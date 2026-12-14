import Ax.Lsp

namespace Ax.Lsp

open Lean (Json)

private def maxMessageBytes : Nat := 4 * 1024 * 1024

/-- A bounded header parser. A clean EOF before any header terminates the
    transport; malformed or truncated frames are errors. -/
private def readLength (input : IO.FS.Stream) : IO (Option Nat) := do
  let mut length : Option Nat := none
  let mut seen := false
  for _ in [:32] do
    let line ← input.getLine
    if line.isEmpty then
      if !seen then return none
      throw (IO.userError "Truncated LSP header.")
    seen := true
    if line == "\r\n" || line == "\n" then
      match length with
      | some n => return some n
      | none => throw (IO.userError "Missing Content-Length.")
    match line.splitOn ":" with
    | key :: values =>
      if key.toLower == "content-length" then
        if length.isSome then throw (IO.userError "Duplicate Content-Length.")
        match (String.intercalate ":" values).trim.toNat? with
        | some n =>
          if n == 0 || n > maxMessageBytes then
            throw (IO.userError "LSP message size exceeds supported bounds.")
          length := some n
        | none => throw (IO.userError "Invalid Content-Length.")
    | [] => pure ()
  throw (IO.userError "Too many LSP headers.")

private def readExactly (input : IO.FS.Stream) (length : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    if bytes.size == length then break
    let chunk ← input.read (USize.ofNat (length - bytes.size))
    if chunk.size == 0 then throw (IO.userError "Truncated LSP body.")
    if chunk.size > length - bytes.size then throw (IO.userError "Invalid LSP stream read.")
    bytes := bytes ++ chunk
  return bytes

def readMessage (input : IO.FS.Stream) : IO (Option Json) := do
  match ← readLength input with
  | none => return none
  | some length =>
    let bytes ← readExactly input length
    let text ← match String.fromUTF8? bytes with
      | some text => pure text
      | none => throw (IO.userError "Invalid UTF-8 in LSP body.")
    match Json.parse text with
    | .ok value => return some value
    | .error error => throw (IO.userError error)

def writeMessage (output : IO.FS.Stream) (message : Json) : IO Unit := do
  let bytes := message.compress.toUTF8
  output.putStr s!"Content-Length: {bytes.size}\r\n\r\n"
  output.write bytes
  output.flush

/-- Stdio is exclusively the JSON-RPC transport, with failures on stderr. -/
def serve (input output : IO.FS.Stream) : IO UInt32 := do
  let mut phase := Phase.initial
  repeat
    match ← readMessage input with
    | none => return (if phase == .shutdown then 0 else 1 : UInt32)
    | some message =>
      let step := handle phase message
      phase := step.phase
      for outgoing in step.messages do
        writeMessage output outgoing
      match phase with
      | .exited code => return code
      | _ => pure ()
  return 1

end Ax.Lsp
