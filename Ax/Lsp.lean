import Lean.Data.Json
import Ax.Analysis

namespace Ax.Lsp

open Lean (Json toJson)

structure Position where
  line : Nat
  character : Nat
  deriving Repr, DecidableEq

/-- The LSP default encoding is UTF-16, unlike Ax's code-point offsets. -/
def positionAt (source : String) (offset : Nat) : Position :=
  (source.toList.take offset).foldl (fun pos c =>
    if c == '\n' then ⟨pos.line + 1, 0⟩
    else ⟨pos.line, pos.character + (if c.toNat > 65535 then 2 else 1)⟩) ⟨0, 0⟩

private def positionJson (p : Position) : Json :=
  Json.mkObj [("line", toJson p.line), ("character", toJson p.character)]

def diagnosticJson (source : String) (d : Ax.Analysis.Diagnostic) : Json :=
  let start := positionAt source d.position.offset
  let stop := positionAt source (d.position.offset + 1)
  Json.mkObj [
    ("range", Json.mkObj [("start", positionJson start), ("end", positionJson stop)]),
    ("severity", toJson (match d.severity with | .error => 1 | .warning => 2 : Nat)),
    ("code", toJson d.code),
    ("source", toJson "ax"),
    ("message", toJson (d.message ++ "\nHelp: " ++ d.suggestion))]

def diagnostics (source : String) : Array Json :=
  match Ax.Analysis.checkSource source with
  | .ok _ => #[]
  | .error d => #[diagnosticJson source d]

private def response (id result : Json) : Json :=
  Json.mkObj [("jsonrpc", toJson "2.0"), ("id", id), ("result", result)]

private def errorResponse (id : Json) (code : Int) (message : String) : Json :=
  Json.mkObj [("jsonrpc", toJson "2.0"), ("id", id),
    ("error", Json.mkObj [("code", toJson code), ("message", toJson message)])]

private def publish (uri : String) (version : Option Json) (items : Array Json) : Json :=
  let fields := [("uri", toJson uri), ("diagnostics", Json.arr items)]
  let fields := match version with
    | some v => ("version", v) :: fields
    | none => fields
  Json.mkObj [("jsonrpc", toJson "2.0"), ("method", toJson "textDocument/publishDiagnostics"),
    ("params", Json.mkObj fields)]

private def field (j : Json) (key : String) : Except String Json :=
  j.getObjVal? key

private def stringField (j : Json) (key : String) : Except String String := do
  (← field j key).getStr?

private def openDocument (params : Json) : Except String Json := do
  let doc ← field params "textDocument"
  let uri ← stringField doc "uri"
  let source ← stringField doc "text"
  let version ← field doc "version"
  pure (publish uri (some version) (diagnostics source))

private def changeDocument (params : Json) : Except String Json := do
  let doc ← field params "textDocument"
  let uri ← stringField doc "uri"
  let version ← field doc "version"
  let changes ← (← field params "contentChanges").getArr?
  if changes.size != 1 then throw "Expected exactly one full-document change."
  let change ← match changes[0]? with
    | some value => .ok value
    | none => .error "Missing document change."
  match field change "range" with
  | .ok _ => throw "Incremental changes are not supported."
  | .error _ => pure ()
  let source ← stringField change "text"
  pure (publish uri (some version) (diagnostics source))

private def closeDocument (params : Json) : Except String Json := do
  let doc ← field params "textDocument"
  let uri ← stringField doc "uri"
  pure (publish uri none #[])

inductive Phase where
  | initial
  | running
  | shutdown
  | exited : UInt32 → Phase
  deriving Repr, DecidableEq

structure Step where
  phase : Phase
  messages : List Json
  deriving Repr

private def initializeResult : Json :=
  Json.mkObj [
    ("capabilities", Json.mkObj [
      ("positionEncoding", toJson "utf-16"),
      ("textDocumentSync", Json.mkObj [("openClose", toJson true), ("change", toJson (1 : Nat))])]),
    ("serverInfo", Json.mkObj [("name", toJson "Ax")])]

private def reject (phase : Phase) (id : Option Json) (code : Int) (message : String) : Step :=
  ⟨phase, match id with | some value => [errorResponse value code message] | none => []⟩

/-- The transport-independent protocol state machine. Full-text synchronization
    makes each diagnostic publication an analysis of the exact supplied text. -/
private def handleMethod (phase : Phase) (message : Json) (id : Option Json)
    (method : String) : Step := Id.run do
  if method == "exit" then
    return ⟨.exited (if phase == .shutdown then 0 else 1), []⟩
  match phase with
  | .initial =>
    if method == "initialize" then
      match id with
      | some value => return ⟨.running, [response value initializeResult]⟩
      | none => return ⟨phase, []⟩
    else return reject phase id (-32002) "Server not initialized."
  | .shutdown | .exited _ => return reject phase id (-32600) "Server is shutting down."
  | .running =>
    if method == "shutdown" then
      match id with
      | some value => return ⟨.shutdown, [response value Json.null]⟩
      | none => return ⟨phase, []⟩
    if ["textDocument/didOpen", "textDocument/didChange", "textDocument/didClose"].contains method then
      let notification := do
        let params ← field message "params"
        match method with
        | "textDocument/didOpen" => openDocument params
        | "textDocument/didChange" => changeDocument params
        | _ => closeDocument params
      match notification with
      | .ok outgoing => return ⟨phase, [outgoing]⟩
      | .error msg => return reject phase id (-32602) msg
    return reject phase id (-32601) "Method not found."

def handle (phase : Phase) (message : Json) : Step :=
  let id := (field message "id").toOption
  match stringField message "method" with
  | .ok method => handleMethod phase message id method
  | .error _ => reject phase id (-32600) "Invalid request."

end Ax.Lsp
