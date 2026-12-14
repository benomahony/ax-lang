import Ax.Lsp.Transport

namespace Ax.Lsp.Conformance

open Ax.Lsp
open Lean (Json toJson)

private def notification (method : String) (params : Json) : Json :=
  Json.mkObj [("jsonrpc", toJson "2.0"), ("method", toJson method), ("params", params)]

private def request (method : String) : Json :=
  Json.mkObj [("jsonrpc", toJson "2.0"), ("id", toJson (7 : Nat)), ("method", toJson method)]

private def opened (source : String) : Json :=
  notification "textDocument/didOpen" (Json.mkObj [
    ("textDocument", Json.mkObj [("uri", toJson "file:///family.ax"),
      ("text", toJson source), ("version", toJson (1 : Nat))])])

private def changed (source : String) : Json :=
  notification "textDocument/didChange" (Json.mkObj [
    ("textDocument", Json.mkObj [("uri", toJson "file:///family.ax"),
      ("version", toJson (2 : Nat))]),
    ("contentChanges", Json.arr #[Json.mkObj [("text", toJson source)]])])

private def closed : Json :=
  notification "textDocument/didClose" (Json.mkObj [
    ("textDocument", Json.mkObj [("uri", toJson "file:///family.ax")])])

private def published (step : Step) : Option (Array Json) := do
  let message ← step.messages.head?
  let params ← (message.getObjVal? "params").toOption
  let items ← (params.getObjVal? "diagnostics").toOption
  items.getArr?.toOption

private def diagnosticCode (items : Array Json) : Option String := do
  let item ← items[0]?
  let value ← (item.getObjVal? "code").toOption
  value.getStr?.toOption

#guard decide (positionAt "😀α\nβ" 1 = ⟨0, 2⟩)
#guard decide (positionAt "😀α\nβ" 2 = ⟨0, 3⟩)
#guard decide (positionAt "😀α\nβ" 3 = ⟨1, 0⟩)
#guard decide (positionAt "😀α\nβ" 99 = ⟨1, 1⟩)
#guard (diagnostics "Assert true.").isEmpty
#guard diagnosticCode (diagnostics "Fact missing().") == some "unknown-relation"
#guard diagnosticCode (diagnostics "Assert true") == some "unexpected-token"
#guard diagnosticCode (diagnostics "Define r() = not r().") == some "non-positive-definition"
#guard (handle .initial (request "initialize")).phase == .running
#guard (handle .initial (request "shutdown")).phase == .initial
#guard (handle .initial (request "shutdown")).messages.length == 1
#guard (handle .running (request "shutdown")).phase == .shutdown
#guard (handle .shutdown (notification "exit" Json.null)).phase == .exited 0
#guard (handle .running (notification "exit" Json.null)).phase == .exited 1
#guard (published (handle .running (opened "Fact missing()."))).map Array.size == some 1
#guard (published (handle .running (changed "Relation r() is closed. Fact r()."))).map Array.size == some 0
#guard (published (handle .running closed)).map Array.size == some 0
#guard (handle .running (notification "initialized" Json.null)).messages.isEmpty
#guard (handle .running (request "unsupported")).messages.length == 1
#guard (handle .running (opened "Assert true.")).phase == .running

end Ax.Lsp.Conformance
