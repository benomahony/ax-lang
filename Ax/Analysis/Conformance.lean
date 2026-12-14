import Ax.Analysis
import Ax.Lsp.Conformance

namespace Ax.Analysis.Conformance

open Ax.Analysis

private def accepted (source : String) : Bool :=
  match checkSource source with
  | .ok _ => true
  | .error _ => false

private def rejected (source code : String) (line column : Nat) : Bool :=
  match checkSource source with
  | .ok _ => false
  | .error d =>
    d.code == code && d.position.line == line && d.position.column == column &&
    !d.message.isEmpty && !d.suggestion.isEmpty && decide (d.severity = .error)

#guard accepted "Type T = {A}. Relation r(x: T) is closed. Fact r(A)."
#guard accepted ""
#guard accepted "Assert false."
#guard rejected "Assert true" "unexpected-token" 1 12
#guard rejected "  @" "invalid-character" 1 3
#guard rejected "Type T = {A}.\n  Fact missing(A)." "unknown-relation" 2 3
#guard rejected "Type T = {A}.\nType T = {B}." "duplicate-type" 2 1
#guard rejected "Type T = {A}.\nRelation r(x: T) is closed.\nFact r(B)." "invalid-fact" 3 1
#guard rejected "Define r() = not r()." "non-positive-definition" 1 1
#guard rejected "Prove true assuming absent." "unknown-obligation" 1 1
#guard decide (positionAt "α\nβ" 2 = ⟨2, 2, 1⟩)
#guard decide (positionAt "abc" 99 = ⟨3, 1, 4⟩)
#guard (match checkSource "Fact missing()." with
  | .error d => d.render "bad.ax" == "bad.ax:1:1: error[unknown-relation]: Relation is not declared. Subject: missing.\n  Help: Declare the relation or correct its name."
  | .ok _ => false)

end Ax.Analysis.Conformance
