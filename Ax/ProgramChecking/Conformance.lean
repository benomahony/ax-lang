import Ax.ProgramChecking

namespace Ax.ProgramChecking.Conformance

open Ax.Syntax Ax.ProgramChecking

private def person : Declaration := .finiteType "Person" ["Alice", "Bob", "Charlie"]
private def parent : Declaration :=
  .relation "parent_of" [⟨"a", "Person"⟩, ⟨"p", "Person"⟩] .closed
private def fact : Declaration :=
  .fact "parent_of" [.entity "Alice", .entity "Bob"] true
private def ancestor : Definition := {
  name := "ancestor_of"
  parameters := [⟨"a", "Person"⟩, ⟨"p", "Person"⟩]
  body := .disj
    (.relation "parent_of" [.bound "a", .bound "p"])
    (.ex "q" "Person" (.conj
      (.relation "parent_of" [.bound "a", .bound "q"])
      (.relation "ancestor_of" [.bound "q", .bound "p"])))
  assertions := [
    .all "p" "Person" (.neg (.relation "ancestor_of" [.bound "p", .bound "p"]))]
}
private def family : Program := [person, parent, fact, .define ancestor]
private def query : Declaration :=
  .find "a" "Person" (.relation "ancestor_of" [.bound "a", .entity "Charlie"])
private def claim : Expr := .relation "parent_of" [.entity "Alice", .entity "Bob"]

private def accepted (p : Program) : Bool :=
  match checkProgram p with
  | .ok _ => true
  | .error _ => false

private def rejected (p : Program) (problem : Problem) (i : Nat) : Bool :=
  match checkProgram p with
  | .ok _ => false
  | .error d => decide (d.problem = problem ∧ d.declarationIndex = i)

#guard accepted []
#guard accepted (family ++ [query])
#guard accepted [fact, parent, person]
#guard accepted (family ++ [.assertion (.neg claim)])
#guard accepted (family ++ [.prove claim ["parent_known"], .deferProof "parent_known" claim])
#guard rejected [person, person] .duplicateType 1
#guard rejected [.finiteType "Person" ["Alice", "Alice"]] .duplicateEntity 0
#guard rejected [person, parent, parent] .duplicateRelation 2
#guard rejected (family ++ [.relation "ancestor_of" [] .closed]) .duplicateRelation 4
#guard rejected [person, .relation "r" [⟨"a", "Missing"⟩] .closed] .unknownType 1
#guard rejected [person, .relation "r" [⟨"a", "Person"⟩, ⟨"a", "Person"⟩] .closed] .duplicateParameter 1
#guard rejected [person, fact] .unknownRelation 1
#guard rejected (family ++ [.fact "ancestor_of" [.entity "Alice", .entity "Bob"] true]) .factOnDefinition 4
#guard rejected [person, parent, .fact "parent_of" [.bound "a", .entity "Bob"] true] .invalidFact 2
#guard rejected [person, parent, .fact "parent_of" [.entity "Alice"] true] .invalidFact 2
#guard rejected [person, parent, .define { ancestor with body := .relation "missing" [] }] .invalidDefinition 2
#guard rejected [person, parent, .define { ancestor with body := .neg ancestor.body }] .nonPositiveDefinition 2
#guard rejected [person, parent, .define { ancestor with body := .implies ancestor.body ancestor.body }] .nonPositiveDefinition 2
#guard rejected [person, parent, .define { ancestor with assertions := [.relation "missing" []] }] .invalidAssertion 2
#guard rejected (family ++ [.assertion (.relation "missing" [])]) .invalidAssertion 4
#guard rejected (family ++ [.prove (.relation "missing" []) []]) .invalidProof 4
#guard rejected (family ++ [.prove claim ["missing"]]) .unknownObligation 4
#guard rejected (family ++ [.deferProof "o" claim, .prove claim ["o", "o"]]) .repeatedObligation 5
#guard rejected (family ++ [.deferProof "o" claim, .deferProof "o" claim]) .duplicateObligation 5
#guard rejected (family ++ [.find "a" "Missing" (.truth true)]) .unknownType 4
#guard rejected (family ++ [.find "a" "Person" (.relation "ancestor_of" [.bound "b", .bound "a"])]) .invalidQuery 4

end Ax.ProgramChecking.Conformance
