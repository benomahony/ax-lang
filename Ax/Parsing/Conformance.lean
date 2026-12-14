import Ax.Parsing
import Ax.ProgramChecking

namespace Ax.Parsing.Conformance

open Ax.Syntax Ax.Parsing Ax.ProgramChecking

private def parses (s : String) : Bool :=
  match parse s with
  | .ok _ => true
  | .error _ => false

private def checks (s : String) : Bool :=
  match parse s with
  | .error _ => false
  | .ok p =>
    match checkProgram p with
    | .ok _ => true
    | .error _ => false

private def failsAt (s code : String) (offset : Nat) : Bool :=
  match parse s with
  | .ok _ => false
  | .error e => e.code == code && e.offset == offset

def familySource : String := "Type Person = {Alice, Bob, Charlie}.\nRelation parent_of(parent: Person, child: Person) is closed.\nFact parent_of(Alice, Bob).\nFact parent_of(Bob, Charlie).\nDefine ancestor_of(a: Person, p: Person) = parent_of(a, p) or exists q in Person: (parent_of(a, q) and ancestor_of(q, p)) Assert forall p in Person: not ancestor_of(p, p).\nFind {a in Person | ancestor_of(a, Charlie)}."

#guard checks familySource
#guard checks ""
#guard checks "# comment\n"
#guard checks "Type T = {}."
#guard checks "Relation r() is open. Fact not r(). Prove not r()."
#guard checks "Type T = {A}. Relation r(x: T) is closed. Defer proof o: r(A). Prove r(A) assuming o."
#guard checks "Define r() = true Assert true Assert not false."
#guard checks "Assert forall x in T: exists x in T: r(x). Type T = {A}. Relation r(x: T) is closed."
#guard checks "Assert true. # trailing comment"
#guard parses "Fact r(A)." 
#guard !(checks "Fact r(A).")
#guard !(parses "Type T = {A,}.")
#guard !(parses "Type T = {,A}.")
#guard !(parses "Relation r(x: T,) is closed.")
#guard !(parses "Relation r() is missing.")
#guard !(parses "Prove true assuming .")
#guard !(parses "Assert (true.")
#guard !(parses "Assert true false.")
#guard !(parses "Type 123 = {}.")
#guard !(parses "Type Assert = {}.")
#guard failsAt "Assert true" "unexpected-token" 11
#guard failsAt "@" "invalid-character" 0
#guard failsAt "Assert true. extra" "expected-declaration" 13
#guard (match parse "Assert true or false and not true." with
  | .ok [.assertion (.disj (.truth true) (.conj (.truth false) (.neg (.truth true))))] => true
  | _ => false)
#guard (match parse "Assert true implies false implies true." with
  | .ok [.assertion (.implies (.truth true) (.implies (.truth false) (.truth true)))] => true
  | _ => false)
#guard (match parse "Assert true and false and true." with
  | .ok [.assertion (.conj (.conj (.truth true) (.truth false)) (.truth true))] => true
  | _ => false)
#guard (match parse "Assert forall x in T: r(x) and r(A)." with
  | .ok [.assertion (.all "x" "T" (.conj (.relation "r" [.bound "x"]) (.relation "r" [.entity "A"])))] => true
  | _ => false)
#guard (match parseLocated "  Assert true.\nAssert false." with
  | .ok [a, b] => a.offset == 2 && b.offset == 15
  | _ => false)

end Ax.Parsing.Conformance
