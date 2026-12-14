import Ax.Execution

namespace Ax.Execution.Conformance

open Ax.Execution

private def output (source : String) : List String :=
  match executeSource source with
  | .ok results => results.map Result.render
  | .error _ => ["execution-error"]

private def family : String :=
  "Type Person = {Alice, Bob, Charlie}. Relation parent_of(a: Person, p: Person) is closed. Fact parent_of(Alice, Bob). Fact parent_of(Bob, Charlie). Define ancestor_of(a: Person, p: Person) = parent_of(a, p) or exists q in Person: (parent_of(a, q) and ancestor_of(q, p)) Assert forall p in Person: not ancestor_of(p, p). Find {a in Person | ancestor_of(a, Charlie)}."

#guard output family == ["Assert: satisfied", "Find: certain {Alice, Bob}; possible {Alice, Bob}"]
#guard output "" == []
#guard output "Assert true. Assert false. Prove false." == ["Assert: satisfied", "Assert: failed (refuted)", "Prove: refuted"]
#guard output "Relation r() is open. Assert r(). Prove r()." == ["Assert: failed (contingent)", "Prove: contingent"]
#guard output "Relation r() is open. Defer proof o: r(). Prove r() assuming o." ==
  ["Defer o: unresolved (contingent)", "Prove: entailed assuming o"]
#guard output "Relation r() is closed. Fact r(). Defer proof o: r(). Prove r() assuming o." ==
  ["Defer o: discharged", "Prove: entailed"]
#guard output "Relation r() is open. Defer proof o: r(). Prove true assuming o." ==
  ["Defer o: unresolved (contingent)", "Prove: entailed"]
#guard output "Relation r() is closed. Defer proof o: r(). Prove r() assuming o." ==
  ["Defer o: unresolved (refuted)", "Prove: inconsistent assuming o"]
#guard output "Type T = {A, B}. Relation r(x: T) is open. Fact r(A). Find {x in T | r(x)}." ==
  ["Find: certain {A}; possible {A, B}"]
#guard output "Type T = {A, B}. Relation r(x: T) is open. Fact not r(A). Find {x in T | r(x)}." ==
  ["Find: certain {}; possible {B}"]
#guard output "Type T = {}. Find {x in T | true}." == ["Find: certain {}; possible {}"]
#guard output "Type T = {A, B}. Relation r(x: T) is closed. Fact r(A). Define s(x: T) = false Assert r(x)." ==
  ["Assert: failed (refuted)"]
#guard output "Type T = {}. Define s(x: T) = false Assert false." == ["Assert: satisfied"]
#guard output "Relation r() is closed. Assert r(). Prove r()." == ["Assert: failed (refuted)", "Prove: refuted"]
#guard output "Relation r() is closed. Fact r(). Fact not r()." == ["execution-error"]
#guard output "Fact missing()." == ["execution-error"]
#guard output "Assert" == ["execution-error"]
#guard output "Relation r() is open. Defer proof a: r(). Defer proof b: true. Prove r() assuming a, b." ==
  ["Defer a: unresolved (contingent)", "Defer b: discharged", "Prove: entailed assuming a"]
#guard (match executeSource "Assert false." with
  | .ok results => results.any Result.assertionFailed
  | .error _ => false)
#guard (match executeSource "Prove false." with
  | .ok results => !(results.any Result.assertionFailed)
  | .error _ => false)
#guard (match executeSource "Type T = {A,B,C,D,E,F,G,H,I,J,K,L,M}. Relation r(x: T) is open." with
  | .error (.modelError (.unknown _)) => true
  | _ => false)


-- Equality is evaluated over entity identity within a resolved finite sort.
#guard output "Type T = {A,B}. Prove A = A. Prove A = B." == ["Prove: entailed", "Prove: refuted"]
#guard output "Type T = {A,B}. Assert forall x in T: x = x." == ["Assert: satisfied"]
#guard output "Type T = {A,B}. Find {x in T | x = B}." == ["Find: certain {B}; possible {B}"]
#guard output "Type T = {A,B}. Define same(x: T,y: T) = x = y. Prove same(A,B)." == ["Prove: refuted"]
#guard output "Type T = {A,B}. Define same(x: T,y: T) = x = y. Prove same(A,A)." == ["Prove: entailed"]
#guard output "Type T = {A,B}. Prove not A = B and A = A." == ["Prove: entailed"]
#guard output "Type T = {A}. Type U = {A}. Prove A = A." == ["execution-error"]
#guard output "Type T = {A}. Type U = {A}. Prove A = A in T." == ["Prove: entailed"]
#guard output "Type T = {A}. Type U = {A}. Assert forall x in T: x = A." == ["Assert: satisfied"]
#guard output "Type T = {A}. Type U = {A}. Assert forall x in T: forall y in U: x = y." == ["execution-error"]
#guard output "Type T = {A}. Prove A = B." == ["execution-error"]
#guard output "Type T = {A}. Prove A = A in Missing." == ["execution-error"]
#guard output "Type T = {}. Assert forall x in T: x = x." == ["Assert: satisfied"]
#guard output "Type T = {A,B}. Relation r(x: T) is open. Find {x in T | x = A and r(x)}." ==
  ["Find: certain {}; possible {A}"]

end Ax.Execution.Conformance
