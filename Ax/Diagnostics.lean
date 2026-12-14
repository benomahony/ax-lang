import Ax.ProgramChecking

namespace Ax.Diagnostics

open Ax.ProgramChecking

structure RuleInfo where
  code : String
  message : String
  suggestion : String
  explanation : String
  deriving Repr

/-- The same metadata drives explanations and static-analysis diagnostics. -/
def staticInfo (problem : Problem) : RuleInfo :=
  let (message, suggestion, explanation) : String × String × String := match problem with
    | .duplicateType => ("Type is declared more than once.", "Keep one declaration for this type.",
      "A type name identifies one finite domain in the programme. Redeclaring it would make the domain ambiguous.")
    | .duplicateEntity => ("A finite type contains duplicate entities.", "Remove repeated entities from the type.",
      "A finite domain is a set. Repeating the same entity must not introduce multiple assignments of that entity.")
    | .duplicateRelation => ("Relation or definition is declared more than once.", "Give each relation a unique name.",
      "A relation name identifies one signature and either a primitive relation or a derived definition. It cannot identify both.")
    | .duplicateParameter => ("A parameter name is repeated.", "Give each parameter a distinct name.",
      "A parameter name identifies one position in a relation signature. Repeated names would make variable binding ambiguous.")
    | .duplicateObligation => ("Proof obligation is declared more than once.", "Give each obligation a unique name.",
      "An obligation name identifies a specific proposition. Its identity must be stable when a proof explicitly depends on it.")
    | .unknownType => ("Type is not declared.", "Declare the finite type or correct its name.",
      "Every parameter and quantified variable ranges over a declared finite domain. Ax cannot enumerate an undefined domain.")
    | .unknownRelation => ("Relation is not declared.", "Declare the relation or correct its name.",
      "Every relation reference must resolve to a primitive relation or a definition with a known signature.")
    | .factOnDefinition => ("A derived relation cannot receive a primitive fact.", "State facts only about primitive relations.",
      "Derived relations are determined by the least fixed point of their definitions. Injecting a fact would bypass that semantics.")
    | .invalidFact => ("Fact does not match its relation signature.", "Check the argument count and entity types.",
      "A fact must be ground: every argument is an entity of the corresponding parameter type, with the declared arity.")
    | .invalidDefinition => ("Definition body is not well typed.", "Check relation signatures, variable scope and quantifier types.",
      "Each application must match its signature; bound variables must be in lexical scope with the expected type.")
    | .nonPositiveDefinition => ("Definition contains negation or implication.", "Use positive expressions in definitions; reserve negation and implication for assertions and queries.",
      "The initial recursive evaluator computes a least fixed point by adding consequences. Positive expressions are monotone under set inclusion; unrestricted negation and implication need a different semantic treatment.")
    | .invalidAssertion => ("Assertion is not well typed.", "Check its relation signatures and variable scope.",
      "An assertion is a proposition that must hold in every admissible world. It is checked, never introduced as a premise.")
    | .invalidProof => ("Proof proposition is not well typed.", "Check its relation signatures and variable scope.",
      "A proof request or deferred obligation must be a well-typed proposition in the programme's signature.")
    | .unknownObligation => ("Referenced proof obligation is not declared.", "Declare the obligation or correct its name.",
      "Conditional proofs may use only explicitly named obligations. An unknown name cannot introduce an implicit premise.")
    | .repeatedObligation => ("Proof obligation is referenced more than once.", "List each obligation at most once.",
      "The dependency context is a set of named propositions, not a multiset of evidence.")
    | .invalidQuery => ("Set query is not well typed.", "Check its binder, relation signatures and variable scope.",
      "A set query filters a finite domain with a well-typed proposition whose binder ranges over that domain.")
  ⟨problem.code, message, suggestion, explanation⟩

def staticProblems : List Problem :=
  [.duplicateType, .duplicateEntity, .duplicateRelation, .duplicateParameter,
   .duplicateObligation, .unknownType, .unknownRelation, .factOnDefinition,
   .invalidFact, .invalidDefinition, .nonPositiveDefinition, .invalidAssertion,
   .invalidProof, .unknownObligation, .repeatedObligation, .invalidQuery]

def otherRules : List RuleInfo := [
  ⟨"invalid-character", "Source contains an unsupported character.", "Use a valid identifier or punctuation.",
   "The lexer accepts identifiers, whitespace, comments and the language's punctuation. Unsupported characters cannot become tokens."⟩,
  ⟨"expected-identifier", "An identifier was expected.", "Use a name that starts with a letter or underscore and is not a keyword.",
   "Names identify types, relations, variables, entities and obligations. Reserved keywords cannot be used as names."⟩,
  ⟨"unexpected-token", "A token does not match the grammar.", "Check the expected token in the source diagnostic.",
   "The parser consumes the source grammar deterministically. A missing delimiter or misplaced operator often causes this error."⟩,
  ⟨"expected-declaration", "A declaration keyword was expected.", "Start a declaration with a supported keyword.",
   "A programme consists of declarations such as Type, Relation, Fact, Define, Assert, Prove, Defer and Find."⟩,
  ⟨"parser-budget", "The parser exhausted its termination budget.", "Simplify the expression or report a parser bug.",
   "The reference parser uses an explicit finite bound. Budget exhaustion is not evidence that a proposition is false."⟩,
  ⟨"read-failed", "Source could not be read.", "Check the path, file permissions and input stream.",
   "The executable could not obtain the source text. No semantic judgment was made."⟩,
  ⟨"execution-failed", "Reasoning could not complete.", "Inspect the grounding or model error reported by the executable.",
   "Invalid facts, inconsistent worlds or resource limits are distinct from a successfully refuted proposition."⟩]

def catalog : List RuleInfo :=
  staticProblems.map staticInfo ++ otherRules

def explain (code : String) : Option RuleInfo :=
  catalog.find? (fun info => info.code == code)

def RuleInfo.render (info : RuleInfo) : String :=
  s!"{info.code}: {info.message}\n{info.explanation}\nHelp: {info.suggestion}"

#guard Ax.Typing.unique (catalog.map RuleInfo.code)
#guard staticProblems.length == 16
#guard catalog.all (fun rule => !rule.message.isEmpty && !rule.suggestion.isEmpty && !rule.explanation.isEmpty)
#guard (explain "unknown-type").isSome
#guard (explain "unexpected-token").isSome
#guard (explain "not-a-diagnostic").isNone
#guard (explain "non-positive-definition").map RuleInfo.code == some "non-positive-definition"

end Ax.Diagnostics
