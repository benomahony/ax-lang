import Std

namespace Ax.Syntax

abbrev Name := String

inductive Term where
  | entity : Name → Term
  | bound : Name → Term
  deriving Repr

inductive Expr where
  | truth : Bool → Expr
  | relation : Name → List Term → Expr
  | equal : Term → Term → Option Name → Expr
  | neg : Expr → Expr
  | conj : Expr → Expr → Expr
  | disj : Expr → Expr → Expr
  | implies : Expr → Expr → Expr
  | all : Name → Name → Expr → Expr
  | ex : Name → Name → Expr → Expr
  deriving Repr

structure Parameter where
  name : Name
  typeName : Name
  deriving Repr

inductive RelationMode where
  | closed
  | openWorld
  deriving Repr, DecidableEq

structure Definition where
  name : Name
  parameters : List Parameter
  body : Expr
  assertions : List Expr := []
  deriving Repr

inductive Declaration where
  | finiteType : Name → List Name → Declaration
  | relation : Name → List Parameter → RelationMode → Declaration
  | fact : Name → List Term → Bool → Declaration
  | define : Definition → Declaration
  | assertion : Expr → Declaration
  | prove : Expr → List Name → Declaration
  | deferProof : Name → Expr → Declaration
  | find : Name → Name → Expr → Declaration
  deriving Repr

abbrev Program := List Declaration

end Ax.Syntax
