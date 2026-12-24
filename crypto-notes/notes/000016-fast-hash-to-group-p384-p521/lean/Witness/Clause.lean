/-! # Clauses of a structure, one at a time -/
namespace HashToGroup

/-- The part of `P` that `f` selects, as a statement of its own. -/
def Clause {P Q : Prop} (_ : P → Q) : Prop := Q
/-- The first premise of that part. -/
def Premise {P A Q : Prop} (_ : P → A → Q) : Prop := A

instance {P Q : Prop} (f : P → Q) [d : Decidable Q] : Decidable (Clause f) := d
instance {P A Q : Prop} (f : P → A → Q) [d : Decidable A] : Decidable (Premise f) := d

end HashToGroup
