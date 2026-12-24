import Validator.Statement
/-! The reader of seals reads only pass, tf, om. -/
namespace ByteValidator
variable {V V' : Validator} (p : V.pass = V'.pass) (t : V.tf = V'.tf) (o : V.om = V'.om)
include p t o
theorem table_same : ∀ l, Table V l = Table V' l
  | [] => rfl
  | _ :: l => by funext U φ; simp only [Table, table_same l, Tree.word, p, t, o]
theorem read_same : Seal.Read V = Seal.Read V' := by funext z g a; simp only [Seal.Read, Seal.Holds, table_same p t o]
theorem Few.same (r : Rows V = Rows V') (h : Few V') : Few V := ⟨fun l => table_same p t o l ▸ h.1 l, r ▸ h.2⟩
end ByteValidator
