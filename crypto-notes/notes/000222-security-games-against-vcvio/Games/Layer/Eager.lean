import Games.Layer.Table
/-! On a finite domain the lazy random oracle is a uniform function drawn at the start. -/
open Sylvanite
namespace Games
variable {Q α : Type} {R : Q → Type} [DecidableEq Q] [Fintype Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- A uniform function stays uniform if its value at one point is drawn again. -/
theorem bind_update (d : Q) (ψ : (∀ q, R q) → PMF α) :
    ((PMF.uniformOfFintype (R d)).bind fun u => (PMF.uniformOfFintype (∀ q, R q)).bind fun g => ψ (Function.update g d u)) =
      (PMF.uniformOfFintype (∀ q, R q)).bind ψ := by
  let e : R d × (∀ q, R q) ≃ R d × (∀ q, R q) :=
    ⟨fun p => (p.2 d, Function.update p.2 d p.1), fun p => (p.2 d, Function.update p.2 d p.1), fun p => by simp, fun p => by simp⟩
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun u g => _), ← e.tsum_eq, ENNReal.tsum_prod']
  simp [e, ← Finset.mul_sum]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- The lazy oracle with uniform answers is a uniform function. -/
theorem rom_eager (c : Comp Q R α) : rom (unif R) c = (PMF.uniformOfFintype (∀ q, R q)).bind fun g => c.eval g := by
  rw [rom_eq_table, table_unif]

end Games
