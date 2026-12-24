import DepthHierarchy.Arithmetic.Semantics
/-!
# The standard model

The natural numbers, with any oracle, are a model of every theory Tⁱ₂(α). So the theories prove only true sentences.
-/
namespace DepthHierarchy.Arithmetic
open FirstOrder Language

private theorem size_half {x : ℕ} (hx : x ≠ 0) : x.size = (x / 2).size + 1 := by
  simpa only [Nat.bit_bodd_div2, ← Nat.div2_val] using Nat.size_bit (b := x.bodd) (n := x.div2) (by rwa [Nat.bit_bodd_div2])

private theorem size_two_mul {x : ℕ} (hx : x ≠ 0) : (2 * x).size = x.size + 1 := Nat.size_bit (b := false) (by simpa using hx)

private theorem size_two_mul_add_one (x : ℕ) : (2 * x + 1).size = x.size + 1 := Nat.size_bit (b := true) (by simp)

theorem basic_standard (α : ℕ → Prop) (v : Fin 4 → ℕ) : ∀ φ ∈ basic, Holds α φ v := by
  let := standard α
  simp only [basic, List.forall_mem_cons]
  and_intros <;> simp +contextual [Holds, Term.le, leSymb, Structure.funMap, Structure.RelMap, size_two_mul, size_two_mul_add_one,
    Nat.size_pow, Nat.size_le_size]
  any_goals first | omega | (intros; ring1)
  exacts [Nat.mul_le_mul_left_iff, size_half]

theorem standard_model (i : ℕ) (α : ℕ → Prop) : letI := standard α; ℕ ⊨ T₂ i :=
  letI := standard α
  model_T₂_iff.2 ⟨fun φ hφ v => basic_standard α v φ hφ,
    fun _ _ _ _ => realize_inductionAxiom.2 fun zero step x => Nat.rec zero step x⟩

end DepthHierarchy.Arithmetic
