import RandomizedEncodings.Filter.Defs
import RandomizedEncodings.Filter.Forms
import RandomizedEncodings.Filter.Bits
import RandomizedEncodings.Calls.Kinds

/-!
# From a filter to a family of symbols (Lemma 10.5)

Give each variable of the filter a vector `v i`. Each linear form of the filter then names a point, and the symbol at
`v` is the weighted sum of the values of `P` at these points. Now move each `v i` by `β i • x`. Every point moves along
a line in the direction `x`, on which `P` is `P x * z ^ n` plus lower powers. The filter kills the lower powers, and
what is left is `P x` times the identity.
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Complexity Finset

variable {F K M Y : Type} [Field F] [Fintype F] [Field K] [Algebra F K] [AddCommGroup M] [Module F M] {n : ℕ}

/-- The sum of the values of `P` on the line `a + t • b`, with the weights of the filter's line `y`. -/
def lineSum (Φ : PowerFilter F) (P : M → K) (y : Φ.Line) (a b : M) : K := ∑ t, Φ.weight y t • P (a + t • b)

/-- The symbol of `P` at `v`, the paper's `Φ(v)`. -/
def symbol (Φ : PowerFilter F) (P : M → K) (v : Φ.Var → M) : K :=
  ∑ y, Φ.lineSum P y (∑ i, Φ.base y i • v i) (∑ i, Φ.direction y i • v i)

variable {Φ : PowerFilter F}

/-- The identity `B Δ_v A = P x • 1`. -/
theorem Selects.sum_symbol (hΦ : Φ.Selects n) {P : M → K} (hP : IsForm F n P) (v : Φ.Var → M) (x : M) (σ τ : Φ.Row) :
    ∑ β, (Φ.B σ β * Φ.A β τ) • Φ.symbol P (v + fun i => Φ.point β i • x) = if σ = τ then P x else 0 := by
  let ξ (y : Φ.Line) (t : F) (i : Φ.Var) : F := Φ.base y i + t * Φ.direction y i
  have moved (β : Φ.Point) : Φ.symbol P (v + fun i => Φ.point β i • x) =
      ∑ y, ∑ t, Φ.weight y t • P (∑ i, ξ y t i • v i + (∑ i, ξ y t i * Φ.point β i) • x) := by
    refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => congrArg (_ • P ·) ?_
    rw [smul_sum, Finset.sum_smul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [smul_smul, ← add_smul, Pi.add_apply, smul_add, smul_smul]
  have filtered (y : Φ.Line) (t : F) :
      ∑ β, (Φ.B σ β * Φ.A β τ) • P (∑ i, ξ y t i • v i + (∑ i, ξ y t i * Φ.point β i) • x) =
        Φ.response n y t σ τ • P x := hP.sum_smul (fun l hl => hΦ.kills l hl y t σ τ) _ x
  calc _ = ∑ y, ∑ t, Φ.weight y t • Φ.response n y t σ τ • P x := by
        simp only [moved, ← filtered, smul_sum]
        refine sum_comm.trans (sum_congr rfl fun y _ => sum_comm.trans ?_)
        exact sum_congr rfl fun t _ => sum_congr rfl fun β _ => smul_comm _ _ _
    _ = _ := by
        simp only [smul_smul, ← Finset.sum_smul, hΦ.passes σ τ]
        split_ifs <;> simp

/-- **Lemma 10.5.** A filter gives a family that represents every bit of every value of `P`, with about the loss of the
filter. Each symbol is a sum of bits of sums along lines, one for each line of the filter. -/
theorem Selects.exists_family [CharP F 2] [Fintype M] {k dim vars points loss lines : ℕ} (hΦ : Φ.Selects n)
    (size : Φ.Within vars points loss lines) (hF : Fintype.card F = 2 ^ k) (hM : Fintype.card M ≤ 2 ^ dim)
    {P : Y → M → K} (hP : ∀ y, IsForm F n (P y)) (χ : K →+ F2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Y → F2),
      IsFamily q (points + dim * vars + (k + k)) (loss * (k * k)) (fun (i : F × M) y => χ (i.1 • P y i.2)) ∧
      Set.range q ⊆ sumsOf lines
        (Set.range fun (i : F × Φ.Line × M × M) y => χ (i.1 • Φ.lineSum (P y) i.2.1 i.2.2.1 i.2.2.2)) := by
  classical
  let _ := ZMod.algebra F 2
  have e : Module.Basis (Fin k) F2 F := Module.finBasisOfFinrankEq F2 F <|
    Nat.pow_right_injective le_rfl ((FiniteField.pow_finrank_eq_card 2 F).trans hF)
  have := e.index_nonempty
  have := size.nonempty
  refine ⟨(Φ.Point × (Φ.Var → M)) × Fin k × Fin k, inferInstance, fun ω y => χ (e ω.2.2 • Φ.symbol (P y) ω.1.2),
    ⟨inferInstance, ?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, pow_add, pow_mul]
    have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    gcongr
    exacts [size.card_point, Nat.one_le_two_pow, size.card_var]
  · rintro ⟨γ, x⟩
    let move (β : Φ.Point) : Φ.Var → M := fun i => Φ.point β i • x
    refine represents_of_field (Ω := Φ.Point × (Φ.Var → M)) (Row := Φ.Row × (Φ.Var → M)) e
      (Δ := fun ω y => Φ.symbol (P y) ω.2) (v := fun y => P y x)
      (fun ω τ => if ω.2 = τ.2 + move ω.1 then Φ.A ω.1 τ.1 else 0)
      (fun σ ω => if ω.2 = σ.2 + move ω.1 then Φ.B σ.1 ω.1 else 0) ?_ ?_ χ γ
    · rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
      exact Nat.mul_le_mul_right _ size.card_row
    · rintro y ⟨σ, v⟩ ⟨τ, v'⟩
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, ite_smul, zero_smul, Fintype.sum_ite_eq', add_left_inj]
      by_cases h : v = v'
      · simpa [h] using hΦ.sum_symbol (hP y) v' x σ τ
      · simp [h]
  · rintro _ ⟨⟨⟨β, v⟩, ι', ι⟩, rfl⟩
    simp only [symbol, smul_sum, map_sum]
    exact sum_mem_sumsOf size.card_line fun l _ => ⟨(e ι, l, _, _), rfl⟩

end RandomizedEncodings.PowerFilter
