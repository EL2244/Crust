import Vrf.Ring.Proof.PrfBad
/-! # Weak PRF of the mode on an ideal permutation -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Finset Vrf.Ideal
open scoped ENNReal
variable {W₀ : Ideal.World} {A B K : Type} [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] {U : ℕ}

theorem mean_ideal (F : (ideal W₀ A B).Ω → ℝ≥0∞) : mean (ideal W₀ A B).μ F =
    mean (unif (A → B)) fun H => mean (unif (Equiv.Perm B)) fun P => mean W₀.μ fun w => F ((H, P), w) := by
  simp only [mean_bind', mean_pure']
theorem fixed_sample {Z α β : Type} {R : Z → Type} (g : (z : Z) → R z) (q : PMF β) (k : β → Prog Z R α) :
    fixed g (sample q >>= k) = q.bind fun b => fixed g (k b) := rfl

section
variable {W : Ideal.World} {K V : Type} [Fintype K] [Nonempty K] [Fintype V] [Nonempty V]
theorem prfReal_eq (F : Fn W K A V) (D : PrfAdv W U A V) : prfReal F D = (mean W.μ fun ω =>
    mean (unif (Fin U → K)) fun k => mean (fixed (answers ω fun p => (F (k p.1) p.2).val ω) D) ind).toReal := by
  simp only [prfReal, World.pr_eq, fixed_sample, mean_bind, fixed_withValues]
theorem prfIdeal_eq (D : PrfAdv W U A V) : prfIdeal D = (mean W.μ fun ω =>
    mean (unif (Fin U × A → V)) fun f => mean (fixed (answers ω f) D) ind).toReal := by
  simp only [prfIdeal, World.pr_eq, fixed_sample, mean_bind, fixed_withValues]
end

variable [Fintype K]
/-- All that either world draws. -/
def drawn (W₀ : Ideal.World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] (U : ℕ) :
    PMF ((A → B) × W₀.Ω × (Fin U → K) × Equiv.Perm B × (Fin U × A → B)) :=
  (unif _).bind fun H => W₀.μ.bind fun w => (unif _).bind fun k => (unif _).bind fun P => (unif _).map fun f => (H, w, k, P, f)

theorem prf_le_bad (i o : K →+ B) (D : PrfAdv (ideal W₀ A B) U A B) : prf (mode i o) D ≤
    (mean (unif (A → B)) fun H => mean W₀.μ fun w => mean (unif (Fin U → K)) fun k =>
      mean (unif (Equiv.Perm B)) fun P => mean (unif (Fin U × A → B)) fun f =>
      mean (run (answers (W := ideal W₀ A B) ((H, P), w) f) D []) fun r => ind (¬ Good i o H k P f r.2)).toReal := by
  have := coefficient_state (drawn W₀ A B K U) (drawn W₀ A B K U)
    (fun s => answers (W := ideal W₀ A B) ((s.1, s.2.2.2.1), s.2.1)
      fun p => s.2.2.2.1 (s.1 p.2 + i (s.2.2.1 p.1)) + o (s.2.2.1 p.1))
    (fun s => answers (W := ideal W₀ A B) ((s.1, s.2.2.2.1), s.2.1) s.2.2.2.2)
    (fun τ s => ¬ Good i o s.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 τ) le_rfl (fun τ => by
      simp only [drawn, mean_bind, mean_map, sub_zero, ENNReal.ofReal_one, one_mul, not_not, mean_const]
      exact mean_mono _ fun H _ => mean_mono _ fun w _ => mean_mono _ fun k _ => ratio i o H w k τ) D
  simp only [drawn, mean_bind, mean_map, mean_const, zero_add] at this
  refine le_trans (le_of_eq ?_) this
  rw [prf, prfReal_eq, prfIdeal_eq, mean_ideal, mean_ideal]
  congr 3 <;> refine congrArg _ (funext fun H => ?_)
  · rw [mean_comm]; exact congrArg _ (funext fun w => mean_comm _ _ _)
  · exact mean_comm _ _ _

omit [Fintype K] in
theorem card_cls (φ : K →+ B) : ((Nat.card (cls φ).range : ℝ))⁻¹ = Nat.card φ.range / Fintype.card B := by
  have : Nat.card (cls φ).range = Nat.card (B ⧸ φ.range) := by
    rw [AddMonoidHom.range_eq_top.2 (QuotientAddGroup.mk'_surjective _), AddSubgroup.card_top]
  rw [this, ← Nat.card_eq_fintype_card, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range]
  have h1 : (Nat.card φ.range : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  push_cast; field_simp
theorem choose_le_real (q t : ℕ) : (q.choose t : ℝ) ≤ q ^ t / t.factorial := Nat.choose_le_pow_div t q

theorem idealPrf : IdealPrf := by
  intro W₀ A B K _ _ _ _ _ i o hi U D q hD
  refine (prf_le_bad i o D).trans ((ENNReal.toReal_mono ?_ (bad_le i o hD)).trans ?_)
  · have : ∀ {C : Type} [AddCommGroup C] {G : Type} [AddCommGroup G] [Finite G] (φ : G →+ C),
        (Nat.card φ.range : ℝ≥0∞)⁻¹ ≠ ⊤ := fun φ => by
      have : Finite φ.range := Set.finite_range φ
      exact ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.card_pos.ne')
    have a := this (AddMonoidHom.id B); have b := this (cls i); have c := this (cls o); have d := this i; have e := this o
    finiteness
  have cB : Nat.card (AddMonoidHom.id B).range = Fintype.card B := by
    rw [AddMonoidHom.range_eq_top.2 surjective_id, AddSubgroup.card_top, Nat.card_eq_fintype_card]
  have cK : Nat.card i.range = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_congr (Equiv.ofInjective i hi)).symm
  refine le_trans (ENNReal.toReal_add_le.trans (add_le_add_left (ENNReal.toReal_add_le.trans (add_le_add_left
    (ENNReal.toReal_add_le.trans (add_le_add_left (ENNReal.toReal_add_le.trans (add_le_add_left
    ENNReal.toReal_add_le _)) _)) _)) _)) ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    card_cls, cB, cK, pow_one]
  have c2 := choose_le_real q 2; have c3 := choose_le_real q 3; have c5 := choose_le_real q 5
  norm_num [Nat.factorial] at c2 c3 c5
  have t2 : (q.choose 2 : ℝ) * (Fintype.card B : ℝ)⁻¹ ≤ q ^ 2 / (2 * Fintype.card B) := by
    rw [← div_div, div_eq_mul_inv (_ / 2)]; gcongr
  gcongr ?_ + ?_ + ?_ + ?_ + ?_ + ?_
  · gcongr
  · gcongr
  · apply le_of_eq; ring
  · apply le_of_eq; ring

theorem prf_le_one {W : Ideal.World} {K V : Type} [Fintype K] [Nonempty K] [Fintype V] [Nonempty V] (F : Fn W K A V)
    (D : PrfAdv W U A V) : prf F D ≤ 1 := by
  have a : 0 ≤ prfReal F D ∧ prfReal F D ≤ 1 := ⟨W.pr_nonneg _, W.pr_le_one _⟩
  have b : 0 ≤ prfIdeal D ∧ prfIdeal D ≤ 1 := ⟨W.pr_nonneg _, W.pr_le_one _⟩
  rw [prf, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

set_option exponentiation.threshold 700 in
theorem idealPrfAscon : IdealPrfAscon := by
  intro W₀ A B K _ _ _ _ _ i o hB hK hi ho U D q hD
  have h := idealPrf W₀ A _ _ i o hi U D q hD
  have cr : Nat.card o.range = 2 ^ 128 := by
    have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup o.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange o).toEquiv, ho, Nat.card_eq_fintype_card, hK] at e
    omega
  rw [hB, hK, cr] at h
  push_cast at h
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  by_cases hq : (q : ℝ) ≤ 2 ^ 128
  swap
  · have := prf_le_one (mode (W₀ := W₀) (A := A) i o) D
    constructor <;> intro _ <;> refine this.trans ?_ <;> rw [le_div_iff₀ (by positivity)] <;> linarith
  have p2 : (q : ℝ) ^ 2 ≤ q * 2 ^ 128 := by rw [pow_succ' _ 1, pow_one]; gcongr
  have p3 : (q : ℝ) ^ 3 ≤ q * (2 ^ 128) ^ 2 := by rw [pow_succ' _ 2]; gcongr
  have p5 : (q : ℝ) ^ 5 ≤ q * (2 ^ 128) ^ 4 := by rw [pow_succ' _ 4]; gcongr
  constructor <;> intro hU
  · have : (U : ℝ) * q ≤ 2 ^ 29 * q := by gcongr; exact_mod_cast hU
    refine h.trans ?_; norm_num at *; linarith
  · have : (U : ℝ) * q ≤ 2 ^ 30 * q := by gcongr; exact_mod_cast hU
    refine h.trans ?_; norm_num at *; linarith

end Vrf.Ring
