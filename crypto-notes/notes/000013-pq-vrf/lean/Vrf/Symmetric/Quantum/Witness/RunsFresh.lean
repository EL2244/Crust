import Vrf.Symmetric.Quantum.Witness.Figures
/-! # A running transcript with fresh coins, at Ascon's sets of trees -/
noncomputable section
namespace Vrf.Symmetric.Quantum.Witness
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding right

abbrev SentRecord (Γ : Gadget) := Script (S := (lean In Γ 136 sizes (.keyed () 0) 0).S) (AsconVrf.rel In Γ.K) (AsconVrf.St In × Bits (Fin 256))
/-- The salt is the statement with 256 sent bits, and the argument of a challenge is the transcript. -/
abbrev longSent (Γ : Gadget) (b : ℕ) [Fintype (AsconVrf.St In)] [Fintype (SentRecord Γ)] : Sizes :=
  { Salt := AsconVrf.St In × Bits (Fin 256), D := SentRecord Γ, Sent := Bits (Fin 256), Key := Unit, counters := 2 ^ 32,
    num := 2 ^ (b - 64) / 9, den := 2 ^ 64, covers := false, binds := false, neSalt := ⟨⟨0, 0, 0, 0, 0, ()⟩, 0⟩,
    neD := ⟨(⟨0, 0, 0, 0, 0, ()⟩, (⟨0, 0, 0, 0, 0, ()⟩, 0), 0, ()), none, fun _ => none, none⟩ }
/-- **Runs,** with fresh coins and 256 sent bits. The two types are finite. -/
def RunsFreshAt : Prop := EachSet fun Γ b => Finite (St In) ∧ Finite (SentRecord Γ) ∧ ∀ [Fintype (St In)] [Fintype (SentRecord Γ)],
  let L := AsconVrf.form In Γ 136 (longSent Γ b) .fresh (.direct (.refl _))
  let D := withKey In Γ 136 (longSent Γ b) .fresh (.direct (.refl _)) (running (S := L.S) L.R L.X (.refl _)) id rfl
  Levels Pt.law D (unif _) (unif _) (passed D)
/-- The term for fresh coins in Runs is at least 1 from the first request on if nothing is sent, and after 2^64 requests if
128 bits are sent. -/
def FreshVoid : Prop := ∀ (St Sent Salt : Type) [Fintype Sent] [Fintype Salt] (e : St × Sent ↪ Salt) (n W' : ℝ),
  let m := 2 * meet (Key := Unit) (.direct e) .fresh n W'
  (Fintype.card Sent = 1 → 1 ≤ n → 1 ≤ m) ∧ (Fintype.card Sent = 2 ^ 128 → 2 ^ 64 ≤ n → 1 ≤ m)

theorem finite_sentRecord (Γ) : Finite (SentRecord Γ) := by
  let L := lean In Γ 136 sizes (.keyed () 0) 0
  have : Finite L.R.St := finite_st
  have : Finite L.R.M0 := inferInstanceAs (Finite Unit)
  have : Finite L.R.Msg := inferInstanceAs (Finite Unit)
  have := finite_st
  have : Finite L.S.First := inferInstance
  have : Finite ((Fin L.S.ln → L.S.K) × (Fin L.S.ln → L.S.K) × L.R.Msg) := inferInstance
  have : Finite ((Fin L.S.dm → L.S.K) × L.S.K) := inferInstance
  exact @Finite.instProd _ _ inferInstance (@Finite.instProd _ _ inferInstance inferInstance)
theorem running_fresh_le {M t W n : ℝ} {τ : ℕ} (hτ : 9 ≤ τ) (hM : M = 2 ^ 256) (t0 : 0 ≤ t) (ht : t ≤ 1 / 2 ^ 200) (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 100) (n0 : 0 ≤ n)
    (hn : n ≤ 2 ^ 64) :
    √(W * (max (1 / 2 ^ 128) (1 / (2 ^ 136) ^ τ) + t)) + 2 * (n * t + (n ^ 2 / 2 / M + 0)) + √(W * 0) ≤ 1 / 2 ^ 14 + 1 / 2 ^ 15 := by
  rw [hM, max_eq_left (one_div_le_one_div_of_le (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega))),
    mul_zero, Real.sqrt_zero]
  have a : √(W * (1 / 2 ^ 128 + t)) ≤ 5 / 2 ^ 16 := Real.sqrt_le_iff.2 ⟨by positivity,
    (mul_le_mul hW (add_le_add le_rfl ht) (by positivity) (by positivity)).trans (by norm_num)⟩
  have e : n * t ≤ 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hn ht t0 (by positivity)
  have f : n ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ n0 hn 2
  norm_num at a e f ⊢; linarith
theorem runsFreshAt : RunsFreshAt := eachSet fun Γ b v => ⟨finite_st, finite_sentRecord Γ, by
  intro _ _ L D μ A q d h n m w
  have i := (Main.idealGame In Γ 136 (longSent Γ b) .fresh (.direct (.refl _)) (running (S := L.S) L.R L.X (.refl _)) id rfl _ μ q d h n).1 A m
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level h.le_succ i.2 (Main.runs In Γ 136 (longSent Γ b) .fresh (.direct (.refl _)) v.exact (finite_at ..) trivial rfl (.refl _) _ μ _ q d h n i.1).2 ?_
  exact running_fresh_le v.trees card_bits (stuck_nonneg _) (v.stuck (longSent Γ b) rfl rfl rfl ..) (sq_nonneg _) (w.work (c := h) (by linarith)) n0 w.few⟩
theorem freshVoid : FreshVoid := fun _ _ _ _ _ e n W' => by
  simp only [meet]
  refine ⟨fun c a => ?_, fun c a => ?_⟩ <;> rw [c]
  · norm_num; nlinarith
  · have f : ((2 : ℝ) ^ 64) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) a 2
    norm_num at f ⊢; linarith
end Vrf.Symmetric.Quantum.Witness
