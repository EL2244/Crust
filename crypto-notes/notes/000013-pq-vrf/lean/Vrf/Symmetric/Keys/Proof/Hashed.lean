import Vrf.Symmetric.Keys.Proof.PlantKeyed
import Vrf.Symmetric.Keys.Proof.Classical
import Vrf.Qrom.Counted
import Vrf.Vole.Proof.Val
/-! # The AES mode with hashed cipher keys -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom
open Vrf.Math (F2 Bits)
variable {U Ω Z C α : Type} {V : Z → Type}

theorem hard_false (μ : PMF U) (t : U → Qrom.Table V) (τ : PMF Ω) : Hard μ t τ (fun _ _ (_ : C) => False) 0 (fun _ => 0) 0 :=
  fun _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ _ => by simp [wins], by simp, ⟨Empty, fun _ => nofun, fun _ => nofun, fun _ => nofun⟩,
    fun _ _ ⟨_, _, h⟩ => h.elim, by simp [Planting.load], by simp [Planting.load], by simp [Planting.heap]⟩
theorem calls_less {o o' : Z → Bool} (h : ∀ z, o' z → o z) {p : Prog Z V α} {n : ℕ} (c : Law.Calls o p n) : Law.Calls o' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (c b hb)
  | ask z k ih =>
    have : (o' z).toNat ≤ (o z).toNat := by have := h z; revert this; cases o' z <;> cases o z <;> simp
    exact ⟨this.trans c.1, fun r => Vole.lawCalls_mono (ih r (c.2 r)) (by omega)⟩
theorem wins_or (τ : PMF Ω) (tab : Ω → Qrom.Table V) (p : Prog Z V α) {win a b : Ω → α → Prop} (h : ∀ w y, win w y → a w y ∨ b w y) :
    wins τ tab p win ≤ wins τ tab p a + wins τ tab p b := by
  have fin (c : Ω → α → Prop) : mean τ (fun w => mean (fixed (tab w) p) fun y => ind (c w y)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_ind_le_one _ _
  rw [wins, wins, wins, ← ENNReal.toReal_add (fin a) (fin b)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin a, fin b⟩) ?_
  simp only [← mean_add]
  exact mean_mono _ fun w _ => mean_mono _ fun y _ => (ind_mono (h w y)).trans (ind_or_le _ _)
theorem modeHashed : ModeHashed := by
  have split {Ω : Type} (u : (Bits 128 → Equiv.Perm (Bits 128)) × ModeHash × Ω) (y : Bits 128 × (Fin 2 → Bits 128))
      (w : modeKey u.1 (fun i => (u.2.1 (y.1, i)).1) (fun i => (u.2.1 (y.1, i)).2) y.2) :
      (hashedCalls Ω).amb u.1 u.2 y ∨ (u.2.1 (y.1, 0)).1 = (u.2.1 (y.1, 1)).1 := by
    by_cases e : (u.2.1 (y.1, 0)).1 = (u.2.1 (y.1, 1)).1
    · exact .inr e
    · refine .inl ((mode_amb ..).2 ⟨fun a b ab => ?_, w⟩)
      fin_cases a <;> fin_cases b <;> first | rfl | exact (e ab).elim | exact (e ab.symm).elim
  refine ⟨fun Ω Z' V' τ tab p j q d h cp => ?_, fun Ω Z' V' τ tab p h l c => (wins_or _ _ p split).trans (add_le_add ?_ ?_)⟩
  · have hd := keyedCalls _ _ _ (hashedCalls Ω) _ 43 (by norm_num) (hashed_crowd τ)
      (five_le _ (by simp only [card_bits, Fintype.card_fin]; decide +kernel))
    rw [mode_weight] at hd
    exact (hd.same (by norm_num) Prod.fst tab (η := 1 / (2 ^ 128 - 1)) split (by rw [card_bits]; norm_num) cp).trans_eq
      (congrArg _ (by norm_num))
  · refine ((keyedClassical _ _ _ (hashedCalls Ω) _).2 (Fintype.card_fin 2) 43 (by norm_num) (hashed_crowd τ) _ _ _ _ (fun _ y => y) p h
      (by rwa [card_bits]) (calls_less (fun z => by rcases z with _ | _ <;> simp) c)).trans ?_
    rw [card_bits, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) h]) (sq_nonneg _)
  · refine ((hard_false _ _ _).same le_rfl Prod.fst tab (η := 1 / 2 ^ 128) (fun _ _ w => .inr w) (by rw [card_bits]; norm_num)
      (.classical c)).trans_eq ?_
    simp only [work, Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero, zero_add]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
end Vrf.Symmetric.Keys
