import Ledger.RcmFirstPlay
import Ledger.PairedMoveRules
import Ledger.AnyAddressWalk
import Ledger.NoOpeningStop
/-! The ledger hop with verdicts by plans and the walk -/
namespace PrunedLedger
open Hide KeyedHops Finset Classical
open scoped BigOperators
variable {N Z U : ℕ} {b : Bool} {H : Hash ℕ} (P : Params)
/-- the counts, PRF and preimage bounds of the full ledger theorem, for one program and one bit -/
def One (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ) (A : PrunedLedger.Adv U) (b : Bool) (Q Z : ℕ) (e e' : ℚ) : Prop :=
  ∃ used : Nm Z → Bool, (keyList Z).countP used ≤ Z ∧ (gameOne H (play' P S A) .init [] []).Cap Z [] ∧
  (∀ K, (gameG P S H Z A).Count K Q Z (2 * Q * Z)) ∧
  (∀ K T, K :: T <:+ keyList Z → if used K then redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z A).pg b) ≤ e
    else (((gameG P S H Z A).pg b).q H keyPos T K).NoUse) ∧
  ∀ j < Z, avg N (fun y => (gameG P S H Z A).find H N y (some j)) ≤ e'
variable (S : Scheme ℕ)
theorem one_hop (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : PrunedLedger.Adv U) (k : A.EarlyOpen ⟨[], [], [], false⟩) {Q e e'}
    (h0 : 0 ≤ e) (o : One P S N H A b Q Z e e') :
    (𝔼 ρ : Nm Z → Fin N, KeyedHops.ind (gameR P S (envR S (om H fun i => ρ ((tbl Z).atom i))) A ⟨[], [], []⟩ ⟨[], []⟩ = b))
      ≤ (gameG P S H Z A).wt N (good b) + Z * (e + e' + 3 * Q / N) := by
  obtain ⟨used, hu, cap, ct, prf, ow⟩ := o
  have d := db_disc H _ fun _ F => UnstoppedGame.early_db (S := S) hP _ k F
  obtain ⟨-, -, o3, o4⟩ := once_same (N := N) (H := H) (b := b) (gameOne H (play' P S A) .init [] []) _ _ (met0 (Z := Z))
  have a := g1_le hN used (keyed_of_disc (once_disc _ _ _ _ _ _ d (fun _ h => h) fun _ h => h) ct)
    (o3 _ (dr_play _ .init [] [] [])) prf ow
  have c : (𝔼 ρ : Nm Z → Fin N, KeyedHops.ind ((play' P S A).run (om H fun i => ρ ((tbl Z).atom i)) = b)) ≤
      KeyedHops.game H (tbl Z).pos N [] _ :=
    Finset.expect_le_expect fun ρ _ => ind_mono fun e => o4 _ nofun (win1_play (ρ := fun c => ρ c) _ .init [] [] []
      ⟨rfl, by simp [St.init], by simp [St.init]⟩ nofun (of_decide_eq_true e) [])
  have st := (gameG_stops _).trans (no_stop hP hN H _ k cap)
  have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).2 hu) (show 0 ≤ e + Q / N by positivity)
  have v : (Z * (e + e' + 3 * Q / N) : ℚ) = Z * (e + Q / N) + Z * e' + (2 * Q * Z : ℕ) / N := by push_cast; ring
  simp only [play_eq' hP hS] at c
  simp only [gameG] at *; linarith

variable {P S}
/-- side 0 outputs 1 or side 1 outputs 0; halts of the walk count for neither -/
theorem ledger_walk (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (H : Hash ℕ) (A : AdvBox U) (tx o) {Q e e'} (h0 : 0 ≤ e)
    (k : ∀ s, A.Keeps Past.Admitted s ⟨[], [], [], false⟩) (c : ∀ s, One P S N H (A.side P tx o s) (!s) Q Z e e') :
    realFixed P S N H (tbl Z).atom (A.side P tx o false) + (1 - realFixed P S N H (tbl Z).atom (A.side P tx o true))
      ≤ 1 + 2 * Z * (e + e' + 3 * Q / N) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨t, w, g⟩ := one_tree' (S := S) (ω := om H fun _ => 0) (N := N) hP (steps' hP) A tx o
  have cl : Closed (τ := Tag) .init := by simp [Closed, St.init]
  have a := fun s => one_hop P S hP hS hN _ (side_keeps A _ _ (k s)) h0 (c s)
  have d := fun s => wt_play (Z := Z) hN _ _ _ _ [] _ iv_init cl (g s _ (iv_init.fix cl)) []
  simp only [gameG, (once_same (H := H) _ _ _ met0).1] at a
  have f : ∀ f : (Nm Z → Fin N) → Bool, (𝔼 ρ, KeyedHops.ind (f ρ = true)) = (𝔼 ρ, KeyedHops.ind (f ρ)) ∧
      (𝔼 ρ, KeyedHops.ind (f ρ = false)) = 1 - 𝔼 ρ, KeyedHops.ind (f ρ) := fun f => ⟨by simp, by
    rw [eq_sub_iff_add_eq, ← expect_add_distrib, ← expect_const (s := (univ : Finset (Nm Z → Fin N))) univ_nonempty (1 : ℚ)]
    exact expect_congr rfl fun ρ _ => by cases f ρ <;> simp [KeyedHops.ind]⟩
  have a0 := a false; have a1 := a true; have d0 := d false; have d1 := d true
  simp only [Bool.not_false, Bool.not_true] at a0 a1 d0 d1
  rw [(f _).1] at a0; rw [(f _).2] at a1
  have := t.sides hN w
  unfold realFixed AdvBox.side at *; linarith
end PrunedLedger
