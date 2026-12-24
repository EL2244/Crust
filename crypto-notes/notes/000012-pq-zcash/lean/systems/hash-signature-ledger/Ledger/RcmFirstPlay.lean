import Ledger.DistinctPairs
import Ledger.OneTreeBothSides
/-! fixed_hash_bound through the play that reads rcm* first -/
namespace PrunedLedger
open Hide KeyedHops Finset Classical
open scoped BigOperators
variable {P : Params} {S : Scheme Nat} {U N Z : Nat} {H : Hash Nat} {b : Bool}
theorem fixed_two (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (H : Hash Nat) {ν} [Fintype ν] [DecidableEq ν]
    (atom : Nat → ν) (A : Adv2 U) {δ : ℚ} (h : ∀ s b u,
      (∀ n, Fix (om H fun _ => 0) [] [] n → UB N (om H fun _ => 0) b (play' P S (A.side P s)) [] [] n u) →
      (𝔼 ρ : ν → Fin N, KeyedHops.ind ((play' P S (A.side P s)).run (om H fun i => ρ (atom i)) = b)) ≤ u + δ) :
    |realFixed P S N H atom (A.side P false) - realFixed P S N H atom (A.side P true)| ≤ 2 * δ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨t, w, g⟩ := one_tree' (S := S) (ω := om H fun _ => 0) (N := N) hP (steps' hP) A
  have a := fun s b => h s b _ (g s b)
  simp only [play_eq' hP hS] at a
  have c : ∀ f : (ν → Fin N) → Bool, (𝔼 ρ, KeyedHops.ind (f ρ = true)) = (𝔼 ρ, KeyedHops.ind (f ρ)) ∧
      (𝔼 ρ, KeyedHops.ind (f ρ = false)) = 1 - 𝔼 ρ, KeyedHops.ind (f ρ) := fun f => ⟨by simp, by
    rw [eq_sub_iff_add_eq, ← expect_add_distrib, ← expect_const (s := (univ : Finset (ν → Fin N))) univ_nonempty (1 : ℚ)]
    exact expect_congr rfl fun ρ _ => by cases f ρ <;> simp [KeyedHops.ind]⟩
  have a1 := a false true; have a2 := a true false; have a3 := a true true; have a4 := a false false
  rw [(c _).1] at a1 a3; rw [(c _).2] at a2 a4
  have := t.sides hN w; have := t.sides_eq (N := N) true w; have := t.sides_eq (N := N) false w
  unfold realFixed; rw [abs_le]; constructor <;> linarith
/-- The first game against A: Leak steers, values come from the hybrid, each pair is compared once -/
noncomputable def gameG (P : Params) (S : Scheme Nat) (H : Hash Nat) (Z : Nat) (A : Adv U) : G1 Tag (Nm Z) :=
  ((gameOne H (play' P S A) .init [] []).once []).named Z []
theorem gameG_stops (A : Adv U) :
    (gameG P S H Z A).stops N = ((gameOne H (play' P S A) .init [] []).named Z []).stops N :=
  (once_same (H := H) (b := true) _ _ _ met0).2.1
theorem fixed_hash_once (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (H : Hash Nat) (A : Adv2 U) {Q Z n : Nat}
    {ε ε' η : ℚ} (used : Nm Z → Bool) (d : ∀ s, (gameOne H (play' P S (A.side P s)) .init [] []).Disc [] [] [])
    (ct : ∀ s K, (gameG P S H Z (A.side P s)).Count K Q Z n)
    (prf : ∀ s b K T, K :: T <:+ keyList Z →
      if used K then redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z (A.side P s)).pg b) ≤ ε
      else (((gameG P S H Z (A.side P s)).pg b).q H keyPos T K).NoUse)
    (ow : ∀ s, ∀ j < Z, avg N (fun y => (gameG P S H Z (A.side P s)).find H N y (some j)) ≤ ε')
    (st : ∀ s, (gameG P S H Z (A.side P s)).stops N ≤ η) :
    |realFixed P S N H (tbl Z).atom (A.side P false) - realFixed P S N H (tbl Z).atom (A.side P true)| ≤
      2 * ((keyList Z).countP used * (ε + Q / N) + Z * ε' + n / N + η) :=
  fixed_two hP hS hN H _ A fun s b u ub => by
    have cl : Closed (τ := Tag) .init := by simp [Closed, St.init]
    obtain ⟨o1, -, o3, o4⟩ := once_same (N := N) (H := H) (b := b) (gameOne H (play' P S (A.side P s)) .init [] []) _ _ (met0 (Z := Z))
    have a := g1_le hN used (keyed_of_disc (once_disc _ _ _ _ _ _ (d s) (fun _ h => h) fun _ h => h) (ct s))
      (o3 _ (dr_play _ .init [] [] [])) (prf s b) (ow s)
    have c := wt_play (Z := Z) hN _ _ _ _ [] _ iv_init cl (ub _ (iv_init.fix cl)) []
    have e : (𝔼 ρ : Nm Z → Fin N, KeyedHops.ind ((play' P S (A.side P s)).run (om H fun i => ρ ((tbl Z).atom i)) = b)) ≤
        KeyedHops.game H (tbl Z).pos N [] _ :=
      Finset.expect_le_expect fun ρ _ => ind_mono fun e => o4 _ nofun (win1_play (ρ := fun c => ρ c) _ .init [] [] []
        ⟨rfl, by simp [St.init], by simp [St.init]⟩ nofun (of_decide_eq_true e) [])
    have := st s
    simp only [gameG] at *; linarith
theorem gameG_only (A : Adv U) (d : (gameOne H (play' P S A) .init [] []).Disc [] [] []) {K T}
    (tn : K :: T <:+ keyList Z) (ρ) :
    (((gameG P S H Z A).pg b).red H keyPos T K ρ (vacant K.1)).Only (·.1 ∈ tagsOf K.1) :=
  red_only tn (once_disc _ _ _ _ _ _ d (fun _ h => h) fun _ h => h).tagged ρ
end PrunedLedger
