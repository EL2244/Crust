import Vrf.Symmetric.Rows.Witness.ShortGame
/-! # The 128-bit form at the work 2^119 -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Ascon128
open Common hiding beside right put
open AsconVrf (Calling)
set_option exponentiation.threshold 600

/-- For each player of the VRF, the ideal game is bounded with each request as a round. At the work 2^119 and 2^64 requests the bound is
0.18, so twice its sum with √(W/2^128) for hiding is below 1/2. The bound in W holds up to the work 2^128. -/
theorem short_level (In : Type) (Γ c z co sa H dg n₀) (Y : Type) (μ : PMF Y) :
    let D := (short In).told Γ (shortCircuit In Γ.K) 9 c z co sa H dg n₀ 0
    let M := shortBeside In (Pt.Ans (R := (shortCircuit In Γ.K).rel) (X := ((short In).form Γ _ 9 c z co sa).X))
    ∀ (A : Calling (D.outputs Y)) q d h n, A.Meets q d h n →
      let ideal := M.keyed.telling (M.world (fun _ => unif _) (.random Pt.law)) (unif _) (unif _) (inMode (passedOn D μ A))
      let W₀ := work q (max d (n + 1)) h; let W' := work q d (h + 2 * n + 3 : ℕ)
      ideal ≤ Ideal.rounds q d h n (2 / 2 ^ 128) (1 / 2 ^ 128) + (n.choose 2 / 2 ^ 192 + W' ^ 3 / 2 ^ 384 + W' ^ 2 / 2 ^ 320) ∧
      (n ≤ 2 ^ 64 → ∀ W : ℝ, W₀ ≤ W → W' ≤ W → W ≤ 2 ^ 128 → ideal ≤ √(16 * W / 2 ^ 128) + (W / 2 ^ 128) ^ 3 + 1 / 2 ^ 61) ∧
      (n ≤ 2 ^ 64 → W₀ ≤ 2 ^ 119 → W' ≤ 2 ^ 119 → ideal ≤ 0.18 ∧ 2 * (√(2 ^ 119 / 2 ^ 128) + ideal) < 1 / 2) := by
  intro D M A q d h n u ideal W₀ W'
  have l := (Top.shortGame In Γ _ 9 c z co sa H dg n₀ 0 (short_exact In) Y μ A q d h n u).2.2.2
  refine ⟨l.1.trans (add_le_add (min_le_right ..) le_rfl), fun a W => l.2 W a, fun a b c => ?_⟩
  have i : ideal ≤ _ := l.2 (2 ^ 119) a b c (by norm_num)
  have r : √(16 * (2 : ℝ) ^ 119 / 2 ^ 128) ≤ 0.177 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s : √((2 : ℝ) ^ 119 / 2 ^ 128) ≤ 0.045 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have t : ((2 : ℝ) ^ 119 / 2 ^ 128) ^ 3 + 1 / 2 ^ 61 ≤ 0.001 := by norm_num
  exact ⟨by linarith, by linarith⟩
/-- Hashes, requests and tests of the player reach the same oracles in the game of the mode. -/
theorem inMode_calls (In Z : Type) (V : Z → Type) (pk) :
    (∀ c (f : Two (fun _ : Hash In => Block) V c → Prop),
      inMode (In := In) (V := V) (fun _ => .ask (.inl (.inl c)) fun y => .ret (f y)) pk = .ask (.inl (.inl c)) fun y => .ret (f y)) ∧
    ∀ m (f : ((short In).frame V).keyed.tested.Reply m → Prop),
      inMode (In := In) (V := V) (fun _ => .ask (.inl (.inr m)) fun y => .ret (f y)) pk = .ask (.inr m) fun y => .ret (f y) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
end Vrf.Symmetric.Rows
