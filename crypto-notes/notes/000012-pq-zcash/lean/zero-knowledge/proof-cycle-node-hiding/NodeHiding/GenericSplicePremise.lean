import NodeHiding.SpliceBound
import NodeHiding.LedgerPrivacy
/-! ledger_priv under the splice premise on 𝒢₂, with the same constant. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding World
open PrunedLedger (Params Scheme Hash Adv2 Nm tbl)
variable {U Q : ℕ} (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ)
  [NeZero N] {Tau Td Ξ Bk St X Str Os Wd Dg Seed Sd Tb Key : Type}
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  {prf col prg stop εY : ℝ} {Q' Z : ℕ}
section
variable {cap : ℕ} {In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)

/-- 𝒢 and 𝒢₁ are not halted at splices (the last term of Terms is 0 by never_halts) -/
theorem ledger_priv_generic_ideal_splice (hP : P.Ok) (hS : S.Correct) {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂)
    (t : w.Terms P S N H (tbl Z).atom R never never prf col prg stop 0)
    (Y : ∀ s, w.mean cap (fun td i F => idealSplice P S N H Z (w.B cap td i F) s) ≤ εY) (e e' : _ → _ → _ → ℚ)
    (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → LedgerSplice P S N H (w.B cap td i F) Q' Z (e td i F) (e' td i F)) :
    |w.pr0 P S N H (tbl Z).atom R never false (some true) - w.pr0 P S N H (tbl Z).atom R never true (some true)|
      ≤ w.mean cap (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + εY) := by
  have box : ∀ hl s b, w.pr1 P S N H (tbl Z).atom cap hl s (some b) ≤ w.mean cap fun td i F =>
      ((((PrunedLedger.gameOne H (PrunedLedger.play' P S ((w.B cap td i F).side P s)) .init [] []).named Z []).wt N (KeyedHops.good b)
        + idealSplice P S N H Z (w.B cap td i F) s + Z * (e td i F + e' td i F + 3 * Q' / N) : ℚ) : ℝ) := fun hl s b => by
    refine w.mean_mono fun td i F h => le_trans ?_ (Rat.cast_le.mpr ((one_hop P S hP hS (NeZero.pos N) _
      (sideHalting_keeps P _ _ _ ((L td i F h).2 s).1) (L td i F h).1 (((L td i F h).2 s).2 b)).trans
      (add_le_add (wt_three P S _ s) le_rfl)))
    simp only [tree_eval, decide_eq_true_eq, Pr, draw, E_bind, E_ret, E_map]
    rw [E_unif, Finset.expect_eq_sum_div_card]
    push_cast [KeyedHops.ind, apply_ite (Rat.cast : ℚ → ℝ)]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ _ => E_le _ fun ξ => ?_) (by positivity)
    split_ifs with x y
    exacts [le_rfl, absurd (decide_eq_true (w.drop_halting P S (ξ := ξ) (fun n st => stepD ((w.T (w.Fn td)).res st)
      (w.sim cap (w.Fn td) i F n st) (List.finRange cap)) _ _ _ _ _ x)) y, zero_le_one, le_rfl]
  have a := fun s b => (w.to_one P S N H _ R h₁ h₂ hid t s b).trans (add_le_add (box _ s b) le_rfl)
  have k : ∀ s, w.pr0 P S N H (tbl Z).atom R never s (some true) - w.pr0 P S N H (tbl Z).atom R never (!s) (some true)
      ≤ w.mean cap (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + εY) := fun s => by
    have x := add_le_add (a s true) (a (!s) false)
    rw [pr0_not, add_add_add_comm, ← mean_add] at x
    have u := x.trans (add_le_add (w.mean_mono (g := fun td i F => 1 + 2 * Z * (e td i F + e' td i F + 3 * Q' / N)
        + (idealSplice P S N H Z (w.B cap td i F) s + idealSplice P S N H Z (w.B cap td i F) (!s))) fun td i F h => by
      have := (Rat.cast_le (K := ℝ)).mpr (two_sides (Z := Z) (H := H) P S hP (NeZero.pos N) (w.B cap td i F) s)
      push_cast at this ⊢; linarith) le_rfl)
    rw [mean_add, mean_add, mean_add] at u
    linarith [w.mean_one (cap := cap), Y s, Y (!s)]
  have k0 := k false; have k1 := k true
  rw [abs_le]; constructor <;> simp only [Bool.not_false, Bool.not_true] at k0 k1 <;> linarith
end

variable {K F Id Pf Dt Zd As : Type} [Field K] [Finite K] [Finite Zd] [Field F] [CharP F 2] [Finite F] [Algebra K F]
/-- ledger_priv under Assumption (Y) in the game 𝒢₂, for steps that use the masked proof, with Q releases and 8 Q attempts -/
theorem ledger_priv_ideal_splice (hP : P.Ok) (hS : S.Correct) (Su : Setup K F) (hZ : Nat.card Zd = 2 ^ 256)
    (Nd : Tau → NodeFormat K F Id St Pf (Dt × Option Td) Zd As 8) (rl : Id)
    (w : World U Q Tau Td Ξ Bk St _ X Str Os _ _ _ _ _) (hT : w.T = fun τ => at' ((Nd τ).node Su).two rl)
    (app : Tau → _) (hR : ∀ τ, (Nd τ).R.app = branch (app τ) w.Fn τ) (zsc : ∀ td, (Nd (w.Fn td)).ZSC Su)
    (hb : ∀ td i, (w.base td).w (some i) ≠ 0 → ∃ b r, (Nd (w.Fn td)).R.Valid (rl, r) b ∧ i = fun _ => simIn td b)
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8)
    (t : w.Terms P S N H (tbl Z).atom R never never prf col prg stop 0)
    (Y : ∀ s, w.mean 8 (fun td i F => idealSplice P S N H Z (w.B 8 td i F) s) ≤ εY) (e e' : _ → _ → _ → ℚ)
    (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → LedgerSplice P S N H (w.B 8 td i F) Q' Z (e td i F) (e' td i F)) :
    |w.pr0 P S N H (tbl Z).atom R never false (some true) - w.pr0 P S N H (tbl Z).atom R never true (some true)|
      ≤ w.mean 8 (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + ε (8 * Q) + stop + εY) := by
  have d : 0 ≤ δ := by unfold δ; positivity
  refine (ledger_priv_generic_ideal_splice P S N H w R hP hS d (δ₂ := n0 * δ) (by positivity) ⟨fun td => ?_, fun td i h r => ?_⟩
    t Y e e' L).trans (le_of_eq ?_)
  · obtain ⟨L, o⟩ := wi_two_levels (words_card Su) hZ (Nat.card_fin _) _ (node_premises Su (zsc td))
    rw [hT]
    exact ⟨_, _, fun r => o.point (rl, r), fun r => o.proof (rl, r)⟩
  · obtain ⟨b, r', v, rfl⟩ := hb td i h
    rw [hT]
    exact sim_valid w.Fn (hR _) (ids := {rl}) (base := fun _ => b) (fun _ m => ⟨r', m ▸ v⟩) rfl r
  · rw [ε, show 2 * (((Q * 8 : ℕ) : ℝ) * (δ + n0 * δ)) = 2 * (8 * Q) * (n0 + 1) * δ by push_cast; ring]
end NodeHiding.HidingResults
