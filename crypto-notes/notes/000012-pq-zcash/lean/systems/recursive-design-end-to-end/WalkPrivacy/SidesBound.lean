import WalkPrivacy.BoundHops
import NodeHiding.NodeBounds
import Ledger.LedgerHopWalk
/-! The bound between the two sides of 𝒢*.  The ledger's bound is proved for the rule of 𝒢*, from the premises Ledger. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open Reproofs Law MaskedHiding NodeHiding NodeHiding.HidingResults WalkPrivacy World
open PrunedLedger (Params Scheme Hash AdvBox Nm tbl)
variable {U Q : ℕ} (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ)

/-- the premises for the programs that run A with rule and walk: early openings, counts, PRF and
preimage bounds; o flips outputs, so the four programs count each bit on each side -/
def Ledger (A : AdvBox U) (Q Z : ℕ) (e e' : ℚ) : Prop := 0 ≤ e ∧ (∀ s, A.Keeps PrunedLedger.Past.Admitted s ⟨[], [], [], false⟩) ∧
  ∀ o s, PrunedLedger.One P S N H (A.side P (·.tx H) o s) (!s) Q Z e e'

theorem narrow_stray : narrow (U := U) P ≤ stray P := by
  rintro s E h R cm Y (⟨a, b, v, m, c⟩ | ⟨a, r, m, t, c⟩)
  exacts [⟨a, .inl ⟨b, v, List.mem_append_right _ m, .inl ⟨.inl c.1, c.2⟩⟩⟩, ⟨a, .inr ⟨r, m, t, fun d => c d.2⟩⟩]

variable [NeZero N] {Tau Td Ξ Bk St X Str Os Wd Dg Seed Sd Tb Key : Type}
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  {g : Test U} {prf col prg stop star : ℝ} {Q' Z : ℕ}
section
variable {cap : ℕ} {In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)

/-- 𝒢* ends with a bit -/
theorem ends_with_bit (atom : ℕ → Nm Z) (s) : w.pr0 P S N H atom R False none' s (End.is false)
    = 1 - w.pr0 P S N H atom R False none' s (End.is true) := w.pr0_not P S N H atom R s

variable (hP : P.Ok) (hS : S.Correct) {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) (c : narrow P ≤ g)
  (t : w.Terms P S N H (tbl Z).atom R g prf col prg stop star) (e e' : _ → _ → _ → ℚ)
  (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → Ledger P S N H (w.B cap td i F) Q' Z (e td i F) (e' td i F))
include hP hS h₁ h₂ hid c t L
/-- The bound holds for any game that agrees with the game `byte` until the first halt, whatever it does afterwards
(a visible refusal, say).  Here p s is its probability of output 1 on side s. -/
theorem privacy_any (p : Bool → ℝ) : let q := w.pr0 P S N H (tbl Z).atom R True g
    (∀ s, p s ≤ q s (End.is true) + (q s End.isStop + q s End.isFound) ∧
      1 - p s ≤ q s (End.is false) + (q s End.isStop + q s End.isFound)) →
    |p false - p true| ≤ w.mean cap (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
      + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) := by
  refine w.main_aux P S N H _ R h₁ h₂ hid c t _ (fun td i F h o => ?_) p
  have r : ∀ A : PrunedLedger.Adv U, led P S N H (tbl Z).atom A true = PrunedLedger.realFixed P S N H (tbl Z).atom A ∧
      led P S N H (tbl Z).atom A false = 1 - led P S N H (tbl Z).atom A true := fun A => by
    refine ⟨?_, by simp only [led, ← Pr_not, Bool.not_eq_true]⟩
    rw [PrunedLedger.realFixed, led, Pr, E_unif, Finset.expect_eq_sum_div_card]
    push_cast [KeyedHops.ind, apply_ite (Rat.cast : ℚ → ℝ)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by congr
  obtain ⟨a, k, n⟩ := L td i F h
  have := (Rat.cast_le (K := ℝ)).mpr (PrunedLedger.ledger_walk hP hS (NeZero.pos N) H _ _ o a k (n o))
  push_cast at this
  rwa [(r _).2, (r _).1, (r _).1]

/-- for any provers with the two levels and any test g that holds narrow; e, e' may depend on ℬ's coins -/
theorem privacy_generic :
    |w.pr0 P S N H (tbl Z).atom R False none' false (End.is true) - w.pr0 P S N H (tbl Z).atom R False none' true (End.is true)|
      ≤ w.mean cap (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) :=
  privacy_any P S N H w R hP hS h₁ h₂ hid c t e e' L (fun s => w.pr0 P S N H (tbl Z).atom R False none' s (End.is true))
    fun s => ⟨w.pr0_halt P S N H _ R g s _, (w.pr0_not P S N H _ R s).ge.trans (w.pr0_halt P S N H _ R g s _)⟩
end

/-- the steps of one id -/
def at' {Id Rt In D₁ D₂ Pt Rc Ob : Type} (T : Two (Id × Rt) In D₁ D₂ Pt Rc Ob) (i : Id) : Two Rt In D₁ D₂ Pt Rc Ob :=
  ⟨fun r => T.Valid (i, r), fun r => T.pt (i, r), fun r => T.att (i, r), fun r => T.res (i, r)⟩

variable {K F Id Pf Dt Zd As : Type} [Field K] [Finite K] [Finite Zd] [Field F] [CharP F 2] [Finite F] [Algebra K F]
/-- **privacy**: Q releases, 8 Q attempts; star bounds the chance that 𝓜
outputs -/
theorem privacy (hP : P.Ok) (hS : S.Correct) (Su : Setup K F) (hZ : Nat.card Zd = 2 ^ 256)
    (Nd : Tau → NodeFormat K F Id St Pf (Dt × Option Td) Zd As 8) (rl : Id)
    (w : World U Q Tau Td Ξ Bk St _ X Str Os _ _ _ _ _) (hT : w.T = fun τ => at' ((Nd τ).node Su).two rl)
    (app : Tau → _) (hR : ∀ τ, (Nd τ).R.app = branch (app τ) w.Fn τ) (zsc : ∀ td, (Nd (w.Fn td)).ZSC Su)
    (hb : ∀ td i, (w.base td).w (some i) ≠ 0 → ∃ b r, (Nd (w.Fn td)).R.Valid (rl, r) b ∧ i = fun _ => simIn td b)
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8)
    (t : w.Terms P S N H (tbl Z).atom R (stray P) prf col prg stop star) (e e' : _ → _ → _ → ℚ)
    (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → Ledger P S N H (w.B 8 td i F) Q' Z (e td i F) (e' td i F)) :
    |w.pr0 P S N H (tbl Z).atom R False none' false (End.is true) - w.pr0 P S N H (tbl Z).atom R False none' true (End.is true)|
      ≤ w.mean 8 (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + ε (8 * Q) + stop + star) := by
  have d : 0 ≤ δ := by unfold δ; positivity
  refine (privacy_generic P S N H w R hP hS d (δ₂ := n0 * δ) (by positivity) ⟨fun td => ?_, fun td i h r => ?_⟩
    (narrow_stray P) t e e' L).trans (le_of_eq ?_)
  · obtain ⟨L, o⟩ := wi_two_levels (words_card Su) hZ (Nat.card_fin _) _ (node_premises Su (zsc td))
    rw [hT]
    exact ⟨_, _, fun r => o.point (rl, r), fun r => o.proof (rl, r)⟩
  · obtain ⟨b, r', v, rfl⟩ := hb td i h
    rw [hT]
    exact sim_valid w.Fn (hR _) (ids := {rl}) (base := fun _ => b) (fun _ m => ⟨r', m ▸ v⟩) rfl r
  · rw [ε, show 2 * (((Q * 8 : ℕ) : ℝ) * (δ + n0 * δ)) = 2 * (8 * Q) * (n0 + 1) * δ by push_cast; ring]
end WalkPrivacy.WalkResults
