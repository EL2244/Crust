import NodeHiding.LedgerHopLoss
import NodeHiding.LedgerPrivacy
/-! ledger_priv with ε_L read for reductions that draw ℬ's coins themselves. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding World
open PrunedLedger (Params Scheme Hash Adv2 Nm tbl)
variable {U Q : ℕ} (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ)
variable [NeZero N] {Tau Td Ξ Bk St X Str Os Wd Dg Seed Sd Tb Key : Type}
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  {g₀ g₁ : Halt U} {prf col prg stop star : ℝ} {Q' Z : ℕ}
section
variable {cap : ℕ} {In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)

theorem ledger_priv_uniform_generic (hP : P.Ok) (hS : S.Correct) {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂)
    (y : Premise P g₀ g₁) (t : w.Terms P S N H (tbl Z).atom R g₀ g₁ prf col prg stop star) {e e' : ℝ}
    (L : w.LedgerU P S N H cap Q' Z e e') :
    |w.pr0 P S N H (tbl Z).atom R never false (some true) - w.pr0 P S N H (tbl Z).atom R never true (some true)|
      ≤ 2 * Z * (e + e' + 3 * Q' / N) + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) := by
  have c : ((invalid.or g₀).or g₁).Covers P := fun R cm B Y h => (y.covers P R cm B Y h).imp_left .inr
  have a := fun s b => (w.to_one P S N H _ R h₁ h₂ hid t s b).trans (add_le_add (w.to_box P S N H _ c s b) le_rfl)
  have k0 := w.ledU P S hP hS L false; have k1 := w.ledU P S hP hS L true
  have n := w.pr0_not P S N H (tbl Z).atom R
  have a1 := a false false; have a2 := a false true; have a3 := a true false; have a4 := a true true
  simp only [Bool.not_false, Bool.not_true] at k0 k1 a1 a2 a3 a4
  rw [abs_le]
  constructor <;> linarith [n false, n true]

omit [NeZero N] in
/-- instance: if ℬ is one program A (as in ledger_priv_instance), Ledger gives LedgerU -/
theorem uniform_of_one {A e e'} (h : ∀ td i F, w.B cap td i F = A) (L : Ledger P S N H A Q' Z e e') (p : 0 ≤ e') :
    w.LedgerU P S N H cap Q' Z e e' := by
  obtain ⟨z, u, a, k, b, c, d, f⟩ := L
  refine ⟨by exact_mod_cast z, fun s x => ?_⟩
  simp only [h]
  exact ⟨u, a, fun _ _ _ _ => ⟨k s, b s, c s, fun K T t n => by simpa only [if_neg n] using d s x K T t⟩,
    fun K T t y => (w.mean_mono fun _ _ _ _ => Rat.cast_le.2 (by simpa only [if_pos y] using d s x K T t)).trans
      (w.mean_const (by exact_mod_cast z)),
    fun j l => (w.mean_mono fun _ _ _ _ => Rat.cast_le.2 (f s j l)).trans (w.mean_const (by exact_mod_cast p))⟩
end

variable {K F Id Pf Dt Zd As : Type} [Field K] [Finite K] [Finite Zd] [Field F] [CharP F 2] [Finite F] [Algebra K F]
/-- for reductions that draw their own coins -/
theorem ledger_priv_uniform (hP : P.Ok) (hS : S.Correct) (Su : Setup K F) (hZ : Nat.card Zd = 2 ^ 256)
    (Nd : Tau → NodeFormat K F Id St Pf (Dt × Option Td) Zd As 8) (rl : Id)
    (w : World U Q Tau Td Ξ Bk St _ X Str Os _ _ _ _ _) (hT : w.T = fun τ => at' ((Nd τ).node Su).two rl)
    (app : Tau → _) (hR : ∀ τ, (Nd τ).R.app = branch (app τ) w.Fn τ) (zsc : ∀ td, (Nd (w.Fn td)).ZSC Su)
    (hb : ∀ td i, (w.base td).w (some i) ≠ 0 → ∃ b r, (Nd (w.Fn td)).R.Valid (rl, r) b ∧ i = fun _ => simIn td b)
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8) (y : Premise P g₀ g₁)
    (t : w.Terms P S N H (tbl Z).atom R g₀ g₁ prf col prg stop star) {e e' : ℝ}
    (L : w.LedgerU P S N H 8 Q' Z e e') :
    |w.pr0 P S N H (tbl Z).atom R never false (some true) - w.pr0 P S N H (tbl Z).atom R never true (some true)|
      ≤ 2 * Z * (e + e' + 3 * Q' / N) + 2 * (prf + col + prg + ε (8 * Q) + stop + star) := by
  have d : 0 ≤ δ := by unfold δ; positivity
  refine (ledger_priv_uniform_generic P S N H w R hP hS d (δ₂ := n0 * δ) (by positivity) ⟨fun td => ?_, fun td i h r => ?_⟩
    y t L).trans (le_of_eq ?_)
  · obtain ⟨L, o⟩ := wi_two_levels (words_card Su) hZ (Nat.card_fin _) _ (node_premises Su (zsc td))
    rw [hT]
    exact ⟨_, _, fun r => o.point (rl, r), fun r => o.proof (rl, r)⟩
  · obtain ⟨b, r', v, rfl⟩ := hb td i h
    rw [hT]
    exact sim_valid w.Fn (hR _) (ids := {rl}) (base := fun _ => b) (fun _ m => ⟨r', m ▸ v⟩) rfl r
  · rw [ε, show 2 * (((Q * 8 : ℕ) : ℝ) * (δ + n0 * δ)) = 2 * (8 * Q) * (n0 + 1) * δ by push_cast; ring]
end NodeHiding.HidingResults
