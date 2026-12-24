import WalkPrivacy.SidesBound
import WalkPrivacy.StrayFormBound
/-! privacy joined to stray_forms. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open Reproofs Law MaskedHiding NodeHiding NodeHiding.HidingResults WalkPrivacy World
open PrunedLedger (Params Scheme Hash Nm tbl)
variable {U Q Q' Z : ℕ} [NeZero U] (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ) [NeZero N]
  {Tau Td Ξ Bk St X Str Os Wd Dg Seed Sd Tb Key Tabs Brk : Type}
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  {prf col prg stop fail brk e₁ e₂ : ℝ} (hP : P.Ok) (hU : U ≤ Z + 1) (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512)
  (x : Bool → Ext U (Coins Tau (Nm Z) Ξ Wd N Q) Tau Td Bk Tabs Brk)
include hP hU h1 h2

omit [Finite St] in
/-- the last term of Terms, from one extractor for each side (with 1 in its place it asks nothing) -/
theorem star_priced {cap : ℕ} {In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
    (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
    {g : Test U} (hg : g ≤ wide P) (t : w.Terms P S N H (tbl Z).atom R g prf col prg stop 1)
    (p : ∀ s, w.Priced P S H R (tbl Z).atom g s (x s) fail brk e₁ e₂) :
    w.Terms P S N H (tbl Z).atom R g prf col prg stop (fail + δ + brk + U * (e₁ + e₂)) := by
  refine ⟨t.prf, t.col, t.prg, t.stop, fun s => ?_⟩
  obtain ⟨r, a, b, c, d⟩ := p s
  have := star_bound P S H w R _ s (x s) hP (seeds_apart hU) hg r h1 h2
  have e := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => add_le_add (c i) (d i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  linarith

variable {K F Id Pf Dt Zd As : Type} [Field K] [Finite K] [Finite Zd] [Field F] [CharP F 2] [Finite F] [Algebra K F]
/-- **privacy with stray_forms** -/
theorem privacy_joined (hS : S.Correct) (Su : Setup K F) (hZ : Nat.card Zd = 2 ^ 256)
    (Nd : Tau → NodeFormat K F Id St Pf (Dt × Option Td) Zd As 8) (rl : Id)
    (w : World U Q Tau Td Ξ Bk St _ X Str Os _ _ _ _ _) (hT : w.T = fun τ => at' ((Nd τ).node Su).two rl)
    (app : Tau → _) (hR : ∀ τ, (Nd τ).R.app = branch (app τ) w.Fn τ) (zsc : ∀ td, (Nd (w.Fn td)).ZSC Su)
    (hb : ∀ td i, (w.base td).w (some i) ≠ 0 → ∃ b r, (Nd (w.Fn td)).R.Valid (rl, r) b ∧ i = fun _ => simIn td b)
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8)
    (t : w.Terms P S N H (tbl Z).atom R (stray P) prf col prg stop 1)
    (p : ∀ s, w.Priced P S H R (tbl Z).atom (stray P) s (x s) fail brk e₁ e₂) (e e' : _ → _ → _ → ℚ)
    (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → Ledger P S N H (w.B 8 td i F) Q' Z (e td i F) (e' td i F)) :
    |w.pr0 P S N H (tbl Z).atom R False none' false (End.is true) - w.pr0 P S N H (tbl Z).atom R False none' true (End.is true)|
      ≤ w.mean 8 (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + ε (8 * Q) + stop + (fail + δ + brk + U * (e₁ + e₂))) :=
  privacy P S N H hP hS Su hZ Nd rl w hT app hR zsc hb R
    (star_priced P S N H hP hU h1 h2 x w R (stray_le P) t p) e e' L
end WalkPrivacy.WalkResults
