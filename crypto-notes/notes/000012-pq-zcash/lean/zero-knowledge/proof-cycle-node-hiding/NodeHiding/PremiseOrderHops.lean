import NodeHiding.SpliceThroughHops
import NodeHiding.WorldDrop
import NodeHiding.LedgerPrivacy
/-! Order of premises: the hops move the event "splice". -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding World
open PrunedLedger (Params Scheme Hash Adv2 Nm tbl)
variable {U Q cap Q' Z : ℕ} (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ) [NeZero N]
  {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key : Type}
  [Finite Td] [Nonempty Td] [Finite St] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
  [Finite Tau] [Nonempty Tau] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed]
  [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)

/-- from 𝒢₂ to 𝒢₁ at half of ε_L, for the program that tests for a splice -/
theorem order_ideal_to_sim (hP : P.Ok) (hS : S.Correct) (s) (e e' : _ → _ → _ → ℚ)
    (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → 0 ≤ e td i F ∧ (w.B cap td i F).Keeps PrunedLedger.Past.Admitted s ⟨[], [], [], false⟩ ∧
      One P S N H (sideHalting P True (fun _ => false) true s (w.B cap td i F) ⟨[], [], [], [], [], []⟩) true Q' Z
        (e td i F) (e' td i F)) :
    w.pr1 P S N H (tbl Z).atom cap splice s none ≤ w.mean cap (fun td i F => idealSplice P S N H Z (w.B cap td i F) s)
      + w.mean cap fun td i F => Z * (e td i F + e' td i F + 3 * Q' / N) := by
  rw [← mean_add]
  refine w.mean_mono fun td i F h => le_trans ?_ ((Rat.cast_le.mpr (one_hop P S hP hS (NeZero.pos N) _
    (sideHalting_keeps P _ _ _ (L td i F h).2.1) (L td i F h).1 (L td i F h).2.2)).trans (le_of_eq (by push_cast; rfl)))
  simp only [tree_eval, decide_eq_true_eq, Pr, draw, E_bind, E_ret, E_map]
  rw [E_unif, Finset.expect_eq_sum_div_card]
  push_cast [KeyedHops.ind, apply_ite (Rat.cast : ℚ → ℝ)]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ _ => E_le _ fun ξ => ?_) (by positivity)
  split_ifs with x y
  exacts [le_rfl, absurd (decide_eq_true (w.drop_splice P S (ξ := ξ) (fun n st => stepD ((w.T (w.Fn td)).res st)
    (w.sim cap (w.Fn td) i F n st) (List.finRange cap)) _ _ _ _ _ x)) y, zero_le_one, le_rfl]

/-- between 𝒢 and 𝒢₁, both ways, for any halt g read from the view (splice, unrec); t bounds prf + col + prg -/
theorem order_real_sim (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (atom : ℕ → Nm Z) {δ₁ δ₂ t stop : ℝ}
    (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) (g : Halt U) (s)
    (t1 : w.hops P S N H atom R invalid s none ≤ t) (t2 : w.hops P S N H atom R (invalid.or g) s none ≤ t)
    (st : w.pr0 P S N H atom R invalid s none + ((unif Td).bind w.base).w none ≤ stop) :
    let ε := √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂)))
    w.pr0 P S N H atom R g s none ≤ w.pr1 P S N H atom cap g s none + 2 * (t + ε) + stop ∧
    w.pr1 P S N H atom cap g s none ≤ w.pr0 P S N H atom R g s none + (t + ε) + stop :=
  w.moves P S N H atom R h₁ h₂ hid g s t1 t2 st

/-- ledger_priv for any game that runs as byte until the first halt of hl (an invalid last input, or the premise
on 𝒢) and then goes on in any way, such as a visible refusal; p s is its chance of output 1 on side s, and
u bounds P_stop + ε* -/
theorem ledger_priv_any (hP : P.Ok) (hS : S.Correct) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) {δ₁ δ₂ t u : ℝ}
    (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) {g₀ g₁ : Halt U} (y : Premise P g₀ g₁) (p : Bool → ℝ)
    (e e' : _ → _ → _ → ℚ) : let q := w.pr0 P S N H (tbl Z).atom R (invalid.or g₀)
    (∀ s, p s ≤ q s (some true) + q s none ∧ 1 - p s ≤ q s (some false) + q s none) →
    (∀ s b, w.hops P S N H (tbl Z).atom R (invalid.or g₀) s (some b) ≤ t) →
    (∀ s, q s none + ((unif Td).bind w.base).w none + w.pr1 P S N H (tbl Z).atom cap g₁ s none ≤ u) →
    (∀ td i F, (w.base td).w (some i) ≠ 0 → Ledger P S N H (w.B cap td i F) Q' Z (e td i F) (e' td i F)) →
    |p false - p true| ≤ w.mean cap (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
      + 2 * (t + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + u) := by
  intro q hp ht hu L
  have c : ((invalid.or g₀).or g₁).Covers P := fun R cm B Y h => (y.covers P R cm B Y h).imp_left .inr
  have a := fun s b => (w.both_ways P S N H (tbl Z).atom R h₁ h₂ hid (hl := invalid.or g₀) (Or.inl trivial) s (some b)).1
  have b := fun s b => (w.pr1_halt (cap := cap) P S N H (tbl Z).atom (invalid.or g₀) g₁ s b).trans
    (add_le_add (w.to_box P S N H _ c s b) le_rfl)
  have k : ∀ s, p s - p (!s) ≤ w.mean cap (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
      + 2 * (t + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + u) := fun s => by
    have x := add_le_add (b s true) (b (!s) false)
    rw [add_add_add_comm, ← mean_add] at x
    have z := x.trans (add_le_add (w.mean_mono (g := fun td i F => 1 + 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
      fun td i F h => by
        obtain ⟨a, u, b, c, d, f, g, k⟩ := L td i F h
        have := (Rat.cast_le (K := ℝ)).mpr (PrunedLedger.LedgerResults.fixed_hash_full hP hS (NeZero.pos N) H _ a u b c d f g k)
        push_cast at this
        have := abs_le.mp this
        cases s <;> simp only [if_true, Bool.false_eq_true, if_false, Bool.not_false, Bool.not_true] <;> linarith) le_rfl)
    rw [mean_add] at z
    linarith [w.mean_one (cap := cap), (hp s).1, (hp !s).2, a s true, a (!s) false, ht s true, ht (!s) false, hu s, hu !s]
  have k0 := k false; have k1 := k true
  rw [abs_le]; constructor <;> simp only [Bool.not_false, Bool.not_true] at k0 k1 <;> linarith
end NodeHiding.HidingResults
