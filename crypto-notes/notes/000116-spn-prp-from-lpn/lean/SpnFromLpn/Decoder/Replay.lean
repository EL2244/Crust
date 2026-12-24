import SpnFromLpn.Decoder.Parities
import SpnFromLpn.Decoder.Programs

/-!
# Replaying the damaged intervals in order (Step 4)

The decoder is much shorter than the number `M` of intervals, so it cannot go through them. It goes through the tests. It
finds the tests that isolate a damaged interval, reads off the digits of that interval, and counts the tests that isolate an
earlier one. This count sorts the damaged intervals.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset Shared

variable {X ι : Type} {w : X → ι → F2} {B T M d d' : ℕ}

theorem eq_of_digits {a b : ℕ} (ha : a < 2 ^ T) (hb : b < 2 ^ T) (h : ∀ i : Fin T, a.testBit i = b.testBit i) : a = b :=
  Nat.eq_of_testBit_eq fun i => (Nat.lt_or_ge i T).elim (fun lt => h ⟨i, lt⟩) fun le => by
    have := Nat.pow_le_pow_right Nat.two_pos le
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem lt_iff_digits {a b : ℕ} (ha : a < 2 ^ T) (hb : b < 2 ^ T) : a < b ↔
    ∃ i : Fin T, ∀ j : Fin T, (j = i → ¬a.testBit j ∧ b.testBit j) ∧ (i < j → (a.testBit j ↔ b.testBit j)) := by
  have high {j : ℕ} (le : T ≤ j) : a.testBit j = b.testBit j := by
    have := Nat.pow_le_pow_right Nat.two_pos le
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  constructor
  · intro lt
    obtain ⟨i, differ, above⟩ := Nat.exists_most_significant_bit (Nat.xor_ne_zero_iff.2 lt.ne)
    replace differ : a.testBit i ≠ b.testBit i := by simpa using differ
    replace above (j : ℕ) (h : i < j) : a.testBit j = b.testBit j := by simpa using above j h
    have wrong := fun hb ha => lt.not_gt (Nat.lt_of_testBit i hb ha fun j h => (above j h).symm)
    have right : ¬a.testBit i ∧ b.testBit i := by
      revert differ wrong
      cases a.testBit i <;> cases b.testBit i <;> simp
    refine ⟨⟨i, lt_of_not_ge fun le => differ (high le)⟩, fun j => ⟨?_, fun h => by rw [above j h]⟩⟩
    rintro rfl
    exact right
  · rintro ⟨i, h⟩
    refine Nat.lt_of_testBit i (by simpa using ((h i).1 rfl).1) ((h i).1 rfl).2 fun j lt => ?_
    exact (Nat.lt_or_ge j T).elim (fun hj => Bool.eq_iff_iff.2 ((h ⟨j, hj⟩).2 lt)) high

section
variable {s : Finset (Fin M)} {y : Test T} {I J : Fin M}

/-- Some damaged interval passes the test and has the property `P`. This is what the syndrome can tell. -/
def Found (y : Test T) (s : Finset (Fin M)) (P : Fin M → Prop) : Prop := ∃ I ∈ s, Passes y I ∧ P I

theorem Isolates.found_iff (h : Isolates y s I) (P : Fin M → Prop) : Found y s P ↔ P I :=
  ⟨fun ⟨J, hJ, passes, hP⟩ => (h.2 J hJ).1 passes ▸ hP, fun hP => ⟨I, h.1, (h.2 I h.1).2 rfl, hP⟩⟩

/-- A test isolates an interval if and only if it finds exactly one value of each digit. -/
theorem exists_isolates_iff (pos : 0 < T) (small : M ≤ 2 ^ T) : (∃ I, Isolates y s I) ↔
    ∀ b : Fin T, ¬(Found y s (·.val.testBit b = true) ↔ Found y s (·.val.testBit b = false)) := by
  refine ⟨fun ⟨I, h⟩ b => by rw [h.found_iff, h.found_iff]; cases I.val.testBit b <;> simp, fun h => ?_⟩
  obtain ⟨I, hI, passes⟩ : ∃ I ∈ s, Passes y I := by
    by_contra absent
    exact h ⟨0, pos⟩ (iff_of_false (fun ⟨I, hI, h, _⟩ => absent ⟨I, hI, h⟩) fun ⟨I, hI, h, _⟩ => absent ⟨I, hI, h⟩)
  refine ⟨I, hI, fun J hJ => ⟨fun passes' => ?_, fun e => e ▸ passes⟩⟩
  refine Fin.ext (eq_of_digits (T := T) (by omega) (by omega) fun b => ?_)
  cases bJ : J.val.testBit b <;> cases bI : I.val.testBit b
  · rfl
  · exact (h b (iff_of_true ⟨I, hI, passes, bI⟩ ⟨J, hJ, passes', bJ⟩)).elim
  · exact (h b (iff_of_true ⟨J, hJ, passes', bJ⟩ ⟨I, hI, passes, bI⟩)).elim
  · rfl

open Classical in
/-- The tests that isolate an interval before `I`. -/
def earlier (T : ℕ) (s : Finset (Fin M)) (I : Fin M) : Finset (Test T) := {y | ∃ J, Isolates y s J ∧ J < I}

theorem mem_earlier : y ∈ earlier T s I ↔ ∃ J, Isolates y s J ∧ J < I := by simp [earlier]

theorem card_earlier_lt (h : Isolates y s I) (lt : I < J) : #(earlier T s I) < #(earlier T s J) := by
  refine card_lt_card ((ssubset_iff_of_subset fun y hy => ?_).2 ⟨y, mem_earlier.2 ⟨I, h, lt⟩, fun hy => ?_⟩)
  · exact mem_earlier.2 ((mem_earlier.1 hy).imp fun _ h => ⟨h.1, h.2.trans lt⟩)
  · obtain ⟨I', h', lt'⟩ := mem_earlier.1 hy
    exact lt'.ne (h'.unique h)

end

/-- A situation in which the test `y` isolates a damaged interval. -/
structure Slot (damaged : X → Finset (Fin M)) (y : Test T) where
  situation : X
  interval : Fin M
  isolates : Isolates y (damaged situation) interval

/-- The property `P` of an isolated interval can be decided in `d` layers. -/
def Knows (w : X → ι → F2) (B T : ℕ) (damaged : X → Finset (Fin M)) (d : ℕ) (P : X → Fin M → Prop) : Prop :=
  ∀ y : Test T, Layers (fun s : Slot damaged y => w s.situation) B d fun s => P s.situation s.interval

variable {damaged : X → Finset (Fin M)} {P : X → Fin M → Prop}

theorem knows_of_found (h : ∀ y : Test T, Layers w B d fun x => Found y (damaged x) (P x)) : Knows w B T damaged d P :=
  fun y => ((h y).comp Slot.situation).congr fun s => (s.isolates.found_iff _).symm

/-- Few intervals are damaged, and the string `w` gives away their digits. -/
structure Locates (w : X → ι → F2) (B T : ℕ) (damaged : X → Finset (Fin M)) (d : ℕ) : Prop where
  small : M ≤ 2 ^ T
  few : ∀ x, #(damaged x) < T
  wide : Nat.card (Fin T) ≤ B
  tests : Nat.card (Test T) ≤ B
  digits : ∀ (y : Test T) (b : Fin T) (v : Bool), Layers w B d fun x => Found y (damaged x) (·.val.testBit b = v)

namespace Locates
variable (h : Locates w B T damaged d)
include h

theorem isolated {x : X} {I : Fin M} (hI : I ∈ damaged x) : ∃ y : Test T, Isolates y (damaged x) I :=
  exists_isolates ((Nat.card_fin M).le.trans h.small) (h.few x).le hI

theorem isolates (y : Test T) : Layers w B (d + 2) fun x => ∃ I, Isolates y (damaged x) I :=
  (Layers.all h.wide fun b => .binary (fun p q => ¬(p ↔ q)) (h.digits y b true) (h.digits y b false)).congr fun x =>
    exists_isolates_iff (Nat.zero_lt_of_lt (h.few x)) h.small

theorem rank (r : ℕ) : Knows w B T damaged (d + 5) fun x I => #(earlier T (damaged x) I) = r := by
  refine fun y => Layers.count (· = r) h.tests fun y' => ?_
  have compare := Layers.any h.wide fun i => .all h.wide fun j =>
    .binary (fun p q => (j = i → ¬p ∧ q) ∧ (i < j → (p ↔ q))) (h.digits y' j true) (h.digits y j true)
  refine ((Layers.binary And ((h.isolates y').mono (Nat.le_succ _)) compare).comp Slot.situation).congr fun s => ?_
  rw [mem_earlier, ← exists_and_right]
  refine exists_congr fun J => and_congr_right fun hJ => ?_
  simp only [hJ.found_iff, s.isolates.found_iff]
  exact lt_iff_digits (J.isLt.trans_le h.small) (s.interval.isLt.trans_le h.small)

theorem any (known : Knows w B T damaged d' P) (le : d + 2 ≤ d') : Layers w B (d' + 2) fun x => ∃ I ∈ damaged x, P x I := by
  choose φ depth same using fun y => (known y).depth.extend (w := w)
  refine (Layers.any h.tests fun y => .binary And ((h.isolates y).mono le) ⟨depth y⟩).congr fun x => ⟨?_, ?_⟩
  · exact fun ⟨I, hI, hP⟩ => (h.isolated hI).imp fun y hy => ⟨⟨I, hy⟩, (same y ⟨x, I, hy⟩).mp hP⟩
  · exact fun ⟨y, ⟨I, hy⟩, hφ⟩ => ⟨I, hy.1, (same y ⟨x, I, hy⟩).mpr hφ⟩

end Locates

/-- **The replay.** If the `L` factors of a damaged interval can be worked out, then a program of polynomial length
multiplies them all, in order. Its length does not depend on the number of intervals. -/
theorem exists_replay {Γ ρ : Type} [Group Γ] [Finite Γ] {τ : (ρ → F2) → Γ} (hτ : IsCut τ) (d : ℕ) :
    ∃ length : ℕ → ℕ, PolyBounded length ∧ ∀ {X ι : Type} {w : X → ι → F2} {B T M L : ℕ} {damaged : X → Finset (Fin M)}
      (θ : X → Fin M → Fin L → Γ), Locates w B T damaged d → L ≤ B →
      (∀ o, ∀ γ ≠ 1, Knows w B T damaged d fun x I => θ x I o = γ) →
      Program τ w (fun x => total fun I => onlyIf (I ∈ damaged x) (total (θ x I))) (length B) := by
  obtain ⟨length, poly, program⟩ := exists_program_of_layers hτ (d + 8)
  refine ⟨fun B => length B * B * (B + 1), (poly.mul .id).mul (.succ .id), fun {X _ w B T M L damaged} θ h short known => ?_⟩
  let rank (x : X) (I : Fin M) : Fin (B + 1) := ⟨#(earlier T (damaged x) I),
    Nat.lt_succ_of_le ((card_le_univ _).trans (Nat.card_eq_fintype_card.ge.trans h.tests))⟩
  have mono (x : X) (I : Fin M) (hI : I ∈ damaged x) (J : Fin M) (lt : I < J) : rank x I < rank x J :=
    (h.isolated hI).elim fun _ hy => card_earlier_lt hy lt
  -- The factors of the damaged interval of rank `r`, or ones if there is none.
  have (x : X) (r : Fin (B + 1)) : ∃ sorted : Fin L → Γ,
      (∀ I ∈ damaged x, rank x I = r → sorted = θ x I) ∧ ((∀ I ∈ damaged x, rank x I ≠ r) → ∀ o, sorted o = 1) := by
    by_cases taken : ∃ I ∈ damaged x, rank x I = r
    · obtain ⟨I, hI, rfl⟩ := taken
      refine ⟨θ x I, fun J hJ e => congrArg _ ?_, fun absent => (absent I hI rfl).elim⟩
      exact le_antisymm (not_lt.1 fun lt => (mono x J hJ I lt).ne e) (not_lt.1 fun lt => (mono x I hI J lt).ne' e)
    · exact ⟨fun _ => 1, fun I hI e => (taken ⟨I, hI, e⟩).elim, fun _ _ => rfl⟩
  choose sorted hit miss using this
  have factor (r : Fin (B + 1)) (o : Fin L) : Program τ w (fun x => sorted x r o) (length B) := by
    refine program fun γ ne => (h.any (P := fun x I => #(earlier T (damaged x) I) = r.val ∧ θ x I o = γ) (d' := d + 6)
      (fun y => .binary And (h.rank r.val y) ((known o γ ne y).mono (by omega))) (by omega)).congr fun x => ⟨fun e => ?_, ?_⟩
    · by_contra absent
      exact ne (e ▸ miss x r (fun I hI eq => absent ⟨I, hI, congrArg Fin.val eq, hit x r I hI eq ▸ e⟩) o)
    · exact fun ⟨I, hI, eq, e⟩ => (congrFun (hit x r I hI (Fin.ext eq)) o).trans e
  refine ((Program.concat (Φ := fun x r => total (sorted x r)) fun r => .concat (factor r)).mono
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ short))).congr fun x => Eq.symm ?_
  exact total_reindex (rank x) (mono x) (fun I hI => congrArg total (hit x _ I hI rfl)) fun r absent =>
    total_eq_one (miss x r absent)

end SpnFromLpn.Decoder
