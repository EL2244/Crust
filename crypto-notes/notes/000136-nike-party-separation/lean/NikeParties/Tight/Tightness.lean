import NikeParties.Statements
import NikeParties.Tight.Lists
import Shared.Complexity.PolyTime.Search.Field
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Protocols that meet the bound (Section 8)

The field has polynomial size, so it is constructed and searched in polynomial time. The bounds that hold with ideal
keys then pass to the real protocol, because agreement and an eavesdropper's success are efficient tests.
-/

noncomputable section

namespace NikeParties

open Complexity Filter Function
open Cryptography (Negligible)

namespace Tight

/-- The field with `q` elements can be listed, its operations are fast, and a uniform key can be cut down to a
uniform element. -/
theorem exists_field {q : ℕ → ℕ} (computed : PolyTime q) (power : ∀ n, ∃ l, q n = 2 ^ (l + 1)) :
    ∃ (F : ℕ → Type) (_ : ∀ n, Field (F n)) (_ : ∀ n, Fintype (F n)) (_ : ∀ n, Coded (F n)) (symbol : ∀ n, Word → F n),
      (∀ n, Fintype.card (F n) = q n) ∧ PField enc F ∧ Listed enc F ∧
      (PTime (ext enc fun _ : ℕ => Word) fun p => symbol p.1 p.2) ∧
      ∀ᶠ n in atTop, (randomWord n).map (symbol n) = unif (F n) := by
  choose l hl using power
  obtain rfl : q = fun n => 2 ^ (l n + 1) := funext hl
  have degree : PTime enc fun n => l n + 1 :=
    ((PTime.const 2).log computed.ptime).congr fun n => (Nat.log_pow one_lt_two _).symm
  have small : PBound enc fun n => Fintype.card (ZMod 2) ^ (l n + 1) := computed.ptime.pbound
  obtain ⟨F⟩ := ComputedExtension.of_small (.const (ZMod 2)) (.const _) degree (fun _ => Nat.succ_pos _) small
  let _ (n : ℕ) : Algebra (ZMod 2) (F.L n) := F.algebra n
  refine ⟨F.L, F.field, F.fintype, F.coded, fun n key => (F.coordinates n).symm (truncate _ key), F.card_eq, F.pfield,
    F.listed (.const _) degree small, F.ptime_iff.2 ?_, ?_⟩
  · simp only [LinearEquiv.apply_symm_apply]
    polytime
  · filter_upwards [eventually_le_two_pow computed.ptime.pbound] with n le
    rw [Nat.pow_le_pow_iff_right one_lt_two] at le
    rw [← law_bijective (F.coordinates n).symm.bijective, law, ← randomWord_map_truncate le, Law.map_map]

/-- A party finds its list by going through all the words, of which there are polynomially many. -/
theorem polyTime_list {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Coded (F n)] {k d : ℕ} [NeZero k]
    {α : ∀ n, Fin (k + d) → F n} {symbol : ∀ n, Word → F n} (field : PField enc F) (listed : Listed enc F)
    (hα : PTime enc α) (hsymbol : PTime (ext enc fun _ : ℕ => Word) fun p => symbol p.1 p.2) (r : ℕ) :
    PolyTime fun p : ℕ × Fin (k + d) × (Fin k → Word) => list (α p.1) r (symbol p.1) p.2.1 p.2.2 := by
  have ⟨_, _, _, _⟩ := field
  have words := listed.piConst (Fin (k + d))
  have search : PTime (ext enc fun _ : ℕ => Fin (k + d) × (Fin k → Word))
    fun p => list (α p.1) r (symbol p.1) p.2.1 p.2.2 := by polytime
  exact (search.pull (fun p : ℕ × Fin (k + d) × (Fin k → Word) => ⟨p.1, p.2⟩) .self).polyTime

variable {O : Oracle} {u : Uniformity} {m : ℕ} [NeZero m] {P : ℕ → Protocol m (List Word)}
  {ideal : ℕ → Law (Transcript m × (Fin m → List Word))}

/-- Whether the lists meet is an efficient test. -/
theorem Indistinguishable.agreement (h : Indistinguishable O u (fun n => (P n).execution) ideal) :
    Negligible fun n => (P n).agreement - (ideal n).pr fun run => ∃ z, ∀ i, z ∈ run.2 i := by
  have first (list : Fin m → List Word) : (∃ z ∈ list 0, ∀ i, z ∈ list i) ↔ ∃ z, ∀ i, z ∈ list i :=
    exists_congr fun z => and_iff_right_of_imp fun h => h 0
  have test := h _ (.pure (g := fun _ run => decide (∃ z ∈ run.2 0, ∀ i, z ∈ run.2 i)) (.of_ptime (by polytime)))
  simp only [Law.bind_pure_comp, Law.pr_map, decide_eq_true_eq, first] at test
  exact test

/-- So is whether an efficient eavesdropper succeeds. -/
theorem Indistinguishable.success (h : Indistinguishable O u (fun n => (P n).execution) ideal)
    {Eve : ℕ → Transcript m → Law (Fin m × Word)} (efficient : PPT O u Eve) :
    Negligible fun n => (P n).success (Eve n) -
      (ideal n).ex fun run => (Eve n run.1).pr fun guess => guess.2 ∈ run.2 guess.1 := by
  have test := h _ ((efficient.pull fun _ (run : Transcript m × (Fin m → List Word)) => run.1).map
    fun _ run guess => decide (guess.2 ∈ run.2 guess.1))
  simp only [Law.pr_bind, Law.pr_map, decide_eq_true_eq] at test
  exact test

end Tight

open Tight

/-- **Proposition 8.1.** -/
theorem tightness : Tightness := by
  rintro O M k d r _ q - - hr computed power large ⟨P, efficient, correct, secure⟩
  obtain ⟨F, _, _, _, symbol, card, field, listed, hsymbol, uniform⟩ := exists_field computed power
  obtain rfl : (fun n => Fintype.card (F n)) = q := funext card
  -- The points of the code are distinct if there is room, and otherwise there is at most one check.
  obtain ⟨α, hα, room⟩ := (Listed.const (Fin (k + d))).exists_injective_of_le listed field.add.zero
  have distinct (n : ℕ) : r ≤ 1 ∨ Injective (α n) := by
    obtain rfl | le := large
    exacts [.inl hr, .inr (room n (by simpa using le n))]
  let output (n : ℕ) := list (α n) r (symbol n)
  have easy := polyTime_list field listed hα hsymbol r
  have ideal := indistinguishable_inGroups ring (output := output) efficient correct secure easy
  refine ⟨fun n => inGroups ring (P n) (output n), isEfficient_inGroups ring efficient easy,
    fun n => hasListSize_list hr (distinct n) (P n), ideal.agreement.congr' ?_, fun Eve hEve => ?_⟩
  · filter_upwards [uniform] with n uniform
    rw [ideal_agreement hr (distinct n) uniform]
  · refine ⟨fun n => max 0 ((inGroups ring (P n) (output n)).success (Eve n) - 1 / (Fintype.card (F n) : ℝ) ^ k),
      (ideal.success hEve).trans_eventually_abs_le ?_, fun n => sub_le_iff_le_add'.1 (le_max_right ..)⟩
    filter_upwards [uniform] with n uniform
    refine (abs_of_nonneg (le_max_left ..)).trans_le ?_
    exact max_le (abs_nonneg _) ((sub_le_sub_left (ideal_success_le uniform ..) _).trans (le_abs_self _))

end NikeParties
