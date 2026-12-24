import Foundations.Extra.Counting
import Foundations.PolyTime.Circuit.ClassW
import Foundations.PolyTime.Circuit.Threshold

/-! Circuits that merely exist become uniform relative to advice, by including their description in the code
of the parameters. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Unif

universe u

variable {α : Type u} {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
  [∀ a, Coded (Idx (Y a))]

/-- Relative to its own description, any family of threshold circuits is uniform. -/
theorem exists_uThr {f : ∀ a, X a → Y a} {d : ℕ} {s : α → ℕ} (h : ∀ a, HasThr (f a) d (s a)) :
    ∃ e : α → Tree, UThr e f d s := by
  choose g gate res using fun a => hasThr_iff.1 (h a)
  choose w neg θ hw eq using gate
  let val (a) (q : Fin d × Fin (s a)) := g a q.1 q.2
  have name (a) (l : ℕ) (v : X a → F2) (hv : v ∈ inputs (X a) ∪ {v | ∃ l' : Fin d, l' < l ∧ ∃ i, v = g a l' i}) :
      ∃ c : (Idx (X a) ⊕ F2) ⊕ Fin d × Fin (s a), (∀ q, c = .inr q → q.1 < l) ∧
        ∀ x, v x = c.elim (wire · x) (val a · x) := by
    obtain (⟨i, rfl⟩ | ⟨c, rfl⟩) | ⟨l', hl, i, rfl⟩ := hv
    exacts [⟨.inl (.inl i), nofun, fun _ => rfl⟩, ⟨.inl (.inr c), nofun, fun _ => rfl⟩,
      ⟨.inr (l', i), by rintro _ ⟨⟩; exact hl, fun _ => rfl⟩]
  choose src low hsrc using fun a (q : Fin d × Fin (s a)) j => name a q.1 _ (hw a q.1 q.2 j)
  choose out _ hout using fun a j => name a d _
    ((res a j).imp_right fun ⟨l, i, e⟩ => ⟨l, l.2, i, e⟩)
  let data (a) := (allOf (Idx (X a)), fun q : Fin d × Fin (s a) => q.1,
    fun q : Fin d × Fin (s a) => List.ofFn fun j => (src a q j, neg a q.1 q.2 j),
    fun q : Fin d × Fin (s a) => θ a q.1 q.2, out a)
  have known : PTime (fun a => enc (data a)) data := PTree.self
  refine ⟨_, _, inferInstance, inferInstance, _, _, _, _, val, known.fst, known.snd.fst, known.snd.snd.fst,
    known.snd.snd.snd.fst, known.snd.snd.snd.snd.unlam, fun a => ⟨fun l => ?_, by simp [data], ?_, fun q x => ?_,
      fun x j => hout a j x⟩⟩
  · exact (Finset.card_le_card_of_injOn Prod.snd (t := .univ) (by simp) fun p hp q hq e =>
      Prod.ext (by simp_all [data]) e).trans (by simp)
  · simpa [data, List.mem_ofFn] using fun q j l i e => low a q j (l, i) e
  · refine (eq a q.1 q.2 x).trans (if_congr (Iff.of_eq (congrArg (_ ≤ ·) ?_)) rfl rfl)
    simp only [hsrc, data, List.countP_eq_length_filter, List.ofFn_eq_map, List.filter_map, List.length_map]
    exact Fin.card_filter_eq_length_filter _ _ _ fun j => by simp

/-- Relative to its own description, any family of circuits of class W is uniform. -/
theorem exists_uW {f : ∀ a, X a → Y a} {r : ℕ} {n m : α → ℕ} (h : ∀ a, InW (f a) r (n a) (m a)) :
    ∃ e : α → Tree, UW e f r n m := by
  classical
  choose g gate res using fun a => inW_iff.1 (h a)
  choose w φ hw eq using fun a (q : Fin r × Fin (n a)) => gate a q.1 q.2
  let val (a) (q : Fin r × Fin (n a)) := g a q.1 q.2
  have name (a) (l : ℕ) (v : X a → F2)
      (hv : v ∈ affSpan (inputs (X a) ∪ {v | ∃ l' : Fin r, l' < l ∧ ∃ i, v = g a l' i})) :
      ∃ c : Option (Idx (X a)) ⊕ Fin r × Fin (n a) → F2, (∀ q, c (.inr q) ≠ 0 → q.1 < l) ∧
        ∀ x, v x = xorVal c (val a) x := by
    have unit (u) (c : F2) (hu : ∀ q, u = .inr q → q.1 < l) : ∃ c' : Option (Idx (X a)) ⊕ Fin r × Fin (n a) → F2,
        (∀ q, c' (.inr q) ≠ 0 → q.1 < l) ∧ ∀ x, c * wireVal (val a) x u = xorVal c' (val a) x :=
      ⟨Pi.single u c, fun q hq => hu q (by_contra fun ne => hq (by rw [Pi.single_eq_of_ne' ne])),
        fun x => (xorVal_single ..).symm⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain rfl | (⟨i, rfl⟩ | ⟨c, rfl⟩) | ⟨l', hl, i, rfl⟩ := hv
      · simpa [wireVal] using unit (.inl none) 1 nofun
      · simpa [wireVal, bits] using unit (.inl (some i)) 1 nofun
      · simpa [wireVal] using unit (.inl none) c nofun
      · simpa [wireVal] using unit (.inr (l', i)) 1 (by rintro _ ⟨⟩; exact hl)
    | zero => exact ⟨0, by simp, by simp [xorVal_eq_sum]⟩
    | add _ _ _ _ h h' =>
      obtain ⟨c, hc, e⟩ := h
      obtain ⟨c', hc', e'⟩ := h'
      refine ⟨c + c', fun q hq => ?_, fun x => by rw [xorVal_add, ← e, ← e', Pi.add_apply]⟩
      by_cases h0 : c (.inr q) = 0
      exacts [hc' q (by simpa [h0] using hq), hc q h0]
    | smul b _ _ h =>
      obtain ⟨c, hc, e⟩ := h
      exact ⟨b • c, fun q hq => hc q (right_ne_zero_of_mul hq), fun x => by
        simp only [Pi.smul_apply, e, xorVal_eq_sum, smul_eq_mul, mul_assoc, Finset.mul_sum]⟩
  choose src low hsrc using fun a (q : Fin r × Fin (n a)) j => name a q.1 _ (hw a q j)
  choose out _ hout using fun a j => name a r _
    (affSpan_mono (Set.union_subset_union_right _ (by rintro _ ⟨l, i, e⟩; exact ⟨l, l.2, i, e⟩)) (res a j))
  let data (a) := (allOf (Idx (X a)), fun q : Fin r × Fin (n a) => q.1,
    fun q : Fin r × Fin (n a) => List.ofFn (src a q), m a, φ a, out a)
  have known : PTime (fun a => enc (data a)) data := PTree.self
  have fan : PTime (fun a => enc (data a)) m := known.snd.snd.snd.fst
  have table : PTime (fun a => enc (data a)) φ := known.snd.snd.snd.snd.fst
  refine ⟨_, _, inferInstance, inferInstance, _, _, fun a q l => φ a q fun j => l.getD j 0, _, val, known.fst,
    known.snd.fst, known.snd.snd.fst, by ptime,
    known.snd.snd.snd.snd.snd.unlam,
    fun a => ⟨fun l => ?_, by simp [data], ?_, fun q x => ?_, fun x j => hout a j x⟩⟩
  · exact (Finset.card_le_card_of_injOn Prod.snd (t := .univ) (by simp) fun p hp q hq e =>
      Prod.ext (by simp_all [data]) e).trans (by simp)
  · simpa [data, List.mem_ofFn] using fun q j l i e => low a q j (l, i) e
  · exact (eq a q x).trans (by simp [hsrc, data])

end Pke.Unif
