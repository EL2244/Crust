import Mathlib
import Foundations.Extra

/-! A list of factors is represented by its product and its total size (`Sized`). The reduction `Red A B c σ` says
that each member of `A` is a sum of at most `2 ^ c` members of `B`, each larger by at most `σ`. Reductions can be
composed and multiplied. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

/-- A pair consisting of a product of factors and their total size. -/
abbrev Sized (F : Type) : Type := F × Multiplicative ℕ

variable {F ι : Type} [CommSemiring F] {A A' B B' C : Set (Sized F)} {c c' σ σ' : ℕ}

/-- Each member of `A` is a sum of at most `2 ^ c` members of `B`, the size of each summand exceeding that
of the member of `A` by at most `σ`. -/
def Red (A B : Set (Sized F)) (c σ : ℕ) : Prop :=
  ∀ p ∈ A, ∃ l : Multiset (Sized F), l.card ≤ 2 ^ c ∧ (∀ q ∈ l, q ∈ B ∧ q.2.toAdd ≤ p.2.toAdd + σ) ∧
    p.1 = (l.map Prod.fst).sum

/-- A reduction whose summands come as an indexed family. -/
theorem Red.of_fintype [Fintype ι] (hι : Fintype.card ι ≤ 2 ^ c)
    (h : ∀ p ∈ A, ∃ q : ι → Sized F, (∀ i, q i ∈ B ∧ (q i).2.toAdd ≤ p.2.toAdd + σ) ∧ p.1 = ∑ i, (q i).1) :
    Red A B c σ := by
  intro p hp
  obtain ⟨q, hq, hsum⟩ := h p hp
  refine ⟨Multiset.map q Finset.univ.val, by simpa using hι, Multiset.forall_mem_map_iff.2 fun i _ => hq i, ?_⟩
  rw [hsum, Multiset.map_map]
  exact Finset.sum_eq_multiset_sum ..

theorem Red.of_subset (h : A ⊆ B) : Red A B 0 0 :=
  fun p hp => ⟨{p}, by simp, by simpa using h hp, by simp⟩

theorem Red.refl (A : Set (Sized F)) : Red A A 0 0 := .of_subset subset_rfl

theorem Red.mono (h : Red A B c σ) (hc : c ≤ c') (hσ : σ ≤ σ') : Red A B c' σ' := by
  intro p hp
  obtain ⟨l, hl, hq, hsum⟩ := h p hp
  exact ⟨l, hl.trans (Nat.pow_le_pow_right Nat.two_pos hc),
    fun q hq' => ⟨(hq q hq').1, (hq q hq').2.trans (Nat.add_le_add_left hσ _)⟩, hsum⟩

theorem Red.mono_left (h : Red A B c σ) (hA : A' ⊆ A) : Red A' B c σ := fun p hp => h p (hA hp)

theorem Red.mono_right (h : Red A B c σ) (hB : B ⊆ B') : Red A B' c σ := by
  intro p hp
  obtain ⟨l, hl, hq, hsum⟩ := h p hp
  exact ⟨l, hl, fun q hq' => ⟨hB (hq q hq').1, (hq q hq').2⟩, hsum⟩

theorem Red.trans (h : Red A B c σ) (h' : Red B C c' σ') : Red A C (c + c') (σ + σ') := by
  intro p hp
  obtain ⟨l, hl, hq, hsum⟩ := h p hp
  choose! l' hl' hq' hsum' using h'
  refine ⟨l.bind l', ?_, fun r hr => ?_, ?_⟩
  · rw [Multiset.card_bind, pow_add]
    have := Multiset.sum_le_card_nsmul (l.map (Multiset.card ∘ l')) (2 ^ c')
      (Multiset.forall_mem_map_iff.2 fun q hq₁ => hl' q (hq q hq₁).1)
    exact this.trans (by simpa using Nat.mul_le_mul_right (2 ^ c') hl)
  · obtain ⟨q, hq₁, hr⟩ := Multiset.mem_bind.1 hr
    have := hq q hq₁
    have := hq' q this.1 r hr
    exact ⟨this.1, by omega⟩
  · rw [hsum, Multiset.map_bind, Multiset.sum_bind]
    exact congrArg _ (Multiset.map_congr rfl fun q hq₁ => hsum' q (hq q hq₁).1)

theorem Red.mul_right (h : Red A B c σ) (C : Set (Sized F)) : Red (A * C) (B * C) c σ := by
  rintro _ ⟨p, hp, r, hr, rfl⟩
  obtain ⟨l, hl, hq, hsum⟩ := h p hp
  refine ⟨l.map (· * r), by simpa using hl, Multiset.forall_mem_map_iff.2 fun q hq' => ?_, ?_⟩
  · have := (hq q hq').2
    exact ⟨Set.mul_mem_mul (hq q hq').1 hr, by simp only [Prod.snd_mul, toAdd_mul]; omega⟩
  · simp [hsum, Multiset.sum_map_mul_right]

theorem Red.mul_left (h : Red A B c σ) (C : Set (Sized F)) : Red (C * A) (C * B) c σ := by
  simpa only [mul_comm C] using h.mul_right C

theorem Red.mul (h : Red A B c σ) (h' : Red A' B' c' σ') : Red (A * A') (B * B') (c + c') (σ + σ') :=
  (h.mul_right A').trans (h'.mul_left B)

theorem Red.prod {s : Finset ι} {A B : ι → Set (Sized F)} (h : ∀ i ∈ s, Red (A i) (B i) c σ) :
    Red (∏ i ∈ s, A i) (∏ i ∈ s, B i) (s.card * c) (s.card * σ) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Red.refl 1
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm] using h.1.mul (ih h.2)

theorem Red.iUnion {κ : Sort _} {A : κ → Set (Sized F)} (h : ∀ k, Red (A k) B c σ) : Red (⋃ k, A k) B c σ :=
  fun p hp => let ⟨k, hk⟩ := Set.mem_iUnion.1 hp; h k p hk

theorem Red.union (h : Red A B c σ) (h' : Red A' B c σ) : Red (A ∪ A') B c σ :=
  fun p hp => hp.elim (h p) (h' p)

theorem Red.iUnion_mul {κ : Sort _} {A : κ → Set (Sized F)} (h : ∀ k, Red (A k * A') B c σ) :
    Red ((⋃ k, A k) * A') B c σ := Set.iUnion_mul A A' ▸ .iUnion h

theorem Red.mul_iUnion {κ : Sort _} {A' : κ → Set (Sized F)} (h : ∀ k, Red (A * A' k) B c σ) :
    Red (A * ⋃ k, A' k) B c σ := Set.mul_iUnion A A' ▸ .iUnion h

/-- The factors `A i` are processed one at a time, and `T t` is the state once those in `t` are done. -/
theorem Red.fold [DecidableEq ι] {s : Finset ι} {A B : ι → Set (Sized F)} {T : Finset ι → Set (Sized F)}
    (h : ∀ t ⊆ s, ∀ i ∈ s, i ∉ t → Red (A i * T t) (B i * T (insert i t)) c σ) :
    Red ((∏ i ∈ s, A i) * T ∅) ((∏ i ∈ s, B i) * T s) (s.card * c) (s.card * σ) := by
  induction s using Finset.induction_on with
  | empty => simpa using Red.refl (T ∅)
  | insert i s hi ih =>
    have first := Red.mul_left
      (ih fun t ht j hj => h t (ht.trans (s.subset_insert i)) j (Finset.mem_insert_of_mem hj)) (A i)
    have last := (h s (s.subset_insert i) i (s.mem_insert_self i) hi).mul_left (∏ j ∈ s, B j)
    rw [mul_left_comm (A i) (∏ j ∈ s, B j)] at first
    simpa only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, mul_assoc,
      mul_left_comm (B i)] using first.trans last

end Pke.Keys.Forehead
