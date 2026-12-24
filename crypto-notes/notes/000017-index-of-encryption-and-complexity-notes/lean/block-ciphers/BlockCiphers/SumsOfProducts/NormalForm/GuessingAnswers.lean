import BlockCiphers.SumsOfProducts.NormalForm.ComputableQuestionsAndSplittings

/-! Any function of the answers equals a sum over the guesses that pass certain tests, each an XOR of circuits that
reads one window and no answers (`UAsks.exists_tests`). Since each answer is determined by those of lower rank, the
true answers form the only guess that passes every test (`sum_guess`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- If each value is determined by the values of lower rank, then these values form the unique guess passing
every test. -/
theorem sum_guess {ι : Type} [Fintype ι] [DecidableEq ι] (rank : ι → ℕ) {a : ι → F2} {Q : (ι → F2) → ι → F2}
    (hQ : ∀ i, a i = Q a i) (lower : ∀ ν ν' i, (∀ i', rank i' < rank i → ν i' = ν' i') → Q ν i = Q ν' i)
    (Φ : (ι → F2) → F2) : Φ a = ∑ ν, (∏ i, (Q ν i + (ν i + 1))) * Φ ν := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun ν _ ne => ?_]
  · simp only [← hQ, ← add_assoc, ← F2.ite_eq, ite_true, Finset.prod_const_one, one_mul]
  · by_contra h
    refine ne (Map.Strict.unique (fun i ν ν' => lower ν ν' i) (funext fun i => ?_) (funext hQ))
    have := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) i (Finset.mem_univ i)
    rw [← add_assoc, ← F2.ite_eq, ite_ne_right_iff] at this
    exact this.1.symm

variable {α : Type u} {e : α → Unif.Tree} {Ω Ans New Wn : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (Ans a)]
  [∀ a, Finite (Ans a)] [∀ a, Coded (New a)] [∀ a, Fintype (New a)] [∀ a, DecidableEq (New a)] [∀ a, Coded (Wn a)]
  {D j : ℕ} {m s n : α → ℕ}

/-- Parameters take the place of the answers read by a circuit. -/
theorem UXC.exists_fix {ans : ∀ a, Ans a → Ω a → F2} {U : ∀ a, Submodule F2 (Ω a → F2)} {f : ∀ a, Ω a → F2}
    (h : UXC D j e m s ans U f) :
    ∃ F : ∀ a, (Ans a → F2) → Ω a → F2,
      UXC D j (ext e fun a => Ans a → F2) (fun p => m p.1) (fun p => s p.1) noAnswers (fun p => U p.1)
        (fun p => F p.1 p.2) ∧ ∀ a x, f a x = F a (fun i => ans a i x) x := by
  induction j generalizing α with
  | zero => exact ⟨fun a _ => f a, ⟨h.1.pull _ ptree_ext, fun p => h.2 p.1⟩, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨G, _, _, c, hG, hc, ι, _, _, w, hι, hm, hw, Φ, hΦ, eΦ⟩ := h
    obtain ⟨F, hF, eq⟩ := ih hw
    let E := ext (ext e fun a => Ans a → F2) fun p => G p.1
    have gate : PTree E fun p => ext e G ⟨p.1.1, p.2⟩ := (ptree_ext.pull _ ptree_ext).node PTime.var
    have hι' := hι.pull _ gate
    refine ⟨fun a ν => ∑ g, fun x => Φ ⟨a, g⟩ (Sum.elim ν fun i => F ⟨⟨a, g⟩, i⟩ ν x),
      ⟨fun p => G p.1, inferInstance, inferInstance, _, hG.pull _ ptree_ext, fun p => ⟨(hc p.1).1, rfl⟩,
        fun p => ι ⟨p.1.1, p.2⟩, inferInstance, inferInstance, fun p i => F ⟨⟨p.1.1, p.2⟩, i⟩ p.1.2, hι',
        fun p => hm _, hF.pull
          (fun p : Σ p : Σ p : Σ a, Ans a → F2, G p.1, ι ⟨p.1.1, p.2⟩ => ⟨⟨⟨p.1.1.1, p.1.2⟩, p.2⟩, p.1.1.2⟩)
          ((gate.ext_map ι).node PTree.self.fst.fst.snd),
        fun p y => Φ ⟨p.1.1, p.2⟩ (Sum.elim p.1.2 fun i => y (.inr i)),
        PTime.substAlong (f := Φ) hΦ _ (gate.pull _ ptree_ext) (by unfold E at *; ptime), fun _ _ => rfl⟩,
      fun a x => ?_⟩
    simp only [(hc a).2, Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => (eΦ ⟨a, g⟩ x).trans (congrArg _ (funext ?_))
    rintro (i | i)
    exacts [rfl, eq ⟨⟨a, g⟩, i⟩ x]

/-- Any function of the answers equals a sum over the guesses passing certain tests, which are given by circuits
that read no answers. -/
theorem UAsks.exists_tests {Win : ∀ a, Wn a → Submodule F2 (Ω a → F2)} {q : ∀ a, New a → Ω a → F2}
    (h : UAsks D j e m s n Win noAnswers q) :
    ∃ (win : ∀ a, New a → Wn a) (Q : ∀ a, (New a → F2) → New a → Ω a → F2), PTime e win ∧
      UXC D j (ext (ext e fun a => New a → F2) fun p => New p.1) (fun p => m p.1.1) (fun p => s p.1.1) noAnswers
        (fun p => Win p.1.1 (win p.1.1 p.2)) (fun p => Q p.1.1 p.1.2 p.2) ∧
      ∀ a x (Φ : (New a → F2) → F2), Φ (fun i => q a i x) = ∑ ν, (∏ i, (Q a ν i x + (ν i + 1))) * Φ ν := by
  obtain ⟨hN, -, rank, win, hrank, hwin, hq⟩ := h
  obtain ⟨F, hF, eq⟩ := hq.exists_fix
  let low (a) (ν : New a → F2) (i : New a) : Empty ⊕ New a → F2 :=
    Sum.elim (fun _ => 0) fun i' => if rank a i' < rank a i then ν i' else 0
  have hlow : PTime (ext (ext e fun a => New a → F2) fun p => New p.1) fun p => low p.1.1 p.1.2 p.2 := by
    unfold low
    ptime
  refine ⟨win, fun a ν i => F ⟨a, i⟩ (low a ν i), hwin,
    hF.pull (fun p : Σ p : Σ a, New a → F2, New p.1 => ⟨⟨p.1.1, p.2⟩, _⟩)
      ((PTree.self.fst.fst.node PTree.self.snd).node hlow),
    fun a x => sum_guess (rank a) (fun i => (eq ⟨a, i⟩ x).trans (congrArg (F ⟨a, i⟩ · x) (funext ?_)))
      fun ν ν' i same => congrArg (F ⟨a, i⟩ · x) (funext ?_)⟩
  · rintro (i' | i')
    exacts [i'.elim, ite_apply ..]
  · rintro (i' | i')
    exacts [rfl, ite_congr rfl (same i') fun _ => rfl]

end Pke.UNormalForm
