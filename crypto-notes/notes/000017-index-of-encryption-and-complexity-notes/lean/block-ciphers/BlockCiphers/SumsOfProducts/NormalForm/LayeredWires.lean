import BlockCiphers.SumsOfProducts.NormalForm.AdditiveBits

/-! In a polynomial-time computable layered circuit (`UWires`), a level-zero wire reads at most one letter, and
every other wire is a function of `m` XORs of lower wires. Level-zero wires are additive if each letter lies in a
computable window, and the wires up to a given level can be numbered (`UWires.exists_numbering`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- A computed circuit, given by wires with levels. A wire of level zero is read from at most one letter, and
any other wire is a computed function of `m` XORs of wires of lower level. -/
def UWires {α : Type u} (e : α → Unif.Tree) {X At Wi : α → Type} [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)]
    [∀ a, Coded (At a)] [∀ a, Finite (At a)] [∀ a, Coded (Wi a)] [∀ a, Fintype (Wi a)] (m : α → ℕ)
    (L : ∀ a, Submodule F2 (X a → F2) → Submodule F2 ((At a → F2) → F2))
    (val : ∀ a, Wi a → (At a → F2) → F2) (lev : ∀ a, Wi a → ℕ) : Prop :=
  ∃ (inp : ∀ a, Wi a → Option (X a)) (ins : ∀ a, Wi a → Fin (m a) → Wi a → F2),
    PTime e lev ∧ PTime e inp ∧ PTime e ins ∧
    (PEval (sub (ext e Wi) fun p => lev p.1 p.2 = 0) fun p => val p.1.1 p.1.2) ∧
    (∀ a i, lev a i = 0 → val a i ∈ L a ((inp a i).elim ⊥ fun x => F2 ∙ Pi.single x 1)) ∧
    (∀ a i k i', ins a i k i' ≠ 0 → lev a i' < lev a i) ∧
    UDet (sub (ext e Wi) fun p => lev p.1 p.2 ≠ 0) (fun p k => ∑ i', ins p.1.1 p.1.2 k i' • val p.1.1 i')
      fun p => val p.1.1 p.1.2

variable {α : Type u} {e : α → Unif.Tree} {X At Wi ι C Ans : α → Type} [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Wi a)] [∀ a, Fintype (Wi a)] [∀ a, Coded (ι a)]
  [∀ a, Finite (ι a)] [∀ a, Coded (C a)] [∀ a, Fintype (C a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] {m : α → ℕ}
  {L : ∀ a, Submodule F2 (X a → F2) → Submodule F2 ((At a → F2) → F2)}
  {val : ∀ a, Wi a → (At a → F2) → F2} {lev : ∀ a, Wi a → ℕ}

theorem UWires.ptime_lev (h : UWires e m L val lev) : PTime e lev := let ⟨_, _, h, _⟩ := h; h

/-- If each letter lies in a computed window, then the wires of level zero are additive. -/
theorem UWires.additive_zero (h : UWires e m L val lev) (mono : ∀ a, Monotone (L a))
    {V : ∀ a, C a → Submodule F2 (X a → F2)}
    {c : ∀ a, Option (X a) → C a} (hc : PTime (ext e fun a => Option (X a)) fun p => c p.1 p.2)
    (hV : ∀ a x, Pi.single x 1 ∈ V a (c a (some x))) {j : ℕ} {m' s : α → ℕ} (hm : ∀ a, 1 ≤ m' a) (hs : ∀ a, 1 ≤ s a)
    {ans : ∀ a, Ans a → (At a → F2) → F2} :
    UAdditive 1 j (sub (ext e Wi) fun p => lev p.1 p.2 ≤ 0) (fun p => m' p.1.1) (fun p => s p.1.1)
      (fun p c => L p.1.1 (V p.1.1 c)) (fun p => ans p.1.1) fun p => val p.1.1 p.1.2 := by
  obtain ⟨inp, -, -, hinp, -, heval, hzero, -⟩ := h
  refine .of_piece (c := fun p => c p.1.1 (inp p.1.1 p.1.2)) (by ptime) (.mono_level (uxc_zero.2
    ⟨heval.pull (fun p : {_p // _} => ⟨p.1, Nat.le_zero.1 p.2⟩) .self,
      fun ⟨⟨a, i⟩, hi⟩ => Poly.le_poly le_rfl _ ?_⟩) (fun _ => hm _) (fun _ => hs _) j.zero_le)
  refine mono a ?_ (hzero a i (Nat.le_zero.1 hi))
  dsimp only
  cases inp a i with
  | none => exact bot_le
  | some x => exact (Submodule.span_singleton_le_iff_mem ..).2 (hV a x)

/-- Each wire of level at most `s + 1` is a gate applied to XORs of wires of level at most `s`; for a wire of
level at most `s` this gate is the identity. -/
theorem UWires.exists_inputs (h : UWires e m L val lev) (hm : PTime e m) (hm₁ : ∀ a, 1 ≤ m a) (s : ℕ) :
    ∃ T : ∀ a, Wi a → Fin (m a) → Finset (Wi a), PTime e T ∧ (∀ a i k, ∀ i' ∈ T a i k, lev a i' ≤ s) ∧
      UDet (sub (ext e Wi) fun p => lev p.1 p.2 ≤ s + 1) (fun p k => ∑ i' ∈ T p.1.1 p.1.2 k, val p.1.1 i')
        fun p => val p.1.1 p.1.2 := by
  classical
  obtain ⟨-, ins, hlev, -, hins, -, -, hlt, hdet⟩ := h
  have := hlev.listed
  refine ⟨fun a i k => if lev a i ≤ s then {i} else Finset.univ.filter fun i' => ins a i k i' = 1 ∧ lev a i' ≤ s,
    by ptime, fun a i k i' hi' => ?_, ?_⟩
  · dsimp only at hi'
    split_ifs at hi' with hi
    exacts [Finset.mem_singleton.1 hi' ▸ hi, (Finset.mem_filter.1 hi').2.2]
  refine (UDet.dite (c := fun p : {p : Σ a, Wi a // lev p.1 p.2 ≤ s + 1} => lev p.1.1 p.1.2 ≤ s)
    (f := fun p _ => val p.1.1 p.1.2) (g := fun p _ => val p.1.1 p.1.2) (by ptime) ?_ ?_).congr fun _ => by simp
  · exact (UDet.entry (i := fun p => ⟨0, hm₁ _⟩) (by ptime)).congr fun p => by simp [p.2]
  refine (hdet.pull (fun p : {p : {_p : Σ a, Wi a // _} // ¬lev p.1.1 p.1.2 ≤ s} =>
    ⟨p.1.1, fun h => p.2 (h ▸ s.zero_le)⟩) .self).congr_word ?_
  rintro ⟨⟨⟨a, i⟩, hi⟩, hi'⟩
  funext k
  dsimp only at hi hi' ⊢
  rw [ite_eq_right hi', Finset.sum_filter]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases F2.eq_zero_or_one (ins a i k i') with h | h
  · simp [h]
  · simp [h, Nat.le_of_lt_succ ((hlt a i k i' (h ▸ one_ne_zero)).trans_le hi)]

/-- Any sufficiently large listed type numbers the wires of level at most `s + 1`; the remaining numbers are
given the zero gate. -/
theorem UWires.exists_numbering (h : UWires e m L val lev) (hm : PTime e m) (hm₁ : ∀ a, 1 ≤ m a) (s : ℕ)
    (hι : Listed e ι) (card : ∀ a, Fintype.card (Wi a) ≤ Nat.card (ι a)) :
    ∃ (ψ : ∀ a, Wi a → ι a) (T : ∀ a, Fin (m a) → ι a → Finset (Wi a)) (f : ∀ a, ι a → (At a → F2) → F2),
      PTime e ψ ∧ PTime e T ∧ (∀ a k τ, ∀ i ∈ T a k τ, lev a i ≤ s) ∧
      UDet (ext e ι) (fun p k => ∑ i ∈ T p.1 k p.2, val p.1 i) (fun p => f p.1 p.2) ∧
      ∀ a i, lev a i ≤ s + 1 → val a i = f a (ψ a i) := by
  classical
  have hlev := h.ptime_lev
  have hW := hlev.listed
  obtain ⟨T, hT, hTs, hdet⟩ := h.exists_inputs hm hm₁ s
  obtain ⟨ψ, hψ⟩ := hW.exists_embedding hι fun a => by simpa using card a
  refine ⟨fun a => ψ a, fun a k τ => (Finset.univ.filter fun i => ψ a i = τ).biUnion fun i => T a i k,
    fun a τ => ∑ i, if ψ a i = τ ∧ lev a i ≤ s + 1 then val a i else 0, hψ, by ptime, fun a k τ i hi => ?_, ?_,
    fun a i hi => by simp [ite_and, hi]⟩
  · obtain ⟨i', -, hi⟩ := Finset.mem_biUnion.1 hi
    exact hTs a i' k i hi
  refine .sum (by ptime) (UDet.dite (c := fun p : Σ p : Σ a, ι a, Wi p.1 => ψ _ p.2 = p.1.2 ∧ lev _ p.2 ≤ s + 1)
    (f := fun p _ => val _ p.2) (g := fun _ _ => 0) (by ptime) ?_ (.fixed (.const 0)))
  refine (hdet.pull (fun p : {_p : Σ p : Σ a, ι a, Wi p.1 // _} => ⟨⟨p.1.1.1, p.1.2⟩, p.2.2⟩)
    (PTree.self.fst.fst.node PTree.self.snd)).congr_word ?_
  rintro ⟨⟨⟨a, τ⟩, i⟩, h, hi⟩
  exact funext fun k => Finset.sum_congr (Finset.ext (by simp [← show ψ a i = τ from h])) fun _ _ => rfl

end Pke.UNormalForm
