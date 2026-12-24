import BlockCiphers.SumsOfProducts.NormalForm.GuessingAnswers
import BlockCiphers.SumsOfProducts.NormalForm.ProductsOfPrograms
import BlockCiphers.SumsOfProducts.NormalForm.ScalesOfNormalForm

/-! An XOR of circuits on a window contained in an affine view has a program in that view, computable in polynomial
time. Hence a function determined by the answers to questions on such windows is a sum, over guesses of the answers,
of products with one program per view (`UAsks.uProducts`). -/

open scoped Classical

section
noncomputable section

namespace Pke.NormalForm

/-- The space of functions that are affine in the bits of the view `v`. -/
def viewSpan {Ω β : Type} [Bits β] (v : Ω → β) : Submodule F2 (Ω → F2) :=
  Submodule.span F2 (Set.range fun (i : Option (Idx β)) x => i.elim 1 fun i => bit i (v x))

section View
variable {Ω β γ : Type} [Bits β] [Bits γ] {v : Ω → β}

theorem mem_viewSpan {g : β → F2} (hg : IsAffine g) : (fun x => g (v x)) ∈ viewSpan v := by
  obtain ⟨c, a, eq⟩ := isAffine_iff.1 hg
  refine (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨fun o => o.elim c a, funext fun x => ?_⟩
  simp [eq, Fintype.sum_option]

theorem viewSpan_le {M : Submodule F2 (Ω → F2)} (one : 1 ∈ M) (h : ∀ i, (fun x => bit i (v x)) ∈ M) :
    viewSpan v ≤ M := Submodule.span_le.2 (by rintro _ ⟨_ | i, rfl⟩; exacts [one, h i])

theorem viewSpan_comp_le {g : β → γ} (hg : IsAffine g) : viewSpan (fun x => g (v x)) ≤ viewSpan v :=
  viewSpan_le (mem_viewSpan (.const 1)) fun i => mem_viewSpan (g := fun y => bit i (g y)) fun _ => hg i

theorem viewSpan_le_degLE {J : Type} [Finite J] {v : (J → F2) → β} (hv : IsAffine v) : viewSpan v ≤ degLE _ F2 1 :=
  viewSpan_le (DegLE.const 1) fun i => degLE_one_iff.2 fun _ => hv i

theorem poly_viewSpan (D : ℕ) :
    Poly D (viewSpan v) =
      Submodule.span F2 (Set.range fun (T : Fin D → Option (Idx β)) x => monVal T (bits (v x))) := by
  refine le_antisymm ((Poly.span_range ..).trans_le (Submodule.span_mono ?_)) (Submodule.span_le.2 ?_)
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨T, hT⟩ := exists_monVal_eq_monom S hS
    refine ⟨fun l => (T l).join, funext fun x => ?_⟩
    rw [Finset.prod_apply]
    refine Eq.trans ?_ (hT _)
    exact Finset.prod_congr rfl fun l _ => by dsimp only; cases T l <;> rfl
  · rintro _ ⟨T, rfl⟩
    have := Poly.prod_mem (U := viewSpan v) Finset.univ (fun _ => 1) (fun l x => (T l).elim 1 (bit · (v x)))
      fun l _ => Poly.le_poly le_rfl _ (Submodule.subset_span ⟨T l, rfl⟩)
    simpa [monVal, Finset.prod_fn] using! this

end View

end Pke.NormalForm
end
end

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

variable {α α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {At ι New Wn Lx β : α → Type} [∀ a, Coded (At a)]
  [∀ a, Fintype (At a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (New a)] [∀ a, Fintype (New a)]
  [∀ a, Coded (Wn a)] [∀ a, Coded (Lx a)] [∀ a, Fintype (Lx a)] [∀ a, Bits (β a)] [∀ a, Coded (Idx (β a))]
  {D j : ℕ} {m s h : α → ℕ}

private theorem PEval.letters {Ω : α → Type} [∀ a, Coded (Ω a)] {v : ∀ a, Ω a → β a}
    (hv : PEval (ext e fun a => Idx (β a)) fun p x => bit p.2 (v p.1 x)) :
    PEval (ext e fun a => Option (Idx (β a))) fun p x => p.2.elim 1 fun i => bit i (v p.1 x) :=
  PTime.optionElim PTime.var.weaken (.const 1)
    (PTime.pull hv (fun p : Σ p : Σ p : Σ a, Option (Idx (β a)), Ω p.1, Idx (β p.1.1) => ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩)
      ((PTree.self.fst.fst.fst.node PTree.self.snd).node PTree.self.fst.snd))

theorem USpan.viewSpan {Ω : α → Type} [∀ a, Coded (Ω a)] {v : ∀ a, Ω a → β a} (hβ : Listed e fun a => Idx (β a))
    (hv : PEval (ext e fun a => Idx (β a)) fun p x => bit p.2 (v p.1 x)) : USpan e fun a => viewSpan (v a) :=
  .span hβ.option hv.letters

/-- There is a program in the view for each computed polynomial in the view's affine functions. -/
private theorem PEval.exists_prog {f : ∀ a, (At a → F2) → F2} {v : ∀ a, (At a → F2) → β a} (hf : PEval e f)
    (hAt : Listed e At) (hβ : Listed e fun a => Idx (β a))
    (hv : PEval (ext e fun a => Idx (β a)) fun p x => bit p.2 (v p.1 x)) (deg : ∀ a, viewSpan (v a) ≤ degLE _ F2 1)
    (mem : ∀ a, f a ∈ NormalForm.Poly D (viewSpan (v a))) :
    ∃ q : ∀ a, β a → F2, UProg e q (fun a => (len (β a) + 1) ^ D * D + 1) ∧ ∀ a x, f a x = q a (v a x) := by
  classical
  have tuples : Listed e fun a => Fin D → Option (Idx (β a)) := hβ.option.piConst _
  let letter (a) (o : Option (Idx (β a))) (x : At a → F2) : F2 := o.elim 1 fun i => bit i (v a x)
  have hletter : PTime (ext (ext e fun a => Option (Idx (β a))) fun p => At p.1 → F2) fun p => letter p.1.1 p.1.2 p.2 :=
    PEval.letters (v := v) hv
  obtain ⟨c, hc, eq⟩ := PEval.exists_coords
    (v := fun a (T : Fin D → Option (Idx (β a))) x => monVal T (bits (v a x)))
    (.deg_const hAt D) tuples
    (show PTime _ fun p : Σ p : Σ a, Fin D → Option (Idx (β a)), At p.1 → F2 => ∏ l, letter p.1.1 (p.1.2 l) p.2 by
      ptime) hf
    (fun a T => by
      simpa using Poly.le_degLE (deg a) D ((poly_viewSpan D).ge (Submodule.subset_span ⟨T, rfl⟩)))
    fun a => (poly_viewSpan D).le (mem a)
  have term : UProg (ext e fun a => Fin D → Option (Idx (β a))) (fun p y => monVal p.2 (bits y)) fun _ => D := by
    simpa using! UProg.prod_univ (e := ext e fun a => Fin D → Option (Idx (β a))) (S := fun _ => 1)
      (f := fun p l (y : β p.1) => (p.2 l).elim 1 (bit · y)) (by ptime) (.const _) (UAffine.uProg (by ptime))
  refine ⟨_, (UProg.sum_const (s := fun a => Finset.univ.filter fun T => c a T = 1) (S := fun _ => D)
    (f := fun a T y => monVal T (bits y)) hβ (by ptime) (term.pull _ ptree_sub)).mono fun a => ?_, fun a x => ?_⟩
  · gcongr
    exact (Finset.card_le_univ _).trans_eq (by simp [card_idx])
  · rw [eq, Finset.sum_filter, Finset.sum_apply]
    exact Finset.sum_congr rfl fun T _ => by rcases F2.eq_zero_or_one (c a T) with h | h <;> simp [h]

/-- For an XOR of circuits on a window contained in the view there is a computed program in the view. -/
theorem UXC.exists_prog {f : ∀ a, (At a → F2) → F2} {v : ∀ a, (At a → F2) → β a}
    (hf : UXC D j e m s noAnswers (fun a => viewSpan (v a)) f) (hAt : Listed e At) (hβ : Listed e fun a => Idx (β a))
    (bd : PBound e fun a => 2 ^ m a) (hv : PEval (ext e fun a => Idx (β a)) fun p x => bit p.2 (v p.1 x))
    (deg : ∀ a, viewSpan (v a) ≤ degLE _ F2 1) :
    ∃ q : ∀ a, β a → F2, UProg e q (fun a => progSize (len (β a)) D (m a) (s a) j) ∧ ∀ a x, f a x = q a (v a x) := by
  classical
  induction j generalizing α with
  | zero => exact hf.1.exists_prog hAt hβ hv deg hf.2
  | succ j ih =>
    obtain ⟨G, _, _, c, hG, hc, ι, _, _, w, hι, hm, hw, Φ, hΦ, eΦ⟩ := hf
    have up : PTree (ext (ext e G) ι) fun p => e p.1.1 := ptree_ext.pull _ ptree_ext
    obtain ⟨q, hq, eq⟩ := ih hw (hAt.pull _ up) (hβ.pull _ up) (bd.pull _ up) (hv.pull _ (up.ext_map _))
      fun p => deg p.1.1
    have small : PBound (ext e G) fun p => 2 ^ Fintype.card (ι p) :=
      (bd.pull _ ptree_ext).two_pow_of_le fun p => hm _
    have table := UProg.table_two_pow (e := ext e G) (Y := fun p => ι p → F2)
      (.tables hι small) (by ptime) (by ptime) (f := fun p y => Φ p (Sum.elim 0 y))
      (PTime.substAlong (f := Φ) hΦ _ ptree_ext (by ptime)) (small.of_le (by simp))
    have inputs : UProgs (ext e G) (fun p (y : β p.1) i => q ⟨p, i⟩ y)
        fun p => progSize (len (β p.1)) D (m p.1) (s p.1) j := .pi (uProgs_F2.2 hq)
    refine ⟨fun a y => ∑ g, Φ ⟨a, g⟩ (Sum.elim 0 fun i => q ⟨⟨a, g⟩, i⟩ y), (UProg.sum_univ
      (S := fun a => 2 ^ (m a + 1) * (m a * progSize (len (β a)) D (m a) (s a) j + 1)) hβ hG
      ((table.subst inputs (by ptime)).mono fun p => ?_)).mono fun a => ?_, fun a x => ?_⟩
    · have := hm p
      simp only [len_fun, len_F2, mul_one]
      gcongr
    · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (hc a).1)
    · rw [(hc a).2, Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => (eΦ ⟨a, g⟩ x).trans (congrArg _ (funext ?_))
      rintro (i | i)
      exacts [i.elim, eq ⟨⟨a, g⟩, i⟩ x]

/-- Computed affine views of a cube, forming a listed family. -/
structure UViews (e : α → Unif.Tree) (v : ∀ a, Lx a → (At a → F2) → β a) : Prop where
  atoms : Listed e At
  views : Listed e Lx
  bits : Listed e fun a => Idx (β a)
  eval : PEval (ext e fun a => Lx a × Idx (β a)) fun p x => bit p.2.2 (v p.1 p.2.1 x)
  deg : ∀ a l, viewSpan (v a l) ≤ degLE _ F2 1

variable {v : ∀ a, Lx a → (At a → F2) → β a}

theorem UViews.pull (h : UViews e v) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UViews e' fun a => v (φ a) :=
  ⟨h.atoms.pull φ hφ, h.views.pull φ hφ, h.bits.pull φ hφ, h.eval.pull _ (hφ.ext_map _), fun a => h.deg (φ a)⟩

/-- Testing that circuits on windows contained in the views take prescribed values. -/
theorem UViews.tests (h : UViews e v) (hι : Listed e ι) (bd : PBound e fun a => 2 ^ m a) {pos : ∀ a, ι a → Lx a}
    (hpos : PTime (ext e ι) fun p => pos p.1 p.2) {Q : ∀ a, ι a → (At a → F2) → F2}
    (hQ : UXC D j (ext e ι) (fun p => m p.1) (fun p => s p.1) noAnswers (fun p => viewSpan (v p.1 (pos p.1 p.2)))
      fun p => Q p.1 p.2) {c : ∀ a, ι a → F2} (hc : PTime (ext e ι) fun p => c p.1 p.2) :
    UProducts e v (fun _ => Empty) (fun a => Fintype.card (ι a) * (progSize (len (β a)) D (m a) (s a) j + 1))
      fun a x => ∏ i, (Q a i x + (c a i + 1)) := by
  have h' := h.pull _ (ptree_ext (ι := ι))
  obtain ⟨q, hq, eq⟩ := hQ.exists_prog h'.atoms h'.bits (bd.pull _ ptree_ext)
    (h.eval.pull (fun p : Σ p : Σ a, ι a, Idx (β p.1) => ⟨p.1.1, pos p.1.1 p.1.2, p.2⟩)
      (PTree.self.fst.fst.node (PTime.pair hpos.weaken .var))) fun p => h.deg ..
  exact (UProducts.prod (q := fun a i y => q ⟨a, i⟩ y + (c a i + 1)) hι h.bits hpos
    (hq.add_const (by ptime))).congr fun a x => Finset.prod_congr rfl fun i _ => congrArg (· + _) (eq ⟨a, i⟩ x)

/-- The normal form: products of computed programs, one per view, summed over guesses of the answers. -/
theorem UAsks.uProducts [∀ a, Nonempty (Lx a)] {Win : ∀ a, Wn a → Submodule F2 ((At a → F2) → F2)}
    {q : ∀ a, New a → (At a → F2) → F2} {f : ∀ a, (At a → F2) → F2} {vw : ∀ a, Wn a → Lx a}
    (hask : UAsks D j e m s h Win noAnswers q) (hf : UDet e q f) (hh : PTime e h) (hv : UViews e v)
    (bd : PBound e fun a => 2 ^ m a) (hvw : PTime (ext e Wn) fun p => vw p.1 p.2)
    (hW : ∀ a w, Win a w ≤ viewSpan (v a (vw a w))) :
    UProducts e v (fun a => Fin (h a)) (fun a => (h a + 1) * (progSize (len (β a)) D (m a) (s a) j + 2)) f := by
  classical
  obtain ⟨win, Q, hwin, hQ, guess⟩ := hask.exists_tests
  obtain ⟨Φ, hΦ, eq⟩ := hf
  have hN := hask.listed
  have hv' := hv.pull _ (ptree_ext (ι := fun a => New a → F2))
  have tests := hv'.tests (pos := fun p i => vw p.1 (win p.1 i)) (Q := fun p => Q p.1 p.2) (c := fun p => p.2)
    (s := fun p => s p.1) (by ptime) (bd.pull _ ptree_ext) (by ptime)
    (hQ.mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl) fun _ => hW ..) (by ptime)
  have all := UProducts.sum (G' := fun _ => Empty ⊕ Empty)
    (S := fun a => Fintype.card (New a) * (progSize (len (β a)) D (m a) (s a) j + 1) + 1)
    (tests.mul (.const hv'.views hv'.bits hΦ))
  refine ((all.embed (by ptime) (.fin hh) fun a => by simpa using hask.2.1 a).mono fun a => ?_).congr
    fun a x => (eq a x).trans (guess a x _)
  have := Nat.mul_le_mul_right (progSize (len (β a)) D (m a) (s a) j + 1) (hask.2.1 a)
  nlinarith

end Pke.UNormalForm
