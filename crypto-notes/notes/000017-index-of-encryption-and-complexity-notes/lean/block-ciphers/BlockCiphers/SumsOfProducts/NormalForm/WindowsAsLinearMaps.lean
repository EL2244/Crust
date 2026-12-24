import BlockCiphers.SumsOfProducts.NormalForm.AdditiveBits
import BlockCiphers.SumsOfProducts.NormalForm.NormalFormStatement
import BlockCiphers.SumsOfProducts.NormalForm.ProgramsFromQuestions

/-! Windows, which are here spaces of linear forms, are read by linear maps that are computable in polynomial time
and whose output length is the largest dimension of a window (`exists_nfData`). A function determined by the answers
to questions on these windows has a normal form on these maps (`exists_normalForm_of_asks`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

open Module Matrix

section Cube
variable {X X' Y C : Type}

/-- Splits a point of the cube into its letters and its further bits. -/
def halves (z : X ⊕ Y → F2) : (X → F2) × (Y → F2) := (fun x => z (.inl x), fun y => z (.inr y))

/-- The function on the cube that a coefficient vector defines in the cell `ρ`. -/
def letters [Fintype X] (ρ : X → X') (Y : Type) : (X → F2) →ₗ[F2] ((X' ⊕ Y → F2) → F2) :=
  LinearMap.funLeft F2 F2 (fun z => (fun x => z (.inl (ρ x)), (halves z).2)) ∘ₗ letterForm X Y

/-- The space of functions that are affine in the further bits. -/
def further (X Y : Type) [Finite Y] : Submodule F2 ((X ⊕ Y → F2) → F2) := viewSpan fun z => (halves z).2

theorem letters_apply [Fintype X] (ρ : X → X') (g : X → F2) (z : X' ⊕ Y → F2) :
    letters ρ Y g z = ∑ x, g x * z (.inl (ρ x)) := rfl

/-- A space of forms, read in every cell `ρ c`, along with the further bits. -/
def cellLift [Fintype X] (ρ : C → X → X') (Y : Type) [Finite Y] :
    Submodule F2 (X → F2) → Submodule F2 ((X' ⊕ Y → F2) → F2) := lift (fun c => letters (ρ c) Y) (further X' Y)

theorem further_le_cellLift [Fintype X] [Finite Y] {ρ : C → X → X'} {V : Submodule F2 (X → F2)} :
    further X' Y ≤ cellLift ρ Y V := le_sup_right

theorem letters_mem_cellLift [Fintype X] [Finite Y] {ρ : C → X → X'} {V : Submodule F2 (X → F2)} (c : C) {g : X → F2}
    (hg : g ∈ V) : letters (ρ c) Y g ∈ cellLift ρ Y V :=
  Submodule.mem_sup_left (Submodule.mem_iSup_of_mem c (Submodule.mem_map_of_mem hg))

/-- If a view `w` reveals the image under `L` of each cell, then it sees the spaces read by `L`. -/
theorem cellLift_le_viewSpan [Fintype X] [Finite Y] {s : ℕ} {L : (X → F2) →ₗ[F2] (Fin s → F2)}
    {V : Submodule F2 (X → F2)} (h : Reads L V) {ρ : C → X → X'} {β : Type} [Bits β] {w : (X' → F2) → β}
    {cell : C → β → Fin s → F2} (affine : ∀ c, IsAffine (cell c))
    (shows : ∀ c x, L (fun j => x (ρ c j)) = cell c (w x)) :
    cellLift ρ Y V ≤ viewSpan fun z => (w (halves z).1, (halves z).2) := by
  refine sup_le (iSup_le fun c => Submodule.map_le_iff_le_comap.2 fun g hg => ?_)
    (viewSpan_comp_le (v := fun z => (w (halves z).1, (halves z).2)) (g := fun q => q.2) (by fun_prop))
  obtain ⟨d, hd⟩ := h g hg
  have eq : letters (ρ c) Y g = fun z => ∑ i, d i * cell c (w (halves z).1) i :=
    funext fun z => (hd _).trans (congrArg (d ⬝ᵥ ·) (shows c (halves z).1))
  have := affine c
  exact Submodule.mem_comap.2 (eq ▸ mem_viewSpan (g := fun q : β × (Y → F2) => ∑ i, d i * cell c q.1 i) (by fun_prop))

end Cube

variable {α : Type u} {e : α → Unif.Tree} {X Y Wn Wn' : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, Coded (Y a)] [∀ a, Fintype (Y a)] [∀ a, Coded (Wn a)] [∀ a, Fintype (Wn a)]
  [∀ a, Coded (Wn' a)] [∀ a, Fintype (Wn' a)] {t s : α → ℕ}

theorem uAffine_halves (hX : Listed e X) (hY : Listed e Y) : UAffine e fun a (z : X a ⊕ Y a → F2) => halves z := by
  unfold halves
  ptime

theorem uForms_cells {X' C : α → Type} [∀ a, Coded (X' a)] [∀ a, Fintype (X' a)] [∀ a, Coded (C a)]
    [∀ a, Fintype (C a)] (hX : Listed e X) (hX' : Listed e X') (hY : Listed e Y) {ρ : ∀ a, C a → X a → X' a}
    (hρ : PTime e ρ) : UForms e fun a => cellLift (ρ a) (Y a) :=
  .lift hX (hX'.sum hY) hρ.listed (by simp only [PEval, letters_apply]; ptime)
    (fun a c g => degLE_one_iff.2
      (show IsAffine fun z : X' a ⊕ Y a → F2 => ∑ x, g x * z (.inl (ρ a c x)) by fun_prop))
    (.viewSpan (by ptime) (show PTime _ fun p : Σ p : Σ a, Σ _ : Y a, Unit, X' p.1 ⊕ Y p.1 → F2 =>
      p.2 (.inr p.1.2.1) by ptime))
    fun a => viewSpan_le_degLE (by unfold halves; fun_prop)

/-- Affine maps of the letters that are computed, paired with the further bits, give views of the cube. -/
theorem uViews_halves {Lx β : α → Type} [∀ a, Coded (Lx a)] [∀ a, Fintype (Lx a)] [∀ a, Bits (β a)]
    [∀ a, Coded (Idx (β a))] (hX : Listed e X) (hY : Listed e Y) (hL : Listed e Lx) (hβ : Listed e fun a => Idx (β a))
    {w : ∀ a, Lx a → (X a → F2) → β a} (hw : UAffine (ext e Lx) fun p => w p.1 p.2) :
    UViews e fun a l (z : X a ⊕ Y a → F2) => (w a l (halves z).1, (halves z).2) := by
  have split := (uAffine_halves hX hY).pull _ (ptree_ext (ι := Lx))
  have hv := (hw.comp split.fst (by ptime)).prodMk split.snd
  exact ⟨hX.sum hY, hL, by ptime,
    UAffine.ptime (hv.pull (fun p : Σ p : Σ a, Lx a × Idx (β a × (Y a → F2)), X p.1 ⊕ Y p.1 → F2 => ⟨p.1.1, p.1.2.1⟩)
      (PTree.self.fst.fst.node PTree.self.fst.snd.fst)) (by ptime) .var PTree.self.fst.snd.snd,
    fun a l => viewSpan_le_degLE (hv.isAffine ⟨a, l⟩)⟩

variable {Win : ∀ a, Wn a → Submodule F2 (X a → F2)}

/-- Given at most `t` computed spaces, each of dimension at most `s`, there are `t` computed matrices with `s`
rows that read them. -/
theorem exists_matrices [∀ a, Nonempty (Wn a)] (hX : Listed e X) (hW : Listed e Wn)
    (hWin : USpan (ext e Wn) fun p => Win p.1 p.2) (ht : PTime e t) (hs : PTime e s)
    (card : ∀ a, Fintype.card (Wn a) ≤ t a) (dim : ∀ a w, finrank F2 (Win a w) ≤ s a) :
    ∃ M : ∀ a, Fin (t a) → Matrix (Fin (s a)) (X a) F2, PTime e M ∧
      ∃ vw : ∀ a, Wn a → Fin (t a), PTime e vw ∧ ∀ a w, Reads (M a (vw a w)).mulVecLin (Win a w) := by
  obtain ⟨v, hv, span⟩ := USpan.exists_spanning (ι := fun p : Σ a, Wn a => X p.1) (by ptime) hWin hs.weaken
    fun p => dim p.1 p.2
  obtain ⟨φ, ψ, hφ, hψ, inv⟩ := hW.exists_retraction (.fin ht) fun a => by simpa using card a
  refine ⟨fun a l => Matrix.of (v ⟨a, ψ a l⟩), .lam (.fin ht) (hv.pull (fun p : Σ a, Fin (t a) => ⟨p.1, ψ p.1 p.2⟩)
    (ptree_ext.node hψ.unlam)), φ, hφ, fun a w => reads_mulVecLin fun g hg => ?_⟩
  rw [inv]
  simpa only [eq_comm] using (Submodule.mem_span_range_iff_exists_fun F2).1 ((span ⟨a, w⟩).le hg)

/-- Given at most `t` computed spaces, there are `t` computed linear maps that read them, with output length
equal to the largest of the dimensions. -/
theorem exists_nfData [∀ a, Nonempty (Wn a)] (hX : Listed e X) (hW : Listed e Wn)
    (hWin : USpan (ext e Wn) fun p => Win p.1 p.2) (ht : PTime e t) (card : ∀ a, Fintype.card (Wn a) ≤ t a) :
    ∃ s : α → ℕ, PTime e s ∧ (∀ a, ∃ w, s a = finrank F2 (Win a w)) ∧ ∃ d : ∀ a, NfData (X a) (t a) (s a),
      UAffine (ext e fun a => Fin (t a)) (fun p x => (d p.1).window p.2 x) ∧
      ∃ vw : ∀ a, Wn a → Fin (t a), PTime e vw ∧ ∀ a w, Reads ((d a).window (vw a w)) (Win a w) := by
  let rk (a) (w : Wn a) : ℕ := finrank F2 (Win a w)
  have hrk : PTime e rk := .lam hW (hWin.finrank (by ptime))
  obtain ⟨w₀, hw₀, max⟩ := PDec.exists_ptime (p := fun a w₀ => ∀ w, rk a w ≤ rk a w₀) hW (by ptime)
    fun a => by simpa using Finset.exists_max_image .univ (rk a) Finset.univ_nonempty
  have hs : PTime e fun a => rk a (w₀ a) := by ptime
  obtain ⟨M, hM, reads⟩ := exists_matrices hX hW hWin ht hs card max
  exact ⟨_, hs, fun a => ⟨_, rfl⟩, fun a => ⟨fun l => (M a l).mulVecLin⟩, .mulVec (by ptime) hM.unlam (.id (by ptime)),
    reads⟩

variable {New : α → Type} [∀ a, Coded (New a)] [∀ a, Fintype (New a)] {D j : ℕ} {m s' h : α → ℕ}

/-- If a function is computed from the answers to questions on windows that `d` reads, then it has the
normal form. -/
theorem exists_normalForm_of_asks {d : ∀ a, NfData (X a) (t a) (s a)} {vw : ∀ a, Wn a → Fin (t a)}
    {q : ∀ a, New a → (X a ⊕ Y a → F2) → F2} {f : ∀ a, (X a → F2) × (Y a → F2) → F2} (hX : Listed e X) (hY : Listed e Y)
    (ht : PTime e t) (hs : PTime e s) (hh : PTime e h) (bd : PBound e fun a => 2 ^ m a) (pos : ∀ a, 0 < t a)
    (hd : UAffine (ext e fun a => Fin (t a)) fun p x => (d p.1).window p.2 x) (hvw : PTime e vw)
    (reads : ∀ a w, Reads ((d a).window (vw a w)) (Win a w))
    (hask : UAsks D j e m s' h (fun a w => cellLift (fun (_ : Unit) x => x) (Y a) (Win a w)) noAnswers q)
    (hf : UDet e q fun a z => f a (halves z)) :
    ∃ χ : ∀ a, (Fin (h a) → F2) → Fin (t a) → (Fin (s a) → F2) × (Y a → F2) → F2,
      UProg (ext e fun a => (Fin (h a) → F2) × Fin (t a)) (fun p => χ p.1 p.2.1 p.2.2)
        (fun p => (h p.1 + 1) * (progSize (s p.1 + Fintype.card (Y p.1)) D (m p.1) (s' p.1) j + 2)) ∧
      ∀ a x y, f a (x, y) = ∑ ν, ∏ l, χ a ν l ((d a).window l x, y) := by
  have (a : α) : Nonempty (Fin (t a)) := ⟨⟨0, pos a⟩⟩
  obtain ⟨χ, hχ, eq⟩ := hask.uProducts hf hh (uViews_halves (w := fun a l x => (d a).window l x) hX hY (.fin ht)
    (by ptime) hd) bd hvw.unlam fun a w => cellLift_le_viewSpan (reads a w) (w := fun x => (d a).window (vw a w) x)
      (cell := fun _ => id) (fun _ => by fun_prop) fun _ _ => rfl
  exact ⟨χ, by simpa using hχ, fun a x y => eq a (Sum.elim x y)⟩

omit [∀ a, Fintype (Wn a)] in
/-- Once the questions that make a bit additive have been asked, one asks for the pieces of that bit. -/
theorem UAsks.exists_det_of_additive {At : α → Type} [∀ a, Coded (At a)] [∀ a, Fintype (At a)]
    {Win : ∀ a, Wn a → Submodule F2 ((At a → F2) → F2)} {Win' : ∀ a, Wn' a → Submodule F2 ((At a → F2) → F2)}
    {q : ∀ a, New a → (At a → F2) → F2} {f : ∀ a, (At a → F2) → F2} {m' s'' h' : α → ℕ}
    (hask : UAsks D j e m s h Win noAnswers q)
    (hadd : UAdditive D j e m s' Win' q f) (hW' : Listed e Wn') (hm : ∀ a, m a ≤ m' a) (hs : ∀ a, s a ≤ s'' a)
    (hs' : ∀ a, s' a ≤ s'' a) (hh : ∀ a, h a + Fintype.card (Wn' a) ≤ h' a) :
    ∃ q' : ∀ a, New a ⊕ Unit × Wn' a → (At a → F2) → F2,
      UAsks D j e m' s'' h' (fun a => Sum.elim (Win a) (Win' a)) noAnswers q' ∧
        UDet e q' f := by
  obtain ⟨q', hask', hdet⟩ := UAdditive.asks (ι := fun _ => Unit) (f := fun a _ => f a) hask.listed (.const _) hW'
    (hadd.pull _ ptree_ext)
  have first := (hask.mono le_rfl hm hs fun _ => le_rfl).mono_windows (Win' := fun a => Sum.elim (Win a) (Win' a))
    (ρ := fun _ => .inl) PTime.var.inl fun _ _ => le_rfl
  have second := (hask'.mono le_rfl hm hs' fun _ => le_rfl).mono_windows (Win' := fun a => Sum.elim (Win a) (Win' a))
    (ρ := fun _ => .inr) PTime.var.inr fun _ _ => le_rfl
  exact ⟨_, (first.trans (.const _) (second.of_knows (.inr hask.listed))).mono_count (by simpa using hh),
    hdet.pull (fun a => ⟨a, ()⟩) (PTime.const ()).ptree_ext⟩

end Pke.UNormalForm
