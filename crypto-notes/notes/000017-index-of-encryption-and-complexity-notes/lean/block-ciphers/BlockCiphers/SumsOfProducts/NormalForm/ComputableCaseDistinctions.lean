import BlockCiphers.SumsOfProducts.NormalForm.ComputableCircuitsOnWindows
import Foundations.PolyTime.Search.Numbering

/-! Subspaces (`USpan`) and XORs of circuits (`UXC`) that are computable in polynomial time may be defined by cases
on an index from a disjoint union or a fixed finite set. The inputs of a gate can be padded with zeros to exactly
the allowed number (`UGate.exists_fin`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

variable {α : Type u} {e : α → Unif.Tree} {Ω Ans ι κ : α → Type} [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)]
  [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (Ω a)] {D j : ℕ} {m s : α → ℕ}

/-- Two listed families of computed subspaces are joined into one family. -/
theorem USpan.sumElim [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] {V : ∀ a, ι a → Submodule F2 (Ω a → F2)}
    {V' : ∀ a, κ a → Submodule F2 (Ω a → F2)} (hι : Listed e ι) (hκ : Listed e κ)
    (h : USpan (ext e ι) fun p => V p.1 p.2) (h' : USpan (ext e κ) fun p => V' p.1 p.2) :
    USpan (ext e fun a => ι a ⊕ κ a) fun p => Sum.elim (V p.1) (V' p.1) p.2 := by
  refine ((USpan.biSup (c := fun (p : Σ a, ι a ⊕ κ a) i => p.2 = .inl i) (U := fun p => V p.1) (by ptime) (by ptime)
    (h.pull _ (ptree_ext.ext_map ι))).sup (USpan.biSup (c := fun (p : Σ a, ι a ⊕ κ a) k => p.2 = .inr k)
    (U := fun p => V' p.1) (by ptime) (by ptime) (h'.pull _ (ptree_ext.ext_map κ)))).congr ?_
  rintro ⟨a, i | k⟩ <;> simp

theorem UXC.congr_all {ans ans' : ∀ a, Ans a → Ω a → F2} {U U' : ∀ a, Submodule F2 (Ω a → F2)} {f f' : ∀ a, Ω a → F2}
    (h : UXC D j e m s ans U f) (eq : ∀ a, ans' a = ans a ∧ U' a = U a ∧ f' a = f a) : UXC D j e m s ans' U' f' := by
  rwa [funext fun a => (eq a).1, funext fun a => (eq a).2.1, funext fun a => (eq a).2.2]

/-- Cases on an index that ranges over a sum type. -/
theorem UXC.sumIndex {ans : ∀ a, ι a ⊕ κ a → Ans a → Ω a → F2} {U : ∀ a, ι a ⊕ κ a → Submodule F2 (Ω a → F2)}
    {f : ∀ a, ι a ⊕ κ a → Ω a → F2}
    (hl : UXC D j (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1 (.inl p.2))
      (fun p => U p.1 (.inl p.2)) fun p => f p.1 (.inl p.2))
    (hr : UXC D j (ext e κ) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1 (.inr p.2))
      (fun p => U p.1 (.inr p.2)) fun p => f p.1 (.inr p.2)) :
    UXC D j (ext e fun a => ι a ⊕ κ a) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1 p.2) (fun p => U p.1 p.2)
      fun p => f p.1 p.2 := by
  have hc : PDec (ext e fun a => ι a ⊕ κ a) fun p => p.2.isLeft = true :=
    PDec.sumCases (f := fun _ s => s.isLeft = true) .var (.const (true = true)) (.const (false = true))
  refine (UXC.dite (f := fun p _ => f p.1 p.2) (g := fun p _ => f p.1 p.2) hc ?_ ?_).congr fun _ => by simp
  · refine (hl.pull (fun p : {p : Σ a, ι a ⊕ κ a // p.2.isLeft = true} => ⟨p.1.1, p.1.2.getLeft p.2⟩)
      (PTree.self.fst.node (PTree.self.snd.snd.congr ?_))).congr_all fun p => by simp
    rintro ⟨⟨a, i | k⟩, h⟩
    exacts [rfl, nomatch h]
  · refine (hr.pull (fun p : {p : Σ a, ι a ⊕ κ a // ¬p.2.isLeft = true} => ⟨p.1.1, p.1.2.getRight (by simpa using p.2)⟩)
      (PTree.self.fst.node (PTree.self.snd.snd.congr ?_))).congr_all fun p => by simp
    rintro ⟨⟨a, i | k⟩, h⟩
    exacts [absurd rfl h, rfl]

variable {ans : ∀ a, Ans a → Ω a → F2} {U : ∀ a, Submodule F2 (Ω a → F2)}

section Const
variable {I : Type} [Coded I] [Finite I] {i : α → I}

/-- Cases on an index that ranges over a fixed finite type. -/
theorem USpan.sigma_const {δ : α → I → Type} [∀ a i, Coded (δ a i)]
    {M : ∀ a i, δ a i → Submodule F2 (Ω a → F2)} (h : ∀ i, USpan (ext e fun a => δ a i) fun p => M p.1 i p.2) :
    USpan (ext e fun a => Σ i, δ a i) fun p => M p.1 p.2.1 p.2.2 := by
  choose J _ _ v hJ hv eq using h
  refine ⟨fun p => J p.2.1 ⟨p.1, p.2.2⟩, inferInstance, inferInstance, fun p => v p.2.1 ⟨p.1, p.2.2⟩, ?_, ?_,
    fun p => eq p.2.1 ⟨p.1, p.2.2⟩⟩
  · exact PTree.of_cover PTime.var.sigmaFst (A := fun i => Σ a, δ a i) (fun i p => ⟨p.1, i, p.2⟩)
      (fun p => ⟨⟨p.1, p.2.2⟩, rfl⟩) fun i => (hJ i).pull id (PTree.self.fst.node PTree.self.snd.snd)
  · exact PTree.of_cover (idx := fun q => q.1.1.2.1) PTree.self.fst.fst.snd.fst
      (A := fun i => Σ q : Σ p, J i p, Ω q.1.1)
      (fun i q => ⟨⟨⟨q.1.1.1, i, q.1.1.2⟩, q.1.2⟩, q.2⟩)
      (fun q => ⟨⟨⟨⟨q.1.1.1, q.1.1.2.2⟩, q.1.2⟩, q.2⟩, rfl⟩) fun i => PTime.pull (hv i) id
          (((PTree.self.fst.fst.fst.node PTree.self.fst.fst.snd.snd).node PTree.self.fst.snd).node PTree.self.snd)

/-- Case distinction on a computed element of a fixed finite type. -/
theorem USpan.constCases {M : ∀ a, I → Submodule F2 (Ω a → F2)} (hi : PTime e i)
    (h : ∀ v, USpan e fun a => M a v) : USpan e fun a => M a (i a) :=
  (USpan.sigma_const (M := fun a v (_ : Unit) => M a v) fun v => (h v).pull _ ptree_ext).pull (fun a => ⟨a, i a, ()⟩)
    (PTree.self.node (PTree.node hi (.const _)))

/-- Case distinction on a computed element of a fixed finite type. -/
theorem UXC.constCases {U : I → ∀ a, Submodule F2 (Ω a → F2)} {f : I → ∀ a, Ω a → F2}
    (h : ∀ i, UXC D j e m s ans (U i) (f i)) (hi : PTime e i) :
    UXC D j e m s ans (fun a => U (i a) a) fun a => f (i a) a := by
  classical
  have part (l : List I) : UXC D j e m s ans (fun a => U (i a) a) fun a => if i a ∈ l then f (i a) a else 0 := by
    induction l with
    | nil => exact UXC.zero.congr (by simp)
    | cons i₀ l ih =>
      refine (UXC.dite (c := fun a => i a = i₀) (f := fun a _ => f i₀ a)
        (g := fun a _ => if i a ∈ l then f (i a) a else 0) (PDec.eq hi (.const _))
        (((h i₀).pull _ ptree_sub).mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl) fun p => by rw [p.2])
        (ih.pull _ ptree_sub)).congr fun a => ?_
      by_cases ha : i a = i₀ <;> simp [ha]
  exact (part (allOf I)).congr (by simp)

end Const

/-- Extension of a word by zeros along a computed injective map. -/
theorem UXC.extend [∀ a, Finite (ι a)] {φ : ∀ a, ι a → κ a} {w : ∀ a, ι a → Ω a → F2} (hφ : PTime e φ)
    (inj : ∀ a, Function.Injective (φ a))
    (h : UXC D j (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1) fun p => w p.1 p.2) :
    UXC D j (ext e κ) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
      fun p => Function.extend (φ p.1) (w p.1) 0 p.2 := by
  classical
  have := hφ.listed
  refine (UXC.dite (c := fun p : Σ a, κ a => ∃ i, φ p.1 i = p.2) (f := fun p h => w p.1 h.choose)
    (g := fun _ _ => 0) (by ptime) ?_ .zero).congr fun p => Function.extend_def ..
  refine h.pull (fun p : {p : Σ a, κ a // ∃ i, φ p.1 i = p.2} => ⟨p.1.1, p.2.choose⟩) (PTree.self.fst.node ?_)
  refine PTime.of_unique (p := fun p i => φ p.1.1 i = p.1.2) (by ptime) (by ptime) fun p i => ?_
  rw [← (inj _).eq_iff, p.2.choose_spec]

/-- The inputs of a gate can be indexed by `Fin (m a)`. -/
theorem UGate.exists_fin {f : ∀ a, Ω a → F2} (h : UGate D j e m s ans U f) (hA : Listed e Ans) (hm : PTime e m) :
    ∃ w : ∀ a, Fin (m a) → Ω a → F2,
      UXC D j (ext e fun a => Fin (m a)) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
        (fun p => w p.1 p.2) ∧ UDet e (fun a => Sum.elim (ans a) (w a)) f := by
  obtain ⟨ι, _, _, w, hι, card, hw, hf⟩ := h
  obtain ⟨φ, hφ⟩ := hι.exists_embedding (.fin hm) fun a => by simpa using card a
  refine ⟨fun a => Function.extend (φ a) (w a) 0, hw.extend hφ fun a => (φ a).injective, hf.of_knows ?_⟩
  refine (UKnows.inl hA).sumElim (.of_map hι (ρ := fun a i => .inr (φ a i)) hφ.unlam.inr fun a i => ?_)
  exact ((φ a).injective.extend_apply ..).symm

end Pke.UNormalForm
