import BlockCiphers.SumsOfProducts.NormalForm.ComputableQuestionsAndSplittings
import ThreeXors.Pads.TwoPartDecomposition.LiftingLinearForms

/-! A bit is additive (`UAdditive`) if it is a sum of pieces, one XOR of circuits for each window. Sums of additive
bits are additive, and asking the pieces as questions determines the bit (`UAdditive.asks`). The structure `UForms`
interprets spaces of linear forms as spaces of affine functions on a cube, preserving polynomial-time computability.
-/

open scoped Classical

section
noncomputable section

namespace Pke.NormalForm

variable {Ω X : Type}

theorem isLift_lift {C : Type} (e : C → (X → F2) →ₗ[F2] (Ω → F2)) (Y : Submodule F2 (Ω → F2)) : IsLift (lift e Y) :=
  isLift_iSup_map_sup e Y

open Matrix

variable [Fintype X] {s : ℕ}

/-- Each form in `V` is a linear combination of the rows of `L`. -/
def Reads (L : (X → F2) →ₗ[F2] (Fin s → F2)) (V : Submodule F2 (X → F2)) : Prop :=
  ∀ g ∈ V, ∃ c : Fin s → F2, ∀ x, g ⬝ᵥ x = c ⬝ᵥ L x

theorem reads_mulVecLin {V : Submodule F2 (X → F2)} {u : Fin s → X → F2}
    (hu : ∀ g ∈ V, ∃ c : Fin s → F2, g = ∑ i, c i • u i) : Reads (Matrix.of u).mulVecLin V := fun g hg => by
  obtain ⟨c, rfl⟩ := hu g hg
  refine ⟨c, fun x => ?_⟩
  rw [mulVecLin_apply, dotProduct_mulVec, vecMul_eq_sum]
  rfl

/-- The function of the letters given by a coefficient vector. -/
def letterForm (X Y : Type) [Fintype X] : (X → F2) →ₗ[F2] ((X → F2) × (Y → F2) → F2) where
  toFun g p := g ⬝ᵥ p.1
  map_add' g g' := funext fun p => add_dotProduct g g' p.1
  map_smul' c g := funext fun p => smul_dotProduct c g p.1

end Pke.NormalForm
end
end

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

variable {α α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X At Ans Ans' C ι : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)]
  [∀ a, Coded (Ans' a)] [∀ a, Finite (Ans' a)] [∀ a, Coded (C a)] [∀ a, Fintype (C a)] [∀ a, Coded (ι a)]

/-- A computed space of forms is interpreted as a computed space of affine functions on a cube. -/
structure UForms (e : α → Unif.Tree) (L : ∀ a, Submodule F2 (X a → F2) → Submodule F2 ((At a → F2) → F2)) : Prop where
  letters : Listed e X
  atoms : Listed e At
  isLift : ∀ a, IsLift (L a)
  span : ∀ ⦃α' : Type u⦄ ⦃e' : α' → Unif.Tree⦄ (φ : α' → α), (PTree e' fun a => e (φ a)) →
    ∀ ⦃V : ∀ a, Submodule F2 (X (φ a) → F2)⦄, USpan e' V → USpan e' fun a => L (φ a) (V a)
  lift_le : ∀ a V, L a V ≤ degLE _ F2 1

variable {L : ∀ a, Submodule F2 (X a → F2) → Submodule F2 ((At a → F2) → F2)}

theorem UForms.pull (h : UForms e L) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UForms e' fun a => L (φ a) :=
  ⟨h.letters.pull φ hφ, h.atoms.pull φ hφ, fun a => h.isLift (φ a),
    fun _ _ ψ hψ _ hV => h.span (fun a => φ (ψ a)) (hφ.pull ψ hψ) hV, fun a => h.lift_le (φ a)⟩
theorem UForms.uSpan (h : UForms e L) {V : ∀ a, Submodule F2 (X a → F2)} (hV : USpan e V) :
    USpan e fun a => L a (V a) := h.span (fun a => a) .self hV

/-- In every cell of a listed set, the forms are interpreted as computed affine functions; the additional
bits span a computed space. -/
theorem UForms.lift {L : ∀ a, C a → (X a → F2) →ₗ[F2] ((At a → F2) → F2)} {Y : ∀ a, Submodule F2 ((At a → F2) → F2)}
    (hX : Listed e X) (hAt : Listed e At) (hC : Listed e C)
    (eval : PEval (ext (ext e C) fun p => X p.1 → F2) fun p => L p.1.1 p.1.2 p.2)
    (deg : ∀ a c g, DegLE (L a c g) 1) (hY : USpan e Y) (le : ∀ a, Y a ≤ degLE _ F2 1) :
    UForms e fun a => lift (L a) (Y a) where
  letters := hX
  atoms := hAt
  isLift _ := isLift_lift ..
  span _ _ φ hφ V hV := (USpan.iSup (U := fun a c => (V a).map (L (φ a) c)) (hC.pull φ hφ)
    ((hV.pull _ ptree_ext).map (L := fun p : Σ a, C (φ a) => L (φ p.1) p.2)
      (hX.pull _ (hφ.pull _ ptree_ext)) (eval.pull _ ((hφ.ext_map C).ext_map fun p => X p.1 → F2)))).sup
    (hY.pull φ hφ)
  lift_le a _ := sup_le (iSup_le fun c => Submodule.map_le_iff_le_comap.2 fun g _ => deg a c g) (le a)

/-- `f` decomposes as a sum of computed pieces, one for each window of `Win`. -/
def UAdditive (D j : ℕ) (e : α → Unif.Tree) (m s : α → ℕ) (Win : ∀ a, C a → Submodule F2 ((At a → F2) → F2))
    (ans : ∀ a, Ans a → (At a → F2) → F2) (f : ∀ a, (At a → F2) → F2) : Prop :=
  ∃ p : ∀ a, C a → (At a → F2) → F2,
    UXC D j (ext e C) (fun x => m x.1) (fun x => s x.1) (fun x => ans x.1) (fun x => Win x.1 x.2) (fun x => p x.1 x.2) ∧
    ∀ a, f a = ∑ c, p a c

variable {D D' j : ℕ} {m m' s s' : α → ℕ} {Win : ∀ a, C a → Submodule F2 ((At a → F2) → F2)}
  {ans : ∀ a, Ans a → (At a → F2) → F2} {ans' : ∀ a, Ans' a → (At a → F2) → F2} {f g : ∀ a, (At a → F2) → F2}

theorem UAdditive.congr (h : UAdditive D j e m s Win ans f) (eq : ∀ a, g a = f a) : UAdditive D j e m s Win ans g :=
  (funext eq : g = f) ▸ h
theorem UAdditive.pull (h : UAdditive D j e m s Win ans f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UAdditive D j e' (fun a => m (φ a)) (fun a => s (φ a)) (fun a => Win (φ a)) (fun a => ans (φ a))
      fun a => f (φ a) :=
  let ⟨p, hp, eq⟩ := h
  ⟨fun a => p (φ a), hp.pull _ (hφ.ext_map _), fun a => eq (φ a)⟩
theorem UAdditive.mono (h : UAdditive D j e m s Win ans f) (hD : D ≤ D') (hm : ∀ a, m a ≤ m' a)
    (hs : ∀ a, s a ≤ s' a) : UAdditive D' j e m' s' Win ans f :=
  let ⟨p, hp, eq⟩ := h
  ⟨p, hp.mono hD (fun x => hm x.1) (fun x => hs x.1) fun _ => le_rfl, eq⟩
theorem UAdditive.of_knows (h : UAdditive D j e m s Win ans f) (hk : UKnows e ans' ans) :
    UAdditive D j e m s Win ans' f :=
  let ⟨p, hp, eq⟩ := h
  ⟨p, hp.of_knows (hk.pull Sigma.fst ptree_ext), eq⟩
theorem UAdditive.of_piece {c : ∀ a, C a} (hc : PTime e c) (h : UXC D j e m s ans (fun a => Win a (c a)) f) :
    UAdditive D j e m s Win ans f := by
  classical
  refine ⟨fun a c' => if c' = c a then f a else 0, UXC.dite (c := fun x : Σ a, C a => x.2 = c x.1)
    (f := fun x _ => f x.1) (g := fun _ _ => 0) (by ptime) ?_ .zero, fun a => by simp⟩
  exact (h.pull (fun x : {x : Σ a, C a // x.2 = c x.1} => x.1.1) PTree.self.fst).mono le_rfl (fun _ => le_rfl)
    (fun _ => le_rfl) fun x => (congrArg (Win _) x.2).ge
theorem UAdditive.sum {T : ∀ a, Finset (ι a)} {f : ∀ a, ι a → (At a → F2) → F2} (hT : PTime e T)
    (h : UAdditive D j (sub (ext e ι) fun p => p.2 ∈ T p.1) (fun p => m p.1.1) (fun p => s p.1.1) (fun p => Win p.1.1)
      (fun p => ans p.1.1) fun p => f p.1.1 p.1.2) :
    UAdditive D j e m (fun a => (T a).card * s a) Win ans fun a => ∑ i ∈ T a, f a i := by
  classical
  obtain ⟨p, hp, eq⟩ := h
  refine ⟨fun a w => ∑ i ∈ T a, if h : i ∈ T a then p ⟨⟨a, i⟩, h⟩ w else 0,
    UXC.sum (Ω := fun x : Σ a, C a => At x.1 → F2) (s := fun x => s x.1)
      (f := fun x i => if h : i ∈ T x.1 then p ⟨⟨x.1, i⟩, h⟩ x.2 else 0) hT.weaken ?_, fun a => ?_⟩
  · exact (hp.pull (fun x : {x : Σ x : Σ a, C a, ι x.1 // x.2 ∈ T x.1.1} => ⟨⟨⟨x.1.1.1, x.1.2⟩, x.2⟩, x.1.1.2⟩)
      ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)).congr fun x => dite_eq_left x.2
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => (eq ⟨⟨a, i⟩, hi⟩).trans (by simp [hi])
/-- The pieces of additive bits are asked as questions. -/
theorem UAdditive.asks [∀ a, Fintype (ι a)] {f : ∀ a, ι a → (At a → F2) → F2} (hA : Listed e Ans) (hι : Listed e ι)
    (hC : Listed e C)
    (h : UAdditive D j (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => Win p.1) (fun p => ans p.1)
      fun p => f p.1 p.2) :
    ∃ q : ∀ a, ι a × C a → (At a → F2) → F2,
      UAsks D j e m s (fun a => Fintype.card (ι a) * Fintype.card (C a)) Win ans q ∧
      UDet (ext e ι) (fun p => Sum.elim (ans p.1) (q p.1)) fun p => f p.1 p.2 := by
  obtain ⟨p, hp, eq⟩ := h
  refine ⟨fun a x => p ⟨a, x.1⟩ x.2, .batch (win := fun _ x => x.2) hA (hι.prod hC)
    (fun _ => (Fintype.card_prod _ _).le) PTime.var.snd (hp.pull (fun x : Σ a, ι a × C a => ⟨⟨x.1, x.2.1⟩, x.2.2⟩)
      ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)), .congr ?_ eq⟩
  exact UDet.sum (by ptime) (UDet.entry (i := fun x : Σ x : Σ a, ι a, C x.1 => Sum.inr (x.1.2, x.2)) (by ptime))

end Pke.UNormalForm
