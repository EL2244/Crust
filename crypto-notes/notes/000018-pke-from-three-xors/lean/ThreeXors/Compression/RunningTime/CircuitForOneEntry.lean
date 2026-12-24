import ThreeXors.Compression.Decoding.EncodingOfCellProgram
import Foundations.PolyTime.Circuit.Sized

/-! # Writing the circuit for one entry of an encoding

Part of Theorem 13.8(c). The circuits of `EncodingOfCellProgram` are written in polynomial time, given such circuits for
the coin maps, the samplers and the noise (`uCirc_cellProgram_encoding`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Unif

instance : Coded (Idx Unit) := inferInstanceAs (Coded Empty)

/-- A circuit can be written by cases on a computed element of a sum type. -/
theorem UCirc.sumCases {α : Type} {e : α → Tree} {X Y ι κ : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
    [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {s : α → ℕ} {c : ∀ a, ι a ⊕ κ a}
    {f : ∀ a, ι a ⊕ κ a → X a → Y a} (hc : PTime e c)
    (hl : UCirc (ext e ι) (fun p => f p.1 (.inl p.2)) fun p => s p.1)
    (hr : UCirc (ext e κ) (fun p => f p.1 (.inr p.2)) fun p => s p.1) : UCirc e (fun a => f a (c a)) s := by
  have left : PTime (sub e fun a => (c a).isLeft) fun p => (c p.1).getLeft p.2 :=
    .of_some (hc.restrict.getLeft?.congr fun p => (Sum.getLeft?_eq_some_iff.2 (Sum.inl_getLeft ..).symm).symm)
  have right : PTime (sub e fun a => ¬(c a).isLeft) fun p => (c p.1).getRight (Sum.not_isLeft.1 p.2) :=
    .of_some (hc.restrict.getRight?.congr fun p => (Sum.getRight?_eq_some_iff.2 (Sum.inr_getRight ..).symm).symm)
  refine (UCirc.dite (f := fun a h => f a (.inl ((c a).getLeft h)))
    (g := fun a h => f a (.inr ((c a).getRight (Sum.not_isLeft.1 h))))
    (.eq (PTime.sumCases (f := fun _ s => s.isLeft) hc (.const true) (.const false)) (.const true))
    (hl.pull (fun p : {a // (c a).isLeft} => ⟨p.1, _⟩) (ptree_sub.node left))
    (hr.pull (fun p : {a // ¬(c a).isLeft} => ⟨p.1, _⟩) (ptree_sub.node right))).congr fun a x => by simp

end Pke.Unif

namespace Pke.IndependentFactors

open Pke.Keys Pke.Keys.W Unif

variable {α : Type} {e : α → Unif.Tree} {X ι β : α → Type} {ω σ c : α → ℕ} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)]

/-- The straight-line program `P a` is computed from the input `e a` in polynomial time. -/
structure UGateShape (e : α → Unif.Tree) (P : ∀ a, Shape (ι a)) : Prop where
  coef : PTime e fun a => (P a).coef
  out : PTime e fun a => (P a).out

/-- The straight-line program for cell programs is computable from the list of the products of the coins. -/
theorem uGateShape_cubicShape [∀ a, DecidableEq (ι a)] (h : Listed e ι) : UGateShape e fun a => cubicShape (ι a) := by
  refine ⟨?_, by unfold cubicShape Shape.ofPairs; ptime⟩
  unfold cubicShape Shape.ofPairs
  ptime

/-- The circuit of `hasCirc_bodyAt`, for one entry of T(v; μ, φ), is written in polynomial time. -/
theorem UGateShape.uCirc_bodyAt {P : ∀ a, Shape (ι a)} (h : UGateShape e P) :
    UCirc e (fun a (q : (ι a → F2) × (ι a → F2) × (ι a → F2)) => (P a).bodyAt q.1 q.2.1 q.2.2)
      fun a => Fintype.card (ι a) * (2 * Fintype.card (ι a) ^ 2 + Fintype.card (ι a) + 4) + 1 := by
  obtain ⟨coef, out⟩ := h
  have hι := coef.listed
  let Q (a) := (ι a → F2) × (ι a → F2) × (ι a → F2)
  -- Write the circuits for a monomial, for a quadratic form, and for a check times its multiplier. Then add up.
  have monomial : UCirc (ext (ext (ext e ι) fun w => ι w.1) fun i => ι i.1.1) (fun j (q : Q j.1.1.1) =>
      (P j.1.1.1).coef j.1.1.2 j.1.2 j.2 • (q.2.1 j.1.2 * q.2.1 j.2)) fun _ => 1 :=
    UProj.op (op := fun (j : Σ i : Σ w : Σ a, ι a, ι w.1, ι i.1.1) y z => (P j.1.1.1).coef j.1.1.2 j.1.2 j.2 * (y * z))
      (by ptime) (by ptime) (by ptime)
  have gate : UCirc (ext e ι) (fun w (q : Q w.1) => (P w.1).gate q.2.1 w.2) _ :=
    .sum_univ (s := fun w => Fintype.card (ι w.1) * (1 + len F2)) (.const _) (hι.pull _ ptree_ext)
      (.sum_univ (s := fun _ => 1) (.const _) ((hι.pull _ ptree_ext).pull _ ptree_ext) monomial)
  have term : UCirc (ext e ι) (fun w (q : Q w.1) => q.2.2 w.2 * (q.2.1 w.2 + q.1 w.2 + (P w.1).gate q.2.1 w.2)) _ :=
    .mul (UProj.uCirc (s := fun _ => 0) (by ptime))
      (.add (.const _) (UProj.op (.const (· + ·)) (by ptime) (by ptime)) gate)
  refine (UCirc.add (.const _) (UProj.uCirc (s := fun _ => 0) (by ptime)) (.sum_univ (s := fun a =>
    0 + (1 + Fintype.card (ι a) * (Fintype.card (ι a) * (1 + len F2) + len F2) + len F2) + 1) (.const _) hι term)).mono
    fun a => le_of_eq ?_
  simp only [len_F2]
  ring

variable [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] {B : ∀ a, NoiseSystem (X a)} [∀ a, Bits (β a)]
  [∀ a, Coded (Idx (β a))]

/-- The circuit for one entry of an encoding is written in polynomial time, from circuits for the entries of the inputs,
of the samplers of Σ and Γ, and of the noises. -/
theorem UGateShape.uCirc_text [∀ a j, Coded (Idx ((B a).Coins j))] {P : ∀ a, Shape (ι a)} (h : UGateShape e P)
    {sam : ∀ a, (B a).Samplers (ω a) (σ a)} {v : ∀ a, β a → ι a → Table (X a)} {x : ∀ a, X a → F2}
    (hv : UCirc (ext e ι) (fun w b => v w.1 b w.2 (x w.1)) fun w => c w.1)
    (sm : UCirc e (fun a b => ((sam a).sm b : Table (X a)) (x a)) ω)
    (sg : UCirc e (fun a b => ((sam a).sg b : Table (X a)) (x a)) ω)
    (val : ∀ j, UCirc e (fun a (z : (B a).Coins j × F2) => (B a).val j (x a) z.1 z.2) σ) :
    UCirc e (fun a (p : β a × (sam a).Raw (ι a)) => (B a).text (P a) (v a p.1) ((sam a).sample p.2) (x a))
      fun a => Fintype.card (ι a) * (2 * Fintype.card (ι a) ^ 2 + Fintype.card (ι a) + 4 + c a + 2 * ω a) +
        2 * (ω a + σ a) + 3 := by
  have hι := h.coef.listed
  let Q (a) := β a × (sam a).Raw (ι a)
  -- The circuits for the guesses or multipliers, for a noise, and for the inputs.
  have guess {f : ∀ a, Q a → ι a → V (sam a).ng} (hf : UProj e f) :
      UCirc e (fun a p w => ((sam a).sg (f a p w) : Table (X a)) (x a)) fun a => Fintype.card (ι a) * ω a :=
    .pi_const hι ((sg.pull _ ptree_ext).comp_proj (.app _ _ (hf.pull _ ptree_ext) .var))
  have block (j : Fin 2) {f : ∀ a, Q a → V (sam a).nm × (B a).Coins j} (hf : UProj e f) :
      UCirc e (fun a p => (B a).blk j ((sam a).sm (f a p).1) (f a p).2 (x a)) fun a => σ a + (0 + ω a) :=
    (val j).comp (hf.snd.uCirc.prodMk (sm.comp_proj hf.fst))
  have words : UCirc e (fun a (p : Q a) w => v a p.1 w (x a)) fun a => Fintype.card (ι a) * c a :=
    .pi_const hι (hv.comp_proj UProj.id.fst)
  -- Put them into the circuit for T(v; μ, φ), and add the two noises.
  refine ((UCirc.add (.const _) (.add (.const _) (h.uCirc_bodyAt.comp
    (words.prodMk ((guess UProj.id.snd.fst.fst).prodMk (guess UProj.id.snd.fst.snd))))
    (block 0 UProj.id.snd.snd.fst)) (block 1 UProj.id.snd.snd.snd)).congr fun a p => ?_).mono fun a => le_of_eq ?_
  · simp only [NoiseSystem.text, NoiseSystem.Samplers.sample, Pi.add_apply, Shape.body_apply]
  · simp only [len_F2]
    ring

variable {W I K' A Ω : α → Type} [∀ a, Finite (W a)] [∀ a, Coded (W a)] [∀ a, Finite (I a)] [∀ a, Coded (I a)]
  [∀ a, Bits (A a)] [∀ a, Coded (Idx (A a))] [∀ a, Bits (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, Zero (Ω a)]

omit [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] in
/-- The circuits for the entries of the input v(P) are written in polynomial time, from those of the coin maps. -/
theorem uCirc_words {word : ∀ a, Submodule F2 (Table (X a))}
    {Γ : ∀ a, SeededWords (word a) (W a) (I a) (K' a) (A a) (Ω a) (ω a)} [∀ a, Coded (Γ a).Pr] {x : ∀ a, X a → F2}
    (hx : PTime e fun a => (Γ a).e (x a))
    (part : UCirc (ext e fun a => Option ((Γ a).Pr × Fin 2))
      (fun q (z : A q.1 × Ω q.1) => (Γ q.1).part q.2 z.1 z.2 ((Γ q.1).e (x q.1)).2) fun q => ω q.1) :
    UCirc (ext e fun a => Wire (Γ a).Pr)
      (fun w (p : A w.1 × Cellwise (W w.1) (I w.1) (Ω w.1)) => (Γ w.1).words p.1 p.2 w.2 (x w.1))
      fun w => ω w.1 + 2 := by
  classical
  let Q (a) := A a × Cellwise (W a) (I a) (Ω a)
  refine UCirc.sumCases (f := fun (w : Σ a, Wire (Γ a).Pr) s (p : Q w.1) => (Γ w.1).words p.1 p.2 s (x w.1)) .var ?_
    (UProj.uCirc ?_)
  -- The input of a wire of a coin is an entry of a coin map. An argument of γ also gets a bit of the row and a bit of
  -- the column.
  · let L := Σ w : Σ a, Wire (Γ a).Pr, Fin 5 × Option ((Γ w.1).Pr × Fin 2)
    have coin := (part.pull (e' := ext (ext e fun a => Wire (Γ a).Pr) fun w => Fin 5 × Option ((Γ w.1).Pr × Fin 2))
      (fun w : L => ⟨w.1.1, w.2.2⟩) (by ptree)).comp_proj
      (f := fun (w : L) (p : Q w.1.1) => (p.1, (p.2.1 w.2.1).1 ((Γ w.1.1).e (x w.1.1)).1)) (by ptime)
    refine ((coin.op (.const (· + ·)) (UProj.uCirc (s := fun _ => 0)
      (f := fun (w : L) (p : Q w.1.1) => if w.2.2 = none then (p.2.1 w.2.1).2.1 ((Γ w.1.1).e (x w.1.1)).1 else 0)
      (.ite (by ptime) (by ptime) .zero))).op (.const (· + ·)) (UProj.uCirc (s := fun _ => 0)
      (f := fun (w : L) (p : Q w.1.1) => if w.2.2 = none then (p.2.1 w.2.1).2.2 ((Γ w.1.1).e (x w.1.1)).2 else 0)
      (.ite (by ptime) (by ptime) .zero))).congr ?_
    rintro ⟨w, a, _ | q⟩ p <;> simp [SeededWords.words]
  -- The input of any other wire is a bit of the program, or 0.
  · refine UProj.congr (f := fun (w : Σ _ : Σ a, Wire (Γ a).Pr, Fin 7) (p : Q w.1.1) =>
      if w.2 = 0 then p.2.2.1 ((Γ w.1.1).e (x w.1.1)).2 else
      if w.2 = 1 then p.2.2.2.1 ((Γ w.1.1).e (x w.1.1)).1 else
      if w.2 = 2 then p.2.2.2.2 ((Γ w.1.1).e (x w.1.1)).2 else 0)
      (.ite (by ptime) (by ptime) (.ite (by ptime) (by ptime) (.ite (by ptime) (by ptime) .zero))) ?_
    rintro ⟨w, i⟩ p
    fin_cases i <;> rfl

/-- The circuit for one entry of the encoding of a cell program is written in polynomial time. -/
theorem uCirc_cellProgram_encoding [∀ a j, Coded (Idx ((B a).Coins j))]
    {Γ : ∀ a, SeededWords (B a).word (W a) (I a) (K' a) (A a) (Ω a) (ω a)} [∀ a, Coded (Γ a).Pr]
    {sam : ∀ a, (B a).Samplers (ω a) (σ a)} {x : ∀ a, X a → F2} (products : Listed e fun a => (Γ a).Pr)
    (hx : PTime e fun a => (Γ a).e (x a))
    (part : UCirc (ext e fun a => Option ((Γ a).Pr × Fin 2))
      (fun q (z : A q.1 × Ω q.1) => (Γ q.1).part q.2 z.1 z.2 ((Γ q.1).e (x q.1)).2) fun q => ω q.1)
    (sm : UCirc e (fun a b => ((sam a).sm b : Table (X a)) (x a)) ω)
    (sg : UCirc e (fun a b => ((sam a).sg b : Table (X a)) (x a)) ω)
    (val : ∀ j, UCirc e (fun a (z : (B a).Coins j × F2) => (B a).val j (x a) z.1 z.2) σ) :
    UCirc e (fun a (q : (A a × Cellwise (W a) (I a) (Ω a)) × (sam a).Raw (Wire (Γ a).Pr)) =>
      (Γ a).text (sam a) q.1.1 q.1.2 q.2 (x a)) fun a => Fintype.card (Wire (Γ a).Pr) *
        (2 * Fintype.card (Wire (Γ a).Pr) ^ 2 + Fintype.card (Wire (Γ a).Pr) + 4 + (ω a + 2) + 2 * ω a) +
          2 * (ω a + σ a) + 3 :=
  open Classical in (uGateShape_cubicShape products).uCirc_text (c := fun a => ω a + 2)
    (v := fun a (q : A a × Cellwise (W a) (I a) (Ω a)) => (Γ a).words q.1 q.2) (uCirc_words hx part) sm sg val

end Pke.IndependentFactors
