import Foundations.PolyTime.Program.Dag

/-! Parity branching programs with several output bits, in uniform families. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y Z ι : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]
  [∀ a, Coded (ι a)] {S T : α → ℕ} {f : ∀ a, X a → Y a}

/-- Given the position of an output bit, the program for that bit is written. -/
def UProgs (e : α → Tree) (f : ∀ a, X a → Y a) (S : α → ℕ) : Prop :=
  UProg (ext e fun a => Idx (Y a)) (fun p x => bit p.2 (f p.1 x)) fun p => S p.1

theorem UProgs.pull (h : UProgs e f S) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UProgs e' (fun a => f (φ a)) fun a => S (φ a) :=
  UProg.pull h (fun p : Σ a, Idx (Y (φ a)) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => Idx (Y a))
theorem UProgs.bit (h : UProgs e f S) {j : ∀ a, Idx (Y a)} (hj : PTime e j) :
    UProg e (fun a x => bit (j a) (f a x)) S := UProg.pull h (fun a => ⟨a, j a⟩) hj.ptree_ext
theorem UProgs.hasProgs (h : UProgs e f S) (a : α) : HasProgs (f a) (S a) := fun j => UProg.hasProg h ⟨a, j⟩
theorem uProgs_F2 {f : ∀ a, X a → F2} : UProgs e f S ↔ UProg e f S :=
  ⟨fun h => h.bit (j := fun _ => ()) (.const _), fun h => h.pull Sigma.fst ptree_ext⟩
theorem UProgs.mono (h : UProgs e f S) (le : ∀ a, S a ≤ T a) : UProgs e f T := UProg.mono h fun p => le p.1
theorem UProgs.congr {g : ∀ a, X a → Y a} (h : UProgs e f S) (eq : ∀ a x, g a x = f a x) : UProgs e g S :=
  UProg.congr h fun p x => congrArg _ (eq p.1 x)
theorem UAffine.uProgs (h : UAffine e f) : UProgs e f fun _ => 1 :=
  UAffine.uProg (.bit .var (h.pull _ ptree_ext))
section
variable [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)] [∀ a i, Coded (Idx (δ a i))]
  {f : ∀ a, X a → ∀ i, δ a i}
theorem UProgs.pi (h : UProgs (ext e ι) (fun p x => f p.1 x p.2) fun p => S p.1) : UProgs e f S :=
  UProg.pull h (fun p : Σ a, Σ i, Idx (δ a i) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma
theorem UProgs.app {i : ∀ a, ι a} (h : UProgs e f S) (hi : PTime e i) : UProgs e (fun a x => f a x (i a)) S :=
  UProg.pull h (fun p : Σ a, Idx (δ a (i a)) => ⟨p.1, i p.1, p.2⟩) (ptree_ext.node (PTree.node hi.weaken PTime.var))
end
theorem UProgs.prodMk {g : ∀ a, X a → Z a} (hf : UProgs e f S) (hg : UProgs e g S) :
    UProgs e (fun a x => (f a x, g a x)) S :=
  UProg.ext_sum (f := fun a (j : Idx (Y a × Z a)) x => Bits.bit j (f a x, g a x)) (S := fun a _ => S a) hf hg
theorem UProj.comp_progs {g : ∀ a, Y a → Z a} (hg : UProj e g) (hf : UProgs e f S) (h1 : ∀ a, 1 ≤ S a)
    (hX : Listed e fun a => Idx (X a)) : UProgs e (fun a x => g a (f a x)) S := by
  obtain ⟨w, hw, eq⟩ := hg
  have const : UAffine (ext (ext e fun a => Idx (Z a)) fun _ => F2) fun p (_ : X p.1.1) => p.2 := by ptime
  refine (UProg.sumCases (f := fun (p : Σ a, Idx (Z a)) s x => Pke.wire s (f p.1 x)) hw ?_ ?_).congr
    fun p x => eq p.1 _ p.2
  exacts [hf.pull Sigma.fst ptree_ext, const.uProg.mono fun p => h1 p.1.1]
theorem UProgs.comp_affine {g : ∀ a, Y a → Z a} (hg : UProgs e g S) (hf : UAffine e f)
    (hX : Listed e fun a => Idx (X a)) : UProgs e (fun a x => g a (f a x)) S :=
  UProg.comp_affine (f := fun p : Σ a, Idx (Z a) => f p.1) hg (hf.pull _ ptree_ext) (hX.pull _ ptree_ext)
theorem UProgs.ite {c : α → Prop} [∀ a, Decidable (c a)] {g : ∀ a, X a → Y a} (hc : PDec e c) (hf : UProgs e f S)
    (hg : UProgs e g S) : UProgs e (fun a x => if c a then f a x else g a x) S :=
  UProg.branch hc.weaken ((UProg.pull hf _ ptree_sub).congr fun p _ => congrArg _ (ite_eq_left p.2))
    ((UProg.pull hg _ ptree_sub).congr fun p _ => congrArg _ (ite_eq_right p.2))
theorem UProgs.vec {g : ∀ a, X a → Y a} (hf : UProgs e f S) (hg : UProgs e g S) :
    UProgs e (fun a x => ![f a x, g a x]) S :=
  .pi (((hf.pull _ ptree_ext).ite (.eq .var (.const 0)) (hg.pull _ ptree_ext)).congr fun ⟨_, i⟩ _ => by
    fin_cases i <;> rfl)

end Pke.Unif
