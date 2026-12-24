import ThreeXors.PublicKeys.CompressingObfuscator.OneRandomTranslate
import Foundations.PolyTime.Circuit.Sized

/-! # Writing the circuit for one sample

The circuit that computes a sample of the obfuscator can be written in polynomial time (`uCirc_copy`), as Proposition
14.6(a) requires. It does the work on the seeds once and shares the result among all slices. Its size is tracked
exactly, because it has to be smaller than the truth table. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {β W I Ω K K' A R T B C Z : α → Type} {r k Z₀ Z₁ : α → ℕ}
  [∀ a, Bits (β a)] [∀ a, Coded (Idx (β a))] [∀ a, Fintype (W a)] [∀ a, Coded (W a)] [∀ a, Fintype (I a)]
  [∀ a, Coded (I a)] [∀ a, Bits (I a)] [∀ a, Coded (Idx (I a))] [∀ a, Bits (Ω a)] [∀ a, Coded (Idx (Ω a))]
  [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Bits (B a)] [∀ a, Coded (Idx (B a))]

section Program
variable {d : ∀ a, β a → W a → B a} {ω : ∀ a, β a → W a → Fin (r a) → Ω a}

/-- Each input of a cell program is a projection of the row data and the seeds, and this projection is written in
polynomial time. -/
private theorem uProj_slot {s : ∀ a, (Idx (B a) ⊕ Idx (I a)) ⊕ Fin (r a) ⊕ F2} (hI : PBits e I) (hs : PTime e s)
    (hd : UProj e d) (hω : UProj e ω) : UProj e fun a q => slot (d a q) (ω a q) (s a) := by
  refine Described.sumCases (f := fun a s q => slot (d a q) (ω a q) s) hs
    (Described.sumCases (f := fun (p : Σ _, _) s q => slot (d p.1 q) (ω p.1 q) (.inl s)) .var ?_ ?_)
    (Described.sumCases (f := fun (p : Σ _, _) s q => slot (d p.1 q) (ω p.1 q) (.inr s)) .var ?_ ?_)
  · exact UProj.prodMk UProj.zero (.prodMk (by ptime) UProj.zero)
  · exact UProj.prodMk UProj.zero (.prodMk UProj.zero (.lam (by ptime)))
  · exact UProj.prodMk (by ptime) UProj.zero
  · exact UProj.prodMk UProj.zero (.prodMk (.lam (by ptime)) UProj.zero)

/-- So is the whole cell program. -/
theorem uProj_program {w : ∀ a, Wires (B a × I a) (r a) (k a)} {flag : ∀ a, β a → I a → F2} {j : ∀ a, Fin (k a)}
    (hI : PBits e I) (hw : PTime e w) (hj : PTime e j) (hd : UProj e d) (hflag : UProj e flag) (hω : UProj e ω) :
    UProj e fun a q => (w a).program (d a q) (flag a q) (ω a q) (j a) :=
  .prodMk (.lam (uProj_slot (hI.pull _ ptree_ext) (by ptime) (hd.pull _ ptree_ext) (hω.pull _ ptree_ext)))
    (hflag.prodMk UProj.zero)

end Program

variable [∀ a, Bits (A a)] [∀ a, Coded (Idx (A a))] [∀ a, Bits (R a)] [∀ a, Coded (Idx (R a))] [∀ a, Bits (T a)]
  [∀ a, Coded (Idx (T a))] {X : ∀ a, SeededTexts (W a) (I a) (Ω a) (K a) (K' a) (A a) (R a) (T a)}

/-- The circuit for one compressed slice is written in polynomial time. It has `Z₁` gates for each of the `k` bits of
the local encoding. -/
theorem uCirc_sheet {w : ∀ a, Wires (B a × I a) (r a) (k a)} {d : ∀ a, β a → W a → B a}
    {p : ∀ a, β a → A a × (I a → F2)} {ξ : ∀ a, β a → (W a → Fin (r a) → Ω a) × (Fin (k a) → R a)}
    (make : UCirc e (fun a (q : (A a × Cellwise (W a) (I a) (Ω a)) × R a) => (X a).make q.1 q.2) Z₁)
    (hI : PBits e I) (hw : PTime e w) (hd : UProj e d) (hp : UProj e p) (hξ : UProj e ξ) :
    UCirc e (fun a q => (X a).sheet (w a) (d a q) (p a q) (ξ a q)) fun a => k a * Z₁ a := by
  have program : UProj (ext e fun a => Fin (k a)) fun x q =>
      (w x.1).program (d x.1 q) (p x.1 q).2 (ξ x.1 q).1 x.2 :=
    uProj_program (hI.pull _ ptree_ext) hw.weaken .var (hd.pull _ ptree_ext) (hp.snd.pull _ ptree_ext)
      (hξ.fst.pull _ ptree_ext)
  have coins : UProj (ext e fun a => Fin (k a)) fun x q => (ξ x.1 q).2 x.2 := by ptime
  exact (UCirc.pi_const hw.listed ((make.pull _ ptree_ext).comp_proj
    (((hp.fst.pull _ ptree_ext).prodMk program).prodMk coins))).mono fun a => by rw [Fintype.card_fin]

variable [∀ a, Bits (W a)] [∀ a, Coded (Idx (W a))] [∀ a, Bits (K a)] [∀ a, Coded (Idx (K a))] [∀ a, Bits (K' a)]
  [∀ a, Coded (Idx (K' a))] [∀ a, Bits (C a)] [∀ a, Coded (Idx (C a))] [∀ a, Fintype (Z a)] [∀ a, Coded (Z a)]
  [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]

/-- The circuit for one sample is written in polynomial time. -/
theorem uCirc_copy {w : ∀ a, Wires ((C a × (W a × I a) × Z a × W a) × I a) (r a) (k a)}
    (aux : UCirc e (fun a => (X a).aux) Z₀) (columns : UCirc e (fun a => (X a).columns) Z₀)
    (make : UCirc e (fun a (q : (A a × Cellwise (W a) (I a) (Ω a)) × R a) => (X a).make q.1 q.2) Z₁)
    (hW : PBits e W) (hI : PBits e I) (hZ : PBits e Z) (contexts : Listed e Z) (hw : PTime e w) :
    UCirc e (fun a (p : C a × _) => (X a).copy (w a) p.1 p.2)
      fun a => Z₀ a + Z₀ a + Fintype.card (Z a) * (k a * Z₁ a) := by
  let Q (a) := C a × CopyCoins (W a) (I a) (Ω a) (K a) (K' a) (R a) (Z a) (r a) (k a)
  have once : UCirc e (fun a (p : Q a) => ((X a).seeds p.2.2.1).2) fun a => Z₀ a + Z₀ a :=
    (aux.comp_proj UProj.id.snd.snd.fst).prodMk (columns.comp_proj UProj.id.snd.snd.fst.snd)
  have data : UProj (ext e Z) fun z (p : Q z.1 × A z.1 × (I z.1 → F2)) (x : W z.1) => (p.1.1, p.1.2.1, z.2, x) := by
    ptime
  have coins : UProj (ext e Z) fun z (p : Q z.1 × A z.1 × (I z.1 → F2)) => p.1.2.2.2 z.2 := by ptime
  have texts := UCirc.pi_const (s := fun a => k a * Z₁ a) (f := fun a (p : Q a × A a × (I a → F2)) z =>
      (X a).sheet (w a) (fun x => (p.1.1, p.1.2.1, z, x)) p.2 (p.1.2.2.2 z)) contexts
    (uCirc_sheet (make.pull _ ptree_ext) (hI.pull _ ptree_ext) hw.weaken data UProj.id.snd coins)
  exact (((UProj.id.snd.fst.uCirc (s := fun _ => 0)).prodMk ((UProj.id.snd.snd.fst.uCirc (s := fun _ => 0)).prodMk
    (once.share texts))).mono fun a => by omega)

end Pke.IndependentFactors
