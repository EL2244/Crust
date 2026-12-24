import ThreeXors.Background.RandomizedEncodings.ShapeOfTriangularEncoding
import Foundations.Prob.Triangular
import Foundations.Program.Closure

/-! The entries of the triangular encoding have degree at most three, and for fixed labels the map from the coins to
the entries outside the corner is a permutation. Hence a function with a branching program has a perfect randomized
encoding of degree three, whose decoder also has a branching program (`HasProg.exists_encoding`). -/

open scoped Classical

noncomputable section

namespace Pke

variable {B : ℕ}

/-- The decoder's path sum is a branching program of size B in the entries. -/
theorem hasProg_triBody (B : ℕ) : HasProg (triBody : (Pair B → F2) → F2) B :=
  hasProg_iff_pathSum.2 ⟨fun u v w => if u = 0 ∧ v = Fin.last B then 0 else w (u, v),
    fun _ _ => IsProj.isAffine (by fun_prop), fun _ => rfl⟩

namespace TriEnc

variable {T : TriEnc B}

/-- Only coins whose rank is below that of an entry affect the terms of that entry. -/
theorem Spec.term_congr (h : T.Spec) (L : Pair B → F2) {g g' : Pair B → F2} {o : Entry B}
    (e : ∀ c, T.rank (some c) < T.rank o → g c = g' c) (t : Pair B) : T.term L g o t = T.term L g' o t := by
  have coin : ∀ a : Option (Pair B), (∀ c, a = some c → T.rank (some c) < T.rank o) → a.elim 1 g = a.elim 1 g' := by
    rintro (_ | c) ha
    · rfl
    · exact e c (ha c rfl)
  rw [term, term, coin _ (h.rank_co1 o t), coin _ (h.rank_co2 o t)]

/-- With the labels fixed, the map from the coins to the entries outside the corner is a permutation. -/
theorem Spec.bijective_entry (h : T.Spec) (L : Pair B → F2) (y : F2) :
    Function.Bijective fun (g : Pair B → F2) (p : Pair B) => T.entry L g y (some p) :=
  bijective_triangular_add (fun p => T.rank (some p)) (g := fun g p => ∑ t, T.term L g (some p) t)
    fun _ _ _ e => Finset.sum_congr rfl fun t _ => h.term_congr L e t

/-- If the labels, the coins and the mask are affine, then each entry is of degree at most 3. -/
theorem degLE_entry (T : TriEnc B) {α : Type} [Bits α] {L g : α → Pair B → F2} {y : α → F2} (hL : IsAffine L)
    (hg : IsAffine g) (hy : IsAffine y) (o : Entry B) : DegLE (fun x => T.entry (L x) (g x) (y x) o) 3 := by
  have letter {f : α → Pair B → F2} (hf : IsAffine f) (a : Option (Pair B)) (c : F2) :
      DegLE (fun x => a.elim c (f x)) 1 := degLE_one_iff.2 ((IsAffine.const c).elim a hf)
  have hterm : ∀ t, DegLE (fun x => T.term (L x) (g x) o t) 3 := fun t =>
    (((letter hL (T.lab o t) (T.cst o t)).mul (letter hg (T.co1 o t) 1)).mul (letter hg (T.co2 o t) 1)).congr
      fun _ => rfl
  exact (((degLE_one_iff.2 (hy.elim o hg)).mono (by omega)).add (DegLE.sum Finset.univ fun t _ => hterm t)).congr
    fun _ => rfl

end TriEnc

/-! ## The encoding of a branching program -/

/-- The core of Lemma 12.35. A function with a branching program has an encoding of degree 3 that consists of a body,
which is a permutation of the coins for each input, and one corner bit. The value is the corner plus a branching program
in the body. -/
theorem HasProg.exists_encoding (hT : TriangularEncodingsExist) {α : Type} [Bits α] {f : α → F2} {S : ℕ}
    (hf : HasProg f S) :
    ∃ (body : α → (Pair S → F2) → Pair S → F2) (corner : α → (Pair S → F2) → F2) (dec : (Pair S → F2) → F2),
      (∀ p, DegLE (fun c : α × (Pair S → F2) => body c.1 c.2 p) 3) ∧
      DegLE (fun c : α × (Pair S → F2) => corner c.1 c.2) 3 ∧ HasProg dec S ∧
      (∀ x, Function.Bijective (body x)) ∧ ∀ x g, dec (body x g) + corner x g = f x := by
  obtain ⟨T, hT⟩ := hT S
  obtain ⟨A, hA, hf⟩ := hasProg_iff_pathSum.1 hf
  let L : α → Pair S → F2 := fun x p => A p.1 p.2 x
  have hL : IsAffine fun c : α × (Pair S → F2) => L c.1 :=
    (IsAffine.pi fun p : Pair S => hA p.1 p.2).comp (by fun_prop)
  have hdeg : ∀ o, DegLE (fun c : α × (Pair S → F2) => T.entry (L c.1) c.2 0 o) 3 :=
    T.degLE_entry hL (by fun_prop) (by fun_prop)
  refine ⟨fun x g p => T.entry (L x) g 0 (some p), fun x g => T.entry (L x) g 0 none, triBody,
    fun p => hdeg (some p), hdeg none, hasProg_triBody S, fun x => hT.bijective_entry (L x) 0, fun x g => ?_⟩
  rw [add_comm, ← triDec, hT.dec_entry, add_zero, hf]

end Pke
