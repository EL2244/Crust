import ShiftConjugacy.Words.RelativeGroups.Shears
/-!
# Quotients of EL

EL is the group of values of words. A subgroup is a predicate on matrices, so that its elements can be multiplied as
matrices. To work modulo a normal subgroup we take a homomorphism φ with that kernel
(`NormalWordGroup.exists_quotient`). The main result is Lemma 7.1(b), `WordHom.central`.
-/
namespace ShiftConjugacy.WordGroups
open Matrix Finset
noncomputable section
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {u v v' w w' : ι → R} {P P' Q : Matrix ι ι R} {i j l : ι} {a b c d : R} {p : R → Prop}

/-- An element of EL. -/
abbrev InEL (P : Matrix ι ι R) : Prop := Word ⊤ P

theorem inEL_of (h : WordWith p P) : InEL P := h.mono fun _ _ => trivial

theorem inEL_letter (h : i ≠ j) : InEL (𝐞 i j a) := .letter h trivial

/-- Proves that a product of words, letters and inverses lies in EL. -/
macro "in_EL" : tactic => `(tactic| focus ((repeat' with_reducible first
  | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter
  | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))

/-- A homomorphism from EL to a group. -/
structure WordHom (φ : Matrix ι ι R → G) : Prop where
  mul : ∀ {P Q}, InEL P → InEL Q → φ (P * Q) = φ P * φ Q

/-- The letters whose entries satisfy `p` are in the kernel. -/
def Kills (φ : Matrix ι ι R → G) (p : R → Prop) : Prop := ∀ i j a, i ≠ j → p a → φ (𝐞 i j a) = 1

theorem map_inv_word (f : R →+* R') (h : WordWith p P) : P⁻¹.map f = (P.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, h.mul_inv, map_one_matrix])).symm

theorem inEL_map (f : R →+* R') (h : WordWith p P) : InEL (P.map f) := h.map f fun _ _ => trivial

section hom
variable {φ : Matrix ι ι R → G} (hφ : WordHom φ)
include hφ

theorem WordHom.one : φ 1 = 1 := mul_eq_left.1 (by rw [← hφ.mul .one .one, mul_one])

theorem WordHom.inv (h : InEL P) : φ P⁻¹ = (φ P)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hφ.mul h.inv h, h.inv_mul, hφ.one])

theorem WordHom.pow (h : InEL P) (n : ℕ) : φ (P ^ n) = φ P ^ n := by
  suffices InEL (P ^ n) ∧ φ (P ^ n) = φ P ^ n from this.2
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨.one, hφ.one⟩
  | succ n ih => rw [pow_succ, pow_succ, hφ.mul ih.1 h, ih.2]; exact ⟨ih.1.mul h, rfl⟩

theorem WordHom.conj (h : InEL P) (h' : InEL Q) : φ (P * Q * P⁻¹) = φ P * φ Q * (φ P)⁻¹ := by
  rw [hφ.mul (h.mul h') h.inv, hφ.mul h h', hφ.inv h]

theorem WordHom.add (h : i ≠ j) : φ (𝐞 i j (a + b)) = φ (𝐞 i j a) * φ (𝐞 i j b) := by
  rw [← transvection_mul_transvection_same _ _ h, hφ.mul (inEL_letter h) (inEL_letter h)]

theorem WordHom.neg (h : i ≠ j) : φ (𝐞 i j (-a)) = (φ (𝐞 i j a))⁻¹ := by rw [← letter_inv h, hφ.inv (inEL_letter h)]

theorem WordHom.congr (hk : Kills φ p) (h : i ≠ j) (hab : p (a - b)) : φ (𝐞 i j a) = φ (𝐞 i j b) := by
  rw [← sub_add_cancel a b, hφ.add h, hk _ _ _ h hab, one_mul]

/-- Two words that agree letter by letter, up to entries that are killed, have the same image. -/
theorem WordHom.map_congr (hk : Kills φ p) (f g : R' →+* R) (h : ∀ a, p (f a - g a)) {p' : R' → Prop}
    {P : Matrix ι ι R'} (hP : WordWith p' P) : φ (P.map f) = φ (P.map g) := by
  induction hP with
  | one => rw [map_one_matrix, map_one_matrix]
  | step hij _ hP ih =>
    rw [Matrix.map_mul, Matrix.map_mul, letter_map, letter_map, hφ.mul (inEL_letter hij) (inEL_map _ hP),
      hφ.mul (inEL_letter hij) (inEL_map _ hP), ih, hφ.congr hk hij (h _)]

theorem WordHom.eq_one (hk : Kills φ p) (hP : WordWith p P) : φ P = 1 := by
  induction hP with
  | one => exact hφ.one
  | step hij ha hP ih => rw [hφ.mul (inEL_letter hij) (inEL_of hP), ih, hk _ _ _ hij ha, mul_one]

theorem WordHom.commute {g : G} (hP : WordWith p P) (h : ∀ i j a, i ≠ j → p a → Commute g (φ (𝐞 i j a))) :
    Commute g (φ P) := by
  induction hP with
  | one => rw [hφ.one]; exact Commute.one_right g
  | step hij ha hP ih => rw [hφ.mul (inEL_letter hij) (inEL_of hP)]; exact (h _ _ _ hij ha).mul_right ih

/-- **Lemma 7.1(b).** An element that is congruent to I modulo 𝔞 = ker f is central modulo EL(𝔞). Apply `suslin` to
the pair (P, I), over the ring of pairs that are congruent modulo 𝔞. This gives words for P e_ij(a) P⁻¹ and for e_ij(a)
that agree modulo 𝔞 letter by letter. -/
theorem WordHom.central [ThreeIndices ι] (f : R →+* R') (hk : Kills φ (f · = 0)) (hP : InEL P)
    (congruent : P.map f = 1) (hQ : InEL Q) : Commute (φ P) (φ Q) := by
  let fst := f.pullbackFst f
  let snd := f.pullbackSnd f
  have lift (P : Matrix ι ι R) (h : P.map f = 1) : ∃ U : Matrix ι ι (f.pullback f), U.map fst = P ∧ U.map snd = 1 :=
    ⟨of fun i j => ⟨(P i j, (1 : Matrix ι ι R) i j), congrFun₂ (h.trans (map_one_matrix f).symm) i j⟩, rfl, rfl⟩
  obtain ⟨U, U₁, U₂⟩ := lift P congruent
  obtain ⟨V, V₁, V₂⟩ := lift P⁻¹ (by rw [map_inv_word f hP, congruent, inv_one])
  have inverse : U * V = 1 := by
    have first : (U * V).map fst = .map 1 fst := by rw [Matrix.map_mul, U₁, V₁, hP.mul_inv, map_one_matrix]
    have second : (U * V).map snd = .map 1 snd := by rw [Matrix.map_mul, U₂, V₂, mul_one, map_one_matrix]
    exact Matrix.ext fun i j => Subtype.ext (Prod.ext (congrFun₂ first i j) (congrFun₂ second i j))
  refine hφ.commute hQ fun i j a hij _ => ?_
  obtain ⟨x, x₁, x₂⟩ : ∃ x, fst x = a ∧ snd x = a := ⟨⟨(a, a), rfl⟩, rfl, rfl⟩
  have same := hφ.map_congr hk fst snd (fun x => by rw [map_sub, sub_eq_zero]; exact x.2)
    (suslin (q := ⊤) (a := x) (b := 1) inverse hij trivial trivial)
  simp only [Matrix.map_mul, letter_map, mul_one, one_mul, U₁, U₂, V₁, V₂, x₁, x₂] at same
  rw [hφ.conj hP (inEL_letter hij)] at same
  exact mul_inv_eq_iff_eq_mul.1 same

end hom

/-- A subgroup of EL. -/
structure WordGroup (N : Matrix ι ι R → Prop) : Prop where
  word : ∀ {P}, N P → InEL P
  one : N 1
  mul : ∀ {P Q}, N P → N Q → N (P * Q)
  inv : ∀ {P}, N P → N P⁻¹

theorem WordGroup.pow {N : Matrix ι ι R → Prop} (h : WordGroup N) (hP : N P) (n : ℕ) : N (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih => rw [pow_succ]; exact h.mul ih hP

/-- A normal subgroup of EL. -/
structure NormalWordGroup (N : Matrix ι ι R → Prop) : Prop extends WordGroup N where
  conj : ∀ {P Q}, InEL P → N Q → N (P * Q * P⁻¹)

/-- The same group, as a subgroup of GL. -/
def WordGroup.subgroup {N : Matrix ι ι R → Prop} (h : WordGroup N) : Subgroup (GL ι R) where
  carrier := {P | N P}
  one_mem' := h.one
  mul_mem' := h.mul
  inv_mem' hP := by simpa using h.inv hP

/-- A normal subgroup is a kernel. -/
theorem NormalWordGroup.exists_quotient {N : Matrix ι ι R → Prop} (h : NormalWordGroup N) :
    ∃ (G : Type) (_ : Group G) (φ : Matrix ι ι R → G), WordHom φ ∧ ∀ {P}, InEL P → (φ P = 1 ↔ N P) := by
  classical
  let EL : Subgroup (GL ι R) := WordGroup.subgroup (N := InEL) ⟨id, .one, .mul, .inv⟩
  let element {P} (hP : InEL P) : EL := ⟨nonsingInvUnit P hP.unit, hP⟩
  let H := h.subgroup.subgroupOf EL
  have : H.Normal := ⟨fun Q hQ P => show N (P.1 * Q.1 * ↑P.1⁻¹) from coe_units_inv P.1 ▸ h.conj P.2 hQ⟩
  refine ⟨EL ⧸ H, inferInstance, fun P => if hP : InEL P then element hP else 1, ⟨fun hP hQ => ?_⟩, fun hP => ?_⟩
  · rw [dite_eq_left hP, dite_eq_left hQ, dite_eq_left (hP.mul hQ)]
    exact congrArg QuotientGroup.mk (Subtype.ext (Units.ext rfl))
  · simp only [dite_eq_left hP]; exact QuotientGroup.eq_one_iff _

end
end ShiftConjugacy.WordGroups
