import DegreeFalls.Regularity.Grading

/-!
# Regularity on a quotient ring

The proofs use regularity on quotients `Λ / I`, for any grading. This file defines it, ties it to the notion in the
statements, and proves the rule (Concatenation) of Section 5.1.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {k V G ι ι' : Type} [CommRing k] [AddCommMonoid G]

/-- Modulo `I`, the multipliers `u` are a trivial syzygy of the members `S` of `f`. In characteristic `2` this says that
`u = U f` for a symmetric matrix `U`. -/
def TrivialMod (I : Ideal (Λ k V)) (f : ι → Λ k V) (S : Finset ι) (u : ι → Λ k V) : Prop :=
  ∃ U : ι → ι → Λ k V, (∀ i j, U i j = U j i) ∧ ∀ i ∈ S, u i - ∑ j ∈ S, U i j * f j ∈ I

/-- The members `S` of the list `f`, which has the degrees `δ`, are **regular** on `Λ / I` in the degrees `T`: every
syzygy whose products have their degrees in `T` is trivial. The variables have the degrees `w`. -/
def Regular (w : V → G) (δ : ι → G) (T : Set G) (I : Ideal (Λ k V)) (f : ι → Λ k V) (S : Finset ι) : Prop :=
  ∀ u : ι → Λ k V, (∀ i ∈ S, u i ∈ piece k w (shift T (δ i))) → ∑ i ∈ S, u i * f i ∈ I → TrivialMod I f S u

variable {w : V → G} {δ : ι → G} {T T' : Set G} {I : Ideal (Λ k V)} {f g u v : ι → Λ k V} {S S' : Finset ι}

/-! ## Trivial syzygies -/

/-- In characteristic `2`, only the diagonal of a symmetric matrix contributes to its quadratic form. -/
theorem sum_symmetric {R : Type} [CommRing R] [CharP R 2] {U : ι → ι → R} (hU : ∀ i j, U i j = U j i)
    (f : ι → R) (S : Finset ι) : ∑ i ∈ S, (∑ j ∈ S, U i j * f j) * f i = ∑ i ∈ S, U i i * (f i * f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih =>
    have : ∑ i ∈ S, U i a * f a * f i = (∑ j ∈ S, U a j * f j) * f a := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [hU]; ring
    simp only [sum_insert ha, add_mul, sum_add_distrib, ih, this]
    linear_combination CharTwo.add_self_eq_zero ((∑ j ∈ S, U a j * f j) * f a)

theorem TrivialMod.of_mem (h : ∀ i ∈ S, u i ∈ I) : TrivialMod I f S u :=
  ⟨0, fun _ _ => rfl, fun i hi => by simpa using h i hi⟩

theorem TrivialMod.add (hu : TrivialMod I f S u) (hv : TrivialMod I f S v) : TrivialMod I f S (u + v) := by
  obtain ⟨U, sU, hU⟩ := hu
  obtain ⟨U', sU', hU'⟩ := hv
  refine ⟨fun i j => U i j + U' i j, fun i j => by simp only [sU i j, sU' i j], fun i hi => ?_⟩
  simp only [Pi.add_apply, add_mul, sum_add_distrib, add_sub_add_comm]
  exact add_mem (hU i hi) (hU' i hi)

theorem TrivialMod.congr (hu : TrivialMod I f S u) (h : ∀ i ∈ S, v i - u i ∈ I) : TrivialMod I f S v := by
  simpa using (TrivialMod.of_mem (u := v - u) h).add hu

theorem TrivialMod.sum {κ : Type} {A : Finset κ} {u : κ → ι → Λ k V} (h : ∀ a ∈ A, TrivialMod I f S (u a)) :
    TrivialMod I f S (∑ a ∈ A, u a) :=
  sum_induction _ _ (fun _ _ => .add) (.of_mem fun _ _ => zero_mem I) h

/-- The matrix of a trivial syzygy can be chosen with entries of the right degrees. -/
theorem TrivialMod.exists_matrix [DecidableEq G] (h : Graded w δ I f) (trivial : TrivialMod I f S u)
    (hu : ∀ i ∈ S, u i ∈ piece k w (shift T (δ i))) :
    ∃ U : ι → ι → Λ k V, (∀ i j, U i j = U j i) ∧ (∀ i j, U i j ∈ piece k w (shift (shift T (δ i)) (δ j))) ∧
      ∀ i ∈ S, u i - ∑ j ∈ S, U i j * f j ∈ I := by
  obtain ⟨U, symm, hU⟩ := trivial
  refine ⟨fun i j => component w (shift (shift T (δ i)) (δ j)) (U i j), fun i j => ?_,
    fun i j => part_mem_supported _ _, fun i hi => ?_⟩
  · simp only [shift_comm T (δ i), symm i j]
  · have := h.ideal.component_mem (shift T (δ i)) (hU i hi)
    rwa [map_sub, map_sum, part_eq_self (hu i hi), sum_congr rfl fun j _ => component_mul (h.form j) _ _] at this

/-! ## Changes that keep regularity -/

/-- Regularity depends only on which monomials are admitted as multipliers, not on the grading that describes them. -/
theorem Regular.regrade {G' : Type} [AddCommMonoid G'] {w' : V → G'} {δ' : ι → G'} {T' : Set G'}
    (reg : Regular w δ T I f S) (h : ∀ i ∈ S, ∀ s, monomial s ∉ I → degree w' s + δ' i ∈ T' → degree w s + δ i ∈ T) :
    Regular w' δ' T' I f S := by
  intro u hu syzygy
  have near (i) (hi : i ∈ S) : u i - component w (shift T (δ i)) (u i) ∈ I := by
    refine map_mem_of_supported (LinearMap.id - component w (shift T (δ i))) (N := I.restrictScalars k) (hu i hi)
      fun s hs => ?_
    change monomial s - part _ (monomial s) ∈ I
    by_cases hT : degree w s + δ i ∈ T
    · rw [part_monomial_of_mem (by exact hT), sub_self]
      exact zero_mem _
    · rw [part_monomial_of_notMem (by exact hT), sub_zero]
      exact by_contra fun hI => hT (h i hi s hI hs)
  refine (reg (fun i => component w (shift T (δ i)) (u i)) (fun i _ => part_mem_supported _ (u i)) ?_).congr near
  simpa [sub_mul] using sub_mem syzygy (sum_mem fun i hi => I.mul_mem_right (f i) (near i hi))

theorem Regular.mono (reg : Regular w δ T I f S) (h : T' ⊆ T) : Regular w δ T' I f S :=
  reg.regrade fun _ _ _ _ hs => h hs

theorem Regular.of_no_multipliers (h : ∀ i ∈ S, ∀ s, degree w s + δ i ∈ T → monomial s ∈ I) : Regular w δ T I f S :=
  fun _ hu _ => .of_mem fun i hi => map_mem_of_supported LinearMap.id (N := I.restrictScalars k) (hu i hi) (h i hi)

@[simp] theorem regular_empty : Regular w δ T I f ∅ := .of_no_multipliers (by simp)

/-- The forms matter only modulo `I`. -/
theorem Regular.congr (reg : Regular w δ T I f S) (h : ∀ i ∈ S, g i - f i ∈ I) : Regular w δ T I g S := by
  have near (c : ι → Λ k V) : ∑ i ∈ S, c i * g i - ∑ i ∈ S, c i * f i ∈ I := by
    simpa [mul_sub] using sum_mem fun i hi => I.mul_mem_left (c i) (h i hi)
  intro u hu syzygy
  obtain ⟨U, symm, hU⟩ := reg u hu (by simpa using sub_mem syzygy (near u))
  exact ⟨U, symm, fun i hi => by simpa using sub_mem (hU i hi) (near (U i))⟩

/-- Regularity passes from a ring to a subring that is a direct summand. This covers a smaller field of coefficients and
fewer variables. -/
theorem Regular.of_retract {K W : Type} [CommRing K] {w' : W → G} {I' : Ideal (Λ K W)} (φ : Λ k V →+* Λ K W)
    (π : Λ K W →+ Λ k V) (reg : Regular w' δ T I' (fun i => φ (f i)) S) (map_one : π 1 = 1)
    (linear : ∀ u v, π (u * φ v) = π u * v) (up : ∀ u ∈ I, φ u ∈ I') (down : ∀ u ∈ I', π u ∈ I)
    (degrees : ∀ T, ∀ u ∈ piece k w T, φ u ∈ piece K w' T) : Regular w δ T I f S := by
  intro u hu syzygy
  obtain ⟨U, symm, hU⟩ := reg (fun i => φ (u i)) (fun i hi => degrees _ _ (hu i hi)) (by simpa using up _ syzygy)
  have retract (v : Λ k V) : π (φ v) = v := by simpa [map_one] using linear 1 v
  exact ⟨fun i j => π (U i j), fun i j => congrArg π (symm i j), fun i hi => by
    simpa [linear, retract] using down _ (hU i hi)⟩

/-- Regularity can be tested one degree at a time. -/
theorem Regular.of_each_degree [Fintype V] [DecidableEq G] (h : Graded w δ I f) (reg : ∀ d ∈ T, Regular w δ {d} I f S) :
    Regular w δ T I f S := by
  intro u hu syzygy
  obtain ⟨A, sub, split⟩ := exists_sum_components (k := k) w δ S T
  refine (TrivialMod.sum (A := A) (u := fun d i => component w (shift {d} (δ i)) (u i)) fun d hd => ?_).congr
    fun i hi => ?_
  · refine reg d (sub d hd) _ (fun i _ => part_mem_supported _ _) ?_
    have := h.ideal.component_mem {d} syzygy
    rwa [map_sum, sum_congr rfl fun i _ => component_mul (h.form i) _ _] at this
  · rw [Finset.sum_apply, split i hi _ (hu i hi), sub_self]
    exact zero_mem _

/-! ## One form at a time -/

/-- The single form `g`, of degree `e`, is regular on `Λ / I`: it annihilates only its own multiples. -/
def RegularForm (w : V → G) (e : G) (T : Set G) (I : Ideal (Λ k V)) (g : Λ k V) : Prop :=
  ∀ u ∈ piece k w (shift T e), u * g ∈ I → u ∈ I ⊔ Ideal.span {g}

section
variable [DecidableEq ι] {j : ι}

private theorem sum_update_mul (hj : j ∉ S) (c : ι → Λ k V) (a : Λ k V) :
    ∑ i ∈ insert j S, Function.update c j a i * f i = a * f j + ∑ i ∈ S, c i * f i := by
  rw [sum_insert hj, Function.update_self]
  exact congrArg _ (sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)])

private theorem update_mem_piece (hj : j ∉ S) {a : Λ k V} (ha : a ∈ piece k w (shift T (δ j)))
    (hu : ∀ i ∈ S, u i ∈ piece k w (shift T (δ i))) :
    ∀ i ∈ insert j S, Function.update u j a i ∈ piece k w (shift T (δ i)) := by
  intro i hi
  rcases mem_insert.1 hi with rfl | hi
  · rwa [Function.update_self]
  · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    exact hu i hi

variable [DecidableEq G]

private theorem Regular.last (h : Graded w δ I f) (reg : Regular w δ T I f (insert j S)) (hj : j ∉ S) :
    RegularForm w (δ j) T (I ⊔ idealOf f S) (f j) := by
  intro a ha mem
  obtain ⟨c, hc, syzygy⟩ := h.ideal.exists_multipliers h.form (mul_mem_piece ha (h.form j)) mem
  obtain ⟨U, -, hU⟩ := reg (Function.update (-c) j a) (update_mem_piece hj ha fun i _ => neg_mem (hc i))
    (by rw [sum_update_mul hj]; simpa [sub_eq_add_neg] using syzygy)
  rw [sup_assoc, ← idealOf_insert]
  exact mem_sup_idealOf.2 ⟨U j, by simpa using hU j (mem_insert_self j S)⟩

/-- A syzygy of a sublist is trivial as a syzygy of the whole list. The row of its matrix for the extra form is again a
syzygy, and the matrix of that one removes the extra form. -/
private theorem Regular.dropLast [PartialOrder G] [CanonicallyOrderedAdd G] (h : Graded w δ I f)
    (square : f j * f j = 0) (hT : IsLowerSet T) (reg : Regular w δ T I f (insert j S)) (hj : j ∉ S) :
    Regular w δ T I f S := by
  intro u hu syzygy
  have hu' := update_mem_piece hj (zero_mem _) hu
  obtain ⟨U, symm, deg, hU⟩ := (reg _ hu' (by rwa [sum_update_mul hj, zero_mul, zero_add])).exists_matrix h hu'
  obtain ⟨U', symm', hU'⟩ := reg (U j)
    (fun i _ => piece_mono ((hT.shift (δ i)).shift_subset (δ j)) (by rw [symm]; exact deg i j))
    (by simpa using hU j (mem_insert_self j S))
  refine ⟨fun i l => U i l + U' i l * f j, fun i l => by simp only [symm i l, symm' i l], fun i hi => ?_⟩
  have h₁ := hU i (mem_insert_of_mem hi)
  have h₂ := I.mul_mem_right (f j) (hU' i (mem_insert_of_mem hi))
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)] at h₁
  convert add_mem h₁ h₂ using 1
  simp only [sum_insert hj, add_mul, sum_add_distrib, mul_right_comm _ (f j), ← sum_mul, symm j i]
  linear_combination U' i j * square

variable [CharP k 2]

private theorem Regular.append (h : Graded w δ I f) (reg : Regular w δ T I f S) (hj : j ∉ S)
    (last : RegularForm w (δ j) T (I ⊔ idealOf f S) (f j)) : Regular w δ T I f (insert j S) := by
  intro u hu syzygy
  rw [sum_insert hj] at syzygy
  have huj := hu j (mem_insert_self j S)
  have mem := last (u j) huj (mem_sup_idealOf.2 ⟨-u, by simpa using syzygy⟩)
  rw [sup_assoc, ← idealOf_insert] at mem
  -- The multiplier of the last form is a combination `c` of the forms, which gives one row and column of the matrix.
  obtain ⟨c, deg, hc⟩ := h.ideal.exists_multipliers h.form huj mem
  obtain ⟨U, symm, hU⟩ := reg (fun i => u i + c i * f j)
    (fun i hi => add_mem (hu i (mem_insert_of_mem hi)) (mul_mem_piece (by rw [shift_comm]; exact deg i) (h.form j)))
    (by
      convert sub_mem syzygy (I.mul_mem_right (f j) hc) using 1
      simp only [sum_insert hj, add_mul, sum_add_distrib, mul_right_comm _ (f j), ← sum_mul]
      linear_combination -c j * h.mul_self j)
  refine ⟨fun i l => if i = j then c l else Function.update (U i) j (c i) l, fun i l => ?_, fun i hi => ?_⟩
  · by_cases hi : i = j <;> by_cases hl : l = j <;> simp [hi, hl, symm i l]
  rcases mem_insert.1 hi with rfl | hi
  · simpa using hc
  · simp only [ite_eq_right (ne_of_mem_of_not_mem hi hj), sum_update_mul hj]
    convert hU i hi using 1
    linear_combination -CharTwo.add_self_eq_zero (c i * f j)

variable [PartialOrder G] [CanonicallyOrderedAdd G]

theorem regular_insert (h : Graded w δ I f) (hT : IsLowerSet T) (hj : j ∉ S) :
    Regular w δ T I f (insert j S) ↔ Regular w δ T I f S ∧ RegularForm w (δ j) T (I ⊔ idealOf f S) (f j) :=
  ⟨fun reg => ⟨reg.dropLast h (h.mul_self j) hT hj, reg.last h hj⟩, fun ⟨reg, last⟩ => reg.append h hj last⟩

/-- **(Concatenation)** Two lists are regular together if and only if the first is regular, and the second is regular
modulo the first. -/
theorem regular_union (h : Graded w δ I f) (hT : IsLowerSet T) (disjoint : Disjoint S S') :
    Regular w δ T I f (S ∪ S') ↔ Regular w δ T I f S ∧ Regular w δ T (I ⊔ idealOf f S) f S' := by
  induction S' using Finset.induction_on with
  | empty => simp
  | insert j S' hj ih =>
    obtain ⟨hjS, disjoint⟩ := disjoint_insert_right.1 disjoint
    rw [union_insert, regular_insert h hT (by simp [hj, hjS]), ih disjoint, regular_insert (h.sup_idealOf S) hT hj,
      idealOf_union, sup_assoc, and_assoc]

end

section
variable [CharP k 2] [DecidableEq G] [PartialOrder G] [CanonicallyOrderedAdd G]

/-- Part of a regular list is regular. -/
theorem Regular.subset (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S) (sub : S' ⊆ S) :
    Regular w δ T I f S' := by
  classical
  rw [← union_sdiff_of_subset sub, regular_union h hT disjoint_sdiff] at reg
  exact reg.1

/-- Part of a regular list is regular, however it is indexed. -/
theorem Regular.comp (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S) (φ : ι' → ι) {S' : Finset ι'}
    (maps : ∀ i ∈ S', φ i ∈ S) (inj : ∀ i ∈ S', ∀ j ∈ S', φ i = φ j → i = j) :
    Regular w (fun i => δ (φ i)) T I (fun i => f (φ i)) S' := by
  classical
  intro u hu syzygy
  obtain ⟨v, hv⟩ : ∃ v : ι → Λ k V, ∀ i ∈ S', v (φ i) = u i :=
    ⟨fun i => ∑ j ∈ S', if φ j = i then u j else 0, fun i hi =>
      (sum_eq_single_of_mem i hi fun j hj ne => ite_eq_right fun e => ne (inj j hj i hi e)).trans (ite_eq_left rfl)⟩
  have reindex (c : ι → Λ k V) : ∑ i ∈ S'.image φ, c i = ∑ i ∈ S', c (φ i) := sum_image fun i hi j hj => inj i hi j hj
  obtain ⟨U, symm, hU⟩ := reg.subset h hT (image_subset_iff.2 maps) v
    (fun _ mem => by obtain ⟨i, hi, rfl⟩ := mem_image.1 mem; rw [hv i hi]; exact hu i hi)
    (by rwa [reindex, sum_congr rfl fun i hi => by rw [hv i hi]])
  refine ⟨fun i j => U (φ i) (φ j), fun i j => symm _ _, fun i hi => ?_⟩
  simpa only [reindex, hv i hi] using hU (φ i) (mem_image_of_mem φ hi)

/-- Modulo the other members of a regular list, a product of some members annihilates only the ideal of the list. This
is the injectivity of the map `C / fC ⊗ Φ → C` by which Section 5.1 defines regularity. -/
theorem Regular.cancel [DecidableEq ι] (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S)
    {R : Finset ι} (sub : R ⊆ S) {c : Λ k V} (hc : c ∈ piece k w (shift T (∑ i ∈ R, δ i)))
    (mem : c * ∏ i ∈ R, f i ∈ I ⊔ idealOf f (S \ R)) : c ∈ I ⊔ idealOf f S := by
  induction R using Finset.induction_on with
  | empty => simpa using mem
  | insert j R hj ih =>
    obtain ⟨hjS, sub⟩ := insert_subset_iff.1 sub
    have others : S \ R = insert j (S \ insert j R) := by grind
    have last := ((regular_insert h hT (by simp)).1 (others ▸ reg.subset h hT sdiff_subset)).2
    rw [sum_insert hj] at hc
    refine ih sub (piece_mono (by rw [← shift_shift]; exact (hT.shift _).shift_subset _) hc) ?_
    rw [others, idealOf_insert, ← sup_assoc]
    refine last _ (mul_mem_piece (by rwa [shift_shift, add_comm]) (prod_mem_forms h.form R)) ?_
    rwa [prod_insert hj, mul_comm (f j), ← mul_assoc] at mem

end

/-! ## The notion in the statements -/

theorem mem_trivialSyzygies {M : ℕ} {f u : Fin M → Λ 𝔽₂ V} : u ∈ trivialSyzygies f ↔ TrivialMod ⊥ f univ u := by
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      let E (i j a b : Fin M) : Λ 𝔽₂ V := if b = j then if a = i then 1 else 0 else 0
      have transpose (i j a b : Fin M) : E i j a b = E j i b a := by simp only [E]; split_ifs <;> rfl
      have apply (i j a : Fin M) : ∑ b, E i j a b * f b = (Pi.single i (f j) : Fin M → Λ 𝔽₂ V) a := by
        simp [E, Pi.single_apply]
      rcases hu with ⟨i, j, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨fun a b => E i j a b + E j i a b, fun a b => ?_, fun a _ => ?_⟩
        · simp only [transpose _ _ a b, add_comm]
        · rw [Ideal.mem_bot, sub_eq_zero, Pi.sub_apply, CharTwo.sub_eq_add]
          simp only [add_mul, sum_add_distrib, apply]
      · exact ⟨E i i, transpose i i, fun a _ => by simp [apply]⟩
    | zero => exact .of_mem fun _ _ => zero_mem _
    | add u v _ _ hu hv => exact hu.add hv
    | smul c u _ hu =>
      obtain ⟨U, symm, hU⟩ := hu
      refine ⟨fun i j => c * U i j, fun i j => congrArg _ (symm i j), fun i hi => ?_⟩
      simpa only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum, mul_assoc] using Ideal.mul_mem_left _ c (hU i hi)
  · rintro ⟨U, symm, hU⟩
    let t (i j : Fin M) : Fin M → Λ 𝔽₂ V := U i j • Pi.single i (f j)
    have diagonal (i) : t i i ∈ trivialSyzygies f := Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, rfl⟩))
    have pair (i j) : t i j + t j i ∈ trivialSyzygies f := by
      convert (trivialSyzygies f).smul_mem (U i j) (Submodule.subset_span (.inl ⟨i, j, rfl⟩)) using 1
      funext a
      simp only [t, symm j i, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, CharTwo.sub_eq_add, smul_add]
    have all (S : Finset (Fin M)) : ∑ i ∈ S, ∑ j ∈ S, t i j ∈ trivialSyzygies f := by
      induction S using Finset.induction_on with
      | empty => exact zero_mem _
      | insert a S ha ih =>
        convert add_mem (add_mem (diagonal a) (sum_mem fun j (_ : j ∈ S) => pair a j)) ih using 1
        simp only [sum_insert ha, sum_add_distrib]
        ring
    convert all univ using 1
    funext a
    rw [sub_eq_zero.1 (Ideal.mem_bot.1 (hU a (mem_univ a))), sum_comm]
    simp [t, Finset.sum_apply, Pi.single_apply]

theorem onlyTrivialSyzygies_iff {M : ℕ} {f : Fin M → Λ 𝔽₂ V} {e : G} :
    OnlyTrivialSyzygies f {s | degree w s + e ∈ T} ↔ Regular w (fun _ => e) T ⊥ f univ := by
  simp only [OnlyTrivialSyzygies, Regular, mem_trivialSyzygies, mem_univ, true_imp_iff, Ideal.mem_bot]
  rfl

theorem Quadratics.regularUpTo_iff {M n D : ℕ} {f : Quadratics M n} :
    f.RegularUpTo D ↔ Regular (fun _ => 1) (fun _ => 2) (Set.Iic D) ⊥ f.form univ := by
  simp only [← onlyTrivialSyzygies_iff, degree_one, Set.mem_Iic, RegularUpTo]

theorem Quadratics.graded {M n : ℕ} (f : Quadratics M n) : Graded (fun _ => 1) (fun _ => 2) ⊥ f.form :=
  ⟨.bot _, fun _ => sum_mem fun s _ => Submodule.smul_mem _ _ (monomial_mem_supported (by simpa using s.2)),
    fun _ => two_ne_zero⟩

theorem Bilinears.regularUpTo_iff {M m n a b : ℕ} {f : Bilinears M m n} :
    f.RegularUpTo a b ↔ Regular bidegree (fun _ => (1, 1)) (Set.Iic (a, b)) ⊥ f.form univ := by
  simp only [← onlyTrivialSyzygies_iff, degree_bidegree, Set.mem_Iic, RegularUpTo, Prod.mk_add_mk, Prod.mk_le_mk]

theorem var_mul_var_mem_forms {α β : Type} {k : Type} [CommRing k] (x : α) (y : β) :
    var (Sum.inl x) * var (Sum.inr y) ∈ forms k (bidegree : α ⊕ β → ℕ × ℕ) (1, 1) := by
  rw [show (1, 1) = bidegree (Sum.inl x : α ⊕ β) + bidegree (Sum.inr y : α ⊕ β) from rfl]
  exact mul_mem_forms (var_mem_forms _ _) (var_mem_forms _ _)

theorem Bilinears.graded {M m n : ℕ} (f : Bilinears M m n) : Graded bidegree (fun _ => (1, 1)) ⊥ f.form :=
  ⟨.bot _, fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (var_mul_var_mem_forms _ _), fun _ => by decide⟩

theorem Bilinears.form_quadratic {M m n : ℕ} (f : Bilinears M m n) (i : Fin M) :
    f.form i ∈ forms 𝔽₂ (fun _ => 1) 2 := by
  refine sum_mem fun _ _ => Submodule.smul_mem _ _ ?_
  rw [← monomial_pair Sum.inl_ne_inr]
  exact monomial_mem_supported (by simp)

/-- Bilinear forms that are regular in all bidegrees of total degree `D` are regular up to `D` as quadratic forms. -/
theorem Bilinears.regular_total {M m n D : ℕ} {f : Bilinears M m n} (reg : ∀ a b, a + b = D → f.RegularUpTo a b) :
    Regular (fun _ => 1) (fun _ => 2) (Set.Iic D) ⊥ f.form univ := by
  have each (d : ℕ × ℕ) (hd : d.1 + d.2 ≤ D) : Regular bidegree (fun _ => (1, 1)) {d} ⊥ f.form univ :=
    (Bilinears.regularUpTo_iff.1 (reg d.1 (D - d.1) (by omega))).mono
      (Set.singleton_subset_iff.2 ⟨le_rfl, Nat.le_sub_of_add_le' hd⟩)
  refine (Regular.of_each_degree (T := {d : ℕ × ℕ | d.1 + d.2 ≤ D}) f.graded each).regrade fun _ _ t _ le => ?_
  have := card_toLeft_add_card_toRight (u := t)
  simp only [degree_one, degree_bidegree, Set.mem_Iic, Set.mem_ofPred_eq, Prod.mk_add_mk] at le ⊢
  omega

end
end DegreeFalls
