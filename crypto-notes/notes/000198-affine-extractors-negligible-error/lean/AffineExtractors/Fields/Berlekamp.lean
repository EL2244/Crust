import AffineExtractors.Fields.LinearEquations

/-!
# Berlekamp's algorithm over `𝔽₂`

A squarefree polynomial `f` is reducible exactly when `g² = g` has a solution other than `0` and `1` modulo `f`. This
equation is linear, and for any such solution `gcd(f, g)` is a proper factor of `f`.
-/

noncomputable section

namespace AffineExtractors.Fields

open Complexity Polynomial

section
variable {f g : 𝔽₂[X]}

theorem isFixed_one_iff : IsFixed f 1 g ↔ f ∣ g * (g - 1) ∧ ¬f ∣ g ∧ ¬f ∣ g - 1 := by
  rw [IsFixed, nonconstant_iff, pow_one, sq, mul_sub_one]

theorem IsFixed.not_irreducible (h : IsFixed f 1 g) : ¬Irreducible f := fun irreducible =>
  have ⟨dvd, ne_zero, ne_one⟩ := isFixed_one_iff.1 h
  (irreducible.prime.dvd_or_dvd dvd).elim ne_zero ne_one

/-- If `f = u v`, take the element that is `0` modulo `u` and `1` modulo `v`. -/
theorem exists_isFixed_one (squarefree : Squarefree f) (pos : 0 < f.natDegree) (reducible : ¬Irreducible f) :
    ∃ g, IsFixed f 1 g := by
  obtain ⟨u, v, hu, hv, rfl⟩ := (irreducible_or_factor (not_isUnit_of_natDegree_pos f pos)).resolve_left reducible
  obtain ⟨a, b, bezout⟩ := (IsRelPrime.of_squarefree_mul squarefree).isCoprime
  refine ⟨a * u, isFixed_one_iff.2 ⟨⟨-(a * b), by linear_combination a * u * bezout⟩, fun ⟨w, hw⟩ => hv ?_,
    fun ⟨w, hw⟩ => hu ?_⟩⟩
  · exact isUnit_of_dvd_one ⟨u * w + b, by linear_combination hw - bezout⟩
  · exact isUnit_of_dvd_one ⟨a - v * w, by linear_combination -hw⟩

theorem IsFixed.proper_gcd (h : IsFixed f 1 g) (ne : f ≠ 0) :
    0 < (EuclideanDomain.gcd f g).natDegree ∧ (EuclideanDomain.gcd f g).natDegree < f.natDegree := by
  obtain ⟨dvd, ne_zero, ne_one⟩ := isFixed_one_iff.1 h
  have factor := EuclideanDomain.gcd_dvd_left f g
  constructor
  · exact natDegree_pos_iff_degree_pos.2 <| degree_pos_of_ne_zero_of_nonunit (ne_zero_of_dvd_ne_zero ne factor)
      fun unit => ne_one ((EuclideanDomain.gcd_isUnit_iff.1 unit).dvd_of_dvd_mul_left dvd)
  · exact not_le.1 fun le =>
      ne_zero ((associated_of_dvd_of_natDegree_le factor ne le).symm.dvd.trans (EuclideanDomain.gcd_dvd_right f g))

end

variable {α : Type*} {e : α → Tree} {f : α → 𝔽₂[X]}

/-- **Berlekamp's algorithm** finds an irreducible factor of a squarefree polynomial in polynomial time. -/
theorem berlekamp (squarefree : ∀ a, Squarefree (f a)) (pos : ∀ a, 0 < (f a).natDegree) (hf : PTime e f) :
    Finds e fun a d => Irreducible d ∧ d ∣ f a := by
  -- For each factor `d` of `f`, look for a nonconstant solution of `g² = g`.
  obtain ⟨g, hg, spec⟩ := finds_fixed (e := ext e fun a => {d : 𝔽₂[X] // d ∣ f a ∧ 0 < d.natDegree})
    (fun x => x.2.2.2) PTime.var.subtypeVal (.const 1)
  have splits (x) (reducible : ¬Irreducible x.2.val) : IsFixed x.2.val 1 (g x) :=
    (exists_isFixed_one ((squarefree x.1).squarefree_of_dvd x.2.2.1) x.2.2.2 reducible).elim (spec x)
  have test (x) : Irreducible x.2.val ↔ ¬IsFixed x.2.val 1 (g x) :=
    ⟨fun h fixed => fixed.not_irreducible h, not_imp_comm.1 (splits x)⟩
  -- While there is one, replace `d` by `gcd(d, g)`.
  obtain ⟨d, hd, spec⟩ := finds_by_descent (e := e) (Done := fun _ d => Irreducible d) (rank := fun _ => natDegree)
    (start := f) (next := fun x => EuclideanDomain.gcd x.2.val (g x)) (fun a => ⟨dvd_rfl, pos a⟩)
    (fun a d inv reducible =>
      have proper := (splits ⟨a, d, inv⟩ reducible).proper_gcd (ne_zero_of_natDegree_gt inv.2)
      ⟨⟨(EuclideanDomain.gcd_dvd_left _ _).trans inv.1, proper.1⟩, proper.2⟩)
    ((smallIf_natDegree_le (ptime_natDegree hf)).mono fun a d inv => natDegree_le_of_dvd inv.1 (squarefree a).ne_zero)
    (by simp only [test, isFixed_one_iff, ← EuclideanDomain.mod_eq_zero]; polytime [ptime_mul])
  exact ⟨d, hd, fun a => ⟨(spec a).2, (spec a).1.1⟩⟩

end AffineExtractors.Fields
