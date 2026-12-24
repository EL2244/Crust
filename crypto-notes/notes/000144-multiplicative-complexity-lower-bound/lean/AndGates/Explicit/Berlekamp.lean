import AndGates.Explicit.Algebras

/-!
# Berlekamp's algorithm

If `f` is squarefree, then `𝔽₂[X] / (f)` is a product of fields, one for each irreducible factor. Squaring is linear, so
the idempotents of this ring are found by linear algebra. We take a nonzero element and multiply it by one idempotent
after another, unless the product would be zero. What is left lies in a single one of the fields, and its annihilator is
an irreducible factor of `f`.
-/

noncomputable section

namespace AndGates.Shoup

open Complexity Polynomial

section Ring

variable {R : Type} [CommRing R]

open Classical in
/-- Multiplies `v` by each member of a list, skipping those that would make the product zero. -/
def narrow (l : List R) (v : R) : R := l.foldr (fun g w => if g * w = 0 then w else g * w) v

theorem narrow_spec {l : List R} (idempotent : ∀ g ∈ l, IsIdempotentElem g) {v : R} (hv : v ≠ 0) :
    narrow l v ≠ 0 ∧ v ∣ narrow l v ∧ ∀ g ∈ l, g * narrow l v = 0 ∨ g * narrow l v = narrow l v := by
  induction l with
  | nil => exact ⟨hv, dvd_rfl, nofun⟩
  | cons g l ih =>
    rw [List.forall_mem_cons] at idempotent ⊢
    obtain ⟨ne, dvd, old⟩ := ih idempotent.2
    rw [narrow, List.foldr_cons, ← narrow]
    split_ifs with h
    · exact ⟨ne, dvd, .inl h, old⟩
    · refine ⟨h, dvd.mul_left g, .inr (by rw [← mul_assoc, idempotent.1.eq]), fun g' hg' => ?_⟩
      rcases old g' hg' with eq | eq <;> simp [mul_left_comm g', eq]

/-- In a finite ring without nilpotents, let every idempotent either kill or fix `w`. If a product kills `w`, then so does
one of its factors. -/
theorem kills_or_kills [Finite R] [IsReduced R] {w : R} (hw : ∀ g : R, IsIdempotentElem g → g * w = 0 ∨ g * w = w) {x y : R}
    (h : x * y * w = 0) : x * w = 0 ∨ y * w = 0 := by
  -- The ring is a product of fields, so `x` generates the same ideal as an idempotent `g`.
  have := IsArtinianRing.isSemisimpleRing_of_isReduced R
  obtain ⟨g, idempotent, same⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  obtain ⟨a, ha⟩ := Ideal.span_singleton_le_span_singleton.1 same.le
  obtain ⟨b, hb⟩ := Ideal.span_singleton_le_span_singleton.1 same.ge
  exact (hw g idempotent).imp (fun kills => by linear_combination w * ha + a * kills)
    fun keeps => by linear_combination b * h + y * w * hb - y * keeps

end Ring

variable {α : Type} {e : α → Tree}

/-- In a ring without nilpotents we can compute a multiple of a nonzero element `v` whose annihilator is a prime ideal. -/
theorem ComputedAlgebra.exists_prime_multiple {R : α → Type} [∀ a, Coded (R a)] [∀ a, CommRing (R a)]
    [∀ a, Algebra 𝔽₂ (R a)] (h : ComputedAlgebra e R) (reduced : ∀ a, IsReduced (R a)) {v : ∀ a, R a}
    (hv : PTime e v) (ne : ∀ a, v a ≠ 0) :
    ∃ w : ∀ a, R a, PTime e w ∧ ∀ a, w a ≠ 0 ∧ v a ∣ w a ∧ ∀ x y, x * y * w a = 0 → x * w a = 0 ∨ y * w a = 0 := by
  have ⟨add, mul, _⟩ := h
  have := add.bounded
  obtain ⟨l, hl, spans⟩ := h.exists_kernel
    (fun a => F2.linearMap (.mk' (fun x => x * x - x) fun x y => by linear_combination F2.module_add_self (x * y)))
    (PTime.congr (f := fun p : Σ a, R a => p.2 * p.2 + p.2) (by polytime) fun p =>
      sub_eq_iff_eq_add.2 (add_add_cancel_right ..).symm)
  refine ⟨fun a => narrow (l a) (v a), by polytime, fun a => ?_⟩
  obtain ⟨nonzero, dvd, listed⟩ := narrow_spec (fun g hg => sub_eq_zero.1 ((spans a).1 g hg)) (ne a)
  have := h.finite a
  refine ⟨nonzero, dvd, fun x y => kills_or_kills fun g hg => ?_⟩
  replace hg := (spans a).2 g (sub_eq_zero.2 hg)
  induction hg using Submodule.span_induction with
  | mem g hg => exact listed g hg
  | zero => simp
  | add g g' _ _ ih ih' =>
    rcases ih with eq | eq <;> rcases ih' with eq' | eq' <;> simp [add_mul, eq, eq', F2.module_add_self]
  | smul c g _ ih => rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [ih]

/-- Modulo a squarefree polynomial there are no nilpotents. -/
theorem isReduced_adjoinRoot {f : 𝔽₂[X]} (hf : Squarefree f) : IsReduced (AdjoinRoot f) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (isRadical_iff_span_singleton.1 hf.isRadical)

/-- **Berlekamp's algorithm.** If a squarefree polynomial has an irreducible factor that divides none of the polynomials in
a given list, then such a factor is found in polynomial time. -/
theorem exists_irreducible_factor {f : α → 𝔽₂[X]} {avoid : α → List 𝔽₂[X]} (hf : PTime e f) (havoid : PTime e avoid)
    (squarefree : ∀ a, Squarefree (f a)) (some : ∀ a, ∃ p, Irreducible p ∧ p ∣ f a ∧ ∀ g ∈ avoid a, ¬p ∣ g) :
    ∃ p : α → 𝔽₂[X], PTime e p ∧ ∀ a, Irreducible (p a) ∧ p a ∣ f a ∧ ∀ g ∈ avoid a, ¬p a ∣ g := by
  obtain ⟨_, ring, root⟩ := computedAlgebra_adjoinRoot hf fun a =>
    let ⟨_, hp, dvd, _⟩ := some a
    hp.natDegree_pos.trans_le (natDegree_le_of_dvd dvd (squarefree a).ne_zero)
  have ⟨add, mul, _⟩ := ring
  have reduced (a) := isReduced_adjoinRoot (squarefree a)
  -- We start from the product of the polynomials to be avoided.
  obtain ⟨w, hw, spec⟩ := ring.exists_prime_multiple reduced (v := fun a => aeval (AdjoinRoot.root (f a)) (avoid a).prod)
    (by simp only [map_list_prod]; polytime [ComputedAlgebra.ptime_aeval]) fun a zero =>
      let ⟨_, hp, dvd, avoids⟩ := some a
      hp.prime.not_dvd_prod avoids (dvd.trans (by simpa using zero))
  obtain ⟨p, hp, annihilator⟩ := ring.exists_annihilator root hw
  simp only [AdjoinRoot.aeval_eq] at spec annihilator
  refine ⟨p, hp, fun a => ?_⟩
  obtain ⟨nonzero, multiple, prime⟩ := spec a
  obtain ⟨ne, kills⟩ := annihilator a
  refine ⟨Prime.irreducible ⟨ne, by simpa [isUnit_iff_dvd_one, kills], fun g g' => ?_⟩, by simp [kills], fun g hg dvd => ?_⟩
  · simpa only [kills, map_mul] using prime _ _
  · obtain ⟨c, hc⟩ := (_root_.map_dvd (AdjoinRoot.mk (f a)) (List.dvd_prod hg)).trans multiple
    exact nonzero (IsNilpotent.eq_zero ⟨2, by linear_combination w a * hc + c * (kills g).1 dvd⟩)

end AndGates.Shoup
