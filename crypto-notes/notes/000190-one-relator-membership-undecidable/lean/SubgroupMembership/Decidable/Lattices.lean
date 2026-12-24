import Shared.Complexity.Computability.Search
import Shared.Complexity.PolyTime.Calculus.MoreNumbers

/-!
# Cosets of lattices

A coset of a subgroup of `ℤ^V` is given by a list of points that span it. We need two facts: its intersection with a
coordinate subspace can be computed, and an increasing sequence of cosets stops growing.
-/

namespace SubgroupMembership.Chordal

open Complexity

variable {V : Type} {C C' : Finset V} {S T : List (V → ℤ)} {x y : V → ℤ}

/-- The vector vanishes outside `C`. -/
def Supported (C : Finset V) (x : V → ℤ) : Prop := ∀ v, v ∉ C → x v = 0

theorem Supported.zero : Supported C 0 := fun _ _ => rfl

theorem Supported.neg (h : Supported C x) : Supported C (-x) := fun v hv => by simp [h v hv]

theorem Supported.add (hx : Supported C x) (hy : Supported C y) : Supported C (x + y) :=
  fun v hv => by simp [hx v hv, hy v hv]

theorem Supported.sub (hx : Supported C x) (hy : Supported C y) : Supported C (x - y) :=
  fun v hv => by simp [hx v hv, hy v hv]

theorem Supported.smul (h : Supported C x) (c : ℤ) : Supported C (c • x) := fun v hv => by simp [h v hv]

theorem Supported.mono (h : Supported C x) (sub : C ⊆ C') : Supported C' x := fun v hv => h v fun mem => hv (sub mem)

theorem Supported.single [DecidableEq V] {v : V} (h : v ∈ C) (k : ℤ) : Supported C (Pi.single v k) :=
  fun _ hu => Pi.single_eq_of_ne (ne_of_mem_of_not_mem h hu).symm _

/-! ## Spans -/

/-- The vector lies in the least coset that contains the points `S`. The empty list spans nothing. -/
def Spans (S : List (V → ℤ)) (x : V → ℤ) : Prop := x ∈ affineSpan ℤ {s | s ∈ S}

theorem Spans.mem (h : x ∈ S) : Spans S x := mem_affineSpan ℤ h

theorem Spans.trans (h : Spans S x) (points : ∀ s ∈ S, Spans T s) : Spans T x := affineSpan_le.2 points h

theorem Spans.exists_mem (h : Spans S x) : ∃ s, s ∈ S := (affineSpan_nonempty ℤ).1 ⟨x, h⟩

/-- A map that is affine on the span need only be checked on the given points. -/
theorem Spans.map (h : Spans S x) (f : (V → ℤ) → V → ℤ) (points : ∀ s ∈ S, Spans T (f s))
    (affine : ∀ (c : ℤ) x y z, Spans S x → Spans S y → Spans S z → f (c • (x - y) + z) = c • (f x - f y) + f z := by
      intros; module) : Spans T (f x) := by
  induction h using affineSpan_induction' with
  | mem s hs => exact points s hs
  | smul_vsub_vadd c x hx y hy z hz ix iy iz =>
    rw [vsub_eq_sub, vadd_eq_add, affine c x y z hx hy hz]
    exact AffineSubspace.smul_vsub_vadd_mem _ c ix iy iz

theorem Spans.supported (h : Spans S x) (points : ∀ s ∈ S, Supported C s) : Supported C x :=
  affineSpan_induction h points fun c _ _ _ hx hy hz => ((hx.sub hy).smul c).add hz

/-- The translations that preserve the span. -/
abbrev periods (S : List (V → ℤ)) : Submodule ℤ (V → ℤ) := vectorSpan ℤ {s | s ∈ S}

theorem Spans.sub_period (h : Spans S x) (period : y ∈ periods S) : Spans S (x - y) :=
  neg_add_eq_sub y x ▸ vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan h (neg_mem period)

/-- **An increasing sequence of cosets stops growing,** because every subgroup of `ℤ^V` is finitely generated. -/
theorem exists_stable [Finite V] (S : ℕ → List (V → ℤ)) (mono : ∀ {i j}, i ≤ j → S i ⊆ S j) :
    ∃ t, ∀ i, ∀ x ∈ S i, Spans (S t) x := by
  by_cases nonempty : ∃ i b, b ∈ S i
  case neg => exact ⟨0, fun i x h => (nonempty ⟨i, x, h⟩).elim⟩
  obtain ⟨i₀, b, hb⟩ := nonempty
  have grows : Monotone fun i => periods (S (i + i₀)) := fun i j le => vectorSpan_mono ℤ (mono (by omega))
  obtain ⟨t, stops⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨_, grows⟩
  refine ⟨t + i₀, fun i x hx => ?_⟩
  have : b - x ∈ periods (S (t + i + i₀)) := vsub_mem_vectorSpan ℤ (mono (by omega) hb) (mono (by omega) hx)
  simpa using (Spans.mem (mono (Nat.le_add_left i₀ t) hb)).sub_period ((stops (t + i) (by omega)).ge this)

/-! ## Intersecting with a coordinate subspace -/

/-- One step of Gaussian elimination over `ℤ`. Modulo the entry `d v` of the period `d`, all points agree at `v`. -/
theorem spans_eliminate {v : V} {d : V → ℤ} (period : d ∈ periods S) (agree : ∀ s ∈ S, ∀ s' ∈ S, d v ∣ s v - s' v) :
    Spans ((S.filter fun s => d v ∣ s v).map fun s => s - (s v / d v) • d) x ↔ Spans S x ∧ x v = 0 := by
  constructor
  · intro h
    induction h using affineSpan_induction' with
    | mem _ h =>
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨s, ⟨hs, dvd⟩, rfl⟩ := h
      exact ⟨(Spans.mem hs).sub_period (Submodule.smul_mem _ _ period), sub_eq_zero.2 (Int.ediv_mul_cancel dvd).symm⟩
    | smul_vsub_vadd c _ _ _ _ _ _ ix iy iz =>
      exact ⟨AffineSubspace.smul_vsub_vadd_mem _ c ix.1 iy.1 iz.1, by simp [ix.2, iy.2, iz.2]⟩
  · rintro ⟨h, zero⟩
    have multiples : periods S ≤ Submodule.comap (.proj v) (Ideal.span {d v}) :=
      Submodule.span_le.2 (Set.vsub_subset_iff.2 fun s hs s' hs' => Ideal.mem_span_singleton.2 (agree s hs s' hs'))
    have dvd {y} (hy : Spans S y) : d v ∣ y v := by
      simpa [zero, Ideal.mem_span_singleton] using multiples (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hy h)
    have := h.map (T := (S.filter fun s => d v ∣ s v).map fun s => s - (s v / d v) • d)
      (fun s => s - (s v / d v) • d)
      (fun s hs => .mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hs, decide_eq_true (dvd (.mem hs))⟩)))
      fun c x y z hx hy hz => by
        rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Int.add_ediv_of_dvd_right (dvd hz),
          Int.mul_ediv_assoc _ ((dvd hx).sub (dvd hy)), Int.sub_ediv_of_dvd _ (dvd hy)]
        module
    rwa [zero, Int.zero_ediv, zero_smul, sub_zero] at this

/-- The coefficients of Bézout's identity can be found by search. -/
theorem exists_bezout : ∃ f : ℤ × ℤ → ℤ × ℤ, TuringComputable f ∧
    ∀ p, (f p).1 * p.1 + (f p).2 * p.2 ∣ p.1 ∧ (f p).1 * p.1 + (f p).2 * p.2 ∣ p.2 := by
  refine IsDecidable.exists_computable
    (q := fun p c : ℤ × ℤ => c.1 * p.1 + c.2 * p.2 ∣ p.1 ∧ c.1 * p.1 + c.2 * p.2 ∣ p.2) (by computable)
    fun ⟨m, n⟩ => ⟨(m.gcdA n, m.gcdB n), ?_⟩
  simp only [mul_comm (m.gcdA n), mul_comm (m.gcdB n), ← Int.gcd_eq_gcd_ab]
  exact ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩

variable [Fintype V] [Coded V]

theorem isDecidable_mem : IsDecidable {p : V × Finset V | p.1 ∈ p.2} := by
  classical
  obtain ⟨table, eq⟩ : ∃ table : V × Finset V → Bool, ∀ p, p.1 ∈ p.2 ↔ table p = true :=
    ⟨fun p => p.1 ∈ p.2, by simp⟩
  exact IsDecidable.congr (A := {p | table p = true}) (by computable) eq

/-- Euclid's algorithm on the entries at `v` of a list of vectors. -/
theorem exists_pivot : ∃ pivot : V × List (V → ℤ) → V → ℤ, TuringComputable pivot ∧ ∀ v l,
    (∀ L : Submodule ℤ (V → ℤ), (∀ d ∈ l, d ∈ L) → pivot (v, l) ∈ L) ∧ ∀ d ∈ l, pivot (v, l) v ∣ d v := by
  obtain ⟨f, hf, bezout⟩ := exists_bezout
  refine ⟨fun p => p.2.foldr (fun d e u => (f (d p.1, e p.1)).1 * d u + (f (d p.1, e p.1)).2 * e u) 0, by computable,
    fun v l => ?_⟩
  induction l with
  | nil => exact ⟨fun L _ => L.zero_mem, nofun⟩
  | cons d l ih =>
    simp only [List.forall_mem_cons, List.foldr_cons]
    exact ⟨fun L h => L.add_mem (L.smul_mem _ h.1) (L.smul_mem _ (ih.1 L h.2)),
      (bezout (_, _)).1, fun e he => (bezout (_, _)).2.trans (ih.2 e he)⟩

/-- The intersection with a coordinate hyperplane can be computed. -/
theorem exists_cut : ∃ cut : V × List (V → ℤ) → List (V → ℤ), TuringComputable cut ∧
    ∀ v S x, Spans (cut (v, S)) x ↔ Spans S x ∧ x v = 0 := by
  obtain ⟨d, hd, spec⟩ : ∃ d : V × List (V → ℤ) → V → ℤ, TuringComputable d ∧
      ∀ v S, d (v, S) ∈ periods S ∧ ∀ s ∈ S, ∀ s' ∈ S, d (v, S) v ∣ s v - s' v := by
    obtain ⟨pivot, hpivot, spec⟩ := exists_pivot (V := V)
    refine ⟨fun p => pivot (p.1, p.2.flatMap fun s => p.2.map fun s' u => s u - s' u), by computable, fun v S => ?_⟩
    have := spec v (S.flatMap fun s => S.map fun s' u => s u - s' u)
    simp only [List.forall_mem_flatMap, List.forall_mem_map] at this
    exact ⟨this.1 _ fun s hs s' hs' => vsub_mem_vectorSpan ℤ hs hs', this.2⟩
  exact ⟨fun p => (p.2.filter fun s => d p p.1 ∣ s p.1).map fun s u => s u - s p.1 / d p p.1 * d p u,
    by computable, fun v S x => spans_eliminate (spec v S).1 (spec v S).2⟩

/-- **The intersection of a coset with a coordinate subspace can be computed.** -/
theorem exists_restrict : ∃ restrict : Finset V × List (V → ℤ) → List (V → ℤ), TuringComputable restrict ∧
    ∀ C S x, Spans (restrict (C, S)) x ↔ Spans S x ∧ Supported C x := by
  classical
  obtain ⟨cut, hcut, spec⟩ := exists_cut (V := V)
  refine ⟨fun p => (allOf V).foldr (fun v S => if v ∈ p.1 then S else cut (v, S)) p.2,
    by computable [isDecidable_mem (V := V)], fun C S x => ?_⟩
  have (l : List V) : Spans (l.foldr (fun v S => if v ∈ C then S else cut (v, S)) S) x ↔
      Spans S x ∧ ∀ v ∈ l, v ∉ C → x v = 0 := by
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.foldr_cons, List.forall_mem_cons]
      split_ifs <;> simp only [spec, ih] <;> tauto
  simpa [Supported] using this (allOf V)

/-- Membership in a coset is decidable: move the point to `0`, and intersect with the zero subspace. -/
theorem isDecidable_spans : IsDecidable {p : List (V → ℤ) × (V → ℤ) | Spans p.1 p.2} := by
  obtain ⟨restrict, _, spec⟩ := exists_restrict (V := V)
  refine IsDecidable.congr (A := {p | restrict (∅, p.1.map fun s u => s u - p.2 u) ≠ []}) (by computable) ?_
  refine fun ⟨S, x⟩ => ⟨fun (h : Spans S x) (empty : restrict (∅, S.map (· - x)) = []) => ?_, fun nonempty => ?_⟩
  · have := (spec ∅ (S.map (· - x)) (x - x)).2
      ⟨h.map (· - x) fun s hs => .mem (List.mem_map_of_mem hs), sub_self x ▸ .zero⟩
    simpa [empty] using this.exists_mem
  · obtain ⟨y, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨h, zero⟩ := (spec ∅ (S.map (· - x)) y).1 (.mem mem)
    obtain rfl : y = 0 := funext fun v => zero v (by simp)
    simpa using h.map (T := S) (· + x) (List.forall_mem_map.2 fun s hs => by simpa using Spans.mem hs)

end SubgroupMembership.Chordal
