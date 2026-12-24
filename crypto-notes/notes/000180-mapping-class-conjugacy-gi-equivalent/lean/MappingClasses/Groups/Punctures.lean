import MappingClasses.Cover.Lifts

/-!
# The edges at a puncture

The permutation `next * rev` turns an edge clockwise about its beginning. Its period at an edge is the *valence* of that
puncture. One period undoes the peripheral loop, and passes each edge at the puncture once. So a sum over all oriented
edges can be taken puncture by puncture.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

variable {T : Triangulation} {p x y : Cusp} {e : Fin T.size} {n : ℕ} {M : Type*} [AddCommMonoid M]

/-- The oriented edges come in twos and in threes. -/
theorem six_dvd_size (T : Triangulation) : 6 ∣ T.size := by
  have dvd (p : ℕ) [Fact p.Prime] {σ : Perm (Fin T.size)} (order : σ ^ p = 1) (free : ∀ e, σ e ≠ e) : p ∣ T.size :=
    by_contra fun h => (Perm.exists_fixed_point_of_prime (p := p) (n := 1) (by simpa) (by simpa)).elim free
  exact Nat.lcm_dvd (dvd 2 (Equiv.ext T.rev_rev) T.rev_ne) (dvd 3 (Equiv.ext T.next_next_next) T.next_ne)

/-- A surface has at least two triangles. -/
theorem six_le_size (T : Triangulation) : 6 ≤ T.size := Nat.le_of_dvd T.size_pos (six_dvd_size T)

namespace Triangulation

theorem valence_pos (T : Triangulation) (e : Fin T.size) : 0 < MulAction.period (T.next * T.rev) e :=
  MulAction.period_pos_of_orderOf_pos (orderOf_pos _) e

/-- The edges `x → v i` follow each other clockwise, and after one period they have gone once around the puncture. -/
theorem Over.exists_clockwise (h : T.Over x y e) (hn : MulAction.period (T.next * T.rev) e = n) :
    ∃ v : ℕ → Cusp, v 0 = y ∧ T.loop x (v n) = y ∧
      ∀ i, T.Over x (v i) (((T.next * T.rev) ^ i) e) ∧ FareyTriangle (v i) x (v (i + 1)) := by
  obtain ⟨v, zero, succ⟩ : ∃ v : ℕ → Cusp, v 0 = y ∧ ∀ i, v (i + 1) = apex (v i) x :=
    ⟨fun i => (apex · x)^[i] y, rfl, fun i => Function.iterate_succ_apply' ..⟩
  have lies (i : ℕ) : T.Over x (v i) (((T.next * T.rev) ^ i) e) := by
    induction i with
    | zero => rwa [zero]
    | succ i ih => rw [succ, pow_succ']; exact ih.rev.next ih.rev.farey.triangle
  have triangle (i : ℕ) : FareyTriangle (v i) x (v (i + 1)) := succ i ▸ (lies i).rev.farey.triangle
  obtain ⟨m, pos, -, loop, distinct⟩ := T.exists_loop_eq_walk h.farey
  have farey (j : ℕ) : Farey x ((apex x)^[j] y) := by
    induction j with
    | zero => exact h.farey
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.triangle.rotate.rotate.farey.symm
  have back (i : ℕ) : ∀ j, i + j = m → T.loop x (v i) = (apex x)^[j] y := by
    induction i with
    | zero => intro j hj; rw [zero, loop, ← hj, zero_add]
    | succ i ih =>
      intro j hj
      have t := (triangle i).map (deck_le_modular (T.loop_mem x))
      rw [T.loop_apply_self, ih (j + 1) (by omega), Function.iterate_succ_apply'] at t
      exact t.unique (farey j).triangle.rotate.rotate
  have under (i j : ℕ) (hj : i + j = m) : T.under x ((apex x)^[j] y) = ((T.next * T.rev) ^ i) e := by
    simpa only [T.loop_apply_self, back i j hj] using ((lies i).map (T.loop_mem x)).under_eq
  have returns : ((T.next * T.rev) ^ n) e = e := hn ▸ MulAction.pow_period_smul (T.next * T.rev) e
  obtain ⟨j, rfl⟩ :=
    Nat.exists_eq_add_of_le (hn.ge.trans (MulAction.period_le_of_fixed pos ((under m 0 rfl).symm.trans h.under_eq)))
  obtain rfl : j = 0 :=
    distinct j (by have := T.valence_pos e; omega) 0 pos ((under n j rfl).trans (returns.trans h.under_eq.symm))
  exact ⟨v, zero, back n 0 rfl, fun i => ⟨lies i, triangle i⟩⟩

open Classical in
/-- The oriented edges that begin at the puncture under `p`. -/
def edgesAt (T : Triangulation) (p : Cusp) : Finset (Fin T.size) := univ.filter fun e => ∃ y, T.Over p y e

theorem mem_edgesAt : e ∈ T.edgesAt p ↔ ∃ y, T.Over p y e := by simp [edgesAt]

theorem Over.mem_edgesAt_iff (h : T.Over x y e) : e ∈ T.edgesAt p ↔ T.puncture p = T.puncture x := by
  obtain ⟨q, hq⟩ := exists_farey p
  rw [mem_edgesAt, (T.over_under hq).exists_over_iff, (T.over_under hq).puncture_eq_iff h]

/-- One period passes each edge at the puncture once. -/
theorem Over.sum_edgesAt (h : T.Over x y e) (hn : MulAction.period (T.next * T.rev) e = n) (f : Fin T.size → M) :
    ∑ e' ∈ T.edgesAt x, f e' = ∑ i ∈ range n, f (((T.next * T.rev) ^ i) e) := by
  have mem (e' : Fin T.size) := (mem_edgesAt (e := e')).trans h.exists_over_iff
  subst hn
  refine (sum_bij (fun (i : ℕ) _ => ((T.next * T.rev) ^ i) e) (fun i _ => (mem _).2 ⟨i, rfl⟩)
    (fun i hi j hj => Function.iterate_injOn_Iio_minimalPeriod (mem_range.1 hi) (mem_range.1 hj)) (fun e' he' => ?_)
    fun _ _ => rfl).symm
  obtain ⟨i, rfl⟩ := ((mem _).1 he').exists_nat_pow_eq
  exact ⟨_, mem_range.2 (Nat.mod_lt i (T.valence_pos e)), Function.iterate_mod_minimalPeriod_eq⟩

/-- A transversal is a set that has exactly one cusp over each puncture. -/
def IsTransversal (T : Triangulation) (s : Finset Cusp) : Prop := ∀ x, ∃! p, p ∈ s ∧ T.puncture p = T.puncture x

theorem exists_isTransversal (T : Triangulation) : ∃ s, T.IsTransversal s := by
  have finite : (Set.range T.puncture).Finite := (Set.finite_Iio _).subset (Set.range_subset_iff.2 T.puncture_lt)
  obtain ⟨s, -, inj, image⟩ :=
    exists_subset_injOn_image_eq_of_surjOn (f := T.puncture) .univ finite.toFinset (by simp [Set.SurjOn])
  refine ⟨s, fun x => ?_⟩
  obtain ⟨p, mem, eq⟩ := mem_image.1 (image ▸ finite.mem_toFinset.2 ⟨x, rfl⟩)
  exact ⟨p, ⟨mem, eq⟩, fun q hq => inj hq.1 mem (hq.2.trans eq.symm)⟩

namespace IsTransversal

variable {s : Finset Cusp}

theorem card_eq (hs : T.IsTransversal s) : s.card = T.vertices := by
  have onto : Set.range T.puncture = ↑(s.image T.puncture) := Set.ext fun k => by
    simp only [mem_coe, mem_image]
    exact ⟨fun ⟨x, eq⟩ => eq ▸ (hs x).exists, fun ⟨p, _, eq⟩ => ⟨p, eq⟩⟩
  rw [← T.ncard_range_puncture, onto, Set.ncard_coe_finset,
    card_image_of_injOn fun p hp q hq eq => (hs q).unique ⟨hp, eq⟩ ⟨hq, rfl⟩]

theorem sum_ite (hs : T.IsTransversal s) {f : Cusp → M} (same : ∀ p, T.puncture p = T.puncture x → f p = f x) :
    ∑ p ∈ s, (if T.puncture p = T.puncture x then f p else 0) = f x := by
  obtain ⟨p, ⟨mem, eq⟩, unique⟩ := hs x
  rw [sum_eq_single_of_mem p mem fun q hq ne => ite_eq_right fun eq => ne (unique q ⟨hq, eq⟩), ite_eq_left eq, same p eq]

/-- Every edge begins at one puncture. -/
theorem sum_edgesAt (hs : T.IsTransversal s) (f : Fin T.size → M) : ∑ p ∈ s, ∑ e ∈ T.edgesAt p, f e = ∑ e, f e := by
  rw [← sum_congr rfl fun p _ => Fintype.sum_ite_mem (T.edgesAt p) f, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨x, y, h⟩ := T.exists_over e
  simp only [h.mem_edgesAt_iff]
  exact hs.sum_ite (f := fun _ => f e) fun _ _ => rfl

end IsTransversal

end Triangulation

/-- A class is a bijection on the punctures. -/
theorem IsLift.vertices_eq {T' : Triangulation} {φ : Perm Cusp} (h : IsLift T T' φ) : T.vertices = T'.vertices := by
  classical
  obtain ⟨s, hs⟩ := T.exists_isTransversal
  rw [← hs.card_eq, ← card_image_of_injective s φ.injective]
  refine Triangulation.IsTransversal.card_eq fun x => ?_
  obtain ⟨x, rfl⟩ := φ.surjective x
  obtain ⟨p, ⟨mem, eq⟩, unique⟩ := hs x
  refine ⟨φ p, ⟨mem_image_of_mem _ mem, h.puncture_eq_iff.2 eq⟩, fun q ⟨hq, eq⟩ => ?_⟩
  obtain ⟨q, mem, rfl⟩ := mem_image.1 hq
  rw [unique q ⟨mem, h.puncture_eq_iff.1 eq⟩]

end MappingClasses
