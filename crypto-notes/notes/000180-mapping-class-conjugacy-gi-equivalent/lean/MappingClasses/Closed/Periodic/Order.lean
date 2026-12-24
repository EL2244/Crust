import MappingClasses.Closed.Periodic.Branched.Counting
import MappingClasses.Closed.Realization.Main
import MappingClasses.Gluing.Betti

/-!
# The order of a periodic class

The paper quotes the bound `2m` on the order (Fact 8.1(b)). Any polynomial bound will do, and we prove Hurwitz's, which
gives `14m`. Realize the class by a branched covering, and count its edges and vertices. The quotient is a hyperbolic
orbifold, and no such orbifold has an Euler characteristic above `-1/42`.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

/-- Hurwitz's case analysis. The covering has degree `q` and Euler characteristic `-χ`. The list `L` gives the number of
points over each branch point, and the quotient without its branch points has Euler characteristic `-c`. -/
private theorem le_of_riemannHurwitz {q c χ : ℕ} {L : List ℕ} (branched : ∀ j ∈ L, ∃ n, 2 ≤ n ∧ n * j = q)
    (few : L.length ≤ c + 2) (pos : 0 < χ) (formula : χ + L.sum = c * q) : q ≤ 42 * χ := by
  have fine (j) (mem : j ∈ L) : 2 * j = q ∨ 3 * j = q ∨ 4 * j = q ∨ 5 * j = q ∨ 6 * j = q ∨ 7 * j ≤ q := by
    obtain ⟨n, two, eq⟩ := branched j mem
    obtain rfl | rfl | rfl | rfl | rfl | le : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n := by omega
    iterate 5 omega
    have := Nat.mul_le_mul_right j le
    omega
  have coarse (j) (mem : j ∈ L) : 2 * j = q ∨ 3 * j ≤ q := by have := fine j mem; omega
  obtain lt | le := lt_or_ge L.length (2 * c)
  · have half : 2 * L.sum ≤ L.length * q := by
      simpa using (L.sum_map_mul_left (fun j => j) 2).symm.trans_le
        (List.sum_le_card_nsmul _ q (List.forall_mem_map.2 fun j mem => by have := coarse j mem; omega))
    have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul, mul_assoc] at this
    omega
  -- Otherwise there are at most four branch points. The extreme case is the sphere with cone orders 2, 3 and 7.
  have : c ≠ 0 := by rintro rfl; omega
  obtain ⟨rfl, length | length⟩ | ⟨rfl, length⟩ : c = 1 ∧ (L.length = 2 ∨ L.length = 3) ∨ c = 2 ∧ L.length = 4 := by
    omega
  · obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 length
    simp only [List.forall_mem_cons, List.sum_cons, List.sum_nil] at coarse formula
    omega
  · have sorted (i j k) (mem : i ∈ L ∧ j ∈ L ∧ k ∈ L) (h : k ≤ i ∧ k ≤ j ∧ χ + i + j + k = q) : q ≤ 42 * χ := by
      wlog le : j ≤ i generalizing i j
      · exact this j i ⟨mem.2.1, mem.1, mem.2.2⟩ (by omega) (by omega)
      have := fine k mem.2.2
      obtain _ | _ := coarse i mem.1
      · obtain _ | _ | _ | _ | _ | _ := fine j mem.2.1 <;> omega
      · omega
    obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.1 length
    simp only [List.sum_cons, List.sum_nil] at formula
    obtain _ | _ | _ : k ≤ i ∧ k ≤ j ∨ i ≤ j ∧ i ≤ k ∨ j ≤ k ∧ j ≤ i := by omega
    exacts [sorted i j k (by simp) (by omega), sorted j k i (by simp) (by omega), sorted k i j (by simp) (by omega)]
  · obtain ⟨i, j, k, l, rfl⟩ := List.length_eq_four.1 length
    simp only [List.forall_mem_cons, List.sum_cons, List.sum_nil] at coarse formula
    omega

variable {T : Triangulation} [closed : T.IsClosed]

namespace Branched.Cover

variable {F : Perm T.Circle} {B : Cover T F} {q : ℕ} [NeZero q] {ρ : B.G →* Multiplicative (ZMod q)}

/-- Over each edge of the quotient lie `q` edges. -/
private theorem size_eq_mul (hρ : IsMonodromy ρ) : B.S.size = q * B.Q.size := by
  choose lift spec using hρ.surjective
  have below (γ : B.G) (e) := (B.Q.over_liftEdge e).map (B.covers.ge γ.2)
  choose edge above using fun γ e => (⟨_, B.S.over_under (below γ e).farey⟩ : ∃ e', B.S.Over _ _ e')
  suffices Function.Bijective fun a : _ × _ => edge (lift a.1) a.2 by simpa using (Fintype.card_of_bijective this).symm
  refine ⟨?_, fun e => ?_⟩
  · rintro ⟨a, e⟩ ⟨a', e'⟩ (same : edge (lift a) e = edge (lift a') e')
    obtain ⟨δ, hδ, tail, head⟩ := (above (lift a) e).exists_deck (same ▸ above (lift a') e')
    let β : B.G := ⟨δ, deck_le_overgroup hδ⟩
    have moved := (below (lift a) e).map (B.covers.ge (deck_le_overgroup hδ))
    rw [tail, head] at moved
    obtain rfl := moved.unique (below (lift a') e')
    have : β * lift a = lift a' := Subtype.ext <|
      deck_ext (B.covers.ge (Subtype.prop _)) (B.covers.ge (Subtype.prop _)) (B.Q.over_liftEdge e).farey.ne tail head
    simpa [spec, (hρ.eq_one_iff β).2 hδ] using congrArg ρ this
  · obtain ⟨x, y, lies⟩ := B.S.exists_over e
    obtain ⟨e', under⟩ : ∃ e', B.Q.Over x y e' := ⟨_, B.Q.over_under lies.farey⟩
    obtain ⟨γ, hγ, rfl, rfl⟩ := (B.Q.over_liftEdge e').exists_deck under
    let β : B.G := ⟨γ, B.covers.le hγ⟩
    have moved := lies.map ((hρ.eq_one_iff (lift (ρ β) * β⁻¹)).1 (by simp [spec]))
    exact ⟨(ρ β, e'), (above _ _).unique (by simpa [β] using moved)⟩

/-- Over one vertex of the quotient lie `q` vertices, and over each of the others a proper divisor of `q`. -/
private theorem exists_orbits (hρ : IsMonodromy ρ) :
    ∃ L : List ℕ, (∀ j ∈ L, ∃ n, 2 ≤ n ∧ n * j = q) ∧ B.Q.vertices = L.length + 1 ∧ B.S.vertices = q + L.sum := by
  classical
  obtain ⟨s, hs⟩ := B.Q.exists_isTransversal
  obtain ⟨v, ⟨hv, same⟩, only⟩ := hs B.vertex
  let orbit (p : Cusp) := (Subgroup.zpowers (ρ (B.root p))).index
  have product (p) : orderOf (ρ (B.root p)) * orbit p = q := by
    rw [← Nat.card_zpowers, Subgroup.card_mul_index]
    simp
  have regular (p) : orderOf (ρ (B.root p)) = 1 ↔ _ :=
    orderOf_eq_one_iff.trans ((hρ.eq_one_iff _).trans (B.unbranched p))
  refine ⟨(s.erase v).toList.map orbit, List.forall_mem_map.2 fun p mem => ⟨_, ?_, product p⟩, ?_, ?_⟩
  · obtain ⟨ne, hp⟩ := Finset.mem_erase.1 (Finset.mem_toList.1 mem)
    exact lt_of_le_of_ne (orderOf_pos _) fun one => ne (only p ⟨hp, ((regular p).1 (Eq.symm one)).symm⟩)
  · rw [List.length_map, Finset.length_toList, Finset.card_erase_add_one hv, hs.card_eq]
  have count : (B.S.puncture '' .univ).ncard = _ := ncard_vertices hρ hs fun _ => True
  simp only [Set.image_univ, ncard_range_puncture, ite_true] at count
  rw [count, Finset.sum_coe_sort s orbit, ← Finset.add_sum_erase _ _ hv]
  exact congrArg₂ _ (by simpa only [(regular v).2 same.symm, one_mul] using product v) (by simp)

end Branched.Cover

open Branched in
/-- **Fact 8.1(b),** with a weaker constant. A periodic class has order at most `14m`, where `T.size = 2m`. -/
theorem Triangulation.ClosedPeriodic.closedOrder_le {f : Perm Cusp} (periodic : T.ClosedPeriodic f)
    (hf : IsLift T T f) : T.closedOrder f ≤ 7 * T.size := by
  obtain ⟨B⟩ := periodic.nonempty_cover hf
  have order : B.S.order B.g = T.closedOrder f := orderMod_congr B.order
  generalize T.closedOrder f = q at order
  have : NeZero q := ⟨order ▸ B.isPeriodic.order_pos.ne'⟩
  obtain ⟨ρ, hρ⟩ := exists_isMonodromy B.isLift order
  obtain ⟨L, branched, below, above⟩ := Cover.exists_orbits hρ
  obtain ⟨c, size⟩ : ∃ c, B.Q.size = 6 * (c + 1) :=
    ⟨B.Q.size / 6 - 1, by have := six_dvd_size B.Q; have := B.Q.size_pos; omega⟩
  have edges : B.S.size = 6 * (c * q + q) := by rw [Cover.size_eq_mul hρ, size]; ring
  have euler := B.keeps.choose_spec.1.size_eq
  have connected := B.Q.six_mul_vertices_le
  have hyperbolic := closed.two_le_genus
  rw [genus, closed.vertices_eq] at hyperbolic
  have := le_of_riemannHurwitz (c := c) (χ := T.size / 6 - 1) branched (by omega) (by omega) (by omega)
  omega

end MappingClasses
