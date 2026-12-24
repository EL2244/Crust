import Foundations.Circuit.Arith

/-! Path sums in the complete acyclic graph with nodes 0, ..., B; the universal program. -/

noncomputable section

namespace Pke

section
variable {R : Type} [CommSemiring R] {B : ℕ}

/-- The product of the labels along a path, summed over all increasing paths from node 0 to node `v`; it uses
only the entries `A u v` with `u < v`. -/
def nodeSum (A : Fin (B + 1) → Fin (B + 1) → R) (v : Fin (B + 1)) : R :=
  if v = 0 then 1 else ∑ u : Finset.Iio v, nodeSum A u.1 * A u.1 v
termination_by v
decreasing_by exact Finset.mem_Iio.1 u.2 |> Fin.lt_def.1

/-- The sum taken over all paths that start at the first node and end at the last one. -/
def pathSum (A : Fin (B + 1) → Fin (B + 1) → R) : R := nodeSum A (Fin.last B)

@[simp] theorem nodeSum_zero (A : Fin (B + 1) → Fin (B + 1) → R) : nodeSum A 0 = 1 := by
  rw [nodeSum, ite_eq_left rfl]

theorem nodeSum_of_ne (A : Fin (B + 1) → Fin (B + 1) → R) {v : Fin (B + 1)} (hv : v ≠ 0) :
    nodeSum A v = ∑ u ∈ Finset.Iio v, nodeSum A u * A u v := by
  rw [nodeSum, ite_eq_right hv]
  exact Finset.sum_coe_sort (Finset.Iio v) fun u => nodeSum A u * A u v

/-- The recurrence satisfied by the path sums at the nodes other than the source. -/
theorem nodeSum_succ (A : Fin (B + 1) → Fin (B + 1) → R) (v : Fin B) :
    nodeSum A v.succ = A 0 v.succ + ∑ u : Fin B with u.val < v.val, nodeSum A u.succ * A u.succ v.succ := by
  rw [nodeSum_of_ne A v.succ_ne_zero, ← Finset.filter_gt_eq_Iio, Finset.sum_filter, Fin.sum_univ_succ,
    Finset.sum_filter]
  simp

/-- The node sums are the only solution of the recurrence. -/
theorem nodeSum_unique (A : Fin (B + 1) → Fin (B + 1) → R) (p : Fin (B + 1) → R) (h0 : p 0 = 1)
    (h : ∀ v, v ≠ 0 → p v = ∑ u ∈ Finset.Iio v, p u * A u v) : nodeSum A = p := by
  funext v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases hv : v = 0
    · rw [hv, nodeSum_zero, h0]
    · rw [nodeSum_of_ne A hv, h v hv]
      exact Finset.sum_congr rfl fun u hu => by rw [ih u (Finset.mem_Iio.1 hu)]

theorem nodeSum_congr {A A' : Fin (B + 1) → Fin (B + 1) → R} {v : Fin (B + 1)}
    (h : ∀ u w, u < w → w ≤ v → A u w = A' u w) : nodeSum A v = nodeSum A' v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases hv : v = 0
    · rw [hv, nodeSum_zero, nodeSum_zero]
    · rw [nodeSum_of_ne A hv, nodeSum_of_ne A' hv]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huv := Finset.mem_Iio.1 hu
      rw [h u v huv le_rfl, ih u huv fun a b hab hb => h a b hab (hb.trans huv.le)]

/-- The path sum via the backward recurrence: every solution `c` of it satisfies `c 0 = pathSum A`. -/
theorem pathSum_eq_of_backward (A : Fin (B + 1) → Fin (B + 1) → R) (c : Fin (B + 1) → R) (hl : c (Fin.last B) = 1)
    (h : ∀ u, u ≠ Fin.last B → c u = ∑ v ∈ Finset.Ioi u, A u v * c v) : pathSum A = c 0 := by
  -- a path either visits node `k` or skips it by exactly one of its edges
  have cut : ∀ k : Fin (B + 1), c 0 = nodeSum A k * c k +
      ∑ u ∈ Finset.Iio k, ∑ v ∈ Finset.Ioi k, nodeSum A u * (A u v * c v) := by
    intro k
    induction k using Fin.induction with
    | zero => simp [show Finset.Iio (0 : Fin (B + 1)) = ∅ from Finset.Iio_bot]
    | succ k ih =>
      have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
      have below : Finset.Iio k.succ = insert k.castSucc (Finset.Iio k.castSucc) := by
        ext u
        simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega
      have above : Finset.Ioi k.castSucc = insert k.succ (Finset.Ioi k.succ) := by
        ext u
        simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [ih, h _ (Fin.castSucc_ne_last k), nodeSum_of_ne A (Fin.succ_ne_zero k), Finset.mul_sum,
        ← Finset.sum_insert (f := fun u => ∑ v ∈ Finset.Ioi k.castSucc, nodeSum A u * (A u v * c v))
          Finset.notMem_Iio_self, ← below, above, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_insert Finset.notMem_Ioi_self, mul_assoc]
  simp [cut (Fin.last B), hl, pathSum, show Finset.Ioi (Fin.last B) = ∅ from Finset.Ioi_top]

/-- The label of the edge from the first to the last node occurs in the path sum with coefficient `1`. -/
theorem pathSum_eq_add_corner (hB : 1 ≤ B) (A : Fin (B + 1) → Fin (B + 1) → R) :
    pathSum A = pathSum (fun u v => if u = 0 ∧ v = Fin.last B then 0 else A u v) + A 0 (Fin.last B) := by
  have hl : (0 : Fin (B + 1)) < Fin.last B := by rw [Fin.lt_def]; exact hB
  have hcorner : A 0 (Fin.last B) = ∑ u ∈ Finset.Iio (Fin.last B), if u = 0 then A 0 (Fin.last B) else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Iio.2 hl)]
  rw [pathSum, pathSum, nodeSum_of_ne _ hl.ne', nodeSum_of_ne _ hl.ne', hcorner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hnode : nodeSum (fun u v => if u = 0 ∧ v = Fin.last B then 0 else A u v) u = nodeSum A u :=
    nodeSum_congr fun a b _ hb => ite_eq_right fun h => (hb.trans_lt (Finset.mem_Iio.1 hu)).ne h.2
  rw [hnode]
  by_cases h0 : u = 0
  · simp [h0]
  · simp [h0]

section Suffix
open Finset

/-- With nodes indexed by natural numbers, the sum over the increasing paths from node `s` to node `r`. -/
def suffixSum (A : ℕ → ℕ → R) (r s : ℕ) : R :=
  if s < r then ∑ t ∈ (Ioc s r).attach, A s t.1 * suffixSum A r t.1 else 1
termination_by r - s
decreasing_by have := mem_Ioc.1 t.2; omega

theorem suffixSum_self (A : ℕ → ℕ → R) (r : ℕ) : suffixSum A r r = 1 := by
  rw [suffixSum, ite_eq_right (lt_irrefl r)]

theorem suffixSum_of_lt (A : ℕ → ℕ → R) {r s : ℕ} (h : s < r) :
    suffixSum A r s = ∑ t ∈ Ioc s r, A s t * suffixSum A r t := by
  rw [suffixSum, ite_eq_left h, sum_attach (Ioc s r) fun t => A s t * suffixSum A r t]

theorem suffixSum_zero (A : ℕ → ℕ → R) (r : ℕ) :
    suffixSum A r 0 = pathSum fun s t : Fin (r + 1) => A s t := by
  refine (pathSum_eq_of_backward _ (fun s => suffixSum A r s) (suffixSum_self A r) fun s hs => ?_).symm
  have hIoc : Ioc (s : ℕ) r = (Ioi s).map Fin.valEmbedding := by
    rw [Fin.map_valEmbedding_Ioi, Ioo_add_one_right_eq_Ioc]
  rw [suffixSum_of_lt A (Fin.val_lt_last hs), hIoc, sum_map]
  rfl

end Suffix

/-- A recurrence on a numbered graph can be written as a path sum: keep the nodes up to the desired one, and
fill the remaining places with copies of it. -/
theorem pathSum_eq_of_numbering {N : Type} [Fintype N] {n S : ℕ} (ψ : N ≃ Fin n) (P : N → R) (L : N → N → R)
    (first : ∀ v, (ψ v).val = 0 → P v = 1) (eq : ∀ v, (ψ v).val ≠ 0 → P v = ∑ u, P u * L u v)
    (lt : ∀ u v, L u v ≠ 0 → ψ u < ψ v) (o : N) (ho : (ψ o).val ≤ S) (ν : Fin (S + 1) → N)
    (hν : ∀ i, ν i = if h : i.val ≤ ψ o then ψ.symm ⟨i, h.trans_lt (ψ o).2⟩ else o) :
    pathSum (fun i j => if j.val ≤ ψ o then L (ν i) (ν j) else if i.val = ψ o then 1 else 0) = P o := by
  have low (i : Fin (S + 1)) (h : i.val ≤ ψ o) : (ψ (ν i)).val = i := by simp [hν, h]
  have high (i : Fin (S + 1)) (h : (ψ o).val ≤ i) : ν i = o := by
    rw [hν]
    split_ifs with h'
    exacts [ψ.symm_apply_eq.2 (Fin.ext (h'.antisymm h)), rfl]
  refine (congrFun (nodeSum_unique _ (fun i => P (ν i)) (first _ (low 0 (Nat.zero_le _))) fun j hj => ?_) _).trans
    (congrArg P (high (Fin.last S) ho))
  by_cases h : j.val ≤ ψ o
  · have below (i) (hi : i ∈ Finset.Iio j) : (ψ (ν i)).val = i :=
      low i ((Fin.lt_def.1 (Finset.mem_Iio.1 hi)).le.trans h)
    simp only [h, ite_true]
    rw [eq _ (low j h ▸ Fin.val_ne_zero_iff.2 hj)]
    refine (Finset.sum_bij_ne_zero (fun i _ _ => ν i) (by simp)
      (fun i hi _ i' hi' _ same => Fin.ext (by rw [← below i hi, ← below i' hi', same])) (fun u _ hu => ?_)
      fun _ _ _ => rfl).symm
    have hu' : (ψ u).val < j := low j h ▸ lt _ _ (right_ne_zero_of_mul hu)
    have same : ν ⟨ψ u, hu'.trans j.2⟩ = u := ψ.injective (Fin.ext (low _ (hu'.le.trans h)))
    exact ⟨⟨ψ u, hu'.trans j.2⟩, Finset.mem_Iio.2 hu', same.symm ▸ hu, same⟩
  · simp only [h, ite_false]
    rw [Finset.sum_eq_single ⟨ψ o, Nat.lt_succ_of_le ho⟩ (fun i _ hi => by simp [Fin.ext_iff.not.1 hi])
      (fun hi => absurd (Finset.mem_Iio.2 (Fin.lt_def.2 (not_le.1 h))) hi), high j (not_le.1 h).le, high _ le_rfl]
    simp

end

/-- The index set of a wiring: an ordered pair of nodes together with a letter, or with none for the
constant 1. -/
abbrev WIdx (B : ℕ) (I : Type) : Type := Fin (B + 1) × Fin (B + 1) × Option I

/-- The label that the universal program puts on the edge from `u` to `v`. -/
def univLabel {B : ℕ} {I : Type} [Fintype I] (a : WIdx B I → F2) (z : I → F2) (u v : Fin (B + 1)) : F2 :=
  affForm (fun i => a (u, v, i)) z

/-- The universal program on letters `z` with wiring `a` and `B` nodes other than the source. -/
def univProg (B : ℕ) {I : Type} [Fintype I] (a : WIdx B I → F2) (z : I → F2) : F2 := pathSum (univLabel a z)

theorem hasArith_pathSum (B : ℕ) :
    HasArith (pathSum : (Fin (B + 1) → Fin (B + 1) → F2) → F2) (2 * (B + 1) ^ 2) B := by
  have nodes := HasArith.rank (fun v : Fin (B + 1) => v.val) (fun v => v.val) (k := B + 1) (d := B)
    (v := fun v (A : Fin (B + 1) → Fin (B + 1) → F2) => nodeSum A v) (fun v => ?_) fun v => v.is_le
  · exact ((IsProj.apply (Fin.last B)).comp_arith nodes).mono (by simp [pow_two, Nat.mul_left_comm]) le_rfl
  by_cases hv : v = 0
  · refine ⟨fun u => (fun _ => if u = 0 then 1 else 0, 0), fun _ => (fun _ => 1, 0), by simp [hv], by simp, ?_⟩
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> exact .inl (.inr ⟨_, rfl⟩)
  refine ⟨fun u => if u < v then (fun A => nodeSum A u, u.val) else (fun _ => 0, 0),
    fun u => if u < v then (fun A => A u v, 1) else (fun _ => 0, 0), fun A => ?_, fun u => ?_, ?_⟩
  · rw [nodeSum_of_ne A hv, ← Finset.filter_gt_eq_Iio, Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ => by by_cases h : u < v <;> simp [h]
  · dsimp only
    split_ifs with h
    exacts [Nat.succ_le_of_lt h, Nat.zero_le _]
  · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> dsimp only <;> split_ifs with h
    exacts [.inr ⟨u, h, rfl⟩, .inl (.inr ⟨0, rfl⟩), .inl (.inl ⟨⟨u, v, ()⟩, rfl⟩), .inl (.inr ⟨0, rfl⟩)]

end Pke
