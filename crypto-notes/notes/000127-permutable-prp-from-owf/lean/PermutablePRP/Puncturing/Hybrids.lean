import PermutablePRP.Puncturing.Tree
import Shared.Probability.Part

/-!
# Replacing the seeds of the tree, one depth at a time

In hybrid `j` the seeds down to depth `j` are independent and uniform, and the others grow from them. The next hybrid differs
in the pairs of children of the nodes of depth `j`, which are uniform instead of outputs of the generator. That would show if
a seed were read together with one of its descendants. So the experiment may choose adaptively which seeds it reads, as long
as none of them lies below another.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Finset

/-- Independent uniform seeds at all nodes of depth less than `n`. -/
def randomSeeds (lam n : ℕ) : Law (Seeds lam) := law fun (ω : Str n → Str lam) p => ω (pad n p)

namespace Hybrids
variable {lam n j : ℕ} {G : Str lam → Str lam × Str lam} {S : Finset (List F2)} {D φ : Seeds lam → ℝ}

/-! ## Experiments that never read one seed below another -/

/-- The nodes have depth less than `n`, and none of them lies below another. -/
structure PrefixFree (n : ℕ) (S : Finset (List F2)) : Prop where
  short : ∀ p ∈ S, p.length < n
  free : IsAntichain (· <+: ·) (S : Set (List F2))

/-- `D` reads a prefix-free set of nodes, which may depend on the seeds that it finds there. -/
def ReadsAdaptively (n : ℕ) (D : Seeds lam → ℝ) : Prop :=
  ∃ read : Seeds lam → Finset (List F2), (∀ t, PrefixFree n (read t)) ∧
    ∀ t t', (∀ p ∈ read t, t' p = t p) → read t' = read t ∧ D t' = D t

/-- Adaptivity does not help against two laws that agree on every fixed prefix-free set: split by the set that is read. -/
theorem ReadsAdaptively.ex_eq (h : ReadsAdaptively n D) {μ ν : Law (Seeds lam)}
    (agree : ∀ S φ, PrefixFree n S → DependsOn φ S → μ.ex φ = ν.ex φ) : μ.ex D = ν.ex D := by
  classical
  obtain ⟨read, free, stable⟩ := h
  have split (ρ : Law (Seeds lam)) (sub : ρ.support ⊆ μ.support ∪ ν.support) :
      ρ.ex D = ∑ S ∈ (μ.support ∪ ν.support).image read, ρ.ex fun t => if read t = S then D t else 0 := by
    rw [← Law.ex_sum]
    exact ρ.ex_congr_support fun t mem => by rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ (sub mem))]
  rw [split μ subset_union_left, split ν subset_union_right]
  refine sum_congr rfl fun S mem => agree S _ ?_ fun t t' same => ?_
  · obtain ⟨t, -, rfl⟩ := mem_image.1 mem
    exact free t
  · have forth := stable t t'
    have back := stable t' t
    grind

/-! ## The hybrids -/

/-- Keep the seeds down to depth `j`, and grow the others from them. -/
def growFrom (G : Str lam → Str lam × Str lam) (j : ℕ) (tree : Seeds lam) : Seeds lam :=
  fun p => ggm G (tree (p.take j)) (p.drop j)

/-- Hybrid number `j`. -/
def hybrid (G : Str lam → Str lam × Str lam) (n j : ℕ) : Law (Seeds lam) := (randomSeeds lam n).map (growFrom G j)

/-- The reduction's tree. An oracle gives each node a seed of its own and a pair of seeds for its children. The pairs are
used at depth `j` only. -/
def splice (G : Str lam → Str lam × Str lam) (n j : ℕ) (O : Str n → Str lam × Str lam × Str lam) : Seeds lam := fun p =>
  if p.length ≤ j then (O (pad n (p.take j))).1 else ggm G (halfAt (O (pad n (p.take j))).2 (p.getD j 0)) (p.drop (j + 1))

theorem hybrid_zero : hybrid G n 0 = law (ggm G) := law_comp (law_apply (K := fun _ => Str lam) (pad n [])) (ggm G)

theorem hybrid_last (free : PrefixFree n S) (reads : DependsOn φ S) : (hybrid G n n).ex φ = (randomSeeds lam n).ex φ :=
  (randomSeeds lam n).ex_congr fun t => reads fun p mem => by
    have le := (free.short p mem).le
    simp [growFrom, List.take_of_length_le le, List.drop_of_length_le le]

/-- If the pairs come from the generator, the reduction's tree looks like hybrid `j`. A node's own seed is not the one that
gave its children, but the two are never both read. -/
theorem splice_real (free : PrefixFree n S) (reads : DependsOn φ S) :
    ((((unif (Str lam)).prod (law G)).iid (Str n)).map (splice G n j)).ex φ = (hybrid G n j).ex φ := by
  classical
  have oracle : ((unif (Str lam)).prod (law G)).iid (Str n) =
      law fun w : (Str n → Str lam) × (Str n → Str lam) => fun z => (w.1 z, G (w.2 z)) := by
    rw [Law.iid, Law.pi_prod, ← law_pi_eq_pi, ← unif_pi, law_prod]
    rfl
  rw [oracle]
  refine .trans (Law.ex_congr (unif _) fun w => ?_)
    (ex_unif_comp (law_piecewise (K := fun _ => Str lam) fun z => z ∉ S.image (pad n))
      fun ω => φ (growFrom G j fun p => ω (pad n p)))
  refine reads fun p (mem : p ∈ S) => ?_
  simp only [splice, growFrom]
  by_cases le : p.length ≤ j
  · rw [ite_eq_left le, List.take_of_length_le le, List.drop_of_length_le le, ite_eq_right (not_not.2 (mem_image_of_mem _ mem)), ggm_nil]
  · have unread : pad n (p.take j) ∉ S.image (pad n) := fun h => by
      obtain ⟨q, hq, eq⟩ := mem_image.1 h
      obtain rfl := pad_injective (free.short q hq) ((List.length_take_le' ..).trans_lt (free.short p mem)) eq
      exact le (free.free.eq hq mem (List.take_prefix ..) ▸ List.length_take_le ..)
    rw [ite_eq_right le, ite_eq_left unread, List.drop_eq_getElem_cons (not_le.1 le), ggm_cons, List.getD_eq_getElem _ _ (not_le.1 le)]

/-- Distinct entries of a uniform table are independent uniform seeds, however the table is indexed. -/
theorem ex_relabel (reads : DependsOn φ S) {I J : Type} [Finite I] [Finite J] {a : List F2 → I} {b : List F2 → J}
    (ha : Set.InjOn a S) (hb : Set.InjOn b S) :
    ((unif (I → Str lam)).ex fun ω => φ fun p => ω (a p)) = (unif (J → Str lam)).ex fun ω => φ fun p => ω (b p) := by
  have standard {I : Type} [Finite I] {a : List F2 → I} (ha : Set.InjOn a S) :
      ((unif (I → Str lam)).ex fun ω => φ fun p => ω (a p)) =
        (unif ({p // p ∈ S} → Str lam)).ex fun v => φ fun p => if h : p ∈ S then v ⟨p, h⟩ else 0 := by
    rw [← ex_unif_comp (law_restrict (e := fun p : {p // p ∈ S} => a p) fun p q h => Subtype.ext (ha p.2 q.2 h))]
    exact Law.ex_congr _ fun ω => reads fun p (mem : p ∈ S) => by simp [mem]
  rw [standard ha, standard hb]

/-- If the pairs are uniform, the reduction's tree looks like hybrid `j + 1`. -/
theorem splice_uniform (free : PrefixFree n S) (reads : DependsOn φ S) :
    ((((unif (Str lam)).prod (unif _)).iid (Str n)).map (splice G n j)).ex φ = (hybrid G n (j + 1)).ex φ := by
  -- The oracle is a uniform table with three entries for each node.
  let table : (Str n × Option F2 → Str lam) ≃ (Str n → Str lam × Str lam × Str lam) :=
    ⟨fun ω z => (ω (z, none), ω (z, some 0), ω (z, some 1)), fun O i => i.2.elim (O i.1).1 (halfAt (O i.1).2),
      fun ω => funext fun
        | (z, none) => rfl
        | (z, some b) => by rcases F2.eq_zero_or_one b with rfl | rfl <;> rfl,
      fun O => rfl⟩
  let entry (p : List F2) : Str n × Option F2 := (pad n (p.take j), p[j]?)
  have spliced (ω) : splice G n j (table ω) = growFrom G (j + 1) fun p => ω (entry p) := funext fun p => by
    simp only [splice, growFrom, entry, List.take_take, Nat.min_eq_left j.le_succ, List.getElem?_take_of_succ]
    split_ifs with le
    · rw [List.drop_of_length_le (by omega), List.getElem?_eq_none le]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (not_le.1 le)]
      exact congrArg (ggm G · _) (congrFun (table.left_inv ω) (_, some _))
  -- The nodes that matter have distinct entries.
  have top : DependsOn (fun t => φ (growFrom G (j + 1) t)) (S.image (List.take (j + 1))) := fun t t' same =>
    reads fun p mem => congrArg (ggm G · _) (same _ (mem_image_of_mem _ mem))
  have short {p} (mem : p ∈ S.image (List.take (j + 1))) : p.length < n ∧ p.take j ++ p[j]?.toList = p := by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 mem
    exact ⟨(List.length_take_le' ..).trans_lt (free.short q hq), by rw [← List.take_add_one, List.take_take, min_self]⟩
  rw [unif_prod_unif, ← unif_fun, Law.ex_map, ← ex_unif_equiv table]
  simp only [spliced]
  refine ex_relabel top (b := pad n) (fun p hp q hq h => ?_) fun p hp q hq => pad_injective (short hp).1 (short hq).1
  obtain ⟨parent, side⟩ := Prod.mk.inj h
  rw [← (short hp).2, ← (short hq).2, side, pad_injective ((List.length_take_le' ..).trans_lt (short hp).1)
    ((List.length_take_le' ..).trans_lt (short hq).1) parent]

/-- **The hybrid argument.** To tell the seeds that grow from a key from random seeds, `D` must at some depth tell an oracle
with pseudorandom pairs from one with uniform pairs. -/
theorem ReadsAdaptively.advantage_le (h : ReadsAdaptively n D) {δ : ℝ}
    (step : ∀ j < n, |((((unif (Str lam)).prod (law G)).iid (Str n)).map (splice G n j)).ex D -
      ((((unif (Str lam)).prod (unif _)).iid (Str n)).map (splice G n j)).ex D| ≤ δ) :
    |(law (ggm G)).ex D - (randomSeeds lam n).ex D| ≤ n * δ := by
  rw [← hybrid_zero (n := n), ← h.ex_eq fun _ _ => hybrid_last (G := G)]
  refine (dist_le_range_sum_of_dist_le (f := fun j => (hybrid G n j).ex D) (d := fun _ => δ) n fun {j} lt => ?_).trans (by simp)
  rw [← h.ex_eq fun _ _ => splice_real (G := G) (j := j), ← h.ex_eq fun _ _ => splice_uniform (G := G) (j := j)]
  exact step j lt

end Hybrids
end PermutablePRP
