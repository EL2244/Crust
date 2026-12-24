import KeysThatCompose.Derivations.Lines
import Shared.Algebra.Groups.Index

/-!
# From one layer of the lower central series to the next

A *layer* is a term of the series modulo the next term. A short list of uniform elements of a layer almost surely
generates it. Given generators `s i`, the product of the commutators `⁅s i, k i⁆` with uniform keys `k i` is uniform
in the next layer, because there it depends on the keys as a surjective homomorphism.
-/

noncomputable section
namespace KeysThatCompose.Pairs.Nilpotent
open Derivations Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {t j : ℕ}

variable (G) in
/-- Term `j` of the lower central series. -/
abbrev series (j : ℕ) : Subgroup G := Subgroup.lowerCentralSeries ⊤ j

/-! ## Commutators are bilinear on the layers -/

def commutators (s k : Fin t → G) : G := (List.ofFn fun i => ⁅s i, k i⁆).prod

theorem commutators_succ (s k : Fin (t + 1) → G) :
    commutators s k = ⁅s 0, k 0⁆ * commutators (Fin.tail s) (Fin.tail k) := by
  rw [commutators, List.ofFn_succ, List.prod_cons]
  rfl

theorem exists_commutators_eq (s : Fin t → G) (i : Fin t) (g : G) : ∃ k, commutators s k = ⁅s i, g⁆ := by
  induction t with
  | zero => exact i.elim0
  | succ t ih =>
    cases i using Fin.cases with
    | zero => exact ⟨Fin.cons g 1, by rw [commutators_succ]; simp [commutators]⟩
    | succ i =>
      obtain ⟨k, eq⟩ := ih (Fin.tail s) i
      exact ⟨Fin.cons 1 k, by simp [commutators_succ, eq, Fin.tail]⟩

/-- An element modulo term `j` of the series. -/
def modulo (j : ℕ) : G →* G ⧸ series G j := QuotientGroup.mk' _

theorem commutator_mem_next {u : G} (hu : u ∈ series G j) (g : G) : ⁅u, g⁆ ∈ series G (j + 1) :=
  commutator_mem_commutator hu (mem_top g)

theorem modulo_commutator {u : G} (hu : u ∈ series G j) (g : G) : modulo (j + 1) ⁅u, g⁆ = 1 :=
  (QuotientGroup.eq_one_iff _).2 (commutator_mem_next hu g)

/-- Each layer is central. -/
theorem commute_modulo {u : G} (hu : u ∈ series G j) (g : G) :
    Commute (modulo (j + 1) u) (modulo (j + 1) g) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, modulo_commutator hu]

theorem modulo_mul_left {v : G} (hv : v ∈ series G j) (u g : G) :
    modulo (j + 2) ⁅u * v, g⁆ = modulo (j + 2) ⁅u, g⁆ * modulo (j + 2) ⁅v, g⁆ := by
  have central := commute_modulo (commutator_mem_next hv g)
  rw [commutatorElement_mul_left_eq_conj_mul, map_mul, map_mul, map_mul, map_inv, (central u).symm.mul_inv_cancel,
    (central _).eq]

theorem modulo_mul_right {u : G} (hu : u ∈ series G j) (g h : G) :
    modulo (j + 2) ⁅u, g * h⁆ = modulo (j + 2) ⁅u, g⁆ * modulo (j + 2) ⁅u, h⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, map_mul, map_mul, map_mul, map_inv,
    ← (commute_modulo (commutator_mem_next hu h) g).right_comm, mul_inv_cancel_right]

theorem modulo_commutators_mul {s : Fin t → G} (hs : ∀ i, s i ∈ series G j) (k k' : Fin t → G) :
    modulo (j + 2) (commutators s (k * k')) = modulo (j + 2) (commutators s k) * modulo (j + 2) (commutators s k') := by
  induction t with
  | zero => simp only [commutators, List.ofFn_zero, List.prod_nil, map_one, mul_one]
  | succ t ih =>
    simp only [commutators_succ, map_mul]
    rw [← (commute_modulo (commutator_mem_next (hs 0) (k' 0)) _).mul_mul_mul_comm, ← modulo_mul_right (hs 0),
      ← ih (s := Fin.tail s) fun i => hs i.succ]
    rfl

/-! ## Uniform elements of a layer -/

/-- Homomorphisms with the same image turn uniform elements into the same distribution. -/
theorem law_eq_of_range {A B : Type} [Group A] [Finite A] [Group B] [Finite B] (φ : A →* G) (ψ : B →* G)
    (same : φ.range = ψ.range) : law φ = law ψ := by
  have left (a : A) : (law fun b => φ a * ψ b) = law ψ := by
    obtain ⟨b, eq⟩ := same.le ⟨a, rfl⟩
    simpa only [map_mul, eq] using law_comp (law_mul_left b) ψ
  have right (b : B) : (law fun a => φ a * ψ b) = law φ := by
    obtain ⟨a, eq⟩ := same.ge ⟨b, rfl⟩
    simpa only [map_mul, eq] using law_comp (law_mul_right a) φ
  simpa only [left, right, Law.bind_const] using (law_prod' fun p : A × B => φ p.1 * ψ p.2).symm.trans (law_prod _)

variable [Finite G] {ρ : Law G} {H N U : Subgroup G}

/-- Modulo `N`, a draw from `ρ` is a uniform element of `H`. -/
def UniformModulo (ρ : Law G) (H N : Subgroup G) : Prop :=
  ρ.map (QuotientGroup.mk : G → G ⧸ N) = (uniformIn H).map QuotientGroup.mk

/-- **Generators of one layer give uniform elements of the next.** -/
theorem uniformModulo_commutators {s : Fin t → G}
    (generates : series G (j + 1) ⊔ closure (Set.range s) = series G j) :
    UniformModulo (law (commutators s)) (series G (j + 1)) (series G (j + 2)) := by
  have hs (i : Fin t) : s i ∈ series G j := generates.le (mem_sup_right (subset_closure ⟨i, rfl⟩))
  let φ := MonoidHom.mk' (fun k => modulo (j + 2) (commutators s k)) (modulo_commutators_mul hs)
  -- The image contains the commutators of the generators, and hence those of all elements of term `j`.
  have onto : series G (j + 1) ≤ φ.range.comap (modulo (j + 2)) := commutator_le.2 fun u hu g _ => by
    let ψ := MonoidHom.mk' (fun v : series G j => modulo (j + 2) ⁅v.1, g⁆)
      fun v w => modulo_mul_left w.2 v g
    have all : series G j ≤ (φ.range.comap ψ).map (series G j).subtype := by
      refine generates.ge.trans (sup_le (fun v hv => ?_) ((closure_le _).2 (Set.range_subset_iff.2 fun i => ?_)))
      · exact ⟨⟨v, generates.le (mem_sup_left hv)⟩, ⟨1, (map_one φ).trans (modulo_commutator hv g).symm⟩, rfl⟩
      · exact ⟨⟨s i, hs i⟩, (exists_commutators_eq s i g).imp fun _ => congrArg (modulo (j + 2)), rfl⟩
    obtain ⟨v, hv, rfl⟩ := all hu
    exact hv
  refine law_eq_of_range φ ((modulo (j + 2)).comp (series G (j + 1)).subtype) (le_antisymm ?_ ?_)
  · rintro _ ⟨k, rfl⟩
    exact ⟨⟨commutators s k, list_prod_mem (by simpa using fun i => commutator_mem_next (hs i) (k i))⟩, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact onto u.2

namespace UniformModulo

theorem ex_eq (h : UniformModulo ρ H N) (f : G → ℝ) (periodic : ∀ g, ∀ z ∈ N, f (g * z) = f g) :
    ρ.ex f = (uniformIn H).ex f := by
  have out (g : G) : f (g : G ⧸ N).out = f g := by
    obtain ⟨z, eq⟩ := QuotientGroup.mk_out_eq_mul N g
    rw [eq, periodic g z z.2]
  simpa only [Law.ex_map, out] using congrArg (·.ex fun q : G ⧸ N => f q.out) h

/-- A uniform element of `N` supplies the randomness that is missing. -/
theorem mul_uniformIn (h : UniformModulo ρ H N) (le : N ≤ H) :
    (ρ.bind fun g => (uniformIn N).map (g * ·)) = uniformIn H :=
  calc _ = (uniformIn H).bind fun g => (uniformIn N).map (g * ·) :=
        Law.ext' fun φ => h.ex_eq (fun g => (unif N).ex fun w => φ (g * w)) fun g z hz => by
          simpa only [mul_assoc, coe_mul] using ex_unif_comp (law_mul_left (⟨z, hz⟩ : N)) fun w => φ (g * w)
    _ = (unif N).bind fun z => (uniformIn H).map (· * z.1) := (unif H).bind_comm (unif N) fun g z => .pure (g.1 * z.1)
    _ = _ := ((unif N).bind_congr fun z => isMask_uniformIn H z (mem_support_uniformIn.2 (le z.2))).trans
        (Law.bind_const ..)

theorem pr_mem (h : UniformModulo ρ H N) (le : N ≤ U) : ρ.pr (· ∈ U) = (uniformIn H).pr (· ∈ U) := by
  classical
  rw [Law.pr_eq, Law.pr_eq]
  exact h.ex_eq _ fun g z hz => by simp only [U.mul_mem_cancel_right (le hz)]

/-- A proper subgroup is missed half of the time, since one of its cosets is just as likely. -/
theorem pr_mem_le_half (h : UniformModulo ρ H N) (le : N ≤ U) (proper : U < H) : ρ.pr (· ∈ U) ≤ 1 / 2 := by
  obtain ⟨g, hg, outside⟩ := SetLike.exists_of_lt proper
  have coset : (uniformIn H).pr (· * g ∈ U) = (uniformIn H).pr (· ∈ U) :=
    congrArg (·.pr (· ∈ U)) (isMask_uniformIn H g (mem_support_uniformIn.2 hg))
  have both := (uniformIn H).pr_le_one fun u => u ∈ U ∨ u * g ∈ U
  rw [Law.pr_or_of_disjoint _ fun u hu => mt (U.mul_mem_cancel_left hu).1 outside, coset, ← h.pr_mem le] at both
  linarith

/-- **Uniform elements soon generate,** because each new one doubles the subgroup half of the time. -/
theorem pr_not_generating (h : UniformModulo ρ H N) (t : ℕ) (above : N ≤ U) (below : U ≤ H) :
    ((ρ.iid (Fin t)).pr fun s => U ⊔ closure (Set.range s) ≠ H) ≤ Nat.card G / Nat.card U * (3 / 4) ^ t := by
  classical
  have pos (U : Subgroup G) : (0 : ℝ) < Nat.card U := Nat.cast_pos.2 Nat.card_pos
  have inside : ∀ g ∈ ρ.support, g ∈ H :=
    Law.pr_eq_one_iff.1 ((h.pr_mem (above.trans below)).trans ((unif H).pr_eq_one fun g => g.2))
  induction t generalizing U with
  | zero =>
    rw [pow_zero, mul_one]
    exact (Law.pr_le_one ..).trans ((one_le_div (pos U)).2 (Nat.cast_le.2 U.card_le_card_group))
  | succ t ih =>
    rw [pow_succ, ← mul_assoc]
    set bound : ℝ := Nat.card G / Nat.card U * (3 / 4) ^ t with hbound
    have nonneg : 0 ≤ bound := by positivity
    rcases below.eq_or_lt with rfl | proper
    · refine (Law.pr_eq_zero_iff.2 fun s hs => not_not.2 (sup_eq_left.2 ((closure_le _).2 ?_))).trans_le (by positivity)
      exact Set.range_subset_iff.2 fun i => inside _ (Law.mem_support_pi.1 hs i)
    have step (g : G) (hg : g ∈ ρ.support) : ((ρ.iid (Fin t)).pr fun s => U ⊔ closure (Set.range (Fin.cons g s)) ≠ H) ≤
        if g ∈ U then bound else bound / 2 := by
      have single {K : Subgroup G} : closure {g} ≤ K ↔ g ∈ K := (closure_le _).trans Set.singleton_subset_iff
      simp only [Fin.range_cons, Set.insert_eq, Subgroup.closure_union, ← sup_assoc]
      refine (ih (above.trans le_sup_left) (sup_le below (single.2 (inside g hg)))).trans ?_
      split_ifs with old
      · rw [sup_eq_left.2 (single.2 old)]
      · have doubles := two_mul_card_le_of_lt (left_lt_sup.2 (mt single.1 old))
        have := pos U
        rw [hbound, mul_div_right_comm, div_div, mul_comm _ (2 : ℝ)]
        gcongr
        exact_mod_cast doubles
    rw [Law.iid, Law.pi_finCons, Law.pr_bind]
    refine (ρ.ex_mono_support step).trans ?_
    rw [ρ.ex_ite]
    linarith [mul_le_mul_of_nonneg_right (h.pr_mem_le_half above proper) nonneg]

end UniformModulo
end KeysThatCompose.Pairs.Nilpotent
