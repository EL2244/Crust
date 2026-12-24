import GraphIsomorphism.Deduction.Tools
import GraphIsomorphism.Deduction.Trials
import GraphIsomorphism.Groups.Height

/-!
# The algorithm of Lemma 7.7

This is the only place where the search solves reduced instances. To read an invariant set, it solves one instance for
each 3-cycle, one for the group, and one for each member of the two lists. If the group that it has then found still
induces all 3-cycles, it has the new pattern. Otherwise the set is an obstruction.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise Deduction

/-- `P'` is the admissible pattern that results from adding `U` to the window of `P`. -/
structure Deduction.Reads {V Ω X L : Type} [MulAction (Perm V) Ω] [MulAction (Perm V) X] [DecidableEq X] [DecidableEq Ω]
    (I : Instance V Ω L) (parts : Finset (Finset X)) (P : Pattern V Ω X) (U : Finset Ω) (P' : Pattern V Ω X) :
    Prop where
  admissible : Admissible I parts P'
  pins_eq : P'.pins = P.pins
  window_eq : P'.window = P.window ∪ U

/-- The number of instances in Lemma 7.7, with `k` points and `t` pins. -/
private theorem instances_le {k t cycles inX inY : ℕ} (eight : 8 ≤ k) (_ : cycles ≤ k ^ 3) (_ : inX ≤ k ^ t)
    (_ : inY ≤ k ^ t) : cycles + 1 + inX + inY ≤ k ^ (t + 4) := by
  have le {m} (le : m ≤ t + 3) : k ^ m ≤ k ^ (t + 3) := Nat.pow_le_pow_right (by omega) le
  have := le (Nat.le_add_left ..)
  have := le (Nat.le_add_right ..)
  have : 1 ≤ k ^ (t + 3) := le (Nat.zero_le _)
  have : k ^ (t + 3) * 8 ≤ k ^ (t + 4) := Nat.mul_le_mul_left _ eight
  omega

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω X L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, MulAction (Perm (V a)) (X a)]
  [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)} {parts : ∀ a, Finset (Finset (X a))} {D unit : α → ℕ}
  {P : ∀ a, Pattern (V a) (Ω a) (X a)} {U : ∀ a, Finset (Ω a)}

namespace GiantCase

section
omit [∀ a, DecidableEq (Ω a)]

theorem pull (h : GiantCase O e I parts D unit) {α' : Type} {e' : α' → Tree} (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : GiantCase (fun a => O (φ a)) e' (fun a => I (φ a)) (fun a => parts (φ a))
      (fun a => D (φ a)) fun a => unit (φ a) :=
  ⟨h.effective.pull φ hφ, h.action.pull φ hφ, h.ptime_instance.pull φ hφ, h.ptime_parts.pull φ hφ, h.time.pull φ hφ,
    fun _ => h.invariant _, fun _ => h.giant _, fun _ => h.nonempty _, fun _ => h.base _, h.solves.pull φ hφ⟩

/-- The same situation, when a value with the property `R` is at hand too. -/
theorem given (h : GiantCase O e I parts D unit) {β : α → Type} [∀ a, Coded (β a)] (R : ∀ a, β a → Prop) :
    GiantCase (fun p : With R => O p.1.1) (sub (ext e β) fun p => R p.1 p.2) (fun p => I p.1.1)
      (fun p => parts p.1.1) (fun p => D p.1.1) fun p => unit p.1.1 :=
  h.pull (fun p : With R => p.1.1) PTree.self.fst

theorem eight_le (h : GiantCase O e I parts D unit) (a : α) : 8 ≤ #(ground (parts a)) :=
  let ⟨Δ, hΔ⟩ := h.nonempty a
  ((h.giant a).eight_le Δ hΔ).trans (card_le_card (subset_ground hΔ))

theorem base_pos (h : GiantCase O e I parts D unit) (a : α) : 0 < D a :=
  (Nat.pow_pos (Nat.zero_lt_of_lt (h.eight_le a))).trans_le (h.base a)

/-- Cosets of a reduced group are searched, with one instance for each. -/
theorem search (h : GiantCase O e I parts D unit) {M B : ∀ a, Subgroup (Perm (V a))} (z : ∀ a, Ω a → L a)
    (S : ∀ a, Finset (Perm (V a))) (hM : PTime e M) (hU : PTime e U) (hz : PTime e z) (hS : PTime e S)
    (reduced : ∀ a x y, Reduced (I a) (parts a) ⟨M a, U a, x, y⟩) (le : ∀ a, M a ≤ B a) :
    Finds O e (fun a => #(S a) * (unit a * weight (D a) (B a) (U a)))
      fun a => Searched (M a) (U a) (I a).x (z a) (S a) := by
  obtain ⟨hV, hΩ, act, -⟩ := h.effective
  have hI := h.ptime_instance
  -- Solve the instances,
  have solved := Computes.listMap (c := fun a _ => unit a * weight (D a) (M a) (U a))
    (f := fun a s => s • (Instance.mk (M a) (U a) (I a).x fun p => z a (s • p)).solution) hS.sorted
    ((h.solves.call (fun p : With fun a s => s ∈ sorted (S a) => p.1.1)
      (fun p => ⟨M p.1.1, U p.1.1, (I p.1.1).x, fun q => z p.1.1 (p.1.2 • q)⟩) PTree.self.fst (by polytime)
      fun _ => reduced ..).map (g := fun p C => p.1.2 • C) (by polytime))
  -- and keep one element of each solution.
  classical
  refine ((solved.map (g := fun _ l => (l.toFinset.filter fun C => C.Nonempty).image fun C => pick C)
    (by polytime)).mono fun a => ?_).finds fun a => ⟨fun g hg => ?_, fun s hs m hm letters => ?_, ?_⟩
  · rw [sum_map_sorted, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (weight_mono (h.base_pos a) (le a) Subset.rfl))
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hg
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_filter.1 hC).1)
    obtain ⟨m, hm, eq⟩ := pick_mem (mem_filter.1 hC).2
    exact ⟨s, mem_sorted.1 hs, m, hm.1, eq.symm,
      fun p hp => by rw [← eq]; exact (congrArg _ (mul_smul ..)).trans (hm.2 p hp)⟩
  · have nonempty : (s • (Instance.mk (M a) (U a) (I a).x fun p => z a (s • p)).solution).Nonempty :=
      ⟨_, m, ⟨hm, by simpa only [mul_smul] using letters⟩, rfl⟩
    obtain ⟨m', hm', eq⟩ := pick_mem nonempty
    exact ⟨m', hm'.1, mem_image.2 ⟨_, mem_filter.2
      ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨s, mem_sorted.2 hs, rfl⟩), nonempty⟩, eq.symm⟩⟩
  · exact card_image_le.trans ((card_filter_le ..).trans ((List.toFinset_card_le _).trans (by simp)))

end

/-- The calls of Lemma 7.7. They yield a subgroup of `H = Aut_B^U(x)`. If `H` induces all 3-cycles, they yield the whole
of the new pattern. -/
theorem candidate (h : GiantCase O e I parts D unit) (hP : PTime e P) (hU : PTime e U)
    (adm : ∀ a, Admissible (I a) (parts a) (P a)) (inv : ∀ a, Invariant (P a).group (U a))
    (sub : ∀ a, U a ⊆ (I a).window) :
    Finds O e (fun a => #(ground (parts a)) ^ (#(P a).pins + 4) * (unit a * weight (D a) (P a).group (U a)))
      fun a (P' : Pattern (V a) (Ω a) (X a)) => P'.group ≤ aut (P a).group (U a) (I a).x ∧
        (Alternates (aut (P a).group (U a) (I a).x) (free (parts a) (P a).pins) →
          Reads (I a) (parts a) (P a) (U a) P') := by
  obtain ⟨hV, hΩ, act, -⟩ := h.effective
  have hI := h.ptime_instance
  have hparts := h.ptime_parts
  have hB : PTime e fun a => (P a).group := by polytime
  have hfree : PTime e fun a => free (parts a) (P a).pins := by polytime
  have permutes (a) := (adm a).invariant_free
  have hslim : PTime e fun a => (P a).slim (parts a) :=
    ptime_inf_complement h.action hB hfree (fun a => (adm a).separate) permutes fun a => (adm a).alternates
  have reduced (a) := (adm a).reduced (inv a) (sub a) (M := (P a).slim (parts a)) fixing_le_complement le_rfl
  -- One instance for each 3-cycle, in a coset of the kernel.
  obtain ⟨S, hS, lifts⟩ := exists_liftsCycles h.action hB hfree permutes fun a => (adm a).alternates
  obtain ⟨cycles, hcycles, ofCycles⟩ := h.search (fun a => (I a).x) S
    (.fixing_of_invariant h.action hB (ptime_ground hfree) fun a => invariant_ground (permutes a)) hU (by polytime) hS
    (fun a => (adm a).reduced (inv a) (sub a) le_rfl fixing_le_complement) fun _ => fixing_le
  -- One for `H ∩ Q`.
  have hgroup : Computes O e (fun a => unit a * weight (D a) (P a).group (U a))
      fun a => aut ((P a).slim (parts a)) (U a) (I a).x := by
    have solved := h.solves.call (fun a => a) (fun a => ⟨(P a).slim (parts a), U a, (I a).x, (I a).x⟩) PTree.self
      (by polytime) fun a => reduced a ..
    refine .recode (f := fun a => (aut ((P a).slim (parts a)) (U a) (I a).x : Set (Perm (V a)))) ?_ fun _ => rfl
    exact (solved.mono fun a => Nat.mul_le_mul_left _ (weight_mono (h.base_pos a) inf_le_left Subset.rfl)).congr
      fun a => Set.ext fun _ => mem_aut ((inv a).mono inf_le_left)
  -- One for each member of the two lists, in a coset of `B ∩ Q`.
  obtain ⟨inX, hX, ofX⟩ := h.search (fun a => (I a).x) (fun a => (P a).inX) hslim hU (by polytime) (by polytime)
    reduced fun _ => inf_le_left
  obtain ⟨inY, hY, ofY⟩ := h.search (fun a => (I a).y) (fun a => (P a).inY) hslim hU (by polytime) (by polytime)
    reduced fun _ => inf_le_left
  have pattern := ((hcycles.pair hgroup).pair (hX.pair hY)).map (g := fun a r =>
    Pattern.mk (P a).pins ((P a).window ∪ U a) (Subgroup.closure (r.1.1 : Set (Perm (V a))) ⊔ r.1.2) r.2.1 r.2.2)
    (by polytime)
  refine (pattern.mono fun a => ?_).finds fun a => ?_
  · have cycles := (lifts a).card_le.trans
      (Nat.pow_le_pow_left (card_le_card (ground_free.subset.trans sdiff_subset)) 3)
    have count := instances_le (h.eight_le a) cycles (adm a).listX.card_le (adm a).listY.card_le
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ count)
  · obtain ⟨le, ge⟩ := closure_sup_aut (adm a).separate (permutes a) (inv a) (lifts a) (ofCycles a)
    refine ⟨le, fun all => ⟨?_, rfl, rfl⟩⟩
    simpa only [Pattern.slim, le_antisymm le (ge all)] using (adm a).read (inv a) (sub a) all (ofX a) (ofY a)

/-- **Lemma 7.7.** An invariant set `U` is added to the window, or found to be an obstruction. -/
theorem update (h : GiantCase O e I parts D unit) (hP : PTime e P) (hU : PTime e U)
    (adm : ∀ a, Admissible (I a) (parts a) (P a)) (inv : ∀ a, Invariant (P a).group (U a))
    (sub : ∀ a, U a ⊆ (I a).window) :
    Finds O e (fun a => #(ground (parts a)) ^ (#(P a).pins + 4) * (unit a * weight (D a) (P a).group (U a)))
      fun a (result : Option (Pattern (V a) (Ω a) (X a))) =>
        result.elim (Obstructs (I a) (parts a) (P a) (U a)) (Reads (I a) (parts a) (P a) (U a)) := by
  classical
  have hparts := h.ptime_parts
  have act := h.action
  refine (h.candidate hP hU adm inv sub).finish
    (fun a P' => if Alternates P'.group (free (parts a) (P a).pins) then some P' else none)
    (.ite ?_ (by polytime) .none) fun a P' ⟨le, reads⟩ => ?_
  · exact pdec_alternates (by polytime) (by polytime) (by polytime)
      fun p => (adm _).invariant_free.mono (p.2.1.trans aut_le)
  · split
    next all => exact reads (all.mono le)
    next no => exact fun all => no ((reads all).pins_eq ▸ (reads all).admissible.alternates)

end GiantCase

end GraphIsomorphism
