import SymmetricActions.Statements
import SymmetricActions.Quantum.Subroutines
import SymmetricActions.Quantum.Measure
import SymmetricActions.Quantum.Moderate

/-! # Small classes do not stop a quantum computer (Section 2, Corollary 12.8)

Sort the points by color, and for each way of cutting them into about `√n` bins run the finder for the permutations that
preserve the bins. The two objects are classical, so we can make as many copies as the finders need. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter Complexity Shared.Quantum

namespace Quantum
open Pointwise

variable {A : Action} {n p t T : ℕ}

/-- The size of the search, without the factor `4 ^ m`. Its factors are the number of binnings, the steps for each copy, the
number of copies and the cost of a step. -/
def searchCost (n p t T : ℕ) : ℕ :=
  (n + 1) ^ t * (overhead p ^ (6 * t) * (4 ^ t * ((T + 1) * n ^ (2 * t))) * (overhead p ^ (6 * t) * T))

theorem le_searchCost (hn : 0 < n) (m : ℕ) : T ≤ 4 ^ m * searchCost n p t T := by
  have := one_le_overhead_pow p (6 * t)
  simp only [searchCost, ← mul_assoc]
  exact Nat.le_mul_of_pos_left T (by positivity)

/-- The search when the classes are intervals. -/
theorem reads_sorted (sub : Subroutines A n p T) (hn : 0 < n) (ht : n < t * t) (m : ℕ) :
    ∃ answer : A.Object n × A.Object n → Perm (Fin n),
      Reads p (1000 * (4 ^ m * searchCost n p t T)) (fun q => ({q} : Set (A.Object n × A.Object n))) answer ∧
      ∀ bin ∈ binnings n t (t + m), ∀ g ∈ preserving bin, ∀ x, answer (x, g • x) • x = g • x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have one : 1 ≤ t := Nat.pos_of_mul_pos_left (hn.trans ht)
  obtain ⟨K, hK⟩ : ∃ K, K = overhead p ^ (6 * t) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = K * (4 ^ (t + m) * ((T + 1) * n ^ (2 * t))) := ⟨_, rfl⟩
  have many : 2 * p + 2400 ≤ K := hK ▸ Nat.le_self_pow (by omega) (overhead p)
  have each (bin) (h : bin ∈ binnings n t (t + m)) : Searchable p K R (preserving bin) := by
    obtain ⟨ℓ, few, search⟩ := searchable_preserving (R := (T + 1) * n ^ (2 * t)) sub.prepare
      (Nat.le_mul_of_pos_right _ (by positivity)) one (by simpa using Nat.le_mul_of_pos_left _ T.succ_pos) bin
      (mem_binnings.1 h).2
    simp only [Fintype.card_fin] at few
    have le : overhead p ^ ℓ ≤ K := hK ▸ Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_mul_le_mul_right (by linarith) one)
    exact search.mono le (hR ▸ Nat.mul_le_mul_right _ le)
  -- The objects themselves are a family.
  have objects : IsFamily (⊤ : Subgroup (Perm (Fin n))) (Set.range fun x : A.Object n => {x}) :=
    ⟨by rintro g _ _ ⟨x, rfl⟩; exact ⟨g • x, Set.image_singleton.symm⟩, Set.pairwiseDisjoint_range_singleton⟩
  obtain ⟨answer, -, right, read⟩ := Finder.union (S' := {g | ∃ bin ∈ binnings n t (t + m), g ∈ preserving bin}) _
    (fun bin h => (each bin h _ T _ sub.acts (objects.of_le le_top)).mono le_rfl le_rfl le_top) sub.acts objects (by omega)
    fun _ h => h
  let member (x : A.Object n) : Set.range fun x : A.Object n => ({x} : Set (A.Object n)) := ⟨{x}, x, rfl⟩
  have copy : Turns p _ (fun q : A.Object n × A.Object n => {q}) fun q => pairs K {q.1} {q.2} :=
    .reversible (s := 0) (f := fun q => (fun _ => q.1, fun _ => q.2)) (g := fun w => (w.1 ⟨0, by omega⟩, w.2 ⟨0, by omega⟩))
      (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop)) (by simp [pairs, copies, Set.univ_pi_singleton])
      (by simp [pairs, copies, Set.univ_pi_singleton])
  refine ⟨_, (Reads.of_turns copy (read.comp (Prod.map member member))).mono ?_, fun bin h g hg x =>
    Set.singleton_injective (Set.image_singleton.symm.trans
      (right (member x, member (g • x)) g ⟨bin, h, hg⟩ Set.image_singleton))⟩
  have short := sub.acts.short
  have : K * len (A.Object n) ≤ K * T := Nat.mul_le_mul_left K (by omega)
  have : T ≤ K * T := Nat.le_mul_of_pos_left T (by omega)
  have : K * T ≤ R * (K * T) := Nat.le_mul_of_pos_left _ (hR ▸ Nat.mul_pos (by omega) (by positivity))
  have : R * (K * T) ≤ (n + 1) ^ t * (R * (K * T)) := Nat.le_mul_of_pos_left _ (by positivity)
  have : (binnings n t (t + m)).card * (R * (K * T) + 400 * (K * T)) ≤ (n + 1) ^ t * (401 * (R * (K * T))) :=
    Nat.mul_le_mul card_binnings (by omega)
  rw [show 4 ^ m * searchCost n p t T = (n + 1) ^ t * (R * (K * T)) by rw [searchCost, hR, ← hK]; ring]
  simp only [len_prod, len_fun, Fintype.card_fin]
  linarith

/-- The search for any coloring: sort, search, and undo the sorting. -/
theorem reads_solution (sub : Subroutines A n p T) (hn : 0 < n) (ht : n < t * t) (m : ℕ) :
    ∃ answer : (Fin n → Fin n) × A.Object n × A.Object n → Perm (Fin n),
      Reads p (2200 * (4 ^ m * searchCost n p t T)) (fun q => ({q} : Set ((Fin n → Fin n) × A.Object n × A.Object n))) answer ∧
      ∀ color : Fin n → Fin n, (∀ i, ({q | color q = i} : Finset (Fin n)).card ≤ m) →
        ∀ g ∈ preserving color, ∀ x, answer (color, x, g • x) • x = g • x := by
  obtain ⟨answer, read, right⟩ := reads_sorted sub hn ht m
  obtain ⟨short, mul, inv, smul⟩ := sub.acts
  have π := sub.sort.comp_proj (IsProj.id (α := (Fin n → Fin n) × A.Object n × A.Object n)).fst
  have sort := Yields.map (p := p) (v := fun q => q)
    (π.prodMk ((smul.comp₂ (t := 0) π IsProj.id.snd.fst.hasCirc).prodMk (smul.comp₂ (t := 0) π IsProj.id.snd.snd.hasCirc)))
  simp only [← Set.singleton_prod_singleton (a := sorter _)] at sort
  refine ⟨_, ((sort.trans ((read.comp _).right.update (mul.comp₂ (inv.comp_proj IsProj.id.snd) mul))).trans .fst).reads.mono ?_,
    fun color small g hg x => ?_⟩
  · have := le_searchCost (p := p) (t := t) (T := T) hn m
    simp only [len_prod]
    omega
  · obtain ⟨bin, mem, uncut⟩ := exists_binning (m := m) (monotone_sorted color)
      (fun i => (Finset.card_le_card_of_injOn (sorter color).symm (fun j => by simp) (Equiv.injective _).injOn).trans
        (small i)) ht
    have found := right bin mem (sorter color * g * (sorter color)⁻¹) (fun j => uncut _ _ (by simpa using hg _))
      (sorter color • x)
    simp only [mul_smul, inv_smul_smul] at found ⊢
    rw [found, inv_smul_smul]

/-- The precision for which the search errs with probability `2 ^ (-n²)`. -/
def precision (n : ℕ) : ℕ := n ^ 2 + 3 * n

theorem ptime_precision : PTime enc precision := by unfold precision; ptime

theorem moderate_searchCost {T : ℕ → ℕ} (hT : PBound enc T) :
    Moderate fun n => searchCost n (precision n) (Nat.sqrt n + 1) (T n) := by
  have levels := Moderate.pow (((PBound.const 2).mul ptime_precision.pbound).add (.const 2400)) 6
  have bins {f : ℕ → ℕ} (h : PBound enc f) : Moderate fun n => f n ^ (Nat.sqrt n + 1) := by simpa using Moderate.pow h 1
  exact (bins (PTime.self.pbound.add (.const 1))).mul ((levels.mul ((bins (.const 4)).mul
    ((Moderate.of_pbound (hT.add (.const 1))).mul (.pow PTime.self.pbound 2)))).mul (levels.mul (.of_pbound hT)))

end Quantum

open SymmetricActions.Quantum

theorem smallClasses : SmallClasses := by
  intro A hA Q
  obtain ⟨T, hT, sub⟩ := exists_subroutines hA ptime_precision
  have moderate := (Moderate.of_pbound (.const 9000)).mul (moderate_searchCost hT)
  have subexponential := moderate.le_two_pow one_pos
  obtain ⟨C, bound⟩ := moderate
  refine ⟨C, ?_⟩
  filter_upwards [subexponential, eventually_ge_atTop 2] with n cheap two m
  obtain ⟨answer, read, right⟩ := reads_solution (t := Nat.sqrt n + 1) (sub n) (by omega) (Nat.lt_succ_sqrt n) (min m n)
  obtain ⟨run, circuit, likely⟩ := read.measure
  obtain ⟨decode, hdecode, decodes⟩ := (sub n).decode
  refine ⟨fun q => (run q).map decode,
    ⟨_, ?_, ((circuit.map subset_rfl hdecode).of_subset Q.isGateSet.contains).of_classical⟩, fun color small x g hg => ?_⟩
  · have := (sub n).acts.short
    have := le_searchCost (p := precision n) (t := Nat.sqrt n + 1) (T := T n) (by omega : 0 < n) (min m n)
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 4) (min_le_left m n)) (bound n two)
    have : len (Fin n → Fin n) = len (Perm (Fin n)) := rfl
    have : len (Idx (Perm (Fin n)) → Bool) = len (Perm (Fin n)) := by simp [card_idx]
    norm_cast
    simp only [len_prod]
    linarith
  · rw [one_mul, Real.rpow_natCast] at cheap
    rw [Law.pr_map]
    refine le_trans (sub_le_sub_left ?_ 1) ((likely _).trans (Law.pr_mono _ fun _ e => ?_))
    · calc _ ≤ (4 : ℝ) ^ n * 2 ^ n / 2 ^ precision n := by
            gcongr ?_ / _
            norm_cast at cheap ⊢
            linarith [Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 4) (min_le_right m n)) cheap, (4 ^ n * 2 ^ n).zero_le]
        _ = _ := by rw [precision, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; field_simp; ring
    · rw [e, decodes]
      exact right color (fun i => le_min (small i) ((Finset.card_le_univ _).trans_eq (by simp))) g hg x

/-- With all the points in one class, the search inverts any action. -/
theorem atMostExponential : AtMostExponential := by
  intro A hA Q ε hε
  obtain ⟨C, search⟩ := smallClasses A hA Q
  obtain ⟨T, hT, sub⟩ := exists_subroutines hA ptime_precision
  have moderate := Moderate.mul ⟨C, fun _ _ => le_rfl⟩ (.of_pbound (((PBound.const 8).mul hT).add (.const 1)))
  filter_upwards [search, moderate.le_two_pow hε, eventually_gt_atTop 0] with n search cheap pos
  obtain ⟨search, ⟨s, size, circuit⟩, likely⟩ := search n
  refine ⟨fun q => search (fun _ => ⟨0, pos⟩, q),
    ⟨_, ?_, circuit.comp (t := 0) Q.isGateSet.contains ((IsProj.const _).prodMk .id).hasCirc⟩,
    fun x g => likely (fun _ => ⟨0, pos⟩) (fun _ => (Finset.card_le_univ _).trans_eq (by simp)) x g fun _ => rfl⟩
  rw [add_mul, Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap (by positivity))
  have := (sub n).acts.short
  have : len (Fin n → Fin n) = len (Perm (Fin n)) := rfl
  have : T n ≤ 4 ^ n * n ^ (C * Nat.sqrt n) * T n := Nat.le_mul_of_pos_left _ (by positivity)
  norm_cast at size ⊢
  simp only [len_prod]
  linarith

end SymmetricActions
