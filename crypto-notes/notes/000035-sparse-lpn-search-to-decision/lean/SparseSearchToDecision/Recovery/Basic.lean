import Shared.Complexity.Circuit.Select
import SparseSearchToDecision.Background.Circuits
import SparseSearchToDecision.Samples

/-!
# Lists that contain the key

The reduction for general predicates outputs a list of candidates for the key. For Goldreich's function such a list
gives a preimage, since each candidate can be checked against the outputs.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset

variable {k : ℕ}

/-- A circuit of size `s` reads `M` samples for a uniform key of `N` bits, and lists `J` strings. With probability at
least `p`, one of them is the key. -/
def ListsKey (model : Positions) (P : Predicate k) (N M s J : ℕ) [NeZero N] (p : ℝ) : Prop :=
  ∃ list : Samples N M k → Fin J → Str N, HasCirc list s ∧
    p ≤ (plantedLocal (model.hypergraph N M k) P).pr fun (seen, x) => ∃ j, list seen j = x

section
variable {model : Positions} {P : Predicate k} {N M M' s s' J J' : ℕ} [NeZero N] {p : ℝ}

/-- More samples, more gates and a longer list do no harm. -/
theorem ListsKey.mono (h : ListsKey model P N M s J p) (samples : M ≤ M') (gates : s ≤ s') (strings : J ≤ J') :
    ListsKey model P N M' s' J' p := by
  obtain ⟨list, circuit, succeeds⟩ := h
  have ignore : IsProj fun seen : Samples N M' k =>
      (fun i => seen.1 (Fin.castLE samples i), fun i => seen.2 (Fin.castLE samples i)) := by fun_prop
  have pad : IsProj fun l : Fin J → Str N => Function.extend (Fin.castLE strings) l 0 := .extend _ .id (.const 0)
  refine ⟨_, (pad.comp_circ (circuit.comp_proj ignore)).mono gates, succeeds.trans ?_⟩
  simp only [plantedLocal_eq, model.withKey_hypergraph, Law.pr_bind, Law.pr_map, Law.iid]
  refine Law.ex_mono _ fun x => ?_
  rw [← Law.pi_map_comp (fun _ : Fin M' => model.sample P x) (Fin.castLE_injective samples), Law.pr_map]
  exact Law.pr_mono _ fun W ⟨j, found⟩ =>
    ⟨j.castLE strings, ((Fin.castLE_injective strings).extend_apply _ _ j).trans found⟩

/-- A randomized circuit is as good as an ordinary one, since its best coins can be fixed. -/
theorem ListsKey.of_random {A : (Fin M → Sample N k) → Law (Fin J → Str N)} (circuit : RandomCirc A s)
    (fails : ((unif (Str N)).ex fun x =>
      (((model.sample P x).iid (Fin M)).bind A).pr fun list => ¬∃ j, list j = x) ≤ p) :
    ListsKey model P N M s J (1 - p) := by
  have rewire : IsProj (zip : Samples N M k → _) := by unfold zip; fun_prop
  obtain ⟨list, small, better⟩ := (circuit.comp_proj rewire).exists_circuit
    (plantedLocal (model.hypergraph N M k) P) Prod.fst fun w list => ∃ j, list j = w.2
  refine ⟨list, small, le_trans ?_ better⟩
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const, Law.pr_bind] at fails
  simp only [plantedLocal_eq, model.withKey_hypergraph, Law.ex_bind, Law.ex_map, zip_unzip]
  linarith

end

/-! ## From a list to a preimage -/

namespace Recovery
variable {N M T J : ℕ}

theorem len_position_le (le : N ≤ T) : len (Fin N) ≤ T := by
  rw [len_fin]
  exact (Nat.clog_le_of_le_pow N.lt_two_pow_self.le).trans le

/-- Goldreich's function has a small circuit that reads the hypergraph along with the key. -/
theorem hasCirc_localFunction (P : Str k → F2) (two : 2 ≤ T) (N_le : N ≤ T) (M_le : M ≤ T) :
    HasCirc (fun w : Tuples N M k × Str N => localFunction P w.1 w.2) (T ^ (3 * k + 20)) := by
  have digits := len_position_le N_le
  have k_le := le_pow_self two k
  have read (i : Fin M) (e : Fin k) : HasCirc (fun w : Tuples N M k × Str N => w.2 (w.1 i e)) (T ^ 10) := by
    have key : HasCirc (fun w : Tuples N M k × Str N => w.2) 0 := IsProj.hasCirc (by fun_prop)
    have position : HasCirc (fun w : Tuples N M k × Str N => w.1 i e) 0 := IsProj.hasCirc (by fun_prop)
    refine (key.lookup position).mono ?_
    rw [Fintype.card_fin, len_F2]
    pow_bound
  have output (i : Fin M) := (HasCirc.table P).comp
    (HasCirc.pi_const (f := fun (w : Tuples N M k × Str N) e => w.2 (w.1 i e)) (read i))
  refine (HasCirc.pi_const (f := fun w : Tuples N M k × Str N => localFunction P w.1 w.2) output).mono ?_
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, len_fun, len_F2]
  pow_bound

/-- A small circuit picks a preimage from any list that contains one. -/
theorem exists_preimage_picker (P : Str k → F2) (two : 2 ≤ T) (N_le : N ≤ T) (M_le : M ≤ T) (J_le : J ≤ T) :
    ∃ picker : Samples N M k × (Fin J → Str N) → Str N, HasCirc picker (T ^ (3 * k + 40)) ∧
      ∀ G y list, (∃ j, localFunction P G (list j) = y) → localFunction P G (picker ((G, y), list)) = y := by
  have check (j : Fin J) := HasCirc.eqTest
    ((hasCirc_localFunction P two N_le M_le).comp_proj
      (f := fun w : Samples N M k × (Fin J → Str N) => (w.1.1, w.2 j)) (by fun_prop))
    (IsProj.hasCirc (s := 0) (f := fun w : Samples N M k × (Fin J → Str N) => w.1.2) (by fun_prop))
  obtain ⟨picker, small, first⟩ :=
    exists_hasCirc_first (φ := fun j w => w.2 j) (t := 0) check fun j => IsProj.hasCirc (by fun_prop)
  refine ⟨picker, small.mono ?_, fun G y list ⟨j, valid⟩ => ?_⟩
  · simp only [len_fun, len_F2, Fintype.card_fin]
    pow_bound
  · obtain ⟨i, mem, least⟩ := exists_min_image {j | localFunction P G (list j) = y} id ⟨j, by simpa using valid⟩
    have preimage := (mem_filter.1 mem).2
    rwa [first ((G, y), list) i (ite_eq_left preimage) fun l lt accepted =>
      lt.not_ge (least l (by simpa using accepted))]

end Recovery

/-- Checking every string in the list against the outputs inverts Goldreich's function. -/
theorem ListsKey.exists_inverter (P : Str k → F2) : ∃ C : ℕ, ∀ (model : Positions) (N M s J T : ℕ) [NeZero N] (p : ℝ),
    ListsKey model (deterministic P) N M s J p → 2 ≤ T → N ≤ T → M ≤ T → J ≤ T →
    ∃ inverter, HasCirc inverter (s + T ^ C) ∧ p ≤ inversionProb (model.hypergraph N M k) P inverter := by
  refine ⟨3 * k + 40, fun model N M s J T _ p ⟨list, circuit, succeeds⟩ two N_le M_le J_le => ?_⟩
  obtain ⟨picker, small, picks⟩ := Recovery.exists_preimage_picker P two N_le M_le J_le
  refine ⟨_, circuit.share small, succeeds.trans ?_⟩
  simp only [plantedLocal, deterministic, Law.pi_pure, Law.map_pure, Law.bind_pure_comp, Law.pr_bind, Law.pr_map]
  exact Law.ex_mono _ fun G => Law.pr_mono _ fun x ⟨j, found⟩ =>
    picks G (localFunction P G x) _ ⟨j, congrArg (localFunction P G) found⟩

end SparseSearchToDecision
