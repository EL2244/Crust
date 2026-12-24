import RandomFrege.Tests
import RandomFrege.Remarks
/-!
# Honest values are caught

Proposition 8.2 is about CNFs, circuits and searches that exist, and the liar has to lie: against the true values of
the gates, the tree of Figure 1 leads a search to a violated clause.
-/
noncomputable section
namespace RandomFrege
open Finset Filter Topology Real ProofSystems ProofSystems.Frege OrCircuit

variable {V G α : Type} {κ : Constants}

/-- The value that a wire really has. -/
def OrCircuit.eval (Γ : OrCircuit V G) (x : V → Bool) : Wire V G → Bool
  | .const b => b
  | .var v sign => x v == sign
  | .gate g sign => ((Γ.inputs g).map (eval Γ x)).any id == sign
termination_by e => e.level Γ.rank
decreasing_by all_goals exact Nat.lt_succ_of_le (Γ.below g _ ‹_›)

/-- The labeling that gives every gate its true value. -/
def OrCircuit.honestLabeling (Γ : OrCircuit V G) (x : V → Bool) : Labeling V G := ⟨x, fun g => Γ.eval x (.gate g true)⟩

theorem OrCircuit.correct_honestLabeling (Γ : OrCircuit V G) (x : V → Bool) (g : G) : Γ.Correct (Γ.honestLabeling x) g := by
  have : (Γ.honestLabeling x).value = Γ.eval x := by
    funext e
    cases e <;> simp [honestLabeling, Labeling.value, eval]
  rw [Correct, this]
  simp [honestLabeling, eval]

theorem Search.meetsNoLie_honestLabeling (Γ : OrCircuit V G) (x : V → Bool) (T : Search G α) :
    T.MeetsNoLie Γ (Γ.honestLabeling x) := by
  induction T with
  | output => trivial
  | query g _ ih => exact ⟨Γ.correct_honestLabeling x g, ih _⟩

/-- One gate for each clause, and one that asks whether any of them is false. -/
def SparseCNF.checker (Φ : SparseCNF κ) : OrCircuit Φ.Var (Option Φ.Clause) where
  inputs
    | some C => (Φ.vars C).toList.map fun v => .var v (!Φ.falsifying C v)
    | none => univ.toList.map fun C => .gate (some C) false
  rank g := g.elim 1 fun _ => 0
  below
    | some _ | none => List.forall_mem_map.2 fun _ _ => le_rfl

/-- Descending from the root finds a violated clause, if there is one. -/
theorem SparseCNF.checker_finds (Φ : SparseCNF κ) {K h : ℕ} (pos : 0 < K)
    (fits : ∀ g, (Φ.checker.inputs g).length ≤ K ^ (h + 1)) : ∃ T : Search _ (Option Φ.Clause), T.Within (h + 1) ∧
      ∀ x, (∃ C, ∀ v ∈ Φ.vars C, x v = Φ.falsifying C v) → ∃ C, T.run (Φ.checker.split K h)
        ((Φ.checker.split K h).honestLabeling x) = some C ∧ ∀ v ∈ Φ.vars C, x v = Φ.falsifying C v := by
  have finds : (Φ.checker.split K h).Finds (0 + (h + 1)) fun ℓ output => ℓ.roots.gate none = true →
      ∃ C, output = some C ∧ ℓ.roots.gate (some C) = false :=
    (descend pos none).andThen fun i => .output univ.toList[i]? fun ℓ found root => by
      obtain ⟨e, input, isTrue⟩ := (found root).1
      rw [checker, List.getElem?_map, Option.map_eq_some_iff] at input
      obtain ⟨C, input, rfl⟩ := input
      exact ⟨C, input, by simpa [Labeling.value] using isTrue⟩
  obtain ⟨T, within, finds⟩ := finds
  refine ⟨T, by simpa using within, fun x ⟨C₀, violated⟩ => ?_⟩
  set ℓ := (Φ.checker.split K h).honestLabeling x
  have up (g e) (he : e ∈ Φ.checker.inputs g) (holds : ℓ.roots.value e = true) : ℓ.roots.gate g = true :=
    let ⟨_, input⟩ := List.getElem?_of_mem he
    let ⟨S, _, ascends⟩ := ascend pos (fits g) input
    (ascends ℓ (S.meetsNoLie_honestLabeling ..) holds).1
  have root : ℓ.roots.gate none = true := by
    refine up none (.gate (some C₀) false) (List.mem_map_of_mem (by simp)) ?_
    obtain ⟨S, -, descends⟩ := descend (Γ := Φ.checker) (h := h) pos (some C₀)
    by_contra isTrue
    obtain ⟨⟨e, input, holds⟩, -⟩ := descends ℓ (S.meetsNoLie_honestLabeling ..) (by simpa [Labeling.value] using isTrue)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? input)
    simp [Labeling.value, show ℓ.roots.var v = _ from violated v (mem_toList.1 hv)] at holds
  obtain ⟨C, output, isFalse⟩ := finds ℓ (T.meetsNoLie_honestLabeling ..) root
  refine ⟨C, output, fun v hv => by_contra fun differs => ?_⟩
  have := up (some C) _ (List.mem_map_of_mem (mem_toList.2 hv)) (by
    simpa [Labeling.value, Bool.eq_not, show ℓ.roots.var = x from rfl] using differs)
  simp [this] at isFalse

/-- At every large width there are a CNF, a circuit and a search as in Proposition 8.2 such that, whatever the assignment,
the search outputs a violated clause when all gates have their true values. -/
theorem honest_values_are_caught : ∃ κ t, ∀ᶠ k in atTop, ∃ c : Challenge κ t, c.Φ.k = k ∧
    ∀ x, ∃ C, c.search.run c.Γ (c.Γ.honestLabeling x) = some C ∧ ∀ v ∈ c.Φ.vars C, x v = c.Φ.falsifying C v := by
  obtain ⟨F, complete⟩ := exists_complete_system
  obtain ⟨c, d, q, met⟩ := hypotheses_can_be_met F _ complete (by decide)
  let a := c + 2
  let κ : Constants := { q := q + 1, c := c + 1, γ := 17 * (a + 1) + 1, L := 2 * (8 * (a + 1) + 1), q_pos := q.succ_pos }
  refine ⟨κ, 8 * (a + 1) + 1, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually met, eventually_ge_atTop 20]
    with k ⟨Φ, vars, width, overlap, degree, _, refutes⟩ large
  rw [Nat.log_pow one_lt_two] at width degree
  rw [Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one one_lt_two, mul_one] at degree
  have clauses : #Φ.toFinset ≤ 2 ^ (a * k) := by
    have count : #Φ.toFinset * k ≤ #Φ.vars * (2 ^ k * k ^ c) := by exact_mod_cast card_clauses_le width degree
    calc _ ≤ _ := (Nat.le_mul_of_pos_right _ (by omega)).trans count
      _ ≤ 2 ^ k * (2 ^ k * (2 ^ k) ^ c) := by gcongr; exact Nat.lt_two_pow_self.le
      _ = _ := by unfold a; ring
  let Ψ := toSparse κ Φ (k := k) (by omega)
    (vars.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ c.succ_pos))) width
    (fun C hC D hD ne => (overlap C hC D hD ne).trans q.le_succ)
    fun v => (degree v).trans (by gcongr; exacts [by exact_mod_cast (by omega : 1 ≤ k), c.le_succ])
  replace clauses : Fintype.card Ψ.Clause ≤ _ := (Fintype.card_coe _).trans_le clauses
  have wide : Ψ.checker.Bounded (2 ^ (a * k) + 1) (2 ^ (a * k) * 2) 2 := by
    refine ⟨by simpa using clauses, ?_, by rintro (_ | _) <;> simp [SparseCNF.checker]⟩
    rintro (_ | C)
    · simpa [SparseCNF.checker] using clauses.trans (Nat.le_mul_of_pos_right _ two_pos)
    · rw [SparseCNF.checker, List.length_map, length_toList, Ψ.card_vars]
      exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (c + 1).succ_pos))).trans
        (Nat.le_mul_of_pos_right _ two_pos)
  obtain ⟨bounded, fits⟩ := wide.trees large
  obtain ⟨search, within, finds⟩ := Ψ.checker_finds ((Nat.two_pow_pos _).trans_le (two_pow_le_fanInFor k)) fits
  refine ⟨{ Φ := Ψ, Gate := _, Γ := _, bounded, search, within }, rfl, fun x => finds x ?_⟩
  by_contra! satisfied
  refine refutes.1.unsatisfiable ⟨fun v => if h : v ∈ Φ.vars then x ⟨v, h⟩ else false, fun C hC => ?_⟩
  obtain ⟨v, hv, differs⟩ := satisfied ⟨C, List.mem_toFinset.2 hC⟩
  obtain ⟨b, literal⟩ := Clause.mem_vars.1 (mem_filter.1 hv).2
  replace differs : x v ≠ decide ((v.1, false) ∈ C) := differs
  by_cases negative : (v.1, false) ∈ C
  · exact ⟨_, negative, by simpa [negative] using differs⟩
  · cases b
    · exact absurd literal negative
    · exact ⟨_, literal, by simpa [negative] using differs⟩

end RandomFrege
