import RangeAvoidance.Power.Subroutines
import Shared.Complexity.Machines.Time

/-!
# The classes with loose access are not too large

The lower bound would be worthless if a hard language could be hidden in the definition of `ELoose`: in the padding, in
the form of the algorithm, or in the choice of a promise. With easy promise problems the classes are exactly `P` and `E`,
and `P ^ prMA` lies between `P ^ NP` (`PNP_subset`) and `EXP`.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- A computation without an oracle is an algorithm that asks no questions. -/
theorem exists_silent {α X : Type} [Coded X] {x : α → X} {f : α → Bool} (h : PTime (fun a => enc (x a)) f) :
    ∃ M : OracleAlgorithm X (List Bool) Bool Bool, M.IsPolyTime ∧ (∀ y, M.rounds y = 0) ∧ ∀ O a, M.run O (x a) = f a :=
  let ⟨F, hF, eq⟩ := h.exists_on_trees false
  ⟨⟨fun _ => 0, fun _ _ => [], fun y _ => F (enc y)⟩, isPolyTime_of_ptime (.const _) (.const _) (hF.pull _ ptree_ext),
    fun _ => rfl, fun _ => eq⟩

theorem empty_inP : (PromiseProblem.ofSet (∅ : Lang)).InP :=
  ⟨fun _ => false, (PTime.const _).polyTime, fun _ h => h.elim, fun _ _ => rfl⟩

theorem PLoose_promiseP : PLoose {Q | Q.InP} = P := Set.ext fun L => by
  rw [mem_P_iff]
  constructor
  · rintro ⟨Q, ⟨O, hO, solves⟩, M, hM, run⟩
    have := (hM.oTime (O := fun _ => O) .self).ptime (hO.call .var)
    rw [run O solves] at this
    exact this.polyTime
  · intro h
    obtain ⟨M, hM, -, run⟩ := exists_silent (x := id) (f := L.boolIndicator) (PolyTime.ptime h)
    exact ⟨_, empty_inP, M, hM, fun O _ => funext (run O)⟩

theorem ELoose_promiseP : ELoose {Q | Q.InP} = E := Set.ext fun L => by
  rw [mem_E_iff]
  constructor
  · rintro ⟨Q, ⟨O, hO, solves⟩, M, hM, run⟩
    exact ((hM.oTime (O := fun _ => O) (x := fun x => (x, 2 ^ x.length)) PTree.self).ptime (hO.call .var)).congr
      fun x => (run O solves x).symm
  · intro h
    obtain ⟨M, hM, -, run⟩ := exists_silent (x := fun x : List Bool => (x, 2 ^ x.length)) (f := L.boolIndicator) h
    exact ⟨_, empty_inP, M, hM, fun O _ => run O⟩

/-- One question decides a language that is itself a problem of the class. -/
theorem mem_PLoose {C : Set Problem} {L : Lang} (h : .ofSet L ∈ C) : L ∈ PLoose C := by
  refine ⟨_, h, ⟨fun _ => 1, fun x _ => x, fun _ l => l.headD false⟩,
    isPolyTime_of_ptime (.const 1) ptree_ext (PTime.var.headD (.const _)), fun O solves => funext fun x => ?_⟩
  by_cases mem : x ∈ L
  · exact (solves.1 x mem).trans (boolIndicator_eq_true.2 mem).symm
  · exact (solves.2 x mem).trans (boolIndicator_eq_false.2 mem).symm

theorem MA_subset : MA ⊆ PLoose prMA := fun _ h => mem_PLoose h

/-- Given the time to list all witnesses and all coins, one can count. -/
theorem pdec_yes {α : Type} {e : α → Tree} {V : α → Verifier} (hV : PTime e V) (witnesses : Listed e fun a => Str (V a).1)
    (coins : Listed e fun a => Str (V a).2.1) : PDec e fun a => V a ∈ circuitProblem.yes := by
  have count : PDec e fun a => ∃ τ : Str (V a).1, 2 * Fintype.card (Str (V a).2.1) ≤
      (Finset.univ.filter fun r : Str (V a).2.1 => (V a).2.2.run (Sum.elim τ r) () = 1).card * 3 := by ptime
  refine count.congr fun a => ?_
  change (∃ τ, 2 / 3 ≤ (V a).accept τ) ↔ _
  refine exists_congr fun τ => ?_
  rw [Verifier.accept, pr_unif, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast Iff.rfl

/-- In exponential time one can try all witnesses and all coins. So the promise hides no advice. -/
theorem PLoose_subset_EXP : PLoose prMA ⊆ EXP := fun L h => by
  classical
  obtain ⟨M, hM, run⟩ := inFP_iff_circuits.1 h
  obtain ⟨b, hb, le⟩ := exists_bound_on_lists (fun x l => (M.query x l).1 + (M.query x l).2.1)
    ((ptime_query hM).sigmaFst.addNat (ptime_query hM).sigmaSnd.sigmaFst) hM.rounds.ptime
  obtain ⟨c, hc⟩ := PBound.le_poly_length (x := id) hb.pbound
  let e := paddedBy fun x : List Bool => 2 ^ x.length ^ c
  have input : PTime e fun x => x := .paddedBy_self
  let Small (p : Σ _ : List Bool, Verifier) := p.2.1 + p.2.2.1 ≤ b p.1
  have cube {n : {p // Small p} → ℕ} (hn : PTime (sub (ext e fun _ => Verifier) Small) n) (le : ∀ p, n p ≤ b p.1.1) :
      Listed (sub (ext e fun _ => Verifier) Small) fun p => Str (n p) :=
    .cube hn (((PTime.paddedBy_bound _).weaken.restrict.pbound.mul (.const (2 ^ c))).of_le fun p =>
      (Nat.pow_le_pow_right two_pos ((le p).trans (hc _))).trans_eq (Nat.pow_add ..))
  have witnesses := cube (n := fun p => p.1.2.1) (by ptime) fun p => (Nat.le_add_right _ _).trans p.2
  have coins := cube (n := fun p => p.1.2.2.1) (by ptime) fun p => (Nat.le_add_left _ _).trans p.2
  have count := pdec_yes (V := fun p : {p // Small p} => p.1.2) (PTime.var (e := e) (ι := fun _ => Verifier)).restrict
    witnesses coins
  let O (x : List Bool) (V : Verifier) := decide (∃ _ : Small ⟨x, V⟩, V ∈ circuitProblem.yes)
  have same (x n) (hn : n ≤ M.rounds x) : M.answers circuitProblem.yes.boolIndicator x n = M.answers (O x) x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have small := le x (M.answers (O x) x n) (by rw [M.length_answers]; omega)
      rw [OracleAlgorithm.answers, OracleAlgorithm.answers, ih (by omega)]
      exact congrArg (_ ++ [·]) (decide_eq_decide.2 ⟨fun h => ⟨small, h⟩, fun h => h.2⟩)
  refine mem_EXP_iff.2 ⟨c, ((hM.oTime (O := O) input).ptime
    (.decide (PDec.dand (.leNat (by ptime) (hb.pull _ input).weaken) count))).congr fun x => ?_⟩
  exact (congrFun (run _ (solvedBy_yes _)) x).symm.trans (congrArg (M.output x) (same x _ le_rfl))

end RangeAvoidance
