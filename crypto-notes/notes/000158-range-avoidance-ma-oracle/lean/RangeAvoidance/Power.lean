import RangeAvoidance.MainTheorem
import RangeAvoidance.Power.Generator
import RangeAvoidance.Power.Universal

/-!
# The power of the oracle (Corollary 5.1)

A solution of range avoidance gives Arthur a short list of pseudorandom coins, and then one question about satisfiability
settles a Merlin–Arthur question. This singles out one consistent oracle. By Theorem 1.1 that oracle is itself in
`P ^ prMA`.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

instance : Nonempty Instance := ⟨⟨0, default⟩⟩

variable {f : Instance → List F2}

/-- A solution of range avoidance turns a verifier into a question about satisfiability. -/
theorem exists_translation : ∃ (G : Verifier → Instance) (C : Verifier → List F2 → Σ n, Netlist (Fin n) Unit), PTime enc G ∧
    PTime (ext (enc : Verifier → Tree) fun _ => List F2) (fun p => C p.1 p.2) ∧
      ∀ f, SolvesAvoidance f → circuitProblem.SolvedBy fun V => CircuitSAT.boolIndicator (C V (f (G V))) := by
  -- Arthur gets a spare coin, so that the list has a column.
  let D (V : Verifier) (τ : Str V.1) (r : Str (V.2.1 + 1)) := V.2.2.run (Sum.elim τ fun i => r i.castSucc) ()
  have hD : PTime (ext enc fun V : Verifier => Str V.1 × Str (V.2.1 + 1)) fun p => D p.1 p.2.1 p.2.2 := by
    dsimp only [D]; ptime
  have accept (V : Verifier) (τ) : (unif (Str (V.2.1 + 1))).pr (D V τ · = 1) = V.accept τ :=
    pr_unif_comp (law_restrict (Ω := F2) (e := Fin.castSucc) fun _ _ => Fin.castSucc_inj.1)
      fun r => V.2.2.run (Sum.elim τ r) () = 1
  clear_value D
  obtain ⟨G, M, coins, hG, hM, hcoins, fools⟩ := exists_generator (by ptime) (by ptime) hD
  -- This circuit asks for a witness that is accepted on half of the list.
  obtain ⟨C, hC, run⟩ := PTime.exists_netlist (e := ext (enc : Verifier → Tree) fun _ => List F2) (ι := fun p => Fin p.1.1)
    (κ := fun _ => Unit)
    (f := fun p τ _ => F2.ofBool (decide (M p.1 ≤ 2 * hammingNorm fun k => D p.1 τ (coins p.1 p.2 k)))) (by ptime)
  have sat (V : Verifier) (y) : ⟨V.1, C ⟨V, y⟩⟩ ∈ CircuitSAT ↔
      ∃ τ, (M V : ℝ) ≤ 2 * hammingNorm fun k => D V τ (coins V y k) := exists_congr fun τ => by
    rw [run ⟨V, y⟩, F2.ofBool_eq_one, decide_eq_true_iff, ← Nat.cast_le (α := ℝ)]
    push_cast
    rfl
  have pos (V) : (0 : ℝ) < M V := Nat.cast_pos.2 (fools V).1
  refine ⟨G, fun V y => ⟨V.1, C ⟨V, y⟩⟩, hG, by ptime, fun f hf => ?_⟩
  have close (V : Verifier) (τ) := abs_le.1 (accept V τ ▸ (fools V).2 _ (hf (G V)) τ)
  exact ⟨fun V ⟨τ, yes⟩ => boolIndicator_eq_true.2 ((sat V _).2 ⟨τ, by nlinarith [(close V τ).1, pos V]⟩),
    fun V no => boolIndicator_eq_false.2 fun h => let ⟨τ, _⟩ := (sat V _).1 h; by nlinarith [(close V τ).2, pos V, no τ]⟩

/-- So one procedure computes a consistent oracle from satisfiability and any solution. -/
theorem exists_consistent_for_all {Ω : Type} {f : Ω → Instance → List F2} (hf : ∀ ω, SolvesAvoidance (f ω)) :
    ∃ O : Ω → {O // circuitProblem.SolvedBy O}, OTime (fun p : Verifier × Ω => enc p.1) (fun p => consistent (O p.2) p.1)
      fun p => Sum.map CircuitSAT.boolIndicator (f p.2) := by
  obtain ⟨G, C, hG, hC, right⟩ := exists_translation
  refine ⟨fun ω => ⟨_, right _ (hf ω)⟩, ?_⟩
  have asked : PTime (fun p : Verifier × Ω => enc p.1) fun p => G p.1 := hG.pull Prod.fst .self
  have short : PSize (fun p : Verifier × Ω => enc p.1) fun p => f p.2 (G p.1) :=
    (Bounded.const F2).psize_list (asked.sigmaFst.succ.pbound.of_le fun p => (hf p.2 (G p.1)).1.le)
  have solution : OTime (fun p : Verifier × Ω => enc p.1) (fun p => f p.2 (G p.1))
      fun p => Sum.map CircuitSAT.boolIndicator (f p.2) :=
    (OTime.ask_of_short (O := fun p : Verifier × Ω => Sum.map CircuitSAT.boolIndicator (f p.2)) (q := fun p => .inr (G p.1))
      asked.inr (((PBound.const 3).add short).add (.const 1))).apply fun _ y => y.getRight?.getD []
  have circuit : PTime (ext (fun p : Verifier × Ω => enc p.1) fun _ => List F2) fun p => C p.1.1 p.2 :=
    hC.pull (fun p : Σ _ : Verifier × Ω, List F2 => ⟨p.1.1, p.2⟩) .self
  exact solution.bind (fun p y => CircuitSAT.boolIndicator (C p.1 y)) <|
    (OTime.ask_of_short (O := fun p : Σ _ : Verifier × Ω, List F2 => Sum.map CircuitSAT.boolIndicator (f p.1.2))
      (q := fun p => .inl (C p.1.1 p.2)) circuit.inl
      (((PBound.const 1).add ((Bounded.const Bool).psize _)).add (.const 1))).apply fun _ y => y.getLeft?.getD false

/-- The case of one solution. -/
theorem exists_consistent (hf : SolvesAvoidance f) :
    ∃ O, PolyTimeWith (Sum.map CircuitSAT.boolIndicator f) (consistent O) :=
  let ⟨O, hO⟩ := exists_consistent_for_all (f := fun _ : Unit => f) fun _ => hf
  ⟨O (), (hO.pull (fun V => (V, ())) .self).polyTimeWith⟩

/-- **Corollary 5.1(a).** -/
theorem same_power : SamePower := fun f hf =>
  have subset : PLoose prMA ⊆ PSatAnd f := fun _ h =>
    let ⟨O, hO⟩ := exists_consistent hf
    ((simulates_of_polyTimeWith hO).trans ((InFP.simulates h).polyTimeWith O)).polyTimeWith ()
  ⟨subset, fun h => Set.Subset.antisymm (fun _ hL => ((simulates_sat.sumMap h.simulates).trans hL).inFP) subset⟩

/-- **Section 5.1.** -/
theorem one_reduction : OneReduction := by
  refine Set.Subset.antisymm (fun L ⟨M, hM, run⟩ => ?_) fun L h => ?_
  · obtain ⟨f, hf, computes⟩ := main_theorem
    have both := simulates_sat.sumMap computes.simulates
    have short : PSize enc (Sum.map CircuitSAT.boolIndicator f) :=
      PBound.pull both.size (fun q => (q, ⟨_, solvedBy_yes _⟩)) .self
    exact (both.trans (run f hf ▸ polyTimeWith_run hM short)).inFP
  · obtain ⟨O, hO⟩ := exists_consistent_for_all (f := fun f : {f // SolvesAvoidance f} => f.1) fun f => f.2
    obtain ⟨M, hM, run⟩ := inFP_iff_circuits.1 h
    have through := oTime_run (O := fun f => Sum.map CircuitSAT.boolIndicator f.1) (g := fun f => consistent (O f)) hM hO
      (hM.psize_answers (x := Prod.fst) PTree.self)
    obtain ⟨M', hM', run', -⟩ := OTime.exists_algorithm_of_short (x := Prod.fst) through (Sum.inl ⟨0, default⟩) false
      (((PBound.const 1).add ((Bounded.const Bool).psize _)).add (.const 1))
    exact ⟨M', hM', fun f hf => funext fun x => (run' (x, ⟨f, hf⟩)).trans (congrFun (run _ (O ⟨f, hf⟩).2) x)⟩

/-- The pair `(G, i)` with a given code. -/
def readPair (x : List Bool) : Instance × ℕ := (ofPrefix (Instance × ℕ) x).getD (⟨0, default⟩, 0)

/-- On the code of `(G, i)`, the bit `i` of `f G`. -/
def bitOf (f : Instance → List F2) (x : List Bool) : Bool := F2.toBool ((f (readPair x).1).getD (readPair x).2 0)

theorem inFP_bitOf (computes : InFP prMA f) : InFP prMA (bitOf f) := by
  have read : PTime (fun p : List Bool × {O // circuitProblem.SolvedBy O} => enc p.1) fun p => readPair p.1 :=
    (PTime.ofPrefix (β := fun _ => Instance × ℕ) (s := Prod.fst) (by ptime) PTree.self).optionGetD (.const _)
  exact Simulates.inFP <| (computes.simulates.call read.fst Prod.snd).apply
    (fun p y => F2.toBool (y.getD (readPair p.1).2 0)) (PTime.var.getD read.snd.weaken (.const _)).f2ToBool

theorem polyTimeWith_bitOf (hf : SolvesAvoidance f) : PolyTimeWith (bitOf f) f := by
  have entry (G : Instance) (i : ℕ) : F2.ofBool (bitOf f (encode (G, i))) = (f G).getD i 0 := by
    have : readPair (encode (G, i)) = (G, i) := by rw [readPair, ofPrefix_encode, Option.getD_some]
    rw [bitOf, this, F2.ofBool_toBool]
  generalize bitOf f = O at entry
  have code : PTime (ext (enc : Instance → Tree) fun _ => ℕ) fun p => encode (p.1, p.2) := by ptime
  have all : OTime enc (fun G : Instance => (List.range (G.1 + 1)).map fun i => F2.ofBool (O (encode (G, i)))) fun _ => O :=
    OTime.map (by ptime) ((OTime.ask (O := fun _ => O) code).apply fun _ => F2.ofBool)
  refine OTime.polyTimeWith (all.congr fun G => ?_)
  simp only [entry]
  exact List.ext_getElem (by simpa using (hf G).1) fun i hi _ => by simp [hi]

/-- **Corollary 5.1(b).** One direction is part (a). For the other, the bits of the solution form a language in `P ^ prMA`. -/
theorem without_coins : WithoutCoins := by
  constructor
  · rintro ⟨f, hf, S, hS, computes⟩
    refine PNP_subset.antisymm fun L hL => ⟨_, circuitSAT_mem_NP, ?_⟩
    have sat : Simulates (fun _ : Unit => (language CircuitSAT).boolIndicator) CircuitSAT.boolIndicator :=
      (OTime.ask (q := fun p => encode p.1) (PTime.encode (f := Prod.fst) PTree.self)).congr fun _ =>
        Bool.eq_iff_iff.2 (by simp)
    have solution := (sat.trans (hardFor_NP_circuitSAT.oTime (.of_mem hS .self)).polyTimeWith).trans computes
    exact ((sat.sumMap solution).trans ((same_power f hf).1 hL)).polyTimeWith ()
  · intro same
    obtain ⟨f, hf, computes⟩ := main_theorem
    obtain ⟨S, hS, decides⟩ : {x | bitOf f x = true} ∈ PWith NP := by
      rw [same]
      exact show InFP prMA (Set.boolIndicator _) by rw [boolIndicator_setOf]; exact inFP_bitOf computes
    have decides : PolyTimeWith S.boolIndicator (bitOf f) := boolIndicator_setOf (bitOf f) ▸ decides
    exact ⟨f, hf, S, hS, ((simulates_of_polyTimeWith decides).trans (polyTimeWith_bitOf hf)).polyTimeWith ()⟩

/-- **Corollary 5.1(c).** `P ^ prMA` is polynomial time with one particular oracle, and such a class has a complete language. -/
theorem complete_language : CompleteLanguage := by
  obtain ⟨f, hf, computes⟩ := main_theorem
  obtain ⟨O, hO⟩ := exists_consistent hf
  obtain ⟨L, hL, hard⟩ := exists_complete (consistent O)
  exact ⟨L, (((simulates_sat.sumMap computes.simulates).trans hO).trans hL).inFP,
    fun _ h => hard _ ((InFP.simulates h).polyTimeWith O)⟩

end RangeAvoidance
