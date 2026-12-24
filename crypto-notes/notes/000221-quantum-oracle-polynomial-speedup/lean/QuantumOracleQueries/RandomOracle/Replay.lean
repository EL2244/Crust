import QuantumOracleQueries.Definitions.ClassicalQueries
import QuantumOracleQueries.RandomOracle.BoundedError

/-!
# An efficient algorithm with classical queries is an ordinary oracle machine

A `ClassicalQueryAlgorithm` tosses fresh coins in every round. If it runs in probabilistic polynomial time, then all these
coins can be tossed in advance, after which it is a deterministic polynomial-time machine with an oracle.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Cryptography

section Replay
variable {X Y Ω Out : Type} (next : List (X × Y) → Ω → X) (H : X → Y)

/-- The queries and answers, as a function of the coins of the rounds. The coins of the latest round come first. -/
def replay : List Ω → List (X × Y)
  | [] => []
  | ω :: earlier => replay earlier ++ [(next (replay earlier) ω, H (next (replay earlier) ω))]

@[simp] theorem length_replay (coins : List Ω) : (replay next H coins).length = coins.length := by
  induction coins <;> simp [replay, *]

/-- Replaying random coins gives the view of the algorithm. -/
theorem view_eq_law_replay [Finite Ω] [Nonempty Ω] {B : ClassicalQueryAlgorithm X Y Out}
    (drawn : ∀ ρ, ρ.length ≤ B.queries → B.next ρ = law (next ρ)) :
    ∀ j ≤ B.queries, B.view H j = law fun coins : Fin j → Ω => replay next H (List.ofFn coins)
  | 0, _ => by simp [ClassicalQueryAlgorithm.view, replay]
  | j + 1, hj => by
    rw [ClassicalQueryAlgorithm.view, view_eq_law_replay drawn j (Nat.le_of_lt hj), law_finCons]
    ext φ
    simp only [Law.ex_bind, ex_law, Law.ex_map]
    rw [Law.ex_comm (unif Ω)]
    refine Law.ex_congr _ fun coins => ?_
    rw [drawn _ (by simpa using Nat.le_of_lt hj)]
    simp [replay]

end Replay

variable {α : Type} {e : α → Tree} {X Y Ω : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Ω a)]

/-- The view can be replayed in polynomial time with any oracle from which `H` can be computed. -/
theorem oTime_replay {next : ∀ a, List (X a × Y a) → Ω a → X a} {H : ∀ a, X a → Y a} {coins : ∀ a, List (Ω a)}
    {oracle : List Bool → Bool} (short : Bounded e fun a => X a × Y a) (hcoins : PTime e coins)
    (hnext : PTime (ext (ext e fun a => List (X a × Y a)) fun p => Ω p.1) fun p => next p.1.1 p.1.2 p.2)
    (hH : OTime (ext e X) (fun p => H p.1 p.2) fun _ => oracle) :
    OTime e (fun a => replay (next a) (H a) (coins a).reverse) fun _ => oracle := by
  obtain ⟨b, hb, small⟩ := short.list hcoins.length.pbound
  let view (a : α) (j : ℕ) := replay (next a) (H a) ((coins a).take j).reverse
  refine (OTime.trajectory (σ := view) hcoins.length PTime.nil hb (fun a j _ => small a ⟨view a j, by simp [view]⟩) ?_).congr
    fun a => by simp [view]
  have round : OTime (ext (ext e fun a => Fin (coins a).length) fun p => List (X p.1 × Y p.1))
      (fun p => H p.1.1 (next p.1.1 p.2 (coins p.1.1)[p.1.2.val])) fun _ => oracle :=
    hH⟪fun p => ⟨p.1.1, next p.1.1 p.2 (coins p.1.1)[p.1.2.val]⟩⟫
  refine ((round.apply fun p y => p.2 ++ [(next p.1.1 p.2 (coins p.1.1)[p.1.2.val], y)]).pull
    (fun p : Σ a, Fin (coins a).length => ⟨p, view p.1 p.2⟩) .self).congr fun p => ?_
  simp only [view, List.take_succ_eq_append_getElem p.2.2, List.reverse_append]
  rfl

/-- One number of coins serves for all views with at most `Q a` entries. -/
theorem exists_common_coins {μ : ∀ a, List (X a) → Law (Y a)} {Q : α → ℕ}
    (h : PSample (ext e fun a => List (X a)) fun p => μ p.1 p.2) (short : Bounded e X) (hQ : PTime e Q) :
    ∃ (r : α → ℕ) (draw : ∀ a, List (X a) → Str (r a) → Y a), PTime e r ∧
      PTime (ext (ext e fun a => List (X a)) fun p => Str (r p.1)) (fun p => draw p.1.1 p.1.2 p.2) ∧
      ∀ a ρ, ρ.length ≤ Q a → μ a ρ = law (draw a ρ) := by
  have restricted : PSample (ext e fun a => {ρ : List (X a) // ρ.length ≤ Q a}) fun p => μ p.1 p.2.1 :=
    h⟪fun p => ⟨p.1, p.2.1⟩⟫
  obtain ⟨r, draw, hr, hdraw, drawn⟩ :=
    PSample.common (f := fun a (ρ : {ρ : List (X a) // ρ.length ≤ Q a}) => μ a ρ.1) restricted (short.list hQ.pbound)
  let cut (a : α) (ρ : List (X a)) : {ρ : List (X a) // ρ.length ≤ Q a} := ⟨ρ.take (Q a), List.length_take_le _ _⟩
  have hcut : PTime (ext e fun a => List (X a)) fun p => cut p.1 p.2 :=
    show PTime (ext e fun a => List (X a)) fun p => p.2.take (Q p.1) by ptime
  exact ⟨r, fun a ρ => draw a (cut a ρ), hr, by ptime,
    fun a ρ hρ => (congrArg _ (List.take_of_length_le hρ).symm).trans (drawn a (cut a ρ))⟩

/-- **An algorithm in probabilistic polynomial time is a probabilistic oracle machine,** if its table `H x` can be computed from
the oracle. -/
theorem InProbabilisticPolyTime.acceptsWithCoins {n m : List Bool → ℕ} {H : ∀ x, Oracle (n x) (m x)} {O : Lang}
    {B : ∀ x, ClassicalQueryAlgorithm (BitString (n x)) (BitString (m x)) Bool} (hB : InProbabilisticPolyTime B)
    (hH : OTime (ext enc fun x => BitString (n x)) (fun p => H p.1 p.2) fun _ => O.boolIndicator) :
    AcceptsWithCoins (PWith {O}) fun x => ((B x).run (H x)).pr (· = true) := by
  have hn : PTime enc n := hB.sizes.ptime.fst
  have hm : PTime enc m := hB.sizes.ptime.snd.fst
  have hQ : PTime enc fun x => (B x).queries := hB.sizes.ptime.snd.snd
  obtain ⟨r, next, hr, hnext, next_drawn⟩ := exists_common_coins (μ := fun x => (B x).next) (ppt_iff.1 hB.next) (by ptime) hQ
  obtain ⟨s, output, hs, houtput, output_drawn⟩ :=
    exists_common_coins (μ := fun x => (B x).output) (ppt_iff.1 hB.output) (by ptime) hQ
  -- All the coins: a string for each round, and one for the output.
  have toss : PSample enc fun x => (unif (Fin (B x).queries → Str (r x))).prod (unif (Str (s x))) := by ptime
  have view := oTime_replay (e := ext enc fun x => (Fin (B x).queries → Str (r x)) × Str (s x)) (oracle := O.boolIndicator)
    (next := fun p => next p.1) (H := fun p => H p.1) (coins := fun p => (List.ofFn p.2.1).reverse)
    (by ptime) (by ptime) (by ptime) hH⟪fun p => ⟨p.1.1, p.2⟩⟫
  simp only [List.reverse_reverse] at view
  refine (AcceptsWithCoins.of_sample
    (test := fun x coins => output x (replay (next x) (H x) (List.ofFn coins.1)) coins.2 = true) toss
    (pIn_of_oTime (view.apply fun p ρ => output p.1 ρ p.2.2))).congr fun x => ?_
  rw [ClassicalQueryAlgorithm.run, view_eq_law_replay (next x) (H x) (next_drawn x) _ le_rfl, Law.pr_prod, law_bind, Law.pr_bind]
  exact Law.ex_congr _ fun coins => by rw [output_drawn x _ (by simp), pr_law]

end QuantumOracleQueries
