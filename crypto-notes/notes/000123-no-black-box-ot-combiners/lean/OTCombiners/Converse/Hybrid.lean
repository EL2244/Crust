import OTCombiners.Converse.Simulation
/-!
# The hybrid argument

Suppose that the runs in `T` protect the other party against `p`. An adversary that guesses the hidden bit notices when
the hidden bits of these runs are flipped. So it notices a flip in one of them. The reduction plays the other runs
itself, puts its own view in the place of that one, and calls the adversary once.
-/
noncomputable section
namespace OTCombiners.Converse
open Complexity

variable {m K κ : ℕ} {X Y : Type} {s : Shape} {candidates : Fin m → OT s} {Z : RandomAdversary} {z : View → Bool}

/-- With the help of `Z`, one of the reductions in `ℛ` breaks the candidate `j` as the party `p`. -/
def BrokenAs (ℛ : Set (UniformReduction (Call m ⊕ View))) (candidates : Fin m → OT s) (Z : RandomAdversary)
    (j : Fin m) (p : Party) : Prop :=
  ∃ R ∈ ℛ, (candidates j).BrokenOnAverage p (R.run candidates Z)

theorem BrokenAs.mem_brokenBy {ℛ} {j : Fin m} {p : Party} (h : BrokenAs ℛ candidates Z j p) :
    j ∈ brokenBy ℛ candidates Z := by
  simpa only [brokenBy, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨p, h⟩

/-! ## One run -/

theorem pr_eq_not {Ω : Type} (μ : Law Ω) (f g : Ω → Bool) :
    μ.pr (fun ω => f ω = !g ω) = 1 - μ.pr fun ω => f ω = g ω := by
  simp only [← Law.pr_not, Bool.eq_not]

theorem pr_hiddenFrom (n : ℕ) (p : Party) (b : Bool) :
    (unif (Inputs n)).pr (fun e => (transfer e).hiddenFrom p = b) = 1 / 2 := by
  let flip (e : Inputs n) : Inputs n := ((((transfer e).flip p).1, e.1.2), (((transfer e).flip p).2, e.2.2))
  have flips (e) : transfer (flip e) = (transfer e).flip p := rfl
  have involutive : Function.Involutive flip := fun e =>
    congrArg (fun x : Transfer => ((x.1, e.1.2), (x.2, e.2.2))) ((transfer e).flip_flip p)
  have := pr_unif_comp (law_bijective involutive.bijective) fun e => (transfer e).hiddenFrom p = b
  simp only [flips, Transfer.hiddenFrom_flip, Bool.not_eq_eq_eq_not, pr_eq_not] at this
  linarith

/-- A test `E` that tells two inputs apart gives a guess of the bit in which they differ. -/
theorem advantage_of_test (P : OT s) (p : Party) (y : Transfer) {guess : View → Bool} (E : Inputs (s.tape κ) → Prop)
    [DecidablePred E] (h : ∀ e, guess (P.view κ p e) =
      if (transfer e).knownTo p = y.knownTo p ∧ E e then y.hiddenFrom p else !y.hiddenFrom p) :
    P.advantage p guess κ =
      (unif _).pr (fun e => transfer e = y ∧ E e) - (unif _).pr fun e => transfer e = y.flip p ∧ E e := by
  rw [OT.advantage, ← pr_hiddenFrom (s.tape κ) p !y.hiddenFrom p]
  simp only [h, hiddenFrom_eq, Transfer.eq_iff p, Transfer.knownTo_flip, Transfer.hiddenFrom_flip]
  simp only [Law.pr_eq, ← Law.ex_sub]
  refine Law.ex_congr _ fun e => ?_
  by_cases same : (transfer e).knownTo p = y.knownTo p <;> by_cases passes : E e <;>
    cases (transfer e).hiddenFrom p <;> cases y.hiddenFrom p <;> simp [same, passes]

/-! ## All runs -/

namespace Scheme
variable (S : Scheme m K X Y) [Fintype X] [Fintype Y]

section
variable (candidates Z z) (p : Party) (input : Bitstring) (spare : Fin K → Bool) (last : X × Y) (b : Bool)

/-- The probability that the runs have the inputs `y` and that `z` says `b`, when it is shown the views of these runs
with a fixed request and reply. -/
def prSays (y : Fin K → Transfer) (κ : ℕ) : ℝ :=
  (unif (Fin K → Inputs (s.tape κ))).pr fun e => (fun r => transfer (e r)) = y ∧
    z (S.assemble s κ input spare last (S.views candidates p e) (rounds s κ + 2)) = b

/-- `Z` notices a flip in the run `r`. -/
def Notices (y : Fin K → Transfer) (r : Fin K) : Prop :=
  NonNegligible fun κ => (Z κ).ex fun z => S.prSays candidates z p input spare last b y κ -
    S.prSays candidates z p input spare last b (Function.update y r ((y r).flip (role (S.reversed r) p))) κ

/-- The other runs have the inputs `y`, and `z` says `b` when the view `v` is put in the place of the run `r`. -/
def Passes (y : Fin K → Transfer) (r : Fin K) (κ : ℕ) (others : Fin K → Inputs (s.tape κ)) (v : View) : Prop :=
  (∀ r' ≠ r, transfer (others r') = y r') ∧
    z (S.assemble s κ input spare last (Function.update (S.views candidates p others) r v) (rounds s κ + 2)) = b

theorem prSays_update (y : Fin K → Transfer) (r : Fin K) (x : Transfer) :
    S.prSays candidates z p input spare last b (Function.update y r x) κ = (unif _).ex fun others =>
      (unif _).pr fun e => transfer e = x ∧ S.Passes candidates z p input spare last b y r κ others
        ((candidates (S.candidate r)).view κ (role (S.reversed r) p) e) := by
  rw [prSays, unif_pi, Law.pr_pi_update _ r]
  refine Law.ex_congr _ fun others => Law.pr_congr _ fun e => ?_
  have views := funext (Function.apply_update
    (fun r => (candidates (S.candidate r)).view κ (role (S.reversed r) p)) others r e)
  have inputs : (fun r' => transfer (Function.update others r e r')) = Function.update y r x ↔
      transfer e = x ∧ ∀ r' ≠ r, transfer (others r') = y r' := by
    simp +contextual [Function.eq_update_iff]
  rw [inputs, Passes, and_assoc]
  unfold Scheme.views
  rw [views]

open Classical in
/-- **The reduction.** It plays the other runs, asks for its own output, and calls `Z` on the view that it builds. One
algorithm serves for all candidates and adversaries. -/
theorem exists_reduction (hs : s.IsPolyTime) (y : Fin K → Transfer) (r : Fin K) :
    ∃ R : UniformReduction (Call m ⊕ View), ∀ (candidates : Fin m → OT s) (Z : RandomAdversary),
      (candidates (S.candidate r)).IsCorrect → S.Notices candidates Z p input spare last b y r →
        (candidates (S.candidate r)).BrokenOnAverage (role (S.reversed r) p) (R.run candidates Z) := by
  let q := role (S.reversed r) p
  let A := ((Fin m → OT s) × (View → Bool)) × Bitstring × View
  let others (a : A) : Fin K → Inputs (s.tape a.2.2.κ) := draw _ a.2.1
  have whole : PTime (fun a : A => enc a.2) fun a => a.2 := PTree.self
  have coins : PTime (fun a : A => enc a.2) fun a => a.2.1 := whole.fst
  have own : PTime (fun a : A => enc a.2) fun a => a.2.2 := whole.snd
  have level : PTime (fun a : A => enc a.2) fun a => a.2.2.κ := by polytime
  have views : OTime (fun a : A => enc a.2) (fun a => S.views a.1.1 p (others a))
      fun a => Sum.elim (call a.1.1) fun v => [a.1.2 v] :=
    oTime_pi fun r' => oTime_view (candidates := fun a : A => a.1.1) hs _ _ r' level coins
  let build (x : (Fin K → View) × View) : View :=
    S.assemble s x.2.κ input spare last (Function.update x.1 r x.2) (rounds s x.2.κ + 2)
  have built : PTime (ext (fun a : A => enc a.2) fun _ => Fin K → View) fun x => build (x.2, x.1.2.2) :=
    (S.polyTime_assemble hs input spare last r).ptime.pull (fun x : Σ _ : A, Fin K → View => (x.2, x.1.2.2))
      (PTime.var.pair own.weaken)
  have answer := views.bind (fun a l => [a.1.2 (build (l, a.2.2))])
    (oTime_adversary (candidates := fun x : Σ _ : A, Fin K → View => x.1.1.1) (Z := fun x => x.1.1.2) built)
  have inputs : PDec (fun a : A => enc a.2) fun a => ∀ r' ≠ r, transfer (others a r') = y r' := by
    have := hs.tape
    have := polyTime_of_finite y
    dsimp only [others, transfer, draw, Inputs.bit, Inputs.choice]
    polytime
  have guess := ((oTime_output (candidates := fun a : A => a.1.1) (S.candidate r) own).pair answer).apply
    (fun a x => if firstTwo (a.2.2.input ++ x.1) = (y r).knownTo q ∧
        (∀ r' ≠ r, transfer (others a r') = y r') ∧ x.2 = [b] then (y r).hiddenFrom q else !(y r).hiddenFrom q)
    (by
      have := inputs.weaken (ι := fun _ => Bitstring × Bitstring)
      have := own.weaken (ι := fun _ => Bitstring × Bitstring)
      polytime)
  obtain ⟨M, fast, run, -⟩ := guess.exists_algorithm_of_short (.inr default) false
    ((Bounded.const Bool).psize_list (.const 1))
  refine ⟨⟨M, fun κ => K * (2 * s.tape κ + 3), fast, by have := hs.tape; polytime⟩,
    fun candidates Z correct gap => NonNegligible.of_le gap fun κ _ => le_of_eq (Law.ex_congr _ fun z => ?_)⟩
  have first := S.prSays_update candidates z p input spare last b (κ := κ) y r (y r)
  rw [Function.update_eq_self] at first
  rw [first, prSays_update, ← Law.ex_sub, ← ex_unif_comp (law_bijective draw_bijective)]
  refine Law.ex_congr _ fun coins => ?_
  rw [Law.ex_pure, correct κ, add_zero]
  refine (advantage_of_test _ q (y r) _ fun e => (run ((candidates, z), List.ofFn coins, _)).trans ?_).symm
  rw [← known_view correct]
  refine if_congr ?_ rfl rfl
  dsimp only [others, known, call, Passes, q]
  cases role (S.reversed r) p <;> simp only [List.cons.injEq, and_true] <;> rfl

variable {candidates Z p input spare last b}

/-- Flip the runs of `T` one at a time. -/
theorem notices_of_flip {y : Fin K → Transfer} {T : Finset (Fin K)}
    (gap : NonNegligible fun κ => (Z κ).ex fun z =>
      S.prSays candidates z p input spare last b y κ - S.prSays candidates z p input spare last b (S.flip p T y) κ) :
    ∃ r ∈ T, ∃ y, S.Notices candidates Z p input spare last b y r := by
  induction T using Finset.induction with
  | empty => exact (NonNegligible.not_zero (gap.of_le fun κ _ => Law.ex_le_const _ fun _ => (sub_self _).le)).elim
  | insert r T fresh ih =>
    have next : S.flip p (insert r T) y =
        Function.update (S.flip p T y) r ((S.flip p T y r).flip (role (S.reversed r) p)) := by
      simp +contextual [Function.eq_update_iff, flip, fresh]
    rw [next] at gap
    rcases (gap.of_le fun κ _ => ((Law.ex_add _ _ _).symm.trans (Law.ex_congr _ fun z =>
      sub_add_sub_cancel _ (S.prSays candidates z p input spare last b (S.flip p T y) κ) _)).ge).of_add with h | h
    · exact (ih h).imp fun _ => And.imp_left Finset.mem_insert_of_mem
    · exact ⟨r, Finset.mem_insert_self r T, _, h⟩

end

variable [Nonempty X] [Nonempty Y] (correct : ∀ j, (candidates j).IsCorrect) {p : Party} {T : Finset (Fin K)}
include correct

theorem pr_eq_sum_prSays (b : Transfer → Bool) :
    (unif _).pr (fun E => z ((S.protocol s (call candidates)).view κ p E) = b (transfer E)) =
      (unif Transfer).ex fun x => (unif (Fin K → Bool)).ex fun spare =>
        ∑ y, S.prSays candidates z p (x.input p) spare (S.messages x y) (b x) y κ := by
  rw [← pr_unif_comp (law_bijective (S.inputs_bijective candidates))]
  simp only [pr_unif_prod (Ξ := Transfer), pr_unif_prod (Ξ := Fin K → Bool), S.view_inputs _ _ _ correct]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun spare => ?_
  rw [Law.pr_eq_sum_fiber _ _ fun e r => transfer (e r)]
  exact Finset.sum_congr rfl fun y _ => Law.pr_congr _ fun e => and_congr_right fun same => same ▸ Iff.rfl

/-- The flips turn an execution in which `z` is wrong into one in which the same answer is right. -/
theorem advantage_eq (protects : S.Protects p T) :
    2 * (S.protocol s (call candidates)).advantage p z κ =
      (unif Transfer).ex fun x => (unif (Fin K → Bool)).ex fun spare => ∑ y,
        (S.prSays candidates z p (x.input p) spare (S.messages x y) (x.hiddenFrom p) y κ -
          S.prSays candidates z p (x.input p) spare (S.messages x y) (x.hiddenFrom p) (S.flip p T y) κ) := by
  have right := S.pr_eq_sum_prSays (κ := κ) (z := z) (p := p) correct (·.hiddenFrom p)
  have wrong := S.pr_eq_sum_prSays (κ := κ) (z := z) (p := p) correct (!·.hiddenFrom p)
  have flips : Function.Involutive (Transfer.flip · p) := fun x => x.flip_flip p
  rw [pr_eq_not, ← ex_unif_comp (law_bijective flips.bijective)] at wrong
  conv at wrong => enter [2, 2, x, 2, spare]; rw [← (S.flip_involutive p T).bijective.sum_comp]
  simp only [protects _ _, Transfer.input_flip, Transfer.hiddenFrom_flip, Bool.not_not] at wrong
  simp only [Finset.sum_sub_distrib, Law.ex_sub, ← right, ← wrong, OT.advantage, hiddenFrom_eq]
  ring

omit correct in
/-- **An attack on the combined protocol gives an attack on one of the runs that protect against it,** by one of
finitely many reductions. -/
theorem exists_reductions (hs : s.IsPolyTime) (h : S.IsCorrect) :
    ∃ ℛ : Set (UniformReduction (Call m ⊕ View)), ℛ.Finite ∧ ∀ (candidates : Fin m → OT s) (Z : RandomAdversary),
      (∀ j, (candidates j).IsCorrect) → ∀ p T, S.Protects p T → (S.protocol s (call candidates)).BrokenOnAverage p Z →
        ∃ r ∈ T, BrokenAs ℛ candidates Z (S.candidate r) (role (S.reversed r) p) := by
  choose R breaks using fun i : Party × Transfer × (Fin K → Bool) × (X × Y) × (Fin K → Transfer) × Fin K =>
    S.exists_reduction i.1 (i.2.1.input i.1) i.2.2.1 i.2.2.2.1 (i.2.1.hiddenFrom i.1) hs i.2.2.2.2.1 i.2.2.2.2.2
  refine ⟨Set.range R, Set.finite_range R, fun candidates Z correct p T protects attack => ?_⟩
  have twice : NonNegligible fun κ => (Z κ).ex fun z => 2 * (S.protocol s (call candidates)).advantage p z κ :=
    NonNegligible.of_le attack fun κ pos => by
      simp only [S.protocol_isCorrect correct h κ, add_zero, Law.ex_const_mul] at pos ⊢
      linarith
  simp only [S.advantage_eq correct protects, Law.ex_comm (Z _), Law.ex_sum (Z _)] at twice
  obtain ⟨x, gap⟩ := twice.of_ex
  obtain ⟨spare, gap⟩ := gap.of_ex
  obtain ⟨y, gap⟩ := gap.of_sum
  obtain ⟨r, mem, y', notices⟩ := S.notices_of_flip gap
  exact ⟨r, mem, _, ⟨(p, x, spare, _, y', r), rfl⟩, breaks _ candidates Z (correct _) notices⟩

end Scheme
end OTCombiners.Converse
