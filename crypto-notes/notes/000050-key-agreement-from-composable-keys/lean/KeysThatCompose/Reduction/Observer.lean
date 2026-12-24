import KeysThatCompose.Background.Advice
import KeysThatCompose.Reduction.Solver

/-!
# An eavesdropper is an observer who sees the marks (Section 4)

At the top of the staircase Alice's bit is committed under masked, marked tuples, in such a way that it would be
perfectly hidden if `n - 3` of the marks were left out. Whoever reads the bit must therefore notice when they are. Her
rate of success is an average over coins that the solver can toss, so it can be measured to any precision from one
tuple: a weaker eavesdropper costs more time, but no more plaintexts.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter Finset

section
variable {n : ℕ} {X Y : Type} [MulAction (Key n) X]

/-- `commit w y a` presents the bit `a` by means of masked copies of the tuples `y i`, and hides it perfectly if `n - 3`
marks are left out. -/
structure CommitsUnderMarks (commit : Tuple n X → Shown n X → F2 → Law Y) : Prop where
  mark : ∀ w y i, ∀ k < i, ∀ a, commit w (Function.update y i (mark k • y i)) a = commit w y a
  key : ∀ w y i (d : Key n), (∀ p : Fin n, p.val < 3 → d p = p) →
    ∀ a, commit w (Function.update y i (d • y i)) a = commit w y a
  hides : ∀ w, ∀ S ⊆ changed w, n - 3 ≤ #S → commit w (markedOutside w S) 1 = commit w (markedOutside w S) 0

namespace Reduction
variable (commit : Tuple n X → Shown n X → F2 → Law Y) (eve : Tuple n X × Y → Law F2)
  (w : Tuple n X) (y : Shown n X)

/-- Commit to a random bit, and accept if Eve reads it. -/
def experiment : Law F2 :=
  (unif F2).bind fun a => ((commit w y a).bind fun c => eve (w, c)).map fun guess => if guess = a then 1 else 0

/-- The probability that Eve reads the bit. -/
def success : ℝ := (experiment commit eve w y).pr (· = 1)

omit [MulAction (Key n) X] in
theorem success_eq : success commit eve w y =
    1 / 2 + (((commit w y 1).bind fun c => eve (w, c)).pr (· = 1) -
      ((commit w y 0).bind fun c => eve (w, c)).pr (· = 1)) / 2 := by
  have zero (guess : F2) : (if guess = 0 then 1 else 0 : F2) = 1 ↔ ¬guess = 1 := by decide +revert
  have one (guess : F2) : (if guess = 1 then 1 else 0 : F2) = 1 ↔ guess = 1 := by decide +revert
  rw [success, experiment, Law.pr_bind, ex_unif_F2, Law.pr_map, Law.pr_map]
  simp only [zero, one, Law.pr_not]
  ring

variable {commit}

theorem isMasked_success (h : CommitsUnderMarks commit) : IsMasked (success commit eve) where
  mark w y i k before := by simp only [success_eq, h.mark w y i k before]
  key w y i d fixes := by simp only [success_eq, h.key w y i d fixes]

/-- Eve sees the marks of every tuple on which she has an advantage. -/
theorem seesMarks_success (h : CommitsUnderMarks commit) {ε : ℝ}
    (reads : 2 * ε ≤
      advantage (fun c => eve (w, c)) (commit w (markedOutside w ∅) 1) (commit w (markedOutside w ∅) 0)) :
    SeesMarks (success commit eve) ε w := fun S subset many => by
  rw [success_eq, success_eq, h.hides w S subset many, sub_self, zero_div, add_sub_add_left_eq_sub, sub_zero, abs_div,
    abs_two, le_div_iff₀' two_pos]
  exact reads

/-- If nearly all tuples are full, and Eve has advantage `1 / S` on nearly all, then she usually sees the marks. -/
theorem usuallySees_success (h : CommitsUnderMarks commit) {μ : Law X} {S : ℕ}
    (full : ((μ.iid (Coordinate n)).pr fun w => ¬Full w) ≤ 1 / (n ^ 3 : ℕ))
    (reads : ((μ.iid (Coordinate n)).pr fun w => advantage (fun c => eve (w, c))
      (commit w (markedOutside w ∅) 1) (commit w (markedOutside w ∅) 0) ≤ 1 / S) ≤ 1 / (n ^ 3 : ℕ)) :
    UsuallySees μ (success commit eve) (1 / (2 * S : ℕ)) where
  masked := isMasked_success eve h
  sees := by
    refine le_trans (Law.pr_le_add _ fun w fails => ?_) ((add_le_add full reads).trans_eq (by push_cast; ring))
    by_contra! good
    exact fails ⟨good.1, seesMarks_success eve w h (le_of_eq_of_le (by push_cast; ring) good.2.le)⟩

end Reduction
end

/-! ## The solver as a circuit -/

namespace Reduction

/-- An observer who runs in polynomial time, and sees the marks with advantage `1 / q`, gives a circuit of polynomial
size that recovers keys. -/
theorem exists_small_solver {α : Type} {e : α → Tree} {n q : α → ℕ} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Bits (X a)]
    [∀ a, Coded (Idx (X a))] [∀ a, MulAction (Key (n a)) (X a)] {μ : ∀ a, Law (X a)}
    {test : ∀ a, Observer (n a) (X a) (Law F2)}
    (hX : PAction e (fun a => Key (n a)) X) (space : PSpace e X) (hn : PTime e n) (hq : PTime e q) (pos : ∀ a, 0 < q a)
    (invariant : ∀ a, Invariant (Key (n a)) (μ a))
    (efficient : PApprox (ext e fun a => Tuple (n a) (X a) × Shown (n a) (X a)) fun p => test p.1 p.2.1 p.2.2) :
    ∃ (size : α → ℕ) (n₀ : ℕ), PBound e size ∧ ∀ a, n₀ ≤ n a →
      UsuallySees (μ a) (fun w y => (test a w y).pr (· = 1)) (1 / q a) →
        ¬ResistsKeyRecovery (Key (n a)) (μ a) (161 * n a) (size a) := by
  obtain ⟨n₀, succeeds⟩ := eventually_atTop.1 markSolver_succeeds
  -- The advice consists of coins for the estimate, and coins for the eight relabelings.
  have short := hX.bounded
  obtain ⟨e₁, estimate, first, hestimate, accurate⟩ := exists_estimate (e := e) (K := fun a => resolution (n a) * q a)
    (test := fun a (p : Tuple (n a) (X a) × _) => test a p.1 p.2) efficient (by ptime) (by ptime)
  have coins (a) (large : n₀ ≤ n a) (sees : UsuallySees (μ a) (fun w y => (test a w y).pr (· = 1)) (1 / q a)) :
      ∃ ρ, 3 / 5 ≤ recoveryRate (μ a) (markSolver (fun w y => estimate a (w, y)) ρ) :=
    succeeds _ large _ _ _ _ (invariant a) (sees.scale (resolution (n a) * q a).cast_nonneg (by simp [(pos a).ne']))
      fun w y => by simpa only [Int.cast_natCast] using accurate a (w, y)
  choose! ρ wins using coins
  obtain ⟨e₂, second, hρ⟩ := exists_advised (e := e₁) (X := fun a => Fin 8 → Key (n a))
    (Bounded.pull (e := e) (β := fun a => Fin 8 → Key (n a)) (by ptime) id first.recover) ρ
  have advised := first.trans second
  have hn : PTime e₂ n := hn.pull id advised.recover
  have space : PSpace e₂ X := space.pull id advised.recover
  have hestimate : PTime (ext e₂ fun a => Tuple (n a) (X a) × Shown (n a) (X a)) fun p => estimate p.1 p.2 :=
    hestimate.pull _ (PTree.ext_map (φ := id) second.recover fun a => Tuple (n a) (X a) × Shown (n a) (X a))
  obtain ⟨size, bound, circ⟩ := advised.pcirc <| PCirc.of_ptime
    (f := fun a => markSolver (fun w y => estimate a (w, y)) (ρ a))
    (ptime_markSolver (estimate := fun a w y => estimate a (w, y)) (hX.pull id advised.recover) hn hρ (by ptime))
  exact ⟨size, n₀, bound, fun a large sees resists => by linarith [resists _ (circ a), wins a large sees]⟩

/-- An eavesdropper against keys of `n` letters, with a bound on her size that is at least `n`. -/
structure Eavesdropper (View : ℕ → Type) [∀ n, Bits (View n)] where
  n : ℕ
  size : ℕ
  guess : View n → Law F2
  letters : 2 ≤ n
  large : n ≤ size
  circ : HasRandomCirc guess size

/-- **An eavesdropper who sees the marks gives a solver,** whose size is polynomial in hers. -/
theorem eavesdropper_recovers_keys {C : ∀ n, Cipher (Key n)} {μ : ∀ n, Law (C n).Block} {Y : ℕ → Type}
    [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))]
    {commit : ∀ n, Tuple n (C n).Block → Shown n (C n).Block → F2 → Law (Y n)}
    (hC : Cipher.IsEfficient C) (invariant : ∀ n, Invariant (Key n) (μ n)) (hY : PSpace enc Y)
    (efficient : PApprox (ext enc fun n => Tuple n (C n).Block × Shown n (C n).Block × F2)
      fun p => commit p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∃ c, ∀ᶠ n in atTop, ∀ S ≥ n, ∀ eve, HasRandomCirc eve S →
      UsuallySees (μ n) (success (commit n) eve) (1 / (2 * S : ℕ)) →
        ¬ResistsKeyRecovery (Key n) (μ n) (161 * n) (S ^ c) := by
  -- One algorithm serves all eavesdroppers. Its input is the size, and the rest is advice.
  let Eve := Eavesdropper fun n => Tuple n (C n).Block × Y n
  obtain ⟨e₁, first, hn⟩ := exists_advised (e := fun E : Eve => enc E.size) (X := fun E => Fin (E.size + 1))
    (Listed.fin (PTime.succ PTree.self)).bounded fun E => ⟨E.n, Nat.lt_succ_of_le E.large⟩
  replace hn : PTime e₁ fun E => E.n := hn
  have blocks := hC.pspace hn
  have commitments := hY.pull _ hn
  obtain ⟨e₂, second, heve⟩ :=
    exists_advised_of_randomCirc (e := e₁) (s := fun E => E.size) first.recover fun E => E.circ
  replace hn : PTime e₂ fun E => E.n := hn.pull id second.recover
  have hsize : PTime e₂ fun E => E.size := (first.trans second).recover
  have heve := heve.approx
  have hcommit : PApprox (ext e₂ fun E => Tuple E.n (C E.n).Block × Shown E.n (C E.n).Block × F2)
      fun p => commit p.1.n p.2.1 p.2.2.1 p.2.2.2 :=
    efficient.pull _ (PTree.ext_map hn fun n => Tuple n (C n).Block × Shown n (C n).Block × F2)
  obtain ⟨size, n₀, bound, breaks⟩ := exists_small_solver (e := e₂) (q := fun E => 2 * E.size)
    (test := fun E => experiment (commit E.n) E.guess) (hC.paction hn) (hC.pspace hn) hn (by ptime)
    (fun E => by linarith [E.letters, E.large]) (fun E => invariant E.n) (by unfold experiment; ptime)
  obtain ⟨c, small⟩ := (bound.pull_of_size id (first.trans second).short).exists_le_pow fun E => E.letters.trans E.large
  refine ⟨c, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 2] with n large two S le eve circ sees resists
  let E : Eve := ⟨n, S, eve, two, le, circ⟩
  exact breaks E large sees fun A hA => resists A (hA.mono (small E))

end Reduction
end KeysThatCompose
