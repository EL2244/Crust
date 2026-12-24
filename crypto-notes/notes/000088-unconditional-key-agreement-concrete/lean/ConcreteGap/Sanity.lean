import ConcreteGap.Statements
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Basic
import Shared.Probability.Part

/-!
# Checks on the definitions

The model hides nothing from the eavesdropper.
If two runs have the same transcript, then Alice's coins from one and Bob's from the other give a third run, in which
neither party notices a change. So keys that always agree are a function of the transcript.

The examples further down show what the definitions accept and reject.
-/

namespace ConcreteGap
open Complexity

theorem Protocol.key_mixed {k : ℕ} (P : Protocol k) (r : Party → Fin P.coins → F2)
    (same : ∀ X Y, P.transcript (r X) = P.transcript (r Y)) (X : Party) :
    P.key X (fun i => r (P.owner (.inl i)) i) = P.key X (r X) := by
  -- A node that `X` uses is its own or public, so it has the same value in the runs of `X` and of its owner.
  have used {X v} (uses : P.Uses X v) :
      v.elim (r (P.owner v)) (P.circuit.value (r (P.owner v))) = v.elim (r X) (P.circuit.value (r X)) := by
    obtain rfl | rfl := Bool.eq_or_eq_not X (P.owner v)
    exacts [rfl, congrFun (same _ _) ⟨v, uses⟩]
  have gates (g) : P.circuit.value (fun i => r (P.owner (.inl i)) i) g = P.circuit.value (r (P.owner (.inr g))) g := by
    induction h : g.1 using Nat.strong_induction_on generalizing g with | _ n ih => ?_
    rw [Gates.value, Gates.value]
    suffices ∀ w, P.circuit.left g = w ∨ P.circuit.right g = w →
        w.elim (fun i => r (P.owner (.inl i)) i)
          (Sum.elim id fun g' => if g' < g then P.circuit.value (fun i => r (P.owner (.inl i)) i) g' else 0) =
        w.elim (r (P.owner (.inr g))) (Sum.elim id fun g' => if g' < g then P.circuit.value (r (P.owner (.inr g))) g' else 0) from
      congrArg₂ _ (this _ (.inl rfl)) (this _ (.inr rfl))
    rintro (i | c | g') argument
    · exact used (v := .inl i) (.inl ⟨g, rfl, argument⟩)
    · rfl
    · exact if_ctx_congr .rfl
        (fun lt => (ih _ (h ▸ lt) g' rfl).trans (used (v := .inr g') (.inl ⟨g, rfl, argument⟩))) fun _ => rfl
  funext j
  simp only [key, Gates.run]
  rcases out : P.circuit.out (X, j) with i | c | g
  exacts [used (v := .inl i) (.inr ⟨j, out⟩), rfl, (gates g).trans (used (v := .inr g) (.inr ⟨j, out⟩))]

theorem largeCircuitsLearnTheKey : LargeCircuitsLearnTheKey := by
  classical
  intro k P agree
  have determined {r r'} (same : P.transcript r = P.transcript r') : P.key alice r = P.key alice r' := by
    have mixed := P.key_mixed (fun X => if X = alice then r else r') (by rintro (_ | _) (_ | _) <;> simp [same])
    exact (mixed alice).symm.trans ((agree _).trans ((mixed bob).trans (agree r').symm))
  exact ⟨fun τ => P.key alice (Function.invFun P.transcript τ), _, HasCirc.table _,
    fun r => determined (Function.invFun_eq ⟨r, rfl⟩)⟩

/-! ## Protocols that fail -/

namespace Protocol
variable {k S : ℕ} {ε : ℝ}

/-- A key that a circuit computes from the transcript is guessed by that circuit, and recognized with one more gate. -/
theorem insecure_of_learns {P : Protocol k} {eve : (P.PublicNode → F2) → Fin k → F2} (small : HasCirc eve S)
    (learns : ∀ r, eve (P.transcript r) = P.key alice r) (i : Fin k) (hε : ε < 1 / 2) :
    ¬P.Unpredictable S ε ∧ ¬P.Indistinguishable (S + 1) ε := by
  have guess : HasCirc (fun τ => eve τ i) S := IsProj.comp_circ (g := fun x : Fin k → F2 => x i) (by fun_prop) small
  refine ⟨fun secure => ?_, fun secure => ?_⟩
  · have := secure _ guess i
    rw [Law.pr_eq_one _ fun r => congrFun (learns r) i] at this
    linarith
  · have := secure (fun w => eve w.1 i + w.2 i + 1) ((guess.comp_proj IsProj.id.fst).op (fun a b => a + b + 1)
      (IsProj.hasCirc (s := 0) (f := fun w : (P.PublicNode → F2) × (Fin k → F2) => w.2 i) (by fun_prop)))
    have equal (a b : F2) : a + b + 1 = 1 ↔ b = a := by revert a b; decide
    have half (x : F2) : (unif (Fin k → F2)).pr (fun u => u i = x) = 1 / 2 := by
      simpa using pr_eq_of_unif (law_apply (K := fun _ : Fin k => F2) i) x
    simp only [equal, Law.pr_prod, half, Law.ex_const] at this
    rw [Law.pr_eq_one _ fun r => (congrFun (learns r) i).symm] at this
    linarith [le_abs_self (1 - 1 / 2 : ℝ)]

/-- If all coins are public, the eavesdropper runs the gates of the parties. -/
theorem insecure_of_public {P : Protocol k} (shown : ∀ c, P.Uses (!P.owner (.inl c)) (.inl c)) (i : Fin k) (hε : ε < 1 / 2) :
    ¬P.Unpredictable P.gates ε ∧ ¬P.Indistinguishable (P.gates + 1) ε :=
  insecure_of_learns (eve := fun τ i => P.circuit.run (fun c => τ ⟨.inl c, shown c⟩) (alice, i))
    (IsProj.comp_circ (g := fun (x : Party × Fin k → F2) i => x (alice, i)) (by fun_prop)
      (P.circuit.hasCirc_run.comp_proj (f := fun (τ : P.PublicNode → F2) c => τ ⟨.inl c, shown c⟩) (by fun_prop)))
    (fun _ => rfl) i hε

/-- Alice draws the key, and Bob reads it. -/
def sent (k : ℕ) : Protocol k where
  coins := k
  gates := 0
  circuit := ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun o => .inl o.2⟩
  owner _ := alice

/-- The keys agree, and no gate is needed to guess them. -/
theorem sent_fails (i : Fin k) (hε : ε < 1 / 2) :
    (sent k).KeysAgree ∧ ¬(sent k).Unpredictable 0 ε ∧ ¬(sent k).Indistinguishable 1 ε :=
  ⟨fun _ => rfl, insecure_of_public (P := sent k) (fun c => .inr ⟨c, rfl⟩) i hε⟩

/-- Each party draws a bit and keeps it. -/
def silent : Protocol 1 where
  coins := 2
  gates := 0
  circuit := ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun o => .inl (if o.1 then 1 else 0)⟩
  owner := Sum.elim (· = 1) Fin.elim0

/-- No circuit guesses Alice's bit, and the keys need not agree. -/
theorem silent_fails : (∀ S, silent.Unpredictable S 0) ∧ ¬silent.KeysAgree := by
  refine ⟨fun S eve _ i => ?_, fun agree => absurd (congrFun (agree ![0, 1]) 0) (by decide)⟩
  have nothing (r) : silent.transcript r = silent.transcript 0 := by
    funext ⟨v, uses⟩
    revert v
    rintro (c | ⟨_, ⟨⟩⟩) (⟨⟨_, ⟨⟩⟩, _⟩ | ⟨j, out⟩)
    exact absurd out (by revert c j; decide)
  simp only [nothing, eq_comm (a := eve _)]
  exact (pr_eq_of_unif (law_apply (K := fun _ : Fin 2 => F2) 0) _).le.trans (by simp)

end Protocol

/-- A gap needs secrets: a family in which all coins are public has no gap above 1. -/
theorem not_hasGap_of_public {P : ℕ → Protocol 128} (shown : ∀ n c, (P n).Uses (!(P n).owner (.inl c)) (.inl c)) {ρ : ℝ}
    (hρ : 1 < ρ) (n₀ : ℕ) : ¬HasGap P ρ n₀ := fun gap => by
  obtain ⟨small, -, secure⟩ := gap (n₀ + 1) n₀.le_succ
  have few : ((P (n₀ + 1)).gates : ℝ) ≤ (n₀ + 1 : ℕ) := Nat.cast_le.2 ((Nat.le_add_left _ _).trans small)
  exact (Protocol.insecure_of_public (shown _) 0 (by norm_num)).1
    (secure _ (few.trans_lt (lt_mul_of_one_lt_left (by positivity) hρ))).1

/-! ## Hard and easy functions -/

/-- A function that is hard on average has no small circuit. -/
theorem HardOnAverage.not_hasCirc {f : List F2 → F2} {C : ℝ} {N₀ N S : ℕ} (hard : HardOnAverage f C N₀) (long : N₀ ≤ N)
    (few : S ≤ C * N) : ¬HasCirc (fun x : Fin N → F2 => f (List.ofFn x)) S := fun small => by
  have := hard N long S few _ small
  rw [Law.pr_eq_one _ fun _ => rfl] at this
  norm_num at this

/-- The parity depends on every bit, and is not hard for one gate for each bit. -/
theorem not_hardOnAverage_parity (N₀ : ℕ) : ¬HardOnAverage List.sum 1 N₀ := fun hard =>
  hard.not_hasCirc le_rfl (one_mul _).ge <| by
    simpa [List.sum_ofFn, len, Idx] using
      HasCirc.sum (s := 0) Finset.univ (f := fun i (x : Fin N₀ → F2) => x i) fun i _ => IsProj.hasCirc (by fun_prop)

open Polynomial in
/-- In the field with four elements, the string `1, X` stands for the polynomial `1 + X ξ`. At `ξ = X` its value is `1 + X² = X`. -/
theorem lookUp_example : lookUp 1 [1, 0, 0, 1] [0, 1] = [0, 1] := by
  have bits (a b : F2) : toPolynomial [a, b] = C a + C b * X := by
    ext (_ | _ | i) <;> simp [toPolynomial, coeff_one, coeff_X, coeff_C]
  have none : toPolynomial [] = 0 := by ext; simp [toPolynomial]
  have value : (1 + X * X : F2[X]) %ₘ (X ^ 2 + X + 1) = X :=
    (div_modByMonic_unique 1 X (by monicity!) ⟨by linear_combination X * CharTwo.two_eq_zero (R := F2[X]),
      by rw [degree_X, show (X ^ 2 + X + 1 : F2[X]).degree = 2 by compute_degree!]; decide⟩).2
  simp [lookUp, Finset.sum_range_succ, List.range_succ, bits, none, value, coeff_X]

/-! ## Cubic graphs -/

/-- Two vertices with three edges between them form a cubic multigraph, and its bisections cut all three. -/
theorem theta_cubic :
    let G : Multigraph (Fin 2) (Fin 3) := ⟨fun _ => 0, fun _ => 1⟩
    G.IsRegularOfDegree 3 ∧ ∀ W : Finset (Fin 2), 2 * W.card = 2 → (G.cut W).card = 3 := by
  refine ⟨fun v => ?_, fun W half => ?_⟩
  · fin_cases v <;> simp [Multigraph.degree]
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show W.card = 1 by omega)
    fin_cases v <;> simp [Multigraph.cut]

/-- From `2³³` vertices on, the width is below `N / 6`. -/
theorem ExplicitBisections.below_sixth (h : ExplicitBisections) {N M : ℕ} (large : 2 ^ 33 ≤ N) {G : Multigraph (Fin N) (Fin M)}
    (cubic : G.IsRegularOfDegree 3) : ∃ W : Finset (Fin N), 2 * W.card = N ∧ 6 * (G.cut W).card < N := by
  obtain ⟨W, half, small⟩ := h N M G cubic
  have root : (90000 : ℝ) ≤ √N := Real.le_sqrt_of_sq_le (by exact_mod_cast le_trans (by norm_num) large)
  have : (6 * (G.cut W).card : ℝ) < N := by nlinarith [small.trans (min_le_left _ _), Real.mul_self_sqrt N.cast_nonneg]
  exact ⟨W, half, by exact_mod_cast this⟩

end ConcreteGap
