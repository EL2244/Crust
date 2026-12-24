import SumOfPermutations.Divergence
import SumOfPermutations.Simulator.Interaction
import SumOfPermutations.Simulator.WorstCase

/-!
# The colors of a random perfect matching are indifferentiable from a random function (Theorem 8.1)

We pass from the real world to the ideal one in three steps: to the exact simulator with a random coloring (Sections 10
to 12), to the simulator that tosses coins (Section 9), and to a random function that may take a value that is not a
color.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography Sim
open scoped Classical

/-- By negating the distinguisher's output, it is enough to bound the advantage in one direction. -/
theorem Procedure.simulates_of_le {X Y Q R M : Type} [Finite X] [Finite Y] [Nonempty Y] {S : Procedure X Y Q R M}
    {C : Construction X Y Q R} {q : ℕ} {ε : ℝ}
    (h : ∀ D, D.AtMost q → C.primitive.pr (fun P => D.run (Sum.map (C.function P) P) = true) ≤
      ((randomOracle X Y).ex fun F => ((S.interact D S.start).run F).pr (· = true)) + ε) : S.Simulates C q ε := fun D hD => by
  have ideal (F : X → Y) (m : M) :
      (S.interact (D.bind fun b => .ret (!b)) m).run F = ((S.interact D m).run F).map (!·) := by
    clear hD
    induction D generalizing m with
    | ret b => rfl
    | ask c next ih => cases c <;> simp only [QueryAlg.bind, interact, Proc.run_bind, ih, Law.bind_map]
  have negated := h (D.bind fun b => .ret (!b)) (hD.bind (n := 0) fun _ => QueryAlg.atMost_ret _)
  simp only [ideal, QueryAlg.run_bind, QueryAlg.run, Law.pr_map, Bool.not_eq_true', ← Bool.not_eq_true, Law.pr_not, Law.ex_sub,
    Law.ex_const] at negated
  exact abs_le.2 ⟨by linarith, by linarith [h D hD]⟩

variable (Γ : Graph) (K : Type) [Finite K]

/-- The primitive is a random perfect matching for each key, and the function gives the color of each input. -/
def matchings : Construction (K × Γ.X) Γ.Y (K × Ask Γ) (Entry Γ) where
  primitive := law fun (π : K → Matching Γ) q => (π q.1).answer q.2
  function P i := Γ.value (P (i.1, .forward i.2)).color

/-- A random function whose values are uniform colors. -/
abbrev randomColoring : Law (K × Γ.X → Γ.Y) := Law.pi fun _ => law Γ.value

variable {Γ K} {D : Distinguisher Γ K} {q : ℕ}

/-- The probability that the distinguisher accepts in the ideal world with the function `F`. -/
def simulatedAccept (D : Distinguisher Γ K) (F : K × Γ.X → Γ.Y) : ℝ :=
  (((simulator Γ K).interact D (simulator Γ K).start).run F).pr (· = true)

theorem Graph.log_le_n (Γ : Graph) : Nat.log 2 (Fintype.card Γ.X) ≤ Γ.n :=
  (Real.natLog_two_le_logb _).trans (Real.logb_le_logb_of_le one_lt_two Γ.L_pos (Γ.L_le_d.trans Γ.d_le_N))

omit [Finite K] in
theorem ready_start (hn : 32 ≤ Γ.n) (hq : q ≤ Γ.L / 128) : Ready q (simulator Γ K).start fun _ => law Γ.value where
  large := by linarith [Graph.L_ge hn]
  nodup _ := List.nodup_nil
  room _ := ⟨fun _ h => by simp [simulator, Memory.view] at h, by simpa [simulator, Memory.view, table] using hq⟩
  touched := ⟨∅, by
    simp only [simulator, Finset.card_empty, Nat.cast_zero]
    linarith [Γ.log_le_n, Graph.n_le hn, Γ.L_pos], fun _ _ => rfl⟩

/-- **Lemma 9.5,** in the direction that is needed and with `3 / L` for `2 / N`. The simulator that tosses coins is almost
the exact one. -/
theorem exactAccept_le_simulatedAccept (hn : 32 ≤ Γ.n) (hq : q ≤ Γ.L / 128) (hD : D.AtMost q) :
    ((unif _).ex fun F => exactAccept F D fun _ => ∅) ≤ (randomColoring Γ K).ex (simulatedAccept D) + 3 / Γ.L := by
  have ready := ready_start (K := K) hn hq
  have close := ready.target_le hD
  have exact : ((randomColoring Γ K).ex fun F => target q F D (simulator Γ K).start.view) =
      (unif _).ex fun F => exactAccept F D fun _ => ∅ := by
    rw [randomColoring, ← law_pi_eq_pi, ex_law, ← ex_unif_equiv (Equiv.curry K Γ.X Γ.Z)]
    simp only [target, Γ.color_value, implies_true, ready.room, and_self, ite_true]
    rfl
  have calls : (5 / 6 : ℝ) ^ (simulator Γ K).start.calls ≤ (1 / 2) ^ (simulator Γ K).start.trials :=
    (pow_mul _ 4 _).trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have trials : (1 / 2 : ℝ) ^ (simulator Γ K).start.trials ≤ 2 / Γ.L := by
    have : Γ.L < 2 ^ (Nat.log 2 (Fintype.card Γ.X) + 1) := by
      rw [Graph.L]; exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two _
    rw [one_div_pow, div_le_div_iff₀ (by positivity) Γ.L_pos, one_mul, ← pow_succ']
    exact this.le
  rw [Law.ex_sub, exact] at close
  have := one_div_pos.2 Γ.L_pos
  rw [div_eq_mul_one_div 2] at trials
  rw [div_eq_mul_one_div 3]
  unfold simulatedAccept
  linarith

/-- In the complete case each query finds the value `0` with probability `1 / N`, and there are at most `3 q / 2`
queries on average. -/
theorem simulatedAccept_le_uniform (hn : 32 ≤ Γ.n) (hq : q ≤ Γ.L / 128) (hD : D.AtMost q) :
    (randomColoring Γ K).ex (simulatedAccept D) ≤ (unif _).ex (simulatedAccept D) + 3 / 2 * q * (1 - Γ.d / Γ.N) := by
  have ratio : Γ.d / Γ.N ≤ 1 := div_le_one_of_le₀ Γ.d_le_N (Γ.d_pos.le.trans Γ.d_le_N)
  have close (g : Γ.Y → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) : (unif Γ.Y).ex g ≤ 1 - Γ.d / Γ.N + (law Γ.value).ex g := by
    refine le_trans (Law.ex_mono _ fun y => ?_) ((ex_color (fun z => g (Γ.value z)) 1).trans_le ?_)
    · split_ifs with h
      exacts [(congrArg g h).ge, (hg y).2]
    · rw [ex_law, ← ex_unif_eq_expect]
      linarith [mul_le_mul_of_nonneg_right ratio ((unif Γ.Z).ex_nonneg _ fun z => (hg (Γ.value z)).1)]
  have rejects (B : K × Γ.X → Law Γ.Y) :
      ((simulator Γ K).interact D (simulator Γ K).start).bill 0 0 (fun b _ => 1 - if b = true then 1 else 0) B =
        1 - (Law.pi B).ex (simulatedAccept D) := by
    have := Proc.bill_eq_ex (B := B) ((simulator Γ K).interact D (simulator Γ K).start) fun b _ => 1 - if b = true then 1 else 0
    simp only [Law.ex_const] at this
    simp only [this, Law.ex_sub, Law.ex_const, ← Law.pr_eq]
    rfl
  have h := Proc.bill_le_of_close (f := fun b => 1 - if b = true then 1 else 0) (fun b => by cases b <;> simp)
    (sub_nonneg.2 ratio) ((simulator Γ K).interact D (simulator Γ K).start) fun _ => close
  rw [Proc.bill_eq_add (b := 1 - _) _ fun _ _ => 0] at h
  simp only [sub_zero, rejects, ← unif_pi] at h
  linarith [(ready_start hn hq).bill_queries hD (sub_nonneg.2 ratio)]

/-- **Theorem 8.1,** for any number of keys and with 39 in place of 40. The last term is zero in the bipartite case. -/
theorem simulator_simulates (P : Params Γ) :
    (simulator Γ K).Simulates (matchings Γ K) P.q (P.bound 39 + 3 / 2 * P.q * (1 - Γ.d / Γ.N)) := by
  have := Fintype.ofFinite K
  have slack : P.bound 37 + 3 / Γ.L ≤ P.bound 39 := by
    have μ : (2 : ℝ) ≤ P.μ := by exact_mod_cast P.μ_ge
    have root : 1 ≤ √P.μ * √P.q := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (by linarith))
      (Real.one_le_sqrt.2 (by exact_mod_cast P.q_pos))
    have := mul_le_mul_of_nonneg_right (mul_le_mul μ root zero_le_one (by linarith)) (inv_pos.2 Γ.L_pos).le
    simp only [Params.bound, div_eq_mul_inv _ Γ.L]
    linarith [inv_pos.2 Γ.L_pos]
  refine Procedure.simulates_of_le fun D hD => ?_
  have real : (matchings Γ K).primitive.pr (fun P => D.run (Sum.map ((matchings Γ K).function P) P) = true) = realAccept D :=
    Law.pr_congr (unif _) fun π => by
      convert Iff.rfl using 3
      funext c
      obtain ⟨k, x⟩ | a := c
      exacts [congrArg (fun e : Entry Γ => Sum.inl (Γ.value e.color)) ((π k).answer_forward_eq x).symm, rfl]
  have exact := realAccept_le_exactAccept P hD
  have coins := exactAccept_le_simulatedAccept P.n_ge P.q_le hD
  have values := simulatedAccept_le_uniform P.n_ge P.q_le hD
  rw [real]
  change _ ≤ (unif _).ex (simulatedAccept D) + _
  linarith

/-- If every value is a color, as in the bipartite case, each of the first `L / 128` answers takes constant expected time. -/
theorem simulator_isPrompt (hn : 32 ≤ Γ.n) (hq : q + 1 ≤ Γ.L / 128) (all : law Γ.value = unif Γ.Y) :
    (simulator Γ K).IsPrompt q 20 := fun A hA => by
  simpa only [Proc.bill_eq_meanTicks, all, ← unif_pi] using (ready_start hn (by exact_mod_cast hq)).bill_last hA

end SumOfPermutations
