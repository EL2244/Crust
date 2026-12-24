import EvaluationWithoutOT.OneOracle

/-!
# Telling two views apart, as a game

Privacy against a semi-honest party says that its views on two pairs of inputs look alike. This file puts that in the
form of a `Game`, for any protocol.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared Filter
open Cryptography (QueryAlg)

variable {Q R Z Addr Req Ans : Type} {T : ℕ → ℕ} {p : Party} {xy xy' : BitString × BitString}

/-- The view of `p` on a pair of inputs. -/
def Protocol.viewOf (P : Protocol Z) (p : Party) (xy : BitString × BitString) : Law View :=
  (P.views xy.1 xy.2).map (side · p)

/-- The adversary sees the view of `p` on a random one of two pairs of inputs, and wins if it says which. -/
def distinguishing (π : ℕ → QueryProtocol Q R Z) (p : Party) (xy xy' : BitString × BitString) : Game Q R View Bool where
  win κ o D := (1 + ((((π κ).run o).viewOf p xy).pr (D · = true) - (((π κ).run o).viewOf p xy').pr (D · = true))) / 2
  par _ := 1 / 2

theorem Protocol.viewOf_eq (P : Protocol Z) (p : Party) (xy : BitString × BitString) :
    P.viewOf p xy = ((secret xy.1 P.length).prod (secret xy.2 P.length)).map (P.view · p P.rounds) := by
  rw [viewOf, views_eq]
  cases p <;> rfl

theorem Protocol.codeLength_viewOf {P : Protocol Z} {n : ℕ} {v : View} (hv : v ∈ (P.viewOf p xy).support)
    (le : P.rounds ≤ n ∧ P.length ≤ n ∧ xy.1.length ≤ n ∧ xy.2.length ≤ n) : codeLength v ≤ 4 * (n + 2) ^ 2 := by
  rw [viewOf, views, Law.map_map] at hv
  obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 hv
  rw [Law.mem_support_prod] at hr
  have short := P.short_iterate (P.honest alice xy.1 r.1) (P.honest bob xy.2 r.2) le_rfl
  cases p
  · exact codeLength_view le.2.2.1 ((length_of_mem_randomString hr.1).trans_le le.2.1) (short.1.trans le.1)
      fun m hm => (short.2 m hm).trans le.2.1
  · exact codeLength_view le.2.2.2 ((length_of_mem_randomString hr.2).trans_le le.2.1) (short.1.trans le.1)
      fun m hm => (short.2 m hm).trans le.2.1

theorem distinguishing_shortInputs {π : ℕ → QueryProtocol Q R Z} {size : ℕ → ℕ} (poly : PolyBounded size)
    (small : ∀ κ, (π κ).rounds ≤ size κ ∧ (π κ).length ≤ size κ) : (distinguishing π p xy xy').ShortInputs := by
  refine ⟨fun κ => 4 * (size κ + (xy.1.length + xy.2.length + xy'.1.length + xy'.2.length) + 2) ^ 2,
    by fun_prop, fun κ o A A' same => ?_⟩
  have small : ((π κ).run o).rounds ≤ size κ ∧ ((π κ).run o).length ≤ size κ := small κ
  refine congrArg₂ (fun a b : ℝ => (1 + (a - b)) / 2) ?_ ?_ <;>
    exact Law.pr_congr_support _ fun v hv => by rw [same v (Protocol.codeLength_viewOf hv (by omega))]

/-- To score an adversary, run the protocol once on each pair of inputs and show it the two views. -/
theorem distinguishing_experiment {π : ℕ → QueryProtocol Q R Z} {κ s t n : ℕ} {ok ok' : Set Q}
    (within : (π κ).Within ok s) (sub : ok ⊆ ok') {A : View → QueryAlg Q R Bool} (few : ∀ v, (A v).AsksWithin ok' t)
    (enough : 2 * (s * s + t) ≤ n) : IsExperiment ok' n ((distinguishing π p xy xy').payoff κ A) := by
  have verdict (r : Secret × Secret) := (within.view sub r p le_rfl).bind fun v => Queryable.run (few v)
  let tapes (xy : BitString × BitString) := (secret xy.1 (π κ).length).prod (secret xy.2 (π κ).length)
  let score (z : Bool × Bool) : ℝ := (1 + (z.1.toNat - z.2.toNat)) / 2
  refine ⟨((tapes xy).prod (tapes xy')).map fun r o =>
    score ((A (((π κ).run o).view r.1 p (π κ).rounds)).run o, (A (((π κ).run o).view r.2 p (π κ).rounds)).run o),
    fun g hg => ?_, fun o => ?_⟩
  · obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 hg
    have range : ∀ z, 0 ≤ score z ∧ score z ≤ 1 := by norm_num [score]
    exact ⟨(((verdict r.1).pair (verdict r.2)).map score).of_le (by omega), fun _ => range _⟩
  · rw [Law.ex_map, Law.ex_prod]
    simp only [score, Game.payoff, distinguishing, Protocol.viewOf_eq, Law.pr_map, Law.ex_div_const, Law.ex_add,
      Law.ex_sub, Law.ex_const]
    simp only [pr_bit_true]
    rfl

/-- The game is hard if, under every source, an adversary with few queries accepts the two views about equally often. -/
theorem distinguishing_hard [Coded Z] {S : ℕ → Service Addr Req Ans} {π : ℕ → QueryProtocol (Query Req) (Answer Ans) Z}
    (runs : (sessionsOracle S).Runs Set.univ π)
    (alike : ∃ b, PolyBounded b ∧ ∀ᶠ κ in atTop, 0 < T κ ∧
      ∀ t ≥ κ, ∀ A : View → QueryAlg (Query Req) (Answer Ans) Bool, (∀ v, (A v).AtMost t) →
        ∀ μ known, IsSource S κ μ known → (∀ O ∈ μ.support, ∀ k, O (.gen k) < (S k.κ).publicKeys k.κ) →
          (μ.ex fun O => (((π κ).run (oracle S O)).viewOf p xy).pr fun v => (A v).run (oracle S O) = true) ≤
            (μ.ex fun O => (((π κ).run (oracle S O)).viewOf p xy').pr fun v => (A v).run (oracle S O) = true) +
              b t * (known.card + 1) / (T κ : ℝ) ^ 2) :
    (distinguishing π p xy xy').HardUnderSources S T := by
  obtain ⟨size, poly, within⟩ := runs
  obtain ⟨b, hb, alike⟩ := alike
  obtain ⟨s, hs, mono, large⟩ := poly.exists_monotone
  obtain ⟨n, hn, total⟩ : ∃ n, PolyBounded n ∧ ∀ t, n t = b t + s t + 2 * (s t * s t + t) :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨distinguishing_shortInputs poly fun κ => ⟨(within κ).1.rounds, (within κ).1.length⟩, n, hn,
    alike.mono fun κ ⟨pos, alike⟩ => ⟨pos, fun t le A few => ?_⟩⟩
  have total := total t
  have small : size κ ≤ s t := (large κ).trans (mono le)
  refine ⟨distinguishing_experiment (within κ).1 (fun _ h => Nat.le_trans h.2 (by omega))
    (fun v => (few v).mono (fun _ h => Nat.le_trans h (by omega)) le_rfl)
    (by have := Nat.mul_le_mul small small; omega), fun μ known source range => ?_⟩
  have gap := alike t le A (fun v => (few v).atMost) μ known source range
  have nonneg : (0 : ℝ) ≤ b t * (known.card + 1) / (T κ : ℝ) ^ 2 := by positivity
  have more : (b t : ℝ) * (known.card + 1) / (T κ : ℝ) ^ 2 ≤ n t * (known.card + 1) / (T κ : ℝ) ^ 2 := by gcongr; omega
  simp only [Game.payoff, distinguishing, Law.ex_div_const, Law.ex_add, Law.ex_sub, Law.ex_const]
  linarith

/-- The gap between the two probabilities of accepting is twice the excess in the game. -/
theorem Game.Secure.gap {O : Oracle} {π : ℕ → QueryProtocol Q R Z} {o : Q → R}
    (h : (distinguishing π p xy xy').Secure o O T) :
    WithSecurity O T fun κ (D : Law (View → Bool)) ε => (D.ex fun d =>
      (((π κ).run o).viewOf p xy).pr (d · = true) - (((π κ).run o).viewOf p xy').pr (d · = true)) ≤ ε := by
  intro g hg
  obtain ⟨c, hc⟩ := h g hg
  refine ⟨c + 1, (hc.and (eventually_ge_atTop 2)).mono fun κ ⟨h, two⟩ advice coins => ?_⟩
  have size : (2 : ℝ) ≤ advice.length + coins + κ := by exact_mod_cast (by omega : 2 ≤ advice.length + coins + κ)
  have double := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ (advice.length + coins + κ : ℝ) ^ c / T κ)
  have := h advice coins
  simp only [distinguishing, Law.ex_div_const, Law.ex_add, Law.ex_const] at this
  rw [div_mul_eq_mul_div _ _ (_ + _), ← pow_succ] at double
  exact le_trans (by linarith) double

end EvaluationWithoutOT
