import ApproximateObfuscation.Background.Machines
import ApproximateObfuscation.Background.Oracles
import ApproximateObfuscation.Background.Queries

/-! # Using an oracle machine in a reduction

Once its input and coins are fixed, a machine is a query algorithm. Both its output and the list of its queries can be computed in
polynomial time, if its oracle can. -/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Shared Function

namespace OracleMachine

section
variable {X Q R : Type} (M : OracleMachine X Q R) (x : X) (ρ : Str M.coins)

/-- The last `k` rounds of the machine, after the answers `sofar`. -/
def resume : (k : ℕ) → (sofar : List R) → QueryAlg Q R F2
  | 0, sofar => .ret (M.output (x, ρ, sofar))
  | k + 1, sofar => .ask (M.query (x, ρ, sofar)) fun r => resume k (sofar ++ [r])

/-- The machine on the input `x` with the coins `ρ`. -/
def start : QueryAlg Q R F2 := M.resume x ρ M.rounds []

theorem atMost_start : (M.start x ρ).AtMost M.rounds := by
  have all (k : ℕ) : ∀ sofar, (M.resume x ρ k sofar).AtMost k := by
    induction k with
    | zero => exact fun _ => QueryAlg.atMost_ret _
    | succ k ih => exact fun _ _ => ih _
  exact all _ _

theorem run_start (O : Q → R) : (M.start x ρ).run O = M.output (x, ρ, M.answers x ρ O) := by
  have all (k : ℕ) : ∀ known, (M.resume x ρ k known).run O =
      M.output (x, ρ, (fun sofar => sofar ++ [O (M.query (x, ρ, sofar))])^[k] known) := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun _ => ih _
  exact all _ _

theorem asked_start (O : Q → R) : (M.start x ρ).asked O =
    (List.range M.rounds).map fun i => M.query (x, ρ, (fun sofar => sofar ++ [O (M.query (x, ρ, sofar))])^[i] []) := by
  have all (k : ℕ) : ∀ known, (M.resume x ρ k known).asked O =
      (List.range k).map fun i => M.query (x, ρ, (fun sofar => sofar ++ [O (M.query (x, ρ, sofar))])^[i] known) := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun _ => by rw [resume, QueryAlg.asked_ask, ih, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  exact all _ _

end

variable {α : Type} {e : α → Tree} {X Q R : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)]
  {M : ∀ a, OracleMachine (X a) (Q a) (R a)} {x : ∀ a, X a} {ρ : ∀ a, Str (M a).coins} {O : ∀ a, Q a → R a}

theorem Computed.firstAnswers {k : α → ℕ} (h : Computed e M) (hR : Bounded e R) (hx : PTime e x) (hρ : PTime e ρ)
    (hO : PTime (ext e Q) fun p => O p.1 p.2) (hk : PTime e k) :
    PTime e fun a => (fun sofar => sofar ++ [O a ((M a).query (x a, ρ a, sofar))])^[k a] [] := by
  have query := h.query
  exact Nonadaptive.ptime_grow (next := fun a sofar => O a ((M a).query (x a, ρ a, sofar))) hR (by ptime) hk

theorem Computed.run (h : Computed e M) (hR : Bounded e R) (hx : PTime e x) (hρ : PTime e ρ)
    (hO : PTime (ext e Q) fun p => O p.1 p.2) : PTime e fun a => ((M a).start (x a) (ρ a)).run (O a) := by
  simp only [run_start]
  exact PTime.subst (f := fun a => (M a).output) h.output (hx.pair (hρ.pair (h.firstAnswers hR hx hρ hO h.rounds)))

theorem Computed.asked (h : Computed e M) (hR : Bounded e R) (hx : PTime e x) (hρ : PTime e ρ)
    (hO : PTime (ext e Q) fun p => O p.1 p.2) : PTime e fun a => ((M a).start (x a) (ρ a)).asked (O a) := by
  have forget : PTree (ext e fun _ => ℕ) fun p => e p.1 := ptree_ext
  have first := (h.pull _ forget).firstAnswers (O := fun p => O p.1) (k := Sigma.snd) (hR.pull Sigma.fst forget)
    (hx.pull _ forget) (hρ.pull _ forget) (hO.pull _ (forget.ext_map Q)) .var
  simp only [asked_start]
  exact h.rounds.range.map
    (PTime.substAlong (f := fun a => (M a).query) h.query _ ptree_ext (hx.weaken.pair (hρ.weaken.pair first)))

end OracleMachine

/-- Let `z` be drawn from `ζ`. An event that is decided efficiently from `z` with few queries is as likely with one of two
indistinguishable oracles as with the other. -/
theorem Attackers.OracleIndist.event {𝒜 : Attackers} {e : ℕ → Tree} {Q R Z : ℕ → Type} [∀ n, Coded (Q n)] [∀ n, Coded (R n)]
    [∀ n, Coded (Z n)] {μ ν : ∀ n, Law (Q n → R n)} (h : 𝒜.OracleIndist μ ν) (he : 𝒜.Knows e) {ζ : ∀ n, Law (Z n)}
    (hζ : PSample e ζ) (E : ∀ n, Z n → (Q n → R n) → Prop) {q : ℕ → ℕ} (hq : PBound e q) (few : ∀ n z, HasQueries (E n z) (q n))
    (fast : ∀ (K : ℕ → Type) [∀ n, Coded (K n)] (F : ∀ n, K n → Q n → R n), (Efficient fun n => uncurry (F n)) →
      PDec (ext (ext e K) fun p => Z p.1) fun p => E p.1.1 p.2 (F p.1.1 p.1.2)) :
    Negligible fun n => (ζ n).ex fun z => (μ n).pr (E n z) - (ν n).pr (E n z) := by
  classical
  let D (n) (O : Q n → R n) : Law F2 := (ζ n).map fun z => if E n z O then 1 else 0
  have gaps (n) (μ ν : Law (Q n → R n)) : gap (D n) μ ν = (ζ n).ex fun z => μ.pr (E n z) - ν.pr (E n z) := by
    simp only [gap, D, Law.pr_map, ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.ex_sub]
    rw [ex_pr_comm μ, ex_pr_comm ν]
  refine (h e he D ⟨⟨q, he.polyBounded hq, fun n ε μ ν close => ?_⟩, fun K _ F hF => ?_⟩).congr fun n => gaps ..
  · exact gaps n μ ν ▸ Law.abs_ex_le_const _ fun z => close.close (few n z) id
  · exact (hζ.pull _ ptree_ext).map (.ite (fast K F hF) (.const 1) (.const 0))

end ApproximateObfuscation
