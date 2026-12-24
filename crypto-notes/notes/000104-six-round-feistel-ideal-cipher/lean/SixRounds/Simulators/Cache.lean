import SixRounds.Simulators.Convinces
import Shared.Cryptography.Ideal.Basic

/-!
# Adding a cache and a budget

Any simulator can be written as a `Program`. To find its next move, the program runs the simulator again from the start, on the
cipher's answers that it has stored, and asks the first query whose answer is missing. So it never repeats a query, and it behaves
like the simulator in every run in which that asks few distinct queries.
-/

noncomputable section
namespace SixRounds
open Cryptography

variable {Q R X Y α β : Type}

/-! ## Running an algorithm on stored answers -/

open Classical in
/-- Run an algorithm on the stored answers `τ`. The result is its first query that is not stored, or else its output. -/
def replay (τ : List (X × Y)) : QueryAlg X Y α → X ⊕ α
  | .ret a => .inr a
  | .ask x k => (τ.lookup x).elim (.inl x) fun y => replay τ (k y)

theorem replay_bind (τ : List (X × Y)) (A : QueryAlg X Y α) (g : α → QueryAlg X Y β) :
    replay τ (A.bind g) = (replay τ A).elim .inl fun a => replay τ (g a) := by
  classical
  induction A with
  | ret a => rfl
  | ask x k ih =>
    simp only [QueryAlg.ask_bind, replay]
    cases τ.lookup x <;> simp [ih]

/-- On true answers, the replay gives the true output or one of the true queries that is not stored yet. -/
theorem replay_spec {f : X → Y} {τ : List (X × Y)} (h : Agrees f τ) (A : QueryAlg X Y α) :
    replay τ A = .inr (A.run f) ∨ ∃ x ∈ A.asked f, x ∉ τ.map Prod.fst ∧ replay τ A = .inl x := by
  classical
  induction A with
  | ret a => exact .inl rfl
  | ask x k ih =>
    rw [replay]
    cases found : τ.lookup x with
    | none =>
      refine .inr ⟨x, by simp, fun hx => ?_, rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      simpa using List.lookup_eq_none_iff.1 found p hp
    | some y =>
      obtain ⟨before, after, split, -⟩ := List.lookup_eq_some_iff.1 found
      obtain rfl : f x = y := h (x, y) (by simp [split])
      exact (ih _).imp_right fun ⟨x, hx, rest⟩ => ⟨x, List.mem_cons_of_mem _ hx, rest⟩

/-! ## Programs keep to their budget -/

namespace Program
variable (σ : Program Q R X Y) (f : X → Y)

/-- The stored answers after the program has dealt with the last of the queries `zs`. -/
def stored (ρ : Str σ.coins) (zs : List Q) (τ : List (X × Y)) : List (X × Y) :=
  (σ.consult ρ zs (σ.budget - τ.length) τ).run f

theorem run_step (ρ : Str σ.coins) (zs : List Q) (τ : List (X × Y)) (z : Q) :
    (σ.simulator.step (ρ, zs, τ) z).run f =
      (σ.answer (ρ, zs ++ [z], σ.stored f ρ (zs ++ [z]) τ), ρ, zs ++ [z], σ.stored f ρ (zs ++ [z]) τ) :=
  QueryAlg.run_map _ _

theorem length_consult (ρ : Str σ.coins) (zs : List Q) (m : ℕ) (τ : List (X × Y)) :
    ((σ.consult ρ zs m τ).asked f).length ≤ m ∧
      ((σ.consult ρ zs m τ).run f).length = τ.length + ((σ.consult ρ zs m τ).asked f).length := by
  induction m generalizing τ with
  | zero => simp [consult]
  | succ m ih =>
    rw [consult]
    cases σ.ask (ρ, zs, τ) with
    | none => simp
    | some x =>
      have := ih (τ ++ [(x, f x)])
      simp at this ⊢
      omega

theorem run_ask_inr (z : Q) (k : Y ⊕ R → QueryAlg (X ⊕ Q) (Y ⊕ R) α) (ρ : Str σ.coins) (zs : List Q) (τ : List (X × Y)) :
    σ.simulator.run f (.ask (.inr z) k) (ρ, zs, τ) =
      σ.simulator.run f (k (.inr (σ.answer (ρ, zs ++ [z], σ.stored f ρ (zs ++ [z]) τ))))
        (ρ, zs ++ [z], σ.stored f ρ (zs ++ [z]) τ) :=
  congrArg (fun p : R × σ.simulator.State => σ.simulator.run f (k (.inr p.1)) p.2) (σ.run_step f ρ zs τ z)

theorem queries_ask_inr (z : Q) (k : Y ⊕ R → QueryAlg (X ⊕ Q) (Y ⊕ R) α) (ρ : Str σ.coins) (zs : List Q) (τ : List (X × Y)) :
    σ.simulator.queries f (.ask (.inr z) k) (ρ, zs, τ) = (σ.stored f ρ (zs ++ [z]) τ).length - τ.length +
      σ.simulator.queries f (k (.inr (σ.answer (ρ, zs ++ [z], σ.stored f ρ (zs ++ [z]) τ))))
        (ρ, zs ++ [z], σ.stored f ρ (zs ++ [z]) τ) := by
  refine congrArg₂ (· + ·) ?_ (congrArg (fun p => σ.simulator.queries f (k (.inr p.1)) p.2) (σ.run_step f ρ zs τ z))
  rw [stored, (σ.length_consult f ρ _ _ τ).2, Nat.add_sub_cancel_left]
  exact congrArg List.length (QueryAlg.asked_map _ _)

/-- A program never asks more queries than its budget allows, whatever the answers are. -/
theorem queries_le (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α) (s : σ.simulator.State) :
    σ.simulator.queries f D s ≤ σ.budget := by
  suffices ∀ ρ zs τ, σ.simulator.queries f D (ρ, zs, τ) ≤ σ.budget - τ.length from
    (this s.1 s.2.1 s.2.2).trans (Nat.sub_le _ _)
  induction D with
  | ret a => exact fun _ _ _ => Nat.zero_le _
  | ask z k ih =>
    intro ρ zs τ
    obtain x | z := z
    · exact ih _ ρ zs τ
    · have len := σ.length_consult f ρ (zs ++ [z]) (σ.budget - τ.length) τ
      refine (σ.queries_ask_inr f z k ρ zs τ).trans_le ((Nat.add_le_add_left (ih _ _ _ _) _).trans ?_)
      unfold stored
      omega

end Program

/-! ## The program of a simulator -/

/-- Answer the queries `zs` in turn, from the state `s`. The result is the last answer (`d` if there is none) and the last
state. -/
def session (S : Simulator Q R X Y) (d : R) (s : S.State) (zs : List Q) : QueryAlg X Y (R × S.State) :=
  zs.foldl (fun A z => A.bind fun p => S.step p.2 z) (.ret (d, s))

theorem session_snoc (S : Simulator Q R X Y) (d : R) (s : S.State) (zs : List Q) (z : Q) :
    session S d s (zs ++ [z]) = (session S d s zs).bind fun p => S.step p.2 z := by
  simp [session]

/-- The simulator `S` with a cache and the budget `qS`. It starts in the state `start ρ`, and answers `d` if the budget is too
small. -/
@[reducible] def cached (S : Simulator Q R X Y) {m : ℕ} (start : Str m → S.State) (qS : ℕ) (d : R) : Program Q R X Y where
  coins := m
  budget := qS
  ask v := (replay v.2.2 (session S d (start v.1) v.2.1)).getLeft?
  answer v := (replay v.2.2 (session S d (start v.1) v.2.1)).elim (fun _ => d) Prod.fst

/-- `τ` lists the answers of `f` to distinct queries from `U`. -/
structure IsCache (f : X → Y) (U : Finset X) (τ : List (X × Y)) : Prop where
  agrees : Agrees f τ
  nodup : (τ.map Prod.fst).Nodup
  subset : ∀ x ∈ τ.map Prod.fst, x ∈ U

section
variable {f : X → Y} {U : Finset X} {τ : List (X × Y)}

theorem IsCache.length_le (h : IsCache f U τ) : τ.length ≤ U.card := by
  classical
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup h.nodup]
  exact Finset.card_le_card fun x hx => h.subset x (List.mem_toFinset.1 hx)

theorem IsCache.snoc (h : IsCache f U τ) {x : X} (mem : x ∈ U) (new : x ∉ τ.map Prod.fst) :
    IsCache f U (τ ++ [(x, f x)]) where
  agrees := by simp [h.agrees]
  nodup := by simpa using h.nodup.concat new
  subset y hy := by
    rw [List.map_append, List.mem_append] at hy
    exact hy.elim (h.subset y) fun hy => by simp_all

variable (S : Simulator Q R X Y) {m qS : ℕ} (start : Str m → S.State) (d : R) (ρ : Str m)

/-- If the queries lie in a set that fits the budget, the program asks until it can finish the session. -/
theorem cached_consult {zs : List Q} (inU : ∀ x ∈ (session S d (start ρ) zs).asked f, x ∈ U) (j : ℕ) (h : IsCache f U τ)
    (enough : U.card ≤ j + τ.length) :
    IsCache f U (((cached S start qS d).consult ρ zs j τ).run f) ∧
      replay (((cached S start qS d).consult ρ zs j τ).run f) (session S d (start ρ) zs) =
        .inr ((session S d (start ρ) zs).run f) := by
  induction j generalizing τ with
  | zero =>
    obtain done | ⟨x, hx, new, -⟩ := replay_spec h.agrees (session S d (start ρ) zs)
    · exact ⟨h, done⟩
    · have := (h.snoc (inU x hx) new).length_le
      simp at this
      omega
  | succ j ih =>
    obtain done | ⟨x, hx, new, stuck⟩ := replay_spec h.agrees (session S d (start ρ) zs)
    · simp [Program.consult, done, h]
    · simpa [Program.consult, stuck] using ih (h.snoc (inU x hx) new) (by simp; omega)

open Classical in
/-- The program behaves like the simulator in a run in which that asks at most `qS` distinct queries. -/
theorem cached_run (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α) (few : (askedBy S f D (start ρ)).toFinset.card ≤ qS) :
    (cached S start qS d).simulator.run f D (ρ, [], []) = S.run f D (start ρ) := by
  suffices ∀ U : Finset X, U.card ≤ qS → ∀ zs τ, IsCache f U τ →
      (∀ x ∈ (session S d (start ρ) zs).asked f ++ askedBy S f D ((session S d (start ρ) zs).run f).2, x ∈ U) →
      (cached S start qS d).simulator.run f D (ρ, zs, τ) = S.run f D ((session S d (start ρ) zs).run f).2 from
    this _ few [] [] ⟨agrees_nil, by simp, by simp⟩ (by simp [session])
  clear few
  intro U small
  induction D with
  | ret a => exact fun _ _ _ _ => rfl
  | ask z k ih =>
    intro zs τ h inU
    obtain x | z := z
    · exact ih _ zs τ h inU
    · obtain ⟨h', done⟩ := cached_consult S (qS := qS) start d ρ (zs := zs ++ [z])
        (fun x hx => inU x (by simp only [session_snoc, QueryAlg.asked_bind, askedBy] at hx ⊢; grind))
        (qS - τ.length) h (by omega)
      have answer : (cached S start qS d).answer (ρ, zs ++ [z], (cached S start qS d).stored f ρ (zs ++ [z]) τ) =
          ((S.step ((session S d (start ρ) zs).run f).2 z).run f).1 := by
        refine (congrArg (Sum.elim (fun _ => d) Prod.fst) done).trans ?_
        simp [session_snoc]
      refine ((cached S start qS d).run_ask_inr f z k ρ zs τ).trans ?_
      rw [answer]
      refine (ih _ (zs ++ [z]) _ h' ?_).trans (by simp [session_snoc, Simulator.run])
      simpa [session_snoc, askedBy] using inU

end

/-! ## From `Convinces` to indifferentiability -/

variable {S : Simulator Q R X Y} {C : (Q → R) → X → Y} {primitive : Law (Q → R)} {ideal : Law (X → Y)} {q qS : ℕ} {ε : ℝ}

open Classical in
/-- A simulator that gives every output at least as often as `S` does within its budget has small advantage, since the
probabilities of the two outputs add up to one. -/
theorem Convinces.advantage_le (h : Convinces S C primitive ideal q qS ε) {S' : Simulator Q R X Y}
    {D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool} (hD : D.AtMost q)
    (le : ∀ f b, (S.init.pr fun s => S.run f D s = b ∧ (askedBy S f D s).toFinset.card ≤ qS) ≤
      S'.init.pr fun s => S'.run f D s = b) : S'.advantage C primitive ideal D ≤ ε := by
  have yes := (h D hD true).trans (ideal.ex_mono fun f => le f true)
  have no := (h D hD false).trans (ideal.ex_mono fun f => le f false)
  simp only [← Bool.not_eq_true, Law.pr_not, Law.ex_sub, Law.ex_const] at no
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If the simulator's randomness comes from fair coins, its program has advantage at most `ε`. -/
theorem Convinces.cached_advantage_le (h : Convinces S C primitive ideal q qS ε) {m : ℕ} {start : Str m → S.State}
    (init : S.init = law start) (d : R) {D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool} (hD : D.AtMost q) :
    (cached S start qS d).simulator.advantage C primitive ideal D ≤ ε :=
  h.advantage_le hD fun f b => by
    rw [init]
    exact (unif (Str m)).pr_mono fun ρ hρ => (cached_run S start d ρ D hρ.2).trans hρ.1

/-- Draw `ω` from `μ`, and then run the simulator `S ω`. -/
@[reducible] def mixture {Ω : Type} (μ : Law Ω) (S : Ω → Simulator Q R X Y) : Simulator Q R X Y where
  State := Σ ω, (S ω).State
  init := μ.bind fun ω => (S ω).init.map fun s => ⟨ω, s⟩
  step s z := ((S s.1).step s.2 z).map fun p => (p.1, ⟨s.1, p.2⟩)

theorem mixture_run {Ω : Type} (μ : Law Ω) (S : Ω → Simulator Q R X Y) (f : X → Y) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α)
    (ω : Ω) (s : (S ω).State) :
    (mixture μ S).run f D ⟨ω, s⟩ = (S ω).run f D s ∧ (mixture μ S).queries f D ⟨ω, s⟩ = (S ω).queries f D s := by
  induction D generalizing s with
  | ret a => exact ⟨rfl, rfl⟩
  | ask z k ih => cases z <;> simp [Simulator.run, Simulator.queries, ih]

/-- A convincing simulator, with a cache and a budget added, shows indifferentiability. -/
theorem Convinces.indifferentiable [Nonempty R] (h : Convinces S C primitive ideal q qS ε) :
    Indifferentiable C primitive ideal q qS ε := by
  have d : R := Classical.arbitrary R
  refine ⟨mixture S.init fun s => (cached S (fun _ : Str 0 => s) qS d).simulator, fun D hD => ⟨fun f _ s _ => ?_, ?_⟩⟩
  · exact (mixture_run S.init (fun s => (cached S (fun _ : Str 0 => s) qS d).simulator) f D s.1 s.2).2.trans_le
      (Program.queries_le _ f D _)
  · refine h.advantage_le hD fun f b => ?_
    rw [Law.pr_bind]
    refine Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun s hs => ge_of_eq ?_
    exact (unif (Str 0)).pr_eq_one fun ρ =>
      (mixture_run _ _ f D s _).1.trans ((cached_run S (fun _ => s) d ρ D hs.2).trans hs.1)

end SixRounds
