import Premises.TheftPremisesMet
import PayingToy.NativeRowSeal
import PayingToy.GrindingLeafProver
/-! Programs that ask a device for at most one approval: their values, runs and budgets. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par Prog
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]
namespace Prover
variable {P : Prover S} {Gb O Out : Type} [Fintype Gb] (D : O → Prop)
/-- No press; queries hold at most two links; outputs meet D. -/
inductive After : P.Adv Gb O → Prop
  | done {o} : D o → After (.done o)
  | coin {n μ nx} : (∀ i, After (nx i)) → After (.coin n μ nx)
  | query {q nx} : #{x | S.Field x q} ≤ 2 → (∀ a, After (nx a)) → After (.query q nx)
/-- Coins, then at most one press. -/
inductive OnePress : P.Adv Gb O → Prop
  | done {o} : D o → OnePress (.done o)
  | coin {n μ nx} : (∀ i, OnePress (nx i)) → OnePress (.coin n μ nx)
  | press {e nx} : (∀ r, After D (nx r)) → OnePress (.press e nx)
variable {D} {fin : Option O → List (P.Req × S.Root) → Out} {fl : S.Ask → Law (Gb × S.Ans)} {K : Table S.Qry S.Ans Gb → Out → ℝ}
local notation "V" => Prog.val S.oracle fl K
theorem After.val (k : ∀ tb o hs, D o → K tb (fin (some o) hs) ≤ 0) {impl} {A : P.Adv Gb O} (h : After D A) : ∀ hs tb, V (A.run fin impl hs) tb ≤ 0 := by
  induction h with
  | done d => exact fun _ _ => k _ _ _ d
  | coin _ ih => exact fun _ _ => Law.E_le _ fun i => ih i _ _
  | @query q _ _ _ ih =>
    intro hs tb
    simp only [Adv.run, Prog.val]
    cases tb q
    exacts [add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (S.oracle.γ1 _)) (Law.E_le _ fun _ => ih _ _ _))
      (mul_nonpos_of_nonneg_of_nonpos (S.oracle.γ0 _) (Law.E_le _ fun _ => ih _ _ _)), ih _ _ _]
/-- On a table that holds no query of these rounds, programmed rounds never stop. -/
theorem loop_new {stop msg} {k : _ → _ → Pg S Gb Out} (hk : ∀ τ x tb, V (k τ x) tb ≤ 0) (l : List S.Chal) : ∀ prev τ x tb,
    (∀ i p t, x.length ≤ i → tb (P.qry i p t) = none) → V (P.loop true stop msg k (l.map some) prev τ x) tb ≤ 0 := by
  induction l with
  | nil => exact fun _ _ _ _ _ => hk _ _ _
  | cons ρ l ih =>
    intro prev τ x tb h
    have g : ∀ q, S.oracle.γ (q, some ρ) = 1 ∧ S.oracle.law (q, some ρ) = (Law.uniform _).prod (Law.dirac ρ) :=
      fun q => by cases q <;> exact ⟨rfl, rfl⟩
    simp only [List.map_cons, loop, Prog.val, h _ _ _ le_rfl, Option.isSome_none, Bool.false_eq_true, and_false, if_false, Option.elim_none,
      if_true, g, sub_self, zero_mul, zero_add, one_mul, Law.E_prod, Law.E_dirac]
    exact Law.E_le _ fun lk => ih _ _ _ _ fun i p t le => (Function.update_of_ne
      (fun e => (Nat.lt_of_succ_le le).ne' (Qry.step.inj e).2.1) _ _).trans (h _ _ _ (Nat.le_of_succ_le le))
variable (fl K) in
/-- From the empty table, the answer to a press costs nothing. -/
def Calm (impl : P.Impl Gb Out) : Prop := ∀ e stop k, (∀ rt r tb, V (k rt r) tb ≤ 0) → V (impl e stop k) (fun _ => none) ≤ 0
theorem view_calm (leaf l v) : Calm fl K (P.fromView leaf l v) := fun e stop k h => by
  simp only [fromView, val_draw]
  exact Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => loop_new (fun _ _ => h _ _) _ _ _ _ _ fun _ _ _ _ => rfl
theorem mid_calm (coins leaf) : Calm fl K (P.mid coins leaf) := fun e stop k h => by
  simp only [mid, val_draw, val_chals]
  exact (EC_mono _ _ fun _ _ => Law.E_le _ fun _ => view_calm _ _ _ _ _ _ h).trans_eq (EC_const _ _ _)
theorem sim_calm : Calm fl K P.sim := fun e stop k h => by
  simp only [sim, val_draw, val_chals]
  exact (EC_mono _ _ fun _ _ => Law.E_le _ fun _ => view_calm _ _ _ _ _ _ h).trans_eq (EC_const _ _ _)
theorem shadow_calm {α : Type} [Fintype α] (ν : Law α) (qf) {K : Table S.Qry S.Ans Gb → Prop → ℝ} : Calm fl K (P.shadow ν qf) := fun e stop k h => by
  simp only [shadow, val_draw, val_chals, Prog.val, Option.isSome_none, Bool.false_eq_true, if_false]
  exact (EC_mono _ _ fun _ _ => Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ =>
    loop_new (fun _ _ => h _ _) _ _ _ _ _ fun _ _ _ _ => rfl).trans_eq (EC_const _ _ _)
theorem OnePress.val (k : ∀ tb o hs, D o → K tb (fin (some o) hs) ≤ 0) {impl} (c : Calm fl K impl) {A : P.Adv Gb O} (h : OnePress D A) :
    V (A.run fin impl []) (fun _ => none) ≤ 0 := by
  induction h with
  | done d => exact k _ _ _ d
  | coin _ ih => exact Law.E_le _ ih
  | press h => exact c _ _ _ fun _ r _ => (h r).val k _ _
theorem After.runs {impl} {A : P.Adv Gb O} (h : After D A) : ∀ hs tb L o, Runs (A.run fin impl hs) tb L o → ∃ x, D x ∧ o = fin (some x) hs := by
  induction h with
  | done d => exact fun _ _ _ _ r => ⟨_, d, r.2⟩
  | coin _ ih => exact fun _ _ _ _ ⟨i, r⟩ => ih i _ _ _ _ r
  | query _ _ ih => exact fun _ _ _ _ ⟨a, _, _, r, _⟩ => ih a _ _ _ _ r
theorem loop_runs {stop msg} {k : _ → _ → Pg S Gb Out} {E : Out → Prop} (s : E stop) (hk : ∀ τ x tb L o, Runs (k τ x) tb L o → E o) (ms) :
    ∀ prev τ x tb L o, Runs (P.loop true stop msg k ms prev τ x) tb L o → E o := by
  induction ms with
  | nil => exact fun _ => hk
  | cons m ms ih =>
    intro prev τ x tb L o r
    rw [loop, Runs] at r
    by_cases b : true = true ∧ (tb (P.qry x.length prev τ)).isSome = true
    · rw [if_pos b] at r; exact r.2 ▸ s
    rw [if_neg b] at r
    obtain ⟨a, _, _, r, -⟩ := r
    dsimp only at r
    by_cases g : a.1 = none <;> simp only [g, if_true, if_false] at r
    exacts [ih _ _ _ _ _ _ r, r.2 ▸ s]
/-- The simulated run ends on an output that meets D, or stops; at most one opening is written. -/
theorem OnePress.runs {A : P.Adv Gb O} (h : OnePress D A) : ∀ tb L o, Runs (A.run fin P.sim []) tb L o →
    ∃ x hs, o = fin x hs ∧ (∀ y ∈ x, D y) ∧ (hs = [] ∨ ∃ e κ lv, hs = [(e, P.root e κ lv)]) := by
  induction h with
  | done d => exact fun _ _ _ r => ⟨_, _, r.2, by simpa, .inl rfl⟩
  | coin _ ih => exact fun _ _ _ ⟨i, r⟩ => ih i _ _ _ r
  | press h =>
    intro tb L o r
    obtain ⟨l, _, _, _, _, r⟩ := chals_runs _ _ _ r
    exact loop_runs (E := fun o => ∃ x hs, o = fin x hs ∧ (∀ y ∈ x, D y) ∧ (hs = [] ∨ ∃ e κ lv, hs = [(e, P.root e κ lv)]))
      ⟨_, _, rfl, by simp, .inr ⟨_, _, _, rfl⟩⟩ (fun _ _ _ _ _ r => let ⟨x, d, e⟩ := (h _).runs _ _ _ _ r
        ⟨_, _, e, by simpa, .inr ⟨_, _, _, rfl⟩⟩) _ _ _ _ _ _ _ r
theorem After.asks {impl} {A : P.Adv Gb O} (h : After D A) : ∀ hs n, A.Asks n → (A.run fin impl hs).Asks (fun q => #{x | S.Field x q.1} ≤ 2) n := by
  induction h with
  | done => exact fun _ _ _ => trivial
  | coin _ ih => exact fun _ _ a i => ih i _ _ (a i)
  | query f _ ih => exact fun _ _ a => ⟨f, a.1, fun x => ih x _ _ (a.2 x)⟩
theorem OnePress.asks {A : P.Adv Gb O} (h : OnePress D A) : ∀ n, A.Asks n → (A.run fin P.sim []).Asks (fun q => #{x | S.Field x q.1} ≤ 2) n := by
  have c1 : ∀ i x τ, #{y | S.Field y (P.qry i x τ)} ≤ 2 := by
    rintro i (x | x) τ
    · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ f => f.1 P.leaf)).trans_le (Nat.zero_le _)
    · exact (card_le_card (t := {x}) fun y m => mem_singleton.2 (mem_filter.1 m).2.symm).trans (by simp)
  have lp : ∀ stop msg (k : _ → _ → Pg S Gb Out) n, (∀ τ c, (k τ c).Asks (fun q => #{x | S.Field x q.1} ≤ 2) n) → ∀ ms prev τ c,
      (P.loop true stop msg k ms prev τ c).Asks (fun q => #{x | S.Field x q.1} ≤ 2) (n + ms.length) := fun stop msg k n hk ms => by
    induction ms with
    | nil => exact fun _ => hk
    | cons m ms ih =>
      intro prev τ c b
      cases b
      swap; · trivial
      refine ⟨c1 _ _ _, Nat.succ_pos _, fun a => ?_⟩
      by_cases g : a.1 = none <;> simp only [g, if_true, if_false]
      exacts [ih _ _ _, trivial]
  have ch : ∀ N n i (k : _ → Pg S Gb Out), (∀ l, l.length = n → (k l).Asks (fun q => #{x | S.Field x q.1} ≤ 2) N) →
      (P.chals n i k).Asks (fun q => #{x | S.Field x q.1} ≤ 2) N := fun N n => by
    induction n with
    | zero => exact fun _ _ h => h _ rfl
    | succ n ih => exact fun _ _ h _ => ih _ _ fun l e => h _ (congrArg (· + 1) e)
  induction h with
  | done => exact fun _ _ => trivial
  | coin _ ih => exact fun _ a i => ih i _ (a i)
  | press h =>
    refine fun n a => ch _ _ _ _ fun l len _ _ _ _ => ?_
    rw [show n = n - (S.last P.id + 1) + (l.map some).length by have := a.1; simp [len]; omega]
    exact lp _ _ _ _ (fun _ _ => (h _).asks _ _ (a.2 _)) _ _ _ _
end Prover
open Prover
section
variable {G : Spec S} {P : Prover S} {O β : Type} {D : O → Prop}
/-- All calls meet E. -/
def Wp.Only {W A O : Type} (E : W → Prop) : Wp W A O → Prop
  | .done _ => True
  | .coin _ _ nx => ∀ i, (nx i).Only E
  | .ask w nx => E w ∧ ∀ a, (nx a).Only E
theorem via_after {X : Calls S} (lf : ∀ g w q, X.Means g w q → #{x | S.Field x q} ≤ 2) {k : β → X.Tab → Calls.Tm S → P.Adv Unit O}
    (h : ∀ b tr tm, After D (k b tr tm)) (p : Wp X.W X.A β) : ∀ tr tm, After D (X.via k p tr tm) := by
  induction p with
  | done => exact h _
  | coin _ _ _ ih => exact fun _ _ => .coin fun i => ih i _ _
  | ask w nx ih =>
    intro tr tm
    rw [Calls.via]
    cases tr w with
    | some a => exact ih _ _ _
    | none =>
      simp only [Option.elim_none]
      split_ifs with x
      exacts [.query (lf _ _ _ x.choose_spec.1) fun _ => .coin fun _ => ih _ _ _, .coin fun _ => ih _ _ _]
theorem via_once {X : Calls S} {k : β → X.Tab → Calls.Tm S → P.Adv Unit O} (h : ∀ b tr tm, OnePress D (k b tr tm)) (p : Wp X.W X.A β) :
    p.Only (fun w => ∀ g q, ¬ X.Means g w q) → ∀ tr tm, OnePress D (X.via k p tr tm) := by
  induction p with
  | done => exact fun _ => h _
  | coin _ _ _ ih => exact fun o _ _ => .coin fun i => ih i (o i) _ _
  | ask w nx ih =>
    intro o tr tm
    rw [Calls.via]
    cases tr w with
    | some a => exact ih _ (o.2 _) _ _
    | none =>
      rw [Option.elim_none, dif_neg fun ⟨_, m, _⟩ => o.1 _ _ m]
      exact .coin fun _ => ih _ (o.2 _) _ _
theorem ready_only (e : P.Req) : (G.ready P e).Only fun w => ∀ g q, ¬ G.Means g w q := by
  have a : ∀ (t : Tm G.Lb) (k : _ → Wp G.W G.A (Option S.Link)), (∀ x, (k x).Only fun w => ∀ g q, ¬ G.Means g w q) →
      (G.ev t k).Only fun w => ∀ g q, ¬ G.Means g w q := fun t => by
    induction t with
    | c0 => exact fun _ h => ⟨nofun, fun _ => h _⟩
    | c1 _ _ i => exact fun _ h => i _ fun _ => ⟨nofun, fun _ => h _⟩
    | c2 _ _ _ i j => exact fun _ h => i _ fun _ => j _ fun _ => ⟨nofun, fun _ => h _⟩
  refine a _ _ fun k => ?_
  split_ifs
  swap; · trivial
  induction G.need (P.x e) with
  | nil => trivial
  | cons z l ih => exact ⟨nofun, fun a => by dsimp only; split_ifs; exacts [ih, trivial]⟩
end
end LoggedLedger
