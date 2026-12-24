import Extraction.LastFork
/-! The simulation lemma: an adversary with oracle queries and Approve calls; honest prover, hybrids, simulator.
Programs are written as means of a continuation k. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
namespace Law
variable {α : Type} [Fintype α] (μ : Law α)
/-- μ given A. -/
noncomputable def given (A : α → Prop) (h : 0 < μ.P A) : Law α where
  w a := μ.w a * ind (A a) / μ.P A
  nonneg a := div_nonneg (mul_nonneg (μ.nonneg a) (ind_nonneg _)) h.le
  total := by rw [← sum_div]; exact div_self h.ne'
theorem given_on {A : α → Prop} (h) {a} (n : (μ.given A h).w a ≠ 0) : A a := by_contra fun c => n (by simp [given, ind_neg c])
/-- A draw that meets A may be drawn again from μ given A. -/
theorem redraw {A : α → Prop} [DecidablePred A] (h) (u v : α → ℝ) :
    μ.E (fun b => if A b then (μ.given A h).E v else u b) = μ.E fun b => if A b then v b else u b := by
  have e : ∀ f : α → ℝ, μ.E (fun b => if A b then f b else u b) =
      μ.E (fun b => ind (A b) * f b) + μ.E fun b => ind (¬ A b) * u b := fun f =>
    (μ.E_congr fun b => by by_cases c : A b <;> simp [ind, c]).trans (μ.E_add _ _)
  rw [e, e, μ.E_mul']
  refine congrArg (· + _) ?_
  change μ.P A * _ = _
  simp only [E, given, mul_sum]
  exact sum_congr rfl fun a _ => by have := h.ne'; unfold P E at this ⊢; field_simp
theorem E_congr' {f g : α → ℝ} (h : ∀ a, μ.w a ≠ 0 → f a = g a) : μ.E f = μ.E g :=
  le_antisymm (μ.E_mono' fun a n => (h a n).le) (μ.E_mono' fun a n => (h a n).ge)
end Law
variable {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]

/-- The approval type: grinding bits g, nonces, salts, requests, the honest IOP prover and the challenges that it refuses. -/
structure Prover (S : Sys) [Fintype S.Nonce] [Fintype S.Salt] where
  id : S.Ty
  (Gb Rc Req : Type)
  [finG : Fintype Gb] [finR : Fintype Rc]
  zero : Gb
  gl : S.Query → Law Gb
  /-- law of the nonce, by round and tries left -/
  nl : ℕ → ℕ → Law S.Nonce
  sl : Law S.Salt
  cap : ℕ
  root : (Fin (S.iop id).ℓ → S.Hash) → S.Hash
  /-- a request holds the instance and the witness -/
  (x : Req → S.Stmt) (y : Req → S.Port)
  coins : Req → Law Rc
  f : Rc → ℕ → S.Sym
  msg : Rc → List (S.Chal × S.Msg) → S.Chal → S.Msg
  /-- after the challenges l, newest first, the prover refuses ρ and tries again. The prover never reaches an l that holds a refused
  challenge, so no can be taken false there. -/
  no : List S.Chal → S.Chal → Prop
  answers : ∀ l, 0 < ((S.iop id).law l.length).P fun ρ => ¬ no l ρ
attribute [instance] Prover.finG Prover.finR

namespace Prover
variable (P : Prover S)
abbrev Full := P.Gb × S.Link × S.Chal
abbrev Table := S.Query → Option P.Full
abbrev T := Tau S.Port S.Hash S.Nonce S.Msg
abbrev Pos := Fin (S.iop P.id).ℓ
abbrev Chals := Fin ((S.iop P.id).last + 1) → S.Chal
/-- τ_r, all leaves, and the opened columns with salts: stub and body follow from these. -/
abbrev Resp := Option (T (S := S) × (P.Pos → S.Hash) × (P.Pos → Option (S.Sym × S.Salt)))
/-- Messages and opened columns. -/
abbrev View := (Fin (S.iop P.id).last → S.Msg) × (P.Pos → Option S.Sym)
noncomputable def full (q : S.Query) : Law P.Full := (P.gl q).prod (S.oracle.law q)
/-- The challenges before round i, newest first. -/
def hist (ρ : P.Chals) : Fin ((S.iop P.id).last + 1) → List S.Chal := Fin.induction [] fun i l => ρ i.castSucc :: l
/-- The prover refuses none of these challenges. -/
def Answered (ρ : P.Chals) : Prop := ∀ i, ¬ P.no (P.hist ρ i) (ρ i)
abbrev Past := {l : List S.Chal // l.length ≤ (S.iop P.id).last}
noncomputable instance : Fintype P.Past := (List.finite_length_le _ _).fintype
/-- A plan names the next challenge after each history. -/
noncomputable def plans : Law (P.Past → S.Chal) :=
  Law.pi fun l => ((S.iop P.id).law l.1.length).given (fun ρ => ¬ P.no l.1 ρ) (P.answers l.1)
def next (φ : P.Past → S.Chal) (l : List S.Chal) (b : S.Chal) : S.Chal := if h : l.length ≤ _ then φ ⟨l, h⟩ else b
def walk (φ : P.Past → S.Chal) : ℕ → List S.Chal := Nat.rec [] fun _ l => P.next φ l (φ ⟨[], Nat.zero_le _⟩) :: l
def along (φ : P.Past → S.Chal) : P.Chals := fun i => P.next φ (P.walk φ i) (φ ⟨[], Nat.zero_le _⟩)
/-- Challenges drawn round by round, each from its law given that the prover answers it. -/
noncomputable def chals : Law P.Chals := P.plans.map P.along
theorem hist_along (φ i) : P.hist (P.along φ) i = P.walk φ i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => simp only [hist, Fin.induction_succ] at ih ⊢; rw [ih]; rfl
theorem walk_len (φ) : ∀ n, (P.walk φ n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (walk_len φ n)
theorem plans_on {φ} (n : P.plans.w φ ≠ 0) (l : List S.Chal) (h : l.length ≤ (S.iop P.id).last) (b) : ¬ P.no l (P.next φ l b) := by
  rw [next, dif_pos h]
  exact Law.given_on _ (P.answers l) (prod_ne_zero_iff.mp n ⟨l, h⟩ (mem_univ _))
theorem along_answered {φ} (n : P.plans.w φ ≠ 0) : P.Answered (P.along φ) := fun i => by
  rw [hist_along]; exact P.plans_on n _ ((P.walk_len φ i).trans_le (Nat.le_of_lt_succ i.2)) _
theorem chals_congr {f g : P.Chals → ℝ} (h : ∀ ρ, P.Answered ρ → f ρ = g ρ) : P.chals.E f = P.chals.E g :=
  (Law.E_map _ _ f).trans ((Law.E_congr' _ fun _ w => h _ (P.along_answered w)).trans (Law.E_map _ _ g).symm)
/-- A try passes if g = 0 and the prover answers the challenge. -/
def Pass (c : List (S.Chal × S.Msg)) (a : P.Full) : Prop := a.1 = P.zero ∧ ¬ P.no (c.map Prod.fst) a.2.2
def Has (q : S.Query) (x : S.Stmt) (d : S.Dig) : Prop := q.id = P.id ∧ q.x = x ∧ q.ds.getLast? = some d
structure St where
  i : Fin ((S.iop P.id).last + 1)
  τ : S.Nonce → T (S := S)
  ds : List S.Dig
  lk : Option S.Link
  c : List (S.Chal × S.Msg)

/-- The prover's loop. pick says which challenge is recorded for a new query that passes. With halt = some v the run
stops, with value v, if a first-round triple is already in the table. -/
noncomputable def loop (x : S.Stmt) (halt : Option ℝ)
    (pick : Fin ((S.iop P.id).last + 1) → List (S.Chal × S.Msg) → S.Chal → S.Chal)
    (msg : Fin (S.iop P.id).last → List (S.Chal × S.Msg) → S.Chal → S.Msg)
    (k : P.Table → Option (T (S := S) × S.Chal) → ℝ) : ℕ → P.St → P.Table → ℝ
  | 0, _, tb => k tb none
  | n+1, st, tb => (P.nl st.i n).E fun ν =>
      let d := S.D P.id st.i (st.τ ν)
      let q : S.Query := ⟨P.id, st.i, x, d :: st.ds, st.lk⟩
      let go (a : P.Full) (tb : P.Table) : ℝ :=
        if P.Pass st.c a then
          if h : st.i < (S.iop P.id).last then
            let m := msg ⟨st.i, h⟩ st.c a.2.2
            loop x halt pick msg k n ⟨.succ ⟨st.i, h⟩, .next (st.τ ν) m, d :: st.ds, some a.2.1, (a.2.2, m) :: st.c⟩ tb
          else k tb (some (st.τ ν, a.2.2))
        else loop x halt pick msg k n st tb
      if halt ≠ none ∧ st.i = 0 ∧ ∃ q', tb q' ≠ none ∧ P.Has q' x d then halt.getD 0 else
      (tb q).elim ((P.full q).E fun a =>
        let a' := if P.Pass st.c a then (a.1, a.2.1, pick st.i st.c a.2.2) else a
        go a' (Function.update tb q (some a'))) (go · tb)
def init (y : S.Port) (rt : S.Hash) : P.St := ⟨0, .first y rt, [], none, []⟩
noncomputable def cols (r : P.Rc) (ρ : S.Chal) (p : P.Pos) : Option S.Sym :=
  if p.val ∈ (S.iop P.id).pos ρ then some (P.f r p) else none
/-- The honest prover. -/
noncomputable def real (halt : Option ℝ) (e : P.Req) (tb : P.Table) (k : P.Table → P.Resp → ℝ) : ℝ :=
  (P.coins e).E fun r => (Law.pi fun _ : P.Pos => P.sl).E fun s =>
    let lv := fun p : P.Pos => S.h (S.leaf (s p, P.f r p))
    P.loop (P.x e) halt (fun _ _ ρ => ρ) (fun _ => P.msg r)
      (fun tb o => k tb (o.map fun z => (z.1, lv, fun p => (P.cols r z.2 p).map (·, s p)))) P.cap (P.init (P.y e) (P.root lv)) tb
/-- The loop of Sim, from challenges, a view, salts and unopened leaves u. -/
noncomputable def simLoop (x : S.Stmt) (y : S.Port) (tb : P.Table) (k : P.Table → P.Resp → ℝ) (ρ : P.Chals) (v : P.View)
    (s : P.Pos → S.Salt) (u : P.Pos → S.Hash) : ℝ :=
  let lv := fun p => (v.2 p).elim (u p) fun c => S.h (S.leaf (s p, c))
  P.loop x (some 0) (fun i _ _ => ρ i) (fun i _ _ => v.1 i)
    (fun tb o => k tb (o.map fun z => (z.1, lv, fun p => (v.2 p).map (·, s p)))) P.cap (P.init y (P.root lv)) tb
def pre (r : P.Rc) (ρ : P.Chals) : Fin ((S.iop P.id).last + 1) → List (S.Chal × S.Msg) :=
  Fin.induction [] fun i c => (ρ i.castSucc, P.msg r c (ρ i.castSucc)) :: c
/-- The honest view on given challenges. -/
noncomputable def view (r : P.Rc) (ρ : P.Chals) : P.View :=
  (fun i => P.msg r (P.pre r ρ i.castSucc) (ρ i.castSucc), P.cols r (ρ (Fin.last _)))
/-- The distinguisher's prover for the distinguishing hypothesis: unopened leaves come from a leaf oracle on the chosen column. -/
noncomputable def mid (leaf : S.Sym → Law S.Hash) (e : P.Req) (tb : P.Table) (k : P.Table → P.Resp → ℝ) : ℝ :=
  P.chals.E fun ρ => (P.coins e).E fun r => (Law.pi fun _ : P.Pos => P.sl).E fun s =>
    (Law.pi fun p : P.Pos => leaf (P.f r p)).E (P.simLoop (P.x e) (P.y e) tb k ρ (P.view r ρ) s)
noncomputable def hashLeaf (c : S.Sym) : Law S.Hash := P.sl.map fun s => S.h (S.leaf (s, c))
/-- Sim(X); z X ρ is the mean over the views that the simulator of the simulation hypothesis outputs. -/
noncomputable def sim (z : S.Stmt × S.Port → P.Chals → (P.View → ℝ) → ℝ) (e : P.Req) (tb : P.Table)
    (k : P.Table → P.Resp → ℝ) : ℝ :=
  P.chals.E fun ρ => z (P.x e, P.y e) ρ fun v => (Law.pi fun _ : P.Pos => P.sl).E fun s =>
    (Law.pi fun _ : P.Pos => Law.uniform S.Hash).E (P.simLoop (P.x e) (P.y e) tb k ρ v s)

/-- All other parties: coins, queries to G, Approve; at the end an event. -/
inductive Adv (P : Prover S) where
  | done (ev : P.Table → Prop)
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Adv P)
  | query (q : S.Query) (next : P.Full → Adv P)
  | approve (e : P.Req) (next : P.Resp → Adv P)
/-- Mean of c times the indicator of the event, with impl answering Approve. -/
noncomputable def val (c : ℝ) (impl : P.Req → P.Table → (P.Table → P.Resp → ℝ) → ℝ) : P.Adv → P.Table → ℝ
  | .done ev, tb => c * ind (ev tb)
  | .coin _ μ nx, tb => μ.E fun i => val c impl (nx i) tb
  | .query q nx, tb => (tb q).elim ((P.full q).E fun a => val c impl (nx a) (Function.update tb q (some a)))
      fun a => val c impl (nx a) tb
  | .approve e nx, tb => impl e tb fun tb r => val c impl (nx r) tb

/-- a is the value without stops, b with stops counted 0, c the probability of a stop. -/
def Rel (a b c : ℝ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a ≤ b + c ∧ a ≤ 1
theorem Rel.mean {α : Type} [Fintype α] (μ : Law α) {a b c : α → ℝ} (h : ∀ x, Rel (a x) (b x) (c x)) :
    Rel (μ.E a) (μ.E b) (μ.E c) :=
  ⟨μ.E_nonneg fun x => (h x).1, μ.E_mono fun x => (h x).2.1, (μ.E_mono fun x => (h x).2.2.1).trans (μ.E_add _ _).le,
    μ.E_le fun x => (h x).2.2.2⟩
theorem Rel.ite {p : Prop} {_ : Decidable p} {a b c : ℝ} (h : Rel a b c) : Rel a (if p then 0 else b) (if p then 1 else c) := by
  split_ifs
  exacts [⟨le_rfl, h.1.trans h.2.1, by linarith [h.2.2.2], h.2.2.2⟩, h]
theorem loop_rel (x pick msg) {k k0 k1} (h : ∀ tb o, Rel (k tb o) (k0 tb o) (k1 tb o)) (n : ℕ) : ∀ st tb,
    Rel (P.loop x none pick msg k n st tb) (P.loop x (some 0) pick msg k0 n st tb) (P.loop x (some 1) pick msg k1 n st tb) := by
  induction n with
  | zero => intro st tb; exact h _ _
  | succ n ih =>
    intro st tb
    refine Rel.mean _ fun ν => ?_
    simp only [ne_eq, not_true_eq_false, false_and, if_false, reduceCtorEq, not_false_eq_true, true_and, Option.getD_some]
    refine Rel.ite ?_
    cases tb _
    · refine Rel.mean _ fun a => ?_
      split_ifs <;> first | exact ih _ _ | exact h _ _
    · simp only [Option.elim_some]
      split_ifs <;> first | exact ih _ _ | exact h _ _
theorem val_rel (A : P.Adv) : ∀ tb, Rel (P.val 1 (P.real none) A tb) (P.val 1 (P.real (some 0)) A tb)
    (P.val 0 (P.real (some 1)) A tb) := by
  induction A with
  | done ev => intro tb; simp [val, Rel, ind_nonneg, ind_le_one]
  | coin n μ nx ih => intro tb; exact Rel.mean _ fun i => ih i tb
  | query q nx ih => intro tb; simp only [val]; cases tb q; exacts [Rel.mean _ fun a => ih a _, ih _ _]
  | approve e nx ih => intro tb; exact Rel.mean _ fun r => Rel.mean _ fun s => P.loop_rel _ _ _ (fun _ _ => ih _ _) _ _ _

theorem loop_pick (x halt msg k) {pick pick'} (n : ℕ) : ∀ (st : P.St) tb, (∀ j c, st.c.length ≤ c.length → pick j c = pick' j c) →
    P.loop x halt pick msg k n st tb = P.loop x halt pick' msg k n st tb := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro st tb h
    have up : ∀ (hl : st.i < (S.iop P.id).last) τ ds lk z tb, P.loop x halt pick msg k n ⟨.succ ⟨st.i, hl⟩, τ, ds, lk, z :: st.c⟩ tb =
        P.loop x halt pick' msg k n ⟨.succ ⟨st.i, hl⟩, τ, ds, lk, z :: st.c⟩ tb :=
      fun hl _ _ _ _ _ => ih _ _ fun j c hj => h j c (Nat.le_of_succ_le hj)
    simp only [loop, up, fun tb => ih st tb h, h st.i st.c le_rfl]
/-- Drawing the challenges first does not change the law. -/
theorem loop_first (x halt msg k) (n : ℕ) : ∀ (st : P.St) tb, st.c.length = st.i →
    P.plans.E (fun φ => P.loop x halt (fun _ c => P.next φ (c.map Prod.fst)) msg k n st tb) =
      P.loop x halt (fun _ _ ρ => ρ) msg k n st tb := by
  induction n with
  | zero => intro _ _ _; exact Law.E_const _ _
  | succ n ih =>
    intro st tb len
    refine (Law.E_comm _ _ _).trans (Law.E_congr _ fun ν => ?_)
    let on := fun pick (a : P.Full) tb => if h : st.i < (S.iop P.id).last then
      P.loop x halt pick msg k n ⟨.succ ⟨st.i, h⟩, .next (st.τ ν) (msg ⟨st.i, h⟩ st.c a.2.2), S.D P.id st.i (st.τ ν) :: st.ds, some a.2.1,
        (a.2.2, msg ⟨st.i, h⟩ st.c a.2.2) :: st.c⟩ tb else k tb (some (st.τ ν, a.2.2))
    let pk := fun (φ : P.Past → S.Chal) (_ : Fin ((S.iop P.id).last + 1)) (c : List (S.Chal × S.Msg)) => P.next φ (c.map Prod.fst)
    have o : ∀ a tb, P.plans.E (fun φ => on (pk φ) a tb) = on (fun _ _ ρ => ρ) a tb := fun a tb => by
      dsimp only [on]
      split_ifs
      exacts [ih _ _ (congrArg (· + 1) len), Law.E_const _ _]
    let q : S.Query := ⟨P.id, st.i, x, S.D P.id st.i (st.τ ν) :: st.ds, st.lk⟩
    let B := halt ≠ none ∧ st.i = 0 ∧ ∃ q', tb q' ≠ none ∧ P.Has q' x (S.D P.id st.i (st.τ ν))
    change P.plans.E (fun φ => if B then halt.getD 0 else (tb q).elim ((P.full q).E fun a =>
        (fun a' => if P.Pass st.c a' then on (pk φ) a' (Function.update tb q (some a')) else
          P.loop x halt (pk φ) msg k n st (Function.update tb q (some a')))
        (if P.Pass st.c a then (a.1, a.2.1, pk φ st.i st.c a.2.2) else a))
        fun a => if P.Pass st.c a then on (pk φ) a tb else P.loop x halt (pk φ) msg k n st tb) =
      if B then halt.getD 0 else (tb q).elim ((P.full q).E fun a =>
        (fun a' => if P.Pass st.c a' then on (fun _ _ ρ => ρ) a' (Function.update tb q (some a')) else
          P.loop x halt (fun _ _ ρ => ρ) msg k n st (Function.update tb q (some a')))
        (if P.Pass st.c a then (a.1, a.2.1, a.2.2) else a))
        fun a => if P.Pass st.c a then on (fun _ _ ρ => ρ) a tb else P.loop x halt (fun _ _ ρ => ρ) msg k n st tb
    by_cases c : B
    · simp only [if_pos c]; exact Law.E_const _ _
    simp only [if_neg c]
    cases tb q with
    | some a =>
      simp only [Option.elim_some]
      split_ifs
      exacts [o _ _, ih _ _ len]
    | none =>
      simp only [Option.elim_none, ite_self, full, Sys.oracle, Law.E_prod]
      refine (Law.E_comm _ _ _).trans (Law.E_congr _ fun g => (Law.E_comm _ _ _).trans (Law.E_congr _ fun lk => ?_))
      by_cases hg : g = P.zero
      swap
      · have f : ∀ z, ¬ P.Pass st.c (g, z) := fun z h => hg h.1
        simp only [f, if_false]
        exact (Law.E_comm _ _ _).trans (Law.E_congr _ fun _ => ih _ _ len)
      have f : ∀ b, P.Pass st.c (g, lk, b) ↔ ¬ P.no (st.c.map Prod.fst) b := fun b => and_iff_right hg
      have le : (st.c.map Prod.fst).length ≤ (S.iop P.id).last := by rw [List.length_map, len]; exact Nat.le_of_lt_succ st.i.2
      have e : ((S.iop P.id).law st.i) = (S.iop P.id).law (st.c.map Prod.fst).length := by rw [List.length_map, len]
      simp only [f]
      rw [show (S.iop q.id).law q.i = _ from e]
      refine (Law.E_comm _ _ _).trans (Eq.trans (Law.E_congr _ fun b => ?_) (Law.redraw _ (P.answers (st.c.map Prod.fst))
        (fun b => P.loop x halt (fun _ _ ρ => ρ) msg k n st (Function.update tb q (some (g, lk, b))))
        fun b => on (fun _ _ ρ => ρ) (g, lk, b) (Function.update tb q (some (g, lk, b)))))
      by_cases r : P.no (st.c.map Prod.fst) b
      · simp only [r, not_true_eq_false, if_false, f]; exact ih _ _ len
      simp only [r, not_false_eq_true, if_true, f]
      let F := fun φ b => on (pk φ) (g, lk, b) (Function.update tb q (some (g, lk, b)))
      let l0 : P.Past := ⟨st.c.map Prod.fst, le⟩
      refine (Law.E_congr' _ (g := fun φ => F φ (φ l0)) fun φ w => ?_).trans ((Law.pi_resample _ l0 F fun φ b => funext fun b' => ?_).trans
        ((Law.E_comm _ _ _).trans (Law.E_congr _ fun _ => o _ _)))
      · rw [if_pos (P.plans_on w _ le _)]; simp only [F, pk, next, dif_pos le, l0]
      · dsimp only [F, on]
        split_ifs with hl
        · refine P.loop_pick _ _ _ _ _ _ _ fun j c hc => funext fun _ => dite_congr rfl (fun _ => Function.update_of_ne (fun e => ?_) _ _) fun _ => rfl
          have := congrArg (·.1.length) e
          simp only [l0, List.length_cons, List.length_map] at hc this
          omega
        · rfl
theorem pre_fst (r : P.Rc) (ρ : P.Chals) (i) : (P.pre r ρ i).map Prod.fst = P.hist ρ i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => simp only [pre, hist, Fin.induction_succ, List.map_cons] at ih ⊢; rw [ih]
/-- Until a stop, the queries are new or repeat failed tries, so the challenges used are those drawn first. -/
theorem loop_known (x v r k) (ρ : P.Chals) (an : P.Answered ρ) {pick} (hp : ∀ i b, pick i (P.pre r ρ i) b = ρ i) (n : ℕ) :
    ∀ (st : P.St) tb, st.c = P.pre r ρ st.i →
    ((st.i = 0 ∧ st.ds = []) ∨ ∃ d, st.ds.getLast? = some d ∧
      ∀ q a, tb q = some a → P.Has q x d → st.i ≤ q.i → q.i = st.i ∧ ¬ P.Pass st.c a) →
    P.loop x (some v) pick (fun _ => P.msg r) k n st tb = P.loop x (some v) (fun i _ _ => ρ i)
      (fun i _ _ => (P.view r ρ).1 i) (fun tb o => k tb (o.map fun z => (z.1, ρ (Fin.last _)))) n st tb := by
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro st tb hc inv
    refine Law.E_congr _ fun ν => ?_
    dsimp only
    refine ite_congr rfl (fun _ => rfl) fun ns => ?_
    generalize S.D P.id st.i (st.τ ν) = d at ns ⊢
    obtain ⟨d1, l1, old⟩ : ∃ d1, (d :: st.ds).getLast? = some d1 ∧
        ∀ q a, tb q = some a → P.Has q x d1 → st.i ≤ q.i → q.i = st.i ∧ ¬ P.Pass st.c a := by
      rcases inv with ⟨h0, he⟩ | ⟨d1, h1, h2⟩
      · exact ⟨d, by simp [he], fun q a h hq _ => (ns ⟨by simp, h0, q, by simp [h], hq⟩).elim⟩
      · exact ⟨d1, by simp [List.getLast?_cons, h1], h2⟩
    cases hq : tb ⟨P.id, st.i, x, d :: st.ds, st.lk⟩ with
    | some a => simp only [Option.elim_some, if_neg (old _ a hq ⟨rfl, rfl, l1⟩ le_rfl).2]; exact ih _ _ hc inv
    | none =>
      refine Law.E_congr _ fun a => ?_
      by_cases hg : P.Pass st.c a
      · have e0 : pick st.i st.c a.2.2 = ρ st.i := by rw [hc]; exact hp _ _
        have ok : P.Pass st.c (a.1, a.2.1, ρ st.i) := ⟨hg.1, by rw [hc, pre_fst]; exact an _⟩
        simp only [hg, e0, ok, if_true]
        split_ifs with hl
        · have e : P.msg r st.c (ρ st.i) = (P.view r ρ).1 ⟨st.i, hl⟩ := by rw [hc]; rfl
          rw [← e]
          refine ih _ _ (by simp only [pre, Fin.induction_succ, hc]; rfl) (Or.inr ⟨d1, l1, fun q b h hh le => ?_⟩)
          rw [Function.update_of_ne (by rintro rfl; exact Nat.not_succ_le_self _ le)] at h
          exact (Nat.not_succ_le_self _ ((old q b h hh (Nat.le_of_succ_le le)).1 ▸ le :)).elim
        · rw [show Fin.last _ = st.i from Fin.ext (by have := st.i.2; simp; omega)]; rfl
      · simp only [hg, if_false]
        refine ih _ _ hc (inv.imp (fun h => h) fun ⟨d2, h1, h2⟩ => ⟨d2, h1, fun q b h hh le => ?_⟩)
        rw [Function.update_apply] at h
        split_ifs at h with e
        exacts [⟨by rw [e], Option.some.inj h ▸ hg⟩, h2 q b h hh le]

theorem pi_split {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] (μ : Law α) (φ : ι → α → β)
    (A : ι → Prop) (F : (ι → α) → (ι → β) → ℝ)
    (hF : ∀ s s' u u', (∀ p, A p → s p = s' p) → (∀ p, ¬ A p → u p = u' p) → F s u = F s' u') :
    (Law.pi fun _ => μ).E (fun s => (Law.pi fun p => μ.map (φ p)).E (F s)) =
    (Law.pi fun _ => μ).E fun s => F s fun p => φ p (s p) := by
  have m : ∀ G : (ι → β) → ℝ, (Law.pi fun p => μ.map (φ p)).E G = (Law.pi fun _ => μ).E fun t => G fun p => φ p (t p) := by
    intro G
    rw [← Law.E_map (Law.pi fun _ => μ) (fun t p => φ p (t p)) G]
    refine sum_congr rfl fun u _ => congrArg (· * G u) ?_
    simp only [Law.pi, Law.map]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_ite_zero]; simp [funext_iff]
  have inv : Function.Involutive fun z : (ι → α) × (ι → α) =>
      ((fun p => if A p then z.1 p else z.2 p), fun p => if A p then z.2 p else z.1 p) := fun z => by
    ext p <;> by_cases h : A p <;> simp [h]
  simp only [m]
  refine (Law.E_prod _ _ fun z : (ι → α) × (ι → α) => F z.1 fun p => φ p (z.2 p)).symm.trans (Eq.trans ?_
    ((Law.E_prod _ (Law.pi fun _ : ι => μ) fun z => F z.1 fun p => φ p (z.1 p)).trans
      (Law.E_congr _ fun s => Law.E_const _ (F s fun p => φ p (s p)))))
  unfold Law.E
  rw [← inv.bijective.sum_comp]
  refine sum_congr rfl fun z _ => congrArg₂ _ ?_ (hF _ _ _ _ (fun p h => if_pos h) fun p h => by simp [h])
  simp only [Law.prod, Law.pi, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by split_ifs; exacts [rfl, mul_comm _ _]
theorem real_eq_mid : P.real (some 0) = P.mid P.hashLeaf := by
  funext e tb k
  unfold real mid
  rw [Law.E_comm P.chals]
  refine Law.E_congr _ fun r => Eq.trans ?_ (Law.E_congr _ fun ρ => (pi_split P.sl (fun (p : P.Pos) s => S.h (S.leaf (s, P.f r p)))
    (fun p => p.val ∈ (S.iop P.id).pos (ρ (Fin.last _))) _ fun s s' u u' h1 h2 => ?_).symm)
  · rw [Law.E_comm P.chals]
    refine Law.E_congr _ fun s => (P.loop_first _ _ _ _ _ _ _ rfl).symm.trans (Eq.trans (Law.E_congr' _ fun φ w =>
      (P.loop_known _ _ r _ (P.along φ) (P.along_answered w) (fun i _ => by
        have := (P.walk_len φ i).trans_le (Nat.le_of_lt_succ i.2)
        simp only [pre_fst, hist_along, along, next, dif_pos this]) _ _ _ rfl
        (Or.inl ⟨rfl, rfl⟩)).trans ?_) (Law.E_map _ _ _).symm)
    generalize P.along φ = ρ
    have : (fun p => ((P.view r ρ).2 p).elim (S.h (S.leaf (s p, P.f r p))) fun c => S.h (S.leaf (s p, c))) =
        fun p : P.Pos => S.h (S.leaf (s p, P.f r p)) := funext fun p => by
      simp only [view, cols]; split_ifs <;> rfl
    simp only [simLoop, this, Option.map_map]
    rfl
  · have a : (fun p => ((P.view r ρ).2 p).elim (u p) fun c => S.h (S.leaf (s p, c))) =
        fun p => ((P.view r ρ).2 p).elim (u' p) fun c => S.h (S.leaf (s' p, c)) := funext fun p => by
      simp only [view, cols]; split_ifs with h; exacts [by rw [h1 p h]; rfl, h2 p h]
    have b : (fun p => ((P.view r ρ).2 p).map (·, s p)) = fun p => ((P.view r ρ).2 p).map (·, s' p) := funext fun p => by
      simp only [view, cols]; split_ifs with h; exacts [by rw [h1 p h], rfl]
    simp only [simLoop, a, b]

/-- The simulation lemma. (Z1) is asked only of challenges that the prover answers. -/
theorem simulation (z : S.Stmt × S.Port → P.Chals → (P.View → ℝ) → ℝ)
    (Z1 : ∀ e ρ g, P.Answered ρ → z (P.x e, P.y e) ρ g = (P.coins e).E fun r => g (P.view r ρ)) (A : P.Adv) (tb : P.Table) {γ ζ1 : ℝ}
    (Z2 : |P.val 1 (P.mid P.hashLeaf) A tb - P.val 1 (P.mid fun _ => Law.uniform S.Hash) A tb| ≤ γ)
    (Z3 : P.val 0 (P.real (some 1)) A tb ≤ ζ1) :
    |P.val 1 (P.real none) A tb - P.val 1 (P.sim z) A tb| ≤ ζ1 + γ := by
  have e : P.sim z = P.mid fun _ => Law.uniform S.Hash := by
    funext e tb k
    exact P.chals_congr fun ρ an => Z1 _ _ _ an
  obtain ⟨-, h1, h2, -⟩ := P.val_rel A tb
  rw [e, abs_le] at *
  rw [real_eq_mid] at h1 h2
  constructor <;> linarith [Z2.1, Z2.2]
end Prover
end TapeTheorems
