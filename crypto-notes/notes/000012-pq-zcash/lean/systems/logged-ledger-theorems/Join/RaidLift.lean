import Join.SealPress
/-! Devices on the calls that parties really make. The real run is lifted to World's game: all other parties call G as in
Calls.lift, and ask the device's rounds again after each press. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger Prog Prover
namespace Wp
variable {W A O O' : Type}
def bind : Wp W A O → (O → Wp W A O') → Wp W A O'
  | done o, f => f o
  | coin n ν nx, f => coin n ν fun i => (nx i).bind f
  | ask w nx, f => ask w fun a => (nx a).bind f
noncomputable def draw {α : Type} [Fintype α] (ν : Law α) (nx : α → Wp W A O) : Wp W A O :=
  coin _ (ν.map (Fintype.equivFin α)) fun i => nx ((Fintype.equivFin α).symm i)
/-- E holds of the last table and the output. -/
def Ens (E : (W → Option A) → O → Prop) : Wp W A O → (W → Option A) → Prop
  | done o, tr => E tr o
  | coin _ _ nx, tr => ∀ i, Ens E (nx i) tr
  | ask w nx, tr => ∀ a, tr w = none ∨ tr w = some a → Ens E (nx a) (Function.update tr w (some a))
theorem val_add [Fintype A] (μ : W → Law A) {k k1 k2} (h : ∀ tr o, k tr o ≤ k1 tr o + k2 tr o) (p : Wp W A O) :
    ∀ tr, p.val μ k tr ≤ p.val μ k1 tr + p.val μ k2 tr := by
  induction p with
  | done => exact fun _ => h _ _
  | coin _ ν _ ih => exact fun _ => (ν.E_mono fun i => ih i _).trans_eq (ν.E_add _ _)
  | ask w _ ih => intro tr; simp only [val]; cases tr w; exacts [(Law.E_mono _ fun a => ih a _).trans_eq (Law.E_add _ _ _), ih _ _]
end Wp
/-- τ_0, …, τ_i. -/
def pre {a b c : Type} : Tau a b c → List (Tau a b c)
  | .first y r => [.first y r]
  | .next τ m => pre τ ++ [.next τ m]
theorem pre_at {a b c : Type} {τ τ' : Tau a b c} {i} (l : (pre τ).length = i + 1) (p : pre τ <+: pre τ') : (pre τ').getD i τ' = τ := by
  obtain ⟨t, e⟩ := p
  rw [← e]
  cases τ <;> simp only [pre, List.length_append, List.length_singleton, Nat.add_right_cancel_iff, Nat.right_eq_add] at l <;> subst l <;> simp [pre]
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {P : Prover S} {O O' Out β : Type}
section
variable {Gb α : Type} [Fintype Gb] [Fintype α] {fl : S.Ask → Law (Gb × S.Ans)} {K : Table S.Qry S.Ans Gb → Out → ℝ} (ν : Law α) {q y}
local notation "V" => Prog.val S.oracle fl K
theorem ask_comm {q'} {nx : _ → Pg S Gb Out} {nx' : α → _ → _} (h : ∀ z tb, tb q = some y → V (nx z) tb = ν.E fun a => V (nx' a z) tb)
    {tb} (e : tb q = some y) : V (.ask q' nx) tb = ν.E fun a => V (.ask q' (nx' a)) tb := by
  simp only [Prog.val]
  cases n : tb q'.1 with
  | some z => exact h _ _ e
  | none =>
    have u : ∀ z, Function.update tb q'.1 z q = some y := fun z => by rwa [Function.update_of_ne fun c => by simp [c, n] at e]
    simp only [Option.elim_none, Law.E_add, Law.E_mul, h _ _ (u _)]
    rw [Law.E_comm _ ν, Law.E_comm _ ν]
/-- A draw after the rounds can be made before them. -/
theorem loop_comm {stop msg l} {k : _ → _ → Pg S Gb Out} {k' : α → _ → _ → _}
    (h : ∀ τ c tb, l <+: pre τ → tb q = some y → V (k τ c) tb = ν.E fun a => V (k' a τ c) tb) (ms) : ∀ prev τ c tb, l <+: pre τ →
    tb q = some y → V (P.loop false stop msg k ms prev τ c) tb = ν.E fun a => V (P.loop false stop msg (k' a) ms prev τ c) tb := by
  induction ms with
  | nil => exact fun _ => h
  | cons m ms ih =>
    intro prev τ c tb p e
    simp only [loop, Bool.false_eq_true, false_and, if_false, show ∀ (q : S.Qry) (p : Pg S Gb Out) tb, V (.peek q fun _ => p) tb = V p tb from
      fun _ _ _ => rfl]
    refine ask_comm ν (fun z tb e => ?_) e
    by_cases g : z.1 = none <;> simp only [g, if_true, if_false]
    exacts [ih _ _ _ _ (by split_ifs; exacts [p, p.trans (List.prefix_append _ _)]) e, (ν.E_const _).symm]
end
noncomputable def Prover.Adv.draw {Gb α : Type} [Fintype α] (ν : Law α) (nx : α → P.Adv Gb O) : P.Adv Gb O :=
  .coin _ (ν.map (Fintype.equivFin α)) fun i => nx ((Fintype.equivFin α).symm i)
namespace Calls
variable (X : Calls S)
abbrev Tm (S : Sys) := Table S.Qry S.Ans Unit
/-- Calls.lift, for the parties beside the devices; then k. -/
noncomputable def via (k : β → X.Tab → Tm S → P.Adv Unit O) : Wp X.W X.A β → X.Tab → Tm S → P.Adv Unit O
  | .done b, tr, tm => k b tr tm
  | .coin n ν nx, tr, tm => .coin n ν fun i => via k (nx i) tr tm
  | .ask w nx, tr, tm => (tr w).elim (if h : ∃ q, X.Means (X.gr tr) w q ∧ tm q = none then
      .query h.choose fun y => .draw (given (X.μ w) (X.read h.choose) (y.1.elim (some y.2) fun _ => none)) fun a =>
        via k (nx a) (Function.update tr w (some a)) (Function.update tm h.choose (some y))
    else .draw (X.μ w) fun a => via k (nx a) (Function.update tr w (some a)) tm) fun a => via k (nx a) tr tm
noncomputable def one (k : X.A → X.Tab → Tm S → Pg S Unit Out) (w : X.W) (tr : X.Tab) (tm : Tm S) : Pg S Unit Out :=
  (tr w).elim (if h : ∃ q, X.Means (X.gr tr) w q ∧ tm q = none then
      .ask (h.choose, none) fun y => draw (given (X.μ w) (X.read h.choose) (y.1.elim (some y.2) fun _ => none)) fun a =>
        k a (Function.update tr w (some a)) (Function.update tm h.choose (some y))
    else draw (X.μ w) fun a => k a (Function.update tr w (some a)) tm) fun a => k a tr tm
variable (P) (call : ℕ → S.Hd ⊕ S.Link → S.T → X.W)
/-- The device's rounds, on calls. An answer without coins (chance 0 for a type with no ground bits) stops the run. -/
def rounds (stop : O) (msg : List S.Chal → S.Msg) (k : S.T → List S.Chal → Wp X.W X.A O) :
    ℕ → S.Hd ⊕ S.Link → S.T → List S.Chal → Wp X.W X.A O
  | 0, _, τ, c => k τ c
  | n + 1, prev, τ, c => .ask (call c.length prev τ) fun a => (X.read (P.qry c.length prev τ) a).elim (.done stop) fun x =>
      rounds stop msg k n (.inr x.1) (if n = 0 then τ else .next τ (msg (x.2 :: c))) (x.2 :: c)
/-- The same calls again, from the last transcript. -/
def redo (τ : S.T) : ℕ → ℕ → S.Hd ⊕ S.Link → Wp X.W X.A Unit
  | 0, _, _ => .done ()
  | n + 1, i, prev => .ask (call i prev ((pre τ).getD i τ)) fun a =>
      (X.read (P.qry i prev ((pre τ).getD i τ)) a).elim (.done ()) fun x => redo τ n (i + 1) (.inr x.1)
variable {X P call} {fin : Option O → List (P.Req × S.Root) → Out} {impl : P.Impl Unit Out} {hs}
theorem via_ask (k : β → X.Tab → Tm S → P.Adv Unit O) (w nx tr tm) : (X.via k (.ask w nx) tr tm).run fin impl hs =
    X.one (fun a tr tm => (X.via k (nx a) tr tm).run fin impl hs) w tr tm := by
  rw [via, one]
  cases tr w with
  | some a => rfl
  | none => simp only [Option.elim_none]; split_ifs <;> rfl
theorem means_up {tr : X.Tab} {w a} (h : tr w = none ∨ tr w = some a) {u k} : X.gr tr u k → X.gr (Function.update tr w (some a)) u k :=
  Exists.imp fun b => .imp_left fun e => by
    rw [Function.update_apply]; split_ifs with c; exacts [by subst c; exact h.elim (fun n => nomatch n.symm.trans e) (·.symm.trans e), e]
variable {kk : Tm S → Out → ℝ} (k0 : ∀ tm o, 0 ≤ kk tm o) {c : ℕ}
local notation "V" => Prog.val S.oracle (fl S) kk
include k0
theorem one_le {seen tr tm w} (h : X.Inv seen tr tm) {f : X.A → X.Tab → ℝ} (f1 : ∀ a tr, f a tr ≤ 1) {k} {b : ℝ} (b0 : 0 ≤ b)
    (le : (X.flds w).length + seen.length ≤ c) (ih : ∀ a seen' tm', tr w = none ∨ tr w = some a → X.Inv seen' (Function.update tr w (some a)) tm' →
      seen'.length ≤ (X.flds w).length + seen.length + 1 → f a (Function.update tr w (some a)) ≤ V (k a (Function.update tr w (some a)) tm') tm' + b) :
    (tr w).elim ((X.μ w).E fun a => f a (Function.update tr w (some a))) (f · tr) ≤ V (X.one k w tr tm) tm + (b + c / Fintype.card S.Link) := by
  have v0 : ∀ p tm, 0 ≤ V p tm := fun p tm => (Law.E_nonneg _ fun _ => k0 _ _).trans (val_tree _ _ _ p tm).le
  rw [one]
  cases nw : tr w with
  | some a =>
    have := ih a seen tm (.inr nw)
    rw [← nw, Function.update_eq_self] at this
    exact (this h (by omega)).trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  | none =>
    have key : ∀ tm' : X.A → _, (∀ a, X.lk a ∉ X.flds w ++ seen → X.Inv (X.lk a :: (X.flds w ++ seen)) (Function.update tr w (some a)) (tm' a)) →
        (X.μ w).E (fun a => f a (Function.update tr w (some a))) ≤ (X.μ w).E (fun a => V (k a (Function.update tr w (some a)) (tm' a)) (tm' a)) +
          (b + c / Fintype.card S.Link) := fun tm' st => by
      refine ((X.μ w).E_mono (g := fun a => _ + (b + ind (X.lk a ∈ X.flds w ++ seen))) fun a => ?_).trans
        (((X.μ w).E_add _ _).trans_le (add_le_add le_rfl ?_))
      · by_cases s : X.lk a ∈ X.flds w ++ seen
        · rw [ind_pos s]
          exact (f1 _ _).trans (le_add_of_nonneg_of_le (v0 _ _) (le_add_of_nonneg_left b0))
        · rw [ind_neg s, add_zero]
          exact ih a _ _ (.inl nw) (st a s) (by simp)
      · rw [Law.E_add, Law.E_const]
        refine add_le_add le_rfl ((hit w (X.flds w ++ seen)).trans ?_)
        gcongr; rwa [List.length_append]
    simp only [Option.elim_none]
    split_ifs with ex
    · obtain ⟨m1, m2⟩ := ex.choose_spec
      generalize ex.choose = q at *
      refine (key (fun a => Function.update tm q (some (wr (X.read q a)))) fun a fr => h.step nw fr (fun q' y e => ?_)
        (fun q' e => ?_) fun q' e => ?_).trans_eq (congrArg (· + _) ?_)
      · rwa [Function.update_of_ne fun c => by simp [c, m2] at e]
      · rw [X.uniq _ _ _ _ h.bij e m1, Function.update_self]
      · by_cases c : q' = q
        exacts [.inr (c ▸ m1), .inl (by rwa [Function.update_of_ne c] at e)]
      · let B : Option S.Ans → X.A → ℝ := fun r a => V (k a (Function.update tr w (some a))
          (Function.update tm q (some (wr r)))) (Function.update tm q (some (wr r)))
        refine ((given_E (X.μ w) (X.read q) B).trans (X.coins _ _ _ m1 fun r => (given (X.μ w) (X.read q) r).E (B r))).trans ?_
        rw [Prog.val, m2, Option.elim_none, fl, Law.E_dirac, val_draw]
        exact congrArg₂ _ rfl (congrArg _ (Law.E_congr _ fun x => (val_draw _ _ _ _ _ _).symm))
    · rw [val_draw]
      refine key (fun _ => tm) fun a fr => h.step nw fr (fun _ _ => _root_.id) (fun q e => ?_) fun _ => .inl
      obtain ⟨u, y, e'⟩ := h.src q fun z => ex ⟨q, e, z⟩
      exact absurd (X.func _ _ _ _ h.bij e e' ▸ nw) y
variable {k : X.Tab → Out → ℝ} (k1 : ∀ tr o, k tr o ≤ 1) {z : ℕ} {b : ℝ} (b0 : 0 ≤ b)
include k1 b0
theorem via_le {E} {f : β → Wp X.W X.A Out} {g : β → X.Tab → Tm S → P.Adv Unit O} (hk : ∀ x tr tm seen, X.Inv seen tr tm → E tr x →
    seen.length + z ≤ c → (f x).val X.μ k tr ≤ V ((g x tr tm).run fin impl hs) tm + b) (p : Wp X.W X.A β) : ∀ tr tm seen n m,
    X.Inv seen tr tm → p.Ens E tr → p.Costs (fun w => (X.flds w).length) n m → seen.length + m + n + z ≤ c →
    (p.bind f).val X.μ k tr ≤ V ((X.via g p tr tm).run fin impl hs) tm + (b + n * (c / Fintype.card S.Link)) := by
  induction p with
  | done x => exact fun _ _ _ _ _ h e _ le => (hk x _ _ _ h e (by omega)).trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  | coin n ν nx ih =>
    exact fun tr tm _ _ _ h e x le => (ν.E_mono fun i => ih i _ _ _ _ _ h (e i) (x i) le).trans_eq
      ((ν.E_add _ _).trans (congrArg _ (ν.E_const _)))
  | ask w nx ih =>
    intro tr tm seen n m h e ⟨n0, cm, x⟩ le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
    dsimp only at cm
    rw [via_ask]
    exact (one_le k0 h (c := c) (f := fun a => ((nx a).bind f).val X.μ k) (fun _ => Wp.val_le _ k1 _) (b := b + n * (c / Fintype.card S.Link))
      (by positivity) (by omega) fun a _ _ u i l => ih a _ _ _ _ _ i (e a u) (x a) (by dsimp only; omega)).trans_eq (by push_cast; ring)
theorem rounds_le {stop msg φ} {f : S.T → List S.Chal → Wp X.W X.A Out} {g : S.T → List S.Chal → X.Tab → Tm S → P.Adv Unit O}
    (st : ∀ tr tm, k tr stop ≤ kk tm stop) (hk : ∀ τ l tr tm seen, X.Inv seen tr tm → seen.length + z ≤ c →
      (f τ l).val X.μ k tr ≤ V ((g τ l tr tm).run fin impl hs) tm + b) (n) : ∀ prev τ l tr tm seen, X.Inv seen tr tm →
    (0 < n → (pre τ).length = l.length + 1) → (∀ i x τ, i < l.length + n → x = prev ∧ i = l.length ∨ x.isRight →
      (X.flds (call i x τ)).length ≤ φ ∧ X.Means (X.gr tr) (call i x τ) (P.qry i x τ)) → seen.length + n * (φ + 1) + z ≤ c →
    (X.rounds P call stop msg f n prev τ l).val X.μ k tr ≤ V (P.loop false stop msg (fun τ' l' =>
      (X.via (fun _ => g τ' l') (X.redo P call τ' n l.length prev) tr tm).run fin impl hs) (List.replicate n none) prev τ l) tm +
      (b + n * (c / Fintype.card S.Link)) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ h _ _ le => (hk _ _ _ _ _ h (by omega)).trans_eq (by simp; rfl)
  | succ n ih =>
    intro prev τ l tr tm seen h len mn le
    obtain ⟨fd, m1⟩ := mn _ prev τ (by omega) (.inl ⟨rfl, rfl⟩)
    rw [Nat.succ_mul] at le
    let R := fun a (tr' : X.Tab) (tm' : Tm S) τ' l' => (X.via (fun _ => g τ' l') ((X.read (P.qry l.length prev τ) a).elim (.done ())
      fun x => X.redo P call τ' n (l.length + 1) (.inr x.1)) tr' tm').run fin impl hs
    let L := fun k (y : Option Unit × S.Ans) => if y.1 = none then P.loop false stop msg k (List.replicate n none) (.inr y.2.1)
      (if List.replicate n (none : Option S.Chal) = [] then τ else .next τ (msg (y.2.2 :: l))) (y.2.2 :: l) else (.done stop : Pg S Unit Out)
    refine (one_le k0 h (c := c) (f := fun a => Wp.val X.μ k _) (fun _ => Wp.val_le _ k1 _) (b := b + n * (c / Fintype.card S.Link))
      (k := fun a tr' tm' => (tm' (P.qry l.length prev τ)).elim (.done stop) (L (R a tr' tm'))) (by positivity) (by omega)
      fun a _ _ u i ln => ?_).trans_eq (congrArg₂ _ ?_ (by push_cast; ring))
    · have up := fun w q m => X.reach (X.gr tr) (X.gr (Function.update tr _ (some a))) w q (fun _ => True) m (fun _ _ => trivial) fun _ _ e _ => ⟨means_up u e, fun _ _ => trivial⟩
      rw [i.agree _ a _ (Function.update_self _ _ _) (up _ _ m1)]
      dsimp only [R]
      cases X.read (P.qry l.length prev τ) a with
      | none => exact (st _ _).trans (le_add_of_nonneg_right (by positivity))
      | some x =>
        simp only [L, wr, Option.elim_some, if_true, List.replicate_eq_nil_iff]
        refine ih _ _ (x.2 :: l) _ _ _ i (fun p => ?_) (fun j y t lt e => (mn j y t (by rw [List.length_cons] at lt; omega)
          (.inr (e.elim (fun e => e.1 ▸ rfl) _root_.id))).imp_right (up _ _)) (by omega)
        rw [if_neg p.ne', pre, List.length_append, len n.succ_pos]; rfl
    have cm : ∀ (ν : Law X.A) (k' : X.A → S.T → List S.Chal → Pg S Unit Out) y tb, tb (P.qry l.length prev τ) = some y → (∀ τ' l' tb, tb (P.qry l.length prev τ) = some y →
        V (X.one (fun a tr tm => R a tr tm τ' l') (call l.length prev τ) tr tm) tb = ν.E fun a => V (k' a τ' l') tb) →
        V (L (fun τ' l' => (X.via (fun _ => g τ' l') (X.redo P call τ' (n + 1) l.length prev) tr tm).run fin impl hs) y) tb =
        ν.E fun a => V (L (k' a) y) tb := fun ν k' y tb e x => by
      by_cases u : y.1 = none <;> simp only [L, u, if_true, if_false]
      swap; · exact (ν.E_const _).symm
      refine loop_comm ν (l := pre τ) (fun τ' l' tb p e => ?_) _ _ _ _ _ (by split_ifs; exacts [List.prefix_rfl, List.prefix_append _ _]) e
      rw [redo, via_ask, pre_at (len n.succ_pos) p]
      exact x τ' l' tb e
    show _ = V (.ask (P.qry l.length prev τ, none) (L _)) tm
    unfold one at cm ⊢
    cases nw : tr (call l.length prev τ) with
    | some a =>
      have e := h.agree _ _ _ nw m1
      rw [nw] at cm
      rw [Prog.val, e, Option.elim_some, Option.elim_some, cm (X.μ (call 0 prev τ)) (fun _ => R a tr tm) _ _ e fun _ _ _ _ => (Law.E_const _ _).symm,
        Law.E_const]
      dsimp only
      rw [e]; rfl
    | none =>
      have m2 : tm (P.qry l.length prev τ) = none := by_contra fun y => (h.src _ y).elim fun u e => e.1 (X.func _ _ _ _ h.bij m1 e.2 ▸ nw)
      have ex : ∃ q, X.Means (X.gr tr) (call l.length prev τ) q ∧ tm q = none := ⟨_, m1, m2⟩
      simp only [nw, Option.elim_none, dif_pos ex, X.uniq _ _ _ _ h.bij ex.choose_spec.1 m1] at cm ⊢
      have e := fun y => cm _ (fun a => R a (Function.update tr _ (some a)) (Function.update tm _ (some y))) y _
        (Function.update_self _ _ tm) fun _ _ _ e => by rw [Prog.val, e, Option.elim_some, val_draw]
      simp only [Prog.val, m2, Option.elim_none, val_draw, Function.update_self, Option.elim_some, e]
omit k0 k1 b0
theorem adv_mono {Gb : Type} (a : P.Adv Gb O) : ∀ {n n'}, n ≤ n' → a.Asks n → a.Asks n' := by
  induction a with
  | done => exact fun _ => _root_.id
  | coin _ _ _ ih => exact fun le h i => ih i le (h i)
  | query _ _ ih => exact fun le h => ⟨h.1.trans_le le, fun x => ih x (by omega) (h.2 x)⟩
  | press _ _ ih => exact fun le h => ⟨h.1.trans le, fun x => ih x (by omega) (h.2 x)⟩
theorem via_asks {g : β → X.Tab → Tm S → P.Adv Unit O} (hk : ∀ x tr tm, (g x tr tm).Asks z) {κ} (p : Wp X.W X.A β) :
    ∀ tr tm n m n', p.Costs κ n m → n + z ≤ n' → (X.via g p tr tm).Asks n' := by
  induction p with
  | done => exact fun _ _ _ _ _ _ le => adv_mono _ (by omega) (hk _ _ _)
  | coin _ _ _ ih => exact fun _ _ _ _ _ h le i => ih i _ _ _ _ _ (h i) le
  | ask w nx ih =>
    intro tr tm n m n' ⟨n0, _, x⟩ le
    rw [via]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _ (x _) (by omega)
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [⟨by omega, fun _ _ => ih _ _ _ _ _ _ (x _) (by omega)⟩, fun _ => ih _ _ _ _ _ _ (x _) (by omega)]
theorem redo_costs (τ n) : ∀ i prev, (X.redo P call τ n i prev).Costs (fun _ => 0) n 0 := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih => exact fun i prev => ⟨n.succ_pos, le_rfl, fun a => by dsimp only; cases X.read _ a; exacts [trivial, ih _ _]⟩
variable {Pos Col Str : Type} [Inhabited Col] {U : Wires X.A Pos Col Str} {em} {D : U.Tab → O → Prop}
theorem lazy_mono {Gb : Type} {a : P.Adv Gb O} {ts n} (h : a.Lazy U D ts n) : ∀ {n'}, n ≤ n' → a.Lazy U D ts n' := by
  induction h with
  | done x => exact fun _ => .done x
  | coin _ ih => exact fun le => .coin fun i => ih i le
  | query lt h => exact fun le => .query (lt.trans_le le) h
  | press lt h => exact fun le => .press (lt.trans le) h
  | call w x lt h => exact fun le => .call w x (lt.trans_le le) h
theorem Beside.via (h : X.Beside U em) {g : β → X.Tab → Tm S → P.Adv Unit O} (hk : ∀ x tr tm, (g x tr tm).Lazy U D (tr ∘ em) z) {κ}
    (p : Wp X.W X.A β) : ∀ tr tm n m n', p.Costs κ n m → n + z ≤ n' → (X.via g p tr tm).Lazy U D (tr ∘ em) n' := by
  induction p with
  | done => exact fun _ _ _ _ _ _ le => lazy_mono (hk _ _ _) (by omega)
  | coin _ _ _ ih => exact fun _ _ _ _ _ x le => .coin fun i => ih i _ _ _ _ _ (x i) le
  | ask w nx ih =>
    intro tr tm n m n' ⟨n0, _, x⟩ le
    rw [Calls.via]
    cases e : tr w with
    | some a => exact ih _ _ _ _ _ _ (x _) (by omega)
    | none =>
      rw [Option.elim_none]
      by_cases r : ∃ u, em u = w
      · obtain ⟨u, rfl⟩ := r
        rw [dif_neg fun ⟨_, y, _⟩ => h.apart _ _ _ y, h.law]
        exact .call (nx := fun a => X.via g (nx a) (Function.update tr _ (some a)) tm) u e (by omega : n - 1 + z < n') fun a =>
          Function.update_comp_eq_of_injective tr h.inj u _ ▸ ih a _ _ _ _ _ (x a) le_rfl
      · have k := fun a tm => Function.update_comp_eq_of_forall_ne tr (some a) (fun u y => r ⟨u, y⟩) ▸ ih a _ tm _ _ _ (x a) le_rfl
        split_ifs
        exacts [.query (by omega) fun _ => .coin fun _ => k _ _, .coin fun _ => lazy_mono (k _ _) (by omega)]
end Calls
end LoggedLedger
