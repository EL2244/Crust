import PaidTheft.LateRaid
/-! Parties that run a program, ask the device once, rebuild the record of its approval from its answer and go on with it. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par Prog
def tauFst {a b c : Type} : Tau a b c → Tau a b c
  | .first y r => .first y r
  | .next τ _ => tauFst τ
def tauPrv {a b c : Type} : Tau a b c → Tau a b c
  | .first y r => .first y r
  | .next τ _ => τ
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]
namespace Prover
variable {P : Prover S} {Gb O Out : Type} [Fintype Gb] (c0 : S.Cl) (e0 : P.Req) (D0 : O → Prop) (D1 : P.Resp → O → Prop)
/-- Coins and queries without c0, then at most one press, on e0. -/
inductive Uses : P.Adv Gb O → Prop
  | done {o} : D0 o → Uses (.done o)
  | coin {n μ nx} : (∀ i, Uses (nx i)) → Uses (.coin n μ nx)
  | query {q nx} : #{x | S.Field x q} ≤ 2 → (∀ id i p d, q ≠ .step id i p d c0) → (∀ a, Uses (nx a)) → Uses (.query q nx)
  | press {nx} : (∀ r, After (D1 r) (nx r)) → Uses (.press e0 nx)
variable {c0 e0 D0 D1} {fin : Option O → List (P.Req × S.Root) → Out} {fl : S.Ask → Law (Gb × S.Ans)} {K : Table S.Qry S.Ans Gb → Out → ℝ}
local notation "V" => Prog.val S.oracle fl K
theorem After.top {D : O → Prop} {A : P.Adv Gb O} (h : After D A) : After (fun _ => True) A := by
  induction h with
  | done => exact .done trivial
  | coin _ ih => exact .coin ih
  | query f _ ih => exact .query f ih
theorem Uses.late {A : P.Adv Gb O} (h : Uses c0 e0 D0 D1 A) : Late c0 (fun _ => True) A := by
  induction h with
  | done => exact .once (.done trivial)
  | coin _ ih => exact .coin ih
  | query f n _ ih => exact .query f n ih
  | press h => exact .once (.press fun r => (h r).top)
theorem After.val1 {D : O → Prop} {hs} (k : ∀ tb o, D o → K tb (fin (some o) hs) ≤ 0) {impl} {A : P.Adv Gb O} (h : After D A) : ∀ tb, V (A.run fin impl hs) tb ≤ 0 := by
  induction h with
  | done d => exact fun _ => k _ _ d
  | coin _ ih => exact fun _ => Law.E_le _ fun i => ih i _
  | @query q _ _ _ ih =>
    intro tb
    simp only [Adv.run, Prog.val]
    cases tb q
    exacts [add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (S.oracle.γ1 _)) (Law.E_le _ fun _ => ih _ _))
      (mul_nonpos_of_nonneg_of_nonpos (S.oracle.γ0 _) (Law.E_le _ fun _ => ih _ _)), ih _ _]
theorem Uses.val (k0 : ∀ tb o, D0 o → K tb (fin (some o) []) ≤ 0) (k1 : ∀ tb o r rt, D1 r o → K tb (fin (some o) [(e0, rt)]) ≤ 0) {impl} (c : Calm' c0 fl K impl)
    {A : P.Adv Gb O} (h : Uses c0 e0 D0 D1 A) : ∀ tb, Clear c0 tb → V (A.run fin impl []) tb ≤ 0 := by
  induction h with
  | done d => exact fun _ _ => k0 _ _ d
  | press h => exact fun tb u => c _ _ _ _ u fun rt r _ => (h r).val1 (fun _ _ => k1 _ _ r rt) _
  | coin _ ih => exact fun _ u => Law.E_le _ fun i => ih i _ u
  | @query q _ _ n _ ih =>
    intro tb u
    have up : ∀ a, Clear c0 (Function.update tb q a) := fun a _ _ _ _ => (Function.update_of_ne (n _ _ _ _).symm _ _).trans (u _ _ _ _)
    simp only [Adv.run, Prog.val]
    cases tb q
    exacts [add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (S.oracle.γ1 _)) (Law.E_le _ fun _ => ih _ _ (up _)))
      (mul_nonpos_of_nonneg_of_nonpos (S.oracle.γ0 _) (Law.E_le _ fun _ => ih _ _ (up _))), ih _ _ u]
/-- Programmed rounds stop, or go on with the same first value; the first query is in the log as programmed. -/
theorem loop_first' {stop msg} {k : _ → _ → Pg S Gb Out} (l : List S.Chal) : ∀ prev τ x tb L o, Runs (P.loop true stop msg k (l.map some) prev τ x) tb L o →
    o = stop ∨ (∃ τ' x' tb' L', tauFst τ' = tauFst τ ∧ Runs (k τ' x') tb' L' o) ∧ (l ≠ [] → ∃ ρ a, ((P.qry x.length prev τ, some ρ), a) ∈ L) := by
  induction l with
  | nil => exact fun _ _ _ _ _ _ r => .inr ⟨⟨_, _, _, _, rfl, r⟩, (absurd rfl ·)⟩
  | cons m ms ih =>
    intro prev τ x tb L o r
    rw [List.map_cons, loop, Runs] at r
    by_cases b : true = true ∧ (tb (P.qry x.length prev τ)).isSome = true
    · rw [if_pos b] at r; exact .inl r.2
    rw [if_neg b] at r
    obtain ⟨a, _, _, r, u⟩ := r
    dsimp only at r u
    by_cases g : a.1 = none <;> simp only [g, if_true, if_false] at r
    swap; · exact .inl r.2
    rw [if_pos ⟨by simpa using b, g⟩] at u
    refine (ih _ _ _ _ _ _ r).imp_right fun ⟨⟨τ', x', tb', L', e, y⟩, _⟩ => ⟨⟨τ', x', tb', L', e.trans ?_, y⟩, fun _ => ⟨m, a.2, by rw [u]; exact .head _⟩⟩
    split_ifs <;> rfl
theorem chals_len {k : List S.Chal → Pg S Gb Out} {tb L o} : ∀ n i, Runs (P.chals n i k) tb L o → ∃ l, l.length = n ∧ Runs (k l) tb L o := fun n => by
  induction n generalizing k with
  | zero => exact fun _ r => ⟨_, rfl, r⟩
  | succ n ih => exact fun _ ⟨_, r⟩ => (ih _ r).elim fun l h => ⟨_ :: l, congrArg (· + 1) h.1, h.2⟩
theorem Uses.runs {A : P.Adv Gb O} (h : Uses c0 e0 D0 D1 A) : ∀ tb L o, Runs (A.run fin P.sim []) tb L o → (∃ y, D0 y ∧ o = fin (some y) []) ∨
    ∃ κ lv, o = fin none [(e0, P.root e0 κ lv)] ∨ ∃ y r ρ a, D1 r y ∧ o = fin (some y) [(e0, P.root e0 κ lv)] ∧
      tauFst r.1 = .first (P.y e0) (P.root e0 κ lv) ∧ ((P.first e0 lv κ, some ρ), a) ∈ L := by
  induction h with
  | done d => exact fun _ _ _ r => .inl ⟨_, d, r.2⟩
  | coin _ ih => exact fun _ _ _ ⟨i, r⟩ => ih i _ _ _ r
  | query _ _ _ ih =>
    rintro _ _ _ ⟨a, _, _, r, u⟩
    refine (ih a _ _ _ r).imp_right fun ⟨κ, lv, x⟩ => ⟨κ, lv, x.imp_right fun ⟨y, r, ρ, b, x1, x2, x3, x4⟩ => ⟨y, r, ρ, b, x1, x2, x3, ?_⟩⟩
    split_ifs at u <;> subst u
    exacts [.tail _ x4, x4]
  | press h =>
    intro tb L o r
    obtain ⟨l, ln, _, _, _, _, r⟩ := chals_len _ _ r
    refine .inr ⟨_, _, (loop_first' _ _ _ _ _ _ _ r).imp_right fun ⟨⟨τ, _, _, _, e, y⟩, z⟩ => ?_⟩
    obtain ⟨x, d, u⟩ := (h _).runs _ _ _ _ y
    obtain ⟨ρ, a, m⟩ := z (by rintro rfl; cases ln)
    exact ⟨x, _, ρ, a, d, u, e, m⟩
end Prover
open Prover
namespace Wp
variable {W A O : Type} [Fintype A] {μ : W → Law A} {U : W → Prop}
theorem val_draw {α : Type} [Fintype α] (ν : Law α) (nx : α → Wp W A O) (k tr) : (draw ν nx).val μ k tr = ν.E fun a => (nx a).val μ k tr :=
  (Law.E_map _ _ _).trans (Law.E_congr _ fun a => by simp only [Equiv.symm_apply_apply])
theorem val_local {k : (W → Option A) → O → ℝ} (hk : ∀ tb tb' o, (∀ w, U w → tb w = tb' w) → k tb o = k tb' o) {p : Wp W A O} :
    ∀ {n} tr tr', p.Within U n → (∀ w, U w → tr w = tr' w) → p.val μ k tr = p.val μ k tr' := by
  induction p with
  | done o => exact fun _ _ _ => hk _ _ _
  | coin _ ν _ ih => exact fun _ _ u e => Law.E_congr _ fun i => ih i _ _ (u i) e
  | ask w _ ih =>
    intro n tr tr' u e
    rw [val, val, ← e w u.1]
    cases tr w with
    | some a => exact ih a _ _ (u.2.2 a) e
    | none => exact Law.E_congr _ fun a => ih a _ _ (u.2.2 a) fun v x => by by_cases c : v = w <;> simp [Function.update_apply, c, e v x]
/-- A program on calls in U, judged on calls in U, may start from any table without them. -/
theorem local_ge {Q K : (W → Option A) → Prop} (hQ : ∀ tb tb', (∀ w, U w → tb w = tb' w) → (Q tb ↔ Q tb')) {p : Wp W A Unit} {n ε} (u : p.Within U n)
    (b : p.val μ (fun tb _ => ind (¬ Q tb)) (fun _ => none) ≤ ε) {tr} (fr : ∀ w, U w → tr w = none) (k : ∀ tb, Ext U tr tb → Q tb → K tb) :
    1 - ε ≤ p.val μ (fun tb _ => ind (K tb)) tr := by
  rw [val_local (fun tb tb' _ e => by rw [hQ tb tb' e]) _ tr u fun w x => (fr w x).symm] at b
  refine le_trans ?_ (val_mono (k := fun tb _ => -1 * ind (¬ Q tb) + 1) u fun tb _ x => ?_)
  · rw [val_affine (-1) 1 fun tb _ => ind (¬ Q tb)]; linarith
  · rw [ind_not]
    exact le_trans (by linarith) (ind_mono (k tb x))
end Wp
section
variable {G : Spec S} {P : Prover S} {O O' Out β : Type}
variable (P) in
/-- The digests and clear parts of a are those of the answer τ. -/
def Prover.From (e : P.Req) (nv : S.Sl → S.NV) (τ : S.T) (a : S.Rec) : Prop := (a.id = P.id ∧ a.hd = P.x e ∧ a.nv = nv) ∧ (∀ i, 2 < i → a.st i = a.st 0) ∧
  ((a.st 0).d, (a.st 0).cl) = (S.D P.id 0 (tauFst τ), P.cl (tauFst τ)) ∧ ((a.st 1).d, (a.st 1).cl) = (S.D P.id 1 (tauPrv τ), P.cl (tauPrv τ)) ∧
  ((a.st 2).d, (a.st 2).cl) = (S.D P.id 2 τ, P.cl τ)
variable (G P) in
noncomputable def Spec.rebuilt (e : P.Req) (nv : S.Sl → S.NV) (τ : S.T) (a0 a1 a2 : G.A) : S.Rec :=
  let s := fun i τ a => (⟨S.D P.id i τ, P.cl τ, G.lk a, (G.par P.id i a).getD default⟩ : S.Step)
  ⟨P.id, P.x e, fun i => if i = 1 then s 1 (tauPrv τ) a1 else if i = 2 then s 2 τ a2 else s 0 (tauFst τ) a0, nv⟩
variable (G P) in
/-- The device's three calls again. -/
noncomputable def Spec.reask (e : P.Req) (nv : S.Sl → S.NV) (τ : S.T) : Wp G.W G.A S.Rec := G.ev (G.ty P.id) fun k =>
  .ask (G.round P k 0 (.inl (P.x e)) (tauFst τ)) fun a0 => .ask (G.round P k 1 (.inr (G.lk a0)) (tauPrv τ)) fun a1 =>
    .ask (G.round P k 2 (.inr (G.lk a1)) τ) fun a2 => .done (G.rebuilt P e nv τ a0 a1 a2)
theorem Spec.reask_outs (e nv τ) : (G.reask P e nv τ).Outs (P.From e nv τ) := by
  have a : ∀ (t : Tm G.Lb) (k : _ → Wp G.W G.A S.Rec), (∀ x, (k x).Outs (P.From e nv τ)) → (G.ev t k).Outs (P.From e nv τ) := fun t => by
    induction t with
    | c0 => exact fun _ h _ => h _
    | c1 _ _ i => exact fun _ h => i _ fun _ _ => h _
    | c2 _ _ _ i j => exact fun _ h => i _ fun _ => j _ fun _ _ => h _
  exact a _ _ fun _ _ _ _ => ⟨⟨rfl, rfl, rfl⟩, fun i l => (if_neg (by omega)).trans (if_neg (by omega)), rfl, rfl, rfl⟩
theorem Spec.ev_known {t : G.calls.Tab} {u k} (h : G.Ev (G.calls.gr t) u k) {Φ} : ∀ f : S.Link → Wp G.W G.A β,
    (G.ev u f).val (fun _ => G.μ) Φ t = (f k).val (fun _ => G.μ) Φ t := by
  have c : ∀ {l ks k} (nx : S.Link → Wp G.W G.A β), G.calls.gr t (.con l ks) k →
      (Wp.ask (.con l ks) fun a => nx (G.lk a)).val (fun _ => G.μ) Φ t = (nx k).val (fun _ => G.μ) Φ t := by
    rintro l ks _ nx ⟨a, x, rfl⟩
    change (t (.con l ks)).elim _ _ = _
    rw [x]; rfl
  induction h with
  | c0 e => exact fun f => c f e
  | c1 _ e i => exact fun f => (i _).trans (c f e)
  | c2 _ _ e i j => exact fun f => (i _).trans ((j _).trans (c f e))
/-- No press; outputs meet A. -/
def Pw.Quiet (A : O → Prop) : Pw G P O → Prop
  | .done o => A o
  | .coin _ _ nx => ∀ i, (nx i).Quiet A
  | .ask _ nx => ∀ a, (nx a).Quiet A
  | .press _ _ => False
theorem Pw.lift_quiet {f : O' → Pw G P O} {A D} (h : ∀ o, A o → (f o).Quiet D) (p : Wp G.W G.A O') : p.Outs A → (Pw.lift f p).Quiet D := by
  induction p with
  | done => exact h _
  | coin _ _ _ ih => exact fun c i => ih i (c i)
  | ask _ _ ih => exact fun c i => ih i (c i)
theorem Wp.outs_top {W A O : Type} (p : Wp W A O) : p.Outs fun _ => True := by
  induction p with
  | done => trivial
  | coin _ _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem Pw.Quiet.all {A D : O → Prop} (h : ∀ o, A o → D o) (a : Pw G P O) : a.Quiet A → a.All D := by
  induction a with
  | done => exact h _
  | coin _ _ _ ih => exact fun c i => ih i (c i)
  | ask _ _ ih => exact fun c i => ih i (c i)
  | press => exact False.elim
theorem Pw.Quiet.after (lf : ∀ id, S.leaf id) (g : G.calls.Tab → O → O') {A} (a : Pw G P O) : a.Quiet A → ∀ tr tm,
    After (fun x => ∃ tr o, A o ∧ x = g tr o) (a.flat g tr tm) := by
  induction a with
  | done => exact fun c _ _ => .done ⟨_, _, c, rfl⟩
  | coin _ _ _ ih => exact fun c _ _ => .coin fun i => ih i (c i) _ _
  | ask _ _ ih => exact fun c _ _ => via_after (X := G.calls) (fun _ _ _ => Spec.two lf) (fun a => ih a (c a)) _ _ _
  | press => exact False.elim
variable (p : Wp G.W G.A β) (e : P.Req) (nv : S.Sl → S.NV) (q : β → S.Rec → Wp G.W G.A Unit) (out : β → S.Rec → O) (idle : O)
/-- After the answer r: rebuild the record a, run q, output. -/
noncomputable def Pw.rest (g : β) (r : Option P.Resp) : Pw G P O :=
  r.elim (.done idle) fun r => Pw.lift (fun a => Pw.lift (fun _ => .done (out g a)) (q g a)) (G.reask P e nv r.1)
/-- Run p, ask the device, use its answer. -/
noncomputable def Pw.use : Pw G P O := Pw.lift (fun g => .press e (Pw.rest e nv q out idle g)) p
theorem Pw.rest_quiet (g r) : (Pw.rest e nv q out idle g (some r)).Quiet fun o => ∃ g a, P.From e nv r.1 a ∧ o = out g a :=
  Pw.lift_quiet (fun a x => Pw.lift_quiet (fun _ _ => by exact ⟨g, a, x, rfl⟩) _ (Wp.outs_top _)) _ (Spec.reask_outs e nv r.1)
theorem use_flat (lf : ∀ id, S.leaf id) {c0} (f : G.calls.Tab → O → O') : ∀ n, p.Within (G.Off c0) n → ∀ tr tm,
    Uses c0 e (fun x => ∃ tr, x = f tr idle) (fun r x => ∃ tr o, (∃ g a, P.From e nv r.1 a ∧ o = out g a) ∧ x = f tr o) ((Pw.use p e nv q out idle).flat f tr tm) := by
  have vo : ∀ {D0 D1} {γ : Type} {k : γ → G.calls.Tab → Calls.Tm S → P.Adv Unit O'} (h : ∀ b tr tm, Uses c0 e D0 D1 (k b tr tm)) (p : Wp G.calls.W G.calls.A γ),
      p.Only (fun w => ∀ g q, ¬ G.calls.Means g w q) → ∀ tr tm, Uses c0 e D0 D1 (G.calls.via k p tr tm) := fun h p => by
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
  induction p with
  | done g =>
    exact fun _ _ tr tm => vo (by
      rintro (_ | k) tr tm
      exacts [.done ⟨_, rfl⟩, .press fun r => via_after (X := G.calls) (fun _ _ _ => Spec.two lf)
        (fun _ => (Pw.Quiet.after lf f _ (Pw.rest_quiet e nv q out idle g r))) _ _ _]) _ (ready_only e) _ _
  | coin _ _ _ ih => exact fun n w tr tm => .coin fun i => ih i n (w i) tr tm
  | ask w nx ih =>
    intro n u tr tm
    change Uses _ _ _ _ (G.calls.via (fun a => (Pw.use (nx a) e nv q out idle).flat f) (@Wp.ask G.calls.W G.calls.A _ w .done) tr tm)
    rw [Calls.via.eq_def]
    dsimp only
    cases tr w with
    | some x => exact ih x _ (u.2.2 x) _ _
    | none =>
      simp only [Option.elim_none]
      split_ifs with x
      · refine .query (Spec.two lf x.choose_spec.1) (fun id i p d q => ?_) fun _ => .coin fun _ => ih _ _ (u.2.2 _) _ _
        have m : G.Means _ w _ := q ▸ x.choose_spec.1
        cases m with
        | l0 => exact u.1 _ _ _ _ rfl
        | l1 => exact u.1 _ _ _ _ rfl
        | n0 n => exact n (lf _)
        | n1 n => exact n (lf _)
      · exact .coin fun _ => ih _ _ (u.2.2 _) _ _
/-- The real device answers, and the record rebuilt from its answer is on the table. -/
theorem use_real {c0} (hc : ∀ τ, P.cl τ = c0) (hl : S.last P.id = 2) {fin : Option O → _ → Out} {coins} (ok : G.full (P.x e) ∧ G.need (P.x e) = [])
    {K : G.calls.Tab → Out → ℝ} (K0 : ∀ tb o, 0 ≤ K tb o) {c : ℝ} (c0' : 0 ≤ c) {Sup : P.Rc → Prop} (sup : ∀ f : P.Rc → ℝ, (∀ r, Sup r → c ≤ f r) → c ≤ (coins e).E f)
    {tb : G.calls.Tab} (fr : ∀ k i p d, tb (.leaf k i p d c0) = none) (g : β)
    (h : ∀ r κ (s : P.Pos → S.Salt) ρ0 ρ1 a t, Sup r → let rt := P.root e κ fun p => S.h (P.col (s p) (P.f r p))
      Wp.Ext G.Plain tb t → P.From e nv (.next (.next (.first (P.y e) rt) (P.msg r [ρ0])) (P.msg r [ρ1, ρ0])) a → (a.st 0).ρ = ρ0 → (a.st 1).ρ = ρ1 → G.Asked t a →
      c ≤ (q g a).val (fun _ => G.μ) (fun t _ => K t (fin (some (out g a)) [(e, rt)])) t) :
    c ≤ ((Pw.press (G := G) e (Pw.rest e nv q out idle g)).real fin coins []).val (fun _ => G.μ) K tb := by
  let I := fun (j : ℕ) (t : G.calls.Tab) => Wp.Ext G.Plain tb t ∧ ∀ k i p d, j ≤ i → t (.leaf k i p d c0) = none
  have ge : ∀ {α : Type} [Fintype α] (ν : Law α) {f : α → ℝ}, (∀ a, c ≤ f a) → c ≤ ν.E f := fun ν _ x => (ν.E_const c).ge.trans (ν.E_mono x)
  have step : ∀ k i prev τ stop (nx : S.Ans → Wp G.W G.A Out) (t : G.calls.Tab), i ≤ 2 → I i t → (∀ a ρ t', G.par P.id i a = some ρ → I (i + 1) t' → Wp.Ext G.Plain t t' →
      t' (G.round P k i prev τ) = some a → c ≤ (nx (G.lk a, ρ)).val (fun _ => G.μ) K t') →
      c ≤ (Wp.ask (G.round P k i prev τ) fun a => (G.read (P.qry i prev τ) a).elim (.done stop) nx).val (fun _ => G.μ) K t := fun k i prev τ stop nx t l j x => by
    have z : t (G.round P k i prev τ) = none := by rw [Spec.round, hc]; exact j.2 _ _ _ _ le_rfl
    change c ≤ (t (G.round P k i prev τ)).elim _ _
    rw [z]
    have co := G.coins P.id i (by omega) fun x => c * ind (x ≠ none)
    rw [P.plain, pow_zero, sub_self, zero_mul, zero_add, one_mul, Law.E_congr _ (g := fun _ => c)
      (fun _ => (congrArg _ (ind_pos (Option.some_ne_none _))).trans (mul_one _)), Law.E_const] at co
    refine co.ge.trans (Law.E_mono _ fun a => ?_)
    change c * ind ((G.par P.id i a).map (G.lk a, ·) ≠ none) ≤ Wp.val _ _ (((G.par P.id i a).map (G.lk a, ·)).elim _ _) _
    cases y : G.par P.id i a with
    | none => exact (mul_eq_zero_of_right _ (ind_neg (by simp))).le.trans (K0 _ _)
    | some ρ =>
      refine (mul_le_of_le_one_right c0' (ind_le_one _)).trans (x a ρ _ y ⟨j.1.trans (.update z nofun a), fun k' i' p d u => ?_⟩ (.update z nofun a) (Function.update_self ..))
      exact (Function.update_of_ne (fun q => by have := (Wq.leaf.inj q).2.1; omega) _ _).trans (j.2 _ _ _ _ (by omega))
  have con : ∀ l ks (nx : G.A → Wp G.W G.A Out) (t : G.calls.Tab), I 0 t → (∀ a (t' : G.calls.Tab), I 0 t' → Wp.Ext G.Plain t t' → t' (.con l ks) = some a → c ≤ (nx a).val (fun _ => G.μ) K t') →
      c ≤ (Wp.ask (.con l ks) nx).val (fun _ => G.μ) K t := by
    intro l ks nx t i x
    change c ≤ (t (.con l ks)).elim _ _
    cases z : t (.con l ks) with
    | some a => exact x a t i (.refl _) z
    | none =>
      exact ge _ fun a => x a _ ⟨i.1.trans (.update z nofun a), fun _ _ _ _ u => (Function.update_of_ne (by intro q; cases q) _ _).trans (i.2 _ _ _ _ u)⟩
        (Wp.Ext.update z nofun a) (Function.update_self ..)
  have ev : ∀ (f : Option S.Link → Wp G.W G.A Out) (u : Tm G.Lb) (k : _ → Wp G.W G.A (Option S.Link)) (t : G.calls.Tab), I 0 t →
      (∀ x t', I 0 t' → Wp.Ext G.Plain t t' → G.Ev (G.calls.gr t') u x → c ≤ ((k x).bind f).val (fun _ => G.μ) K t') →
      c ≤ ((G.ev u k).bind f).val (fun _ => G.μ) K t := fun f u => by
    induction u with
    | c0 => exact fun _ _ i x => con _ _ _ _ i fun a _ j y z => x _ _ j y (.c0 ⟨a, z, rfl⟩)
    | c1 _ _ a => exact fun _ _ i x => a _ _ i fun _ _ i y v => con _ _ _ _ i fun a _ j y' z => x _ _ j (y.trans y') (.c1 (v.grow y') ⟨a, z, rfl⟩)
    | c2 _ _ _ a b =>
      exact fun _ _ i x => a _ _ i fun _ _ i y v => b _ _ i fun _ _ i y1 v1 => con _ _ _ _ i fun a _ j y' z =>
        x _ _ j ((y.trans y1).trans y') (.c2 ((v.grow y1).grow y') (v1.grow y') ⟨a, z, rfl⟩)
  refine ev _ _ _ _ ⟨.refl _, fun _ _ _ _ _ => fr _ _ _ _⟩ fun k t i _ v => ?_
  rw [if_pos ok.1, ok.2]
  simp only [Spec.chk, Wp.bind, Option.elim_some]
  refine le_of_le_of_eq (sup _ fun r sr => ?_) (Wp.val_draw (coins e) _ _ _).symm
  refine le_of_le_of_eq (ge _ fun κ => ?_) (Wp.val_draw _ _ _ _).symm
  refine le_of_le_of_eq (ge _ fun s => ?_) (Wp.val_draw _ _ _ _).symm
  rw [hl]
  refine step _ 0 _ _ _ _ _ (by omega) i fun a0 ρ0 t0 p0 i0 x0 y0 => step _ 1 _ _ _ _ _ (by omega) i0 fun a1 ρ1 t1 p1 i1 x1 y1 =>
    step _ 2 _ _ _ _ _ (by omega) i1 fun a2 ρ2 t2 p2 i2 x2 y2 => ?_
  have v2 := ((v.grow x0).grow x1).grow x2
  replace y0 := x2.1 _ _ (x1.1 _ _ y0)
  replace y1 := x2.1 _ _ y1
  have key : ∀ (w : G.W) a (nx : G.A → Wp G.W G.A S.Rec) Φ, t2 w = some a → (Wp.ask w nx).val (fun _ => G.μ) Φ t2 = (nx a).val (fun _ => G.μ) Φ t2 := fun w a nx Φ x => by
    change (t2 w).elim _ _ = _
    rw [x]; rfl
  refine le_of_le_of_eq ?_ ((Pw.lift_real _ _).trans ((Spec.ev_known v2 _).trans ((key _ _ _ _ y0).trans ((key _ _ _ _ y1).trans ((key _ _ _ _ y2).trans (Pw.lift_real _ _)))))).symm
  refine h r κ s ρ0 ρ1 _ t2 sr i2.1 ⟨⟨rfl, rfl, rfl⟩, fun i l => (if_neg (by omega)).trans (if_neg (by omega)), rfl, rfl, rfl⟩
    (congrArg (·.getD default) p0) (congrArg (·.getD default) p1) ⟨fun i (l : S.last P.id < i) => (if_neg (by omega)).trans (if_neg (by omega)), fun i (l : i ≤ S.last P.id) => ?_⟩
  rw [hl] at l
  interval_cases i
  exacts [⟨_, a0, .l0 P.leaf v2 ⟨ok.1, fun z u => absurd (ok.2 ▸ u : z ∈ []) nofun⟩, y0, rfl, p0.trans (congrArg (fun x => some (x.getD default)) p0).symm⟩,
    ⟨_, a1, .l1 P.leaf v2, y1, rfl, p1.trans (congrArg (fun x => some (x.getD default)) p1).symm⟩,
    ⟨_, a2, .l1 P.leaf v2, y2, rfl, p2.trans (congrArg (fun x => some (x.getD default)) p2).symm⟩]
end
end LoggedLedger
