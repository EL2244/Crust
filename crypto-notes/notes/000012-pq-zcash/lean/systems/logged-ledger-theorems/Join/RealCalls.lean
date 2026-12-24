import Join.ShortHeaders
/-! G on the calls that parties really make. A call holds digests (types, statements, inner names) where the block game holds
what they digest; G answers raw strings, whose law does not read the table. The run is lifted to the block game; the verdicts
agree unless a new link was seen before. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger WitnessLedger.Par Prog
section
variable {α β : Type} [Fintype α] (μ : Law α) (φ : α → β)
/-- μ given φ = r. -/
noncomputable def given (r : β) : Law α := if h : μ.P (φ · = r) = 0 then μ else
  ⟨fun a => μ.w a * ind (φ a = r) / μ.P (φ · = r), fun a => div_nonneg (mul_nonneg (μ.nonneg a) (ind_nonneg _)) (μ.P_nonneg _),
    by rw [← sum_div]; exact div_self h⟩
theorem given_E (f : β → α → ℝ) : μ.E (fun a => f (φ a) a) = μ.E fun b => (given μ φ (φ b)).E (f (φ b)) := by
  have pos : ∀ a, μ.w a ≠ 0 → μ.P (φ · = φ a) ≠ 0 := fun a n z => n <| by
    simpa [ind] using (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (μ.nonneg x) (ind_nonneg (φ x = φ a))).mp z a (mem_univ _)
  have e : ∀ b, μ.w b * (given μ φ (φ b)).E (f (φ b)) =
      ∑ a, μ.w a * f (φ a) a / μ.P (φ · = φ a) * (μ.w b * ind (φ b = φ a)) := fun b => by
    by_cases n : μ.w b = 0
    · simp [n]
    rw [given, dif_neg (pos b n), Law.E, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases c : φ a = φ b
    · simp only [c, ind_pos]; ring
    · simp only [ind_neg c, ind_neg (Ne.symm c)]; ring
  show _ = ∑ b, _
  rw [sum_congr rfl fun b _ => e b, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  by_cases n : μ.w a = 0
  · simp [n]
  · exact (div_mul_cancel₀ _ (pos a n)).symm
end

/-- Any probabilistic program that calls G on W and reads answers in A. -/
inductive Wp (W A O : Type) where
  | done (o : O)
  | coin (n : ℕ) (ν : Law (Fin n)) (nx : Fin n → Wp W A O)
  | ask (w : W) (nx : A → Wp W A O)
namespace Wp
variable {W A O : Type} [Fintype A]
/-- The mean of k on the last table and the output; a new call w is answered by μ w. -/
noncomputable def val (μ : W → Law A) (k : (W → Option A) → O → ℝ) : Wp W A O → (W → Option A) → ℝ
  | done o, tr => k tr o
  | coin _ ν nx, tr => ν.E fun i => val μ k (nx i) tr
  | ask w nx, tr => (tr w).elim ((μ w).E fun a => val μ k (nx a) (Function.update tr w (some a))) fun a => val μ k (nx a) tr
/-- At most n calls, holding at most m fields in all, on any path. -/
def Costs (c : W → ℕ) : Wp W A O → ℕ → ℕ → Prop
  | done _, _, _ => True
  | coin _ _ nx, n, m => ∀ i, Costs c (nx i) n m
  | ask w nx, n, m => 0 < n ∧ c w ≤ m ∧ ∀ a, Costs c (nx a) (n - 1) (m - c w)
theorem val_le (μ : W → Law A) {k} (h : ∀ tr o, k tr o ≤ 1) (p : Wp W A O) : ∀ tr, p.val μ k tr ≤ 1 := by
  induction p with
  | done o => exact fun _ => h _ _
  | coin _ ν _ ih => exact fun _ => ν.E_le fun _ => ih _ _
  | ask w nx ih => intro tr; rw [val]; cases tr w; exacts [Law.E_le _ fun _ => ih _ _, ih _ _]
end Wp

/-- One link a call, one call a link. -/
def Bij {W L : Type} (g : W → L → Prop) : Prop := (∀ w k k', g w k → g w k' → k = k') ∧ ∀ w w' k, g w k → g w' k → w = w'
/-- The calls. g w k says that call w was answered with link k; Means g w q, that w is the call by which V asks q. -/
structure Calls (S : Sys) where
  (W A : Type)
  [finA : Fintype A]
  μ : W → Law A
  lk : A → S.Link
  flds : W → List S.Link
  /-- zero bits, link and coins, as the type and round of q read them -/
  read : S.Qry → A → Option S.Ans
  Means : (W → S.Link → Prop) → W → S.Qry → Prop
  unif : ∀ w k, (μ w).P (lk · = k) ≤ 1 / Fintype.card S.Link
  coins : ∀ g w q, Means g w q → ∀ f : Option S.Ans → ℝ, (μ w).E (fun a => f (read q a)) =
    (1 - S.oracle.γ (q, none)) * f none + S.oracle.γ (q, none) * (S.oracle.law (q, none)).E fun x => f (some x)
  /-- Means reads only calls that are reached from the fields of w -/
  reach : ∀ g g' w q (s : S.Link → Prop), Means g w q → (∀ k ∈ flds w, s k) →
    (∀ w' k, g w' k → s k → g' w' k ∧ ∀ k' ∈ flds w', s k') → Means g' w q
  uniq : ∀ g w q q', Bij g → Means g w q → Means g w q' → q = q'
  func : ∀ g w w' q, Bij g → Means g w q → Means g w' q → w = w'
attribute [instance] Calls.finA
namespace Calls
variable {S : Sys} (X : Calls S) {O O' : Type}
abbrev Tab := X.W → Option X.A
def gr (tr : X.Tab) (w : X.W) (k : S.Link) : Prop := ∃ a, tr w = some a ∧ X.lk a = k
noncomputable def y0 (S : Sys) : S.Ans := (Classical.arbitrary _, default)
noncomputable def wr (r : Option S.Ans) : Option Unit × S.Ans := r.elim (some (), y0 S) (none, ·)
noncomputable def fl (S : Sys) (_ : S.Ask) : Law (Unit × S.Ans) := Law.dirac ((), y0 S)
/-- The same run in the block game; it keeps copies of both tables. -/
noncomputable def lift (fin : X.Tab → O → O') : Wp X.W X.A O → X.Tab → Table S.Qry S.Ans Unit → Prover.Pg S Unit O'
  | .done o, tr, _ => .done (fin tr o)
  | .coin n ν nx, tr, tm => .coin n ν fun i => lift fin (nx i) tr tm
  | .ask w nx, tr, tm => (tr w).elim (if h : ∃ q, X.Means (X.gr tr) w q ∧ tm q = none then
      .ask (h.choose, none) fun y => draw (given (X.μ w) (X.read h.choose) (y.1.elim (some y.2) fun _ => none)) fun a =>
        lift fin (nx a) (Function.update tr w (some a)) (Function.update tm h.choose (some y))
    else draw (X.μ w) fun a => lift fin (nx a) (Function.update tr w (some a)) tm) fun a => lift fin (nx a) tr tm
variable {X}
theorem lift_asks (fin : X.Tab → O → O') {c} (p : Wp X.W X.A O) : ∀ tr tm n m n', p.Costs c n m → n ≤ n' →
    (X.lift fin p tr tm).Asks (·.2 = none) n' := by
  induction p with
  | done o => exact fun _ _ _ _ _ _ _ => trivial
  | coin n μ nx ih => exact fun _ _ _ _ _ h le i => ih i _ _ _ _ _ (h i) le
  | ask w nx ih =>
    intro tr tm n m n' h le
    rw [lift]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _ (h.2.2 _) (by omega)
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [⟨rfl, h.1.trans_le le, fun _ _ => ih _ _ _ _ _ _ (h.2.2 _) (by omega)⟩, fun _ => ih _ _ _ _ _ _ (h.2.2 _) (by omega)]
theorem lift_out (fin : X.Tab → O → O') (p : Wp X.W X.A O) : ∀ tr tm tb L o', (X.lift fin p tr tm).Runs tb L o' →
    ∃ tr o, o' = fin tr o := by
  induction p with
  | done o => exact fun _ _ _ _ _ h => ⟨_, _, h.2⟩
  | coin n μ nx ih => exact fun _ _ _ _ _ ⟨i, hh⟩ => ih i _ _ _ _ _ hh
  | ask w nx ih =>
    intro tr tm tb L o'
    rw [lift]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [fun ⟨_, _, _, ⟨_, hh⟩, _⟩ => ih _ _ _ _ _ _ hh, fun ⟨_, hh⟩ => ih _ _ _ _ _ _ hh]
variable (X) in
/-- V gets x for q from the real table. -/
def Sees (tr : X.Tab) (q : S.Qry) (x : S.Ans) : Prop := ∃ w a, X.Means (X.gr tr) w q ∧ tr w = some a ∧ X.read q a = some x
structure Inv (seen : List S.Link) (tr : X.Tab) (tm : Table S.Qry S.Ans Unit) : Prop where
  old : ∀ w k, X.gr tr w k → k ∈ seen ∧ ∀ k' ∈ X.flds w, k' ∈ seen
  bij : Bij (X.gr tr)
  src : ∀ q, tm q ≠ none → ∃ w, tr w ≠ none ∧ X.Means (X.gr tr) w q
  agree : ∀ w a q, tr w = some a → X.Means (X.gr tr) w q → tm q = some (wr (X.read q a))
theorem Inv.step {seen tr tm tm'} (h : X.Inv seen tr tm) {w a} (n : tr w = none) (fr : X.lk a ∉ X.flds w ++ seen)
    (keep : ∀ q y, tm q = some y → tm' q = some y) (new : ∀ q, X.Means (X.gr tr) w q → tm' q = some (wr (X.read q a)))
    (src : ∀ q, tm' q ≠ none → tm q ≠ none ∨ X.Means (X.gr tr) w q) :
    X.Inv (X.lk a :: (X.flds w ++ seen)) (Function.update tr w (some a)) tm' := by
  have up : ∀ w' k, X.gr (Function.update tr w (some a)) w' k → (w' = w ∧ X.lk a = k) ∨ X.gr tr w' k := fun w' k ⟨b, e, l⟩ => by
    rw [Function.update_apply] at e; split_ifs at e with c; exacts [.inl ⟨c, Option.some.inj e ▸ l⟩, .inr ⟨b, e, l⟩]
  have no : ∀ k, ¬ X.gr tr w k := fun k ⟨_, e, _⟩ => nomatch n.symm.trans e
  have fw : ∀ w' q, X.Means (X.gr tr) w' q → X.Means (X.gr (Function.update tr w (some a))) w' q := fun w' q m =>
    X.reach _ _ _ _ (fun _ => True) m (fun _ _ => trivial) fun u k e _ => ⟨e.imp fun b x => ⟨by
      rw [Function.update_of_ne fun c : u = w => no k (c ▸ e)]; exact x.1, x.2⟩, fun _ _ => trivial⟩
  have bk : ∀ w' q, (∀ k ∈ X.flds w', k ∈ X.flds w ++ seen) → X.Means (X.gr (Function.update tr w (some a))) w' q →
      X.Means (X.gr tr) w' q := fun w' q f m => X.reach _ _ _ _ (· ∈ X.flds w ++ seen) m f fun u k e s =>
    (up u k e).elim (fun c => absurd (c.2 ▸ s) fr) fun e => ⟨e, fun k' x => List.mem_append_right _ ((h.old _ _ e).2 k' x)⟩
  refine ⟨fun u k e => ?_, ⟨fun u k k' ⟨_, e, l⟩ ⟨_, e', l'⟩ => l ▸ l' ▸ congrArg _ (Option.some.inj (e.symm.trans e')),
    fun u u' k e e' => ?_⟩, fun q x => ?_, fun u b q e m => ?_⟩
  · rcases up u k e with ⟨rfl, rfl⟩ | e
    exacts [⟨.head _, fun _ x => .tail _ (List.mem_append_left _ x)⟩,
      (h.old _ _ e).imp (fun x => .tail _ (List.mem_append_right _ x)) fun x _ y => .tail _ (List.mem_append_right _ (x _ y))]
  · rcases up u k e with c | c <;> rcases up u' k e' with c' | c'
    exacts [c.1.trans c'.1.symm, absurd (List.mem_append_right _ (c.2 ▸ (h.old _ _ c').1)) fr,
      absurd (List.mem_append_right _ (c'.2 ▸ (h.old _ _ c).1)) fr, h.bij.2 _ _ _ c c']
  · rcases src q x with x | x
    · obtain ⟨u, y, m⟩ := h.src q x
      exact ⟨u, by rwa [Function.update_of_ne fun c : u = w => y (c ▸ n)], fw _ _ m⟩
    · exact ⟨w, by simp, fw _ _ x⟩
  · rw [Function.update_apply] at e
    split_ifs at e with c
    · subst c; cases e; exact new q (bk _ _ (fun _ => List.mem_append_left _) m)
    · exact keep _ _ (h.agree _ _ _ e (bk _ _ (fun k x => List.mem_append_right _ ((h.old _ _ ⟨b, e, rfl⟩).2 k x)) m))
theorem start : X.Inv [] (fun _ => none) fun _ => none :=
  have n : ∀ w k, ¬ X.gr (fun _ => none) w k := fun _ _ ⟨_, x, _⟩ => nomatch x
  ⟨fun _ _ x => (n _ _ x).elim, ⟨fun _ _ _ x => (n _ _ x).elim, fun _ _ _ x => (n _ _ x).elim⟩, fun _ x => absurd rfl x, fun _ _ _ x => nomatch x⟩
theorem hit (w : X.W) (l : List S.Link) : (X.μ w).P (X.lk · ∈ l) ≤ l.length / Fintype.card S.Link := by
  induction l with
  | nil => simpa using (Law.P_false _).le
  | cons k l ih =>
    refine le_trans (Law.P_mono _ fun _ => List.mem_cons.mp) ((Law.P_or _ _ _).trans ((add_le_add (X.unif w k) ih).trans_eq ?_))
    rw [List.length_cons]; push_cast; ring
/-- The real run against the lifted one: n calls, c links ever seen. -/
theorem lifted (fin : X.Tab → O → O') {k : X.Tab → O → ℝ} {kk : Table S.Qry S.Ans Unit → O' → ℝ} (k1 : ∀ tr o, k tr o ≤ 1)
    (k0 : ∀ tm o, 0 ≤ kk tm o) (hk : ∀ tr tm o, (∀ q x, X.Sees tr q x → tm q = some (none, x)) → k tr o ≤ kk tm (fin tr o)) (c : ℕ)
    (p : Wp X.W X.A O) : ∀ tr tm seen n m, X.Inv seen tr tm → p.Costs (fun w => (X.flds w).length) n m → seen.length + m + n ≤ c →
    p.val X.μ k tr ≤ Prog.val S.oracle (fl S) kk (X.lift fin p tr tm) tm + n * (c / Fintype.card S.Link) := by
  have v0 : ∀ p tm, 0 ≤ Prog.val S.oracle (fl S) kk p tm := fun p tm =>
    (Law.E_nonneg _ fun _ => k0 _ _).trans (val_tree _ _ _ p tm).le
  induction p with
  | done o =>
    exact fun tr tm _ n _ h _ _ => (hk tr tm o fun q x ⟨_, _, m, e, r⟩ => by rw [h.agree _ _ _ e m, r]; rfl).trans
      (le_add_of_nonneg_right (by positivity))
  | coin n ν nx ih =>
    exact fun tr tm _ _ _ h x le => (ν.E_mono fun i => ih i _ _ _ _ _ h (x i) le).trans_eq
      ((ν.E_add _ _).trans (congrArg _ (ν.E_const _)))
  | ask w nx ih =>
    intro tr tm seen n m h ⟨n0, cm, x⟩ le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
    have e0 : (0 : ℝ) ≤ c / Fintype.card S.Link := by positivity
    rw [Wp.val, lift]
    cases nw : tr w with
    | some a => exact (ih a _ _ _ _ _ h (x a) (by omega)).trans (add_le_add le_rfl (by push_cast; nlinarith))
    | none =>
      have key : ∀ tm' : X.A → _, (∀ a, X.lk a ∉ X.flds w ++ seen → X.Inv (X.lk a :: (X.flds w ++ seen)) (Function.update tr w (some a)) (tm' a)) →
          (X.μ w).E (fun a => (nx a).val X.μ k (Function.update tr w (some a))) ≤ (X.μ w).E (fun a =>
            Prog.val S.oracle (fl S) kk (X.lift fin (nx a) (Function.update tr w (some a)) (tm' a)) (tm' a)) +
            (n + 1 : ℕ) * (c / Fintype.card S.Link) := fun tm' st => by
        refine ((X.μ w).E_mono (g := fun a => _ + (ind (X.lk a ∈ X.flds w ++ seen) + n * (c / Fintype.card S.Link))) fun a => ?_).trans
          (((X.μ w).E_add _ _).trans_le (add_le_add le_rfl ?_))
        · by_cases s : X.lk a ∈ X.flds w ++ seen
          · rw [ind_pos s]
            exact (Wp.val_le _ k1 _ _).trans (le_add_of_nonneg_of_le (v0 _ _) (le_add_of_nonneg_right (by positivity)))
          · rw [ind_neg s, zero_add]
            exact ih a _ _ _ _ _ (st a s) (x a) (by simp only [List.length_cons, List.length_append] at *; omega)
        · rw [Law.E_add, Law.E_const]
          have a := hit w (X.flds w ++ seen)
          have b : ((X.flds w ++ seen).length : ℝ) / Fintype.card S.Link ≤ c / Fintype.card S.Link := by
            gcongr; rw [List.length_append]; dsimp only at cm; omega
          push_cast; unfold Law.P at a; linarith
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
        · let B : Option S.Ans → X.A → ℝ := fun r a => Prog.val S.oracle (fl S) kk (X.lift fin (nx a) (Function.update tr w (some a))
            (Function.update tm q (some (wr r)))) (Function.update tm q (some (wr r)))
          have e1 := given_E (X.μ w) (X.read q) B
          have e2 := X.coins _ _ _ m1 fun r => (given (X.μ w) (X.read q) r).E (B r)
          refine (e1.trans e2).trans ?_
          rw [Prog.val, m2, Option.elim_none, fl, Law.E_dirac, val_draw]
          exact congrArg₂ _ rfl (congrArg _ (Law.E_congr _ fun x => (val_draw _ _ _ _ _ _).symm))
      · rw [val_draw]
        refine key (fun _ => tm) fun a fr => h.step nw fr (fun _ _ => id) (fun q e => ?_) fun _ => .inl
        obtain ⟨u, y, e'⟩ := h.src q fun z => ex ⟨q, e, z⟩
        exact absurd (X.func _ _ _ _ h.bij e e' ▸ nw) y
variable (X) in
/-- V accepts the tree o on what it reads from the real table. -/
def AccW (tr : X.Tab) (o : S.Occ) : Prop := ∃ L : List (S.Ask × S.Ans), (∀ e ∈ L, X.Sees tr e.1.1 e.2) ∧ Acc L o
end Calls

variable {S : Sys} {F : Fmt S} (is : F.Is) (P : Par S.Hash)
/-- Any program against G on calls. V7 is V's test of a tree. -/
structure Bare extends Reads (F.heads is) P where
  X : Calls S
  V7 : X.Tab → S.Occ → Prop
  acc : ∀ tr o, V7 tr o → X.AccW tr o
  p : Wp X.W X.A (Out F P)
  (Q Fd δ : ℕ)
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  costs : p.Costs (fun w => (X.flds w).length) Q Fd
namespace Bare
variable {is P} (Y : Bare is P)
/-- Covers, with V7 on the real table. -/
def Covers (tr : Y.X.Tab) (b : Blk F P) (xs : List P.Stmt) : Prop :=
  b.more = true ∧ (∀ z ∈ b.shown, Y.V7 tr z.1) ∧ ∀ x ∈ xs, ∀ g < groups x.f.sd.n,
    (∃ z a, .full z a ∈ b.ents ∧ Y.Derives x g z.1.rc (a.map (·.1.rc))) ∨
    ∃ r η a, .head r η ∈ b.ents ∧ Y.Derives x g r a ∧ ∃ o p c, Placed b.shown o p ∧ ¬ S.leaf o.rc.id ∧ o.content c = some (r :: a.toList)
noncomputable def moves (tr : Y.X.Tab) (o : Out F P) : List (Op P) :=
  o.moves.map fun m => m.elim .undo fun b => .apply b.forms b.mints fun xs => decide (Y.Covers tr b xs)
def Bad (ops : List (Op P)) (o : Out F P) : Prop :=
  let c := trail Y.δ ops
  let V : View P := ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => Y.port Y.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
  (Tr V.ch ∧ V.Rng Y.G) ∧ (V.Sup o.claims ∨ V.Dbl ∨ V.Dev)
/-- Sup, Dbl or Dev on the chain that V accepts from the real table; the log keeps requests that pass Approve's tests. -/
def Broken (tr : Y.X.Tab) (o : Out F P) : Prop := Y.Bad (Y.moves tr o) {o with lg := o.lg.filter (·.2.Ok)}
noncomputable def vet (tr : Y.X.Tab) (o : Out F P) : Out F P :=
  {o with moves := o.moves.map (Option.map fun b => {b with more := b.more && decide (∀ z ∈ b.shown, Y.V7 tr z.1)}),
          lg := o.lg.filter (·.2.Ok), held := []}
noncomputable def game : Game is P where
  toReads := Y.toReads
  Gb := Unit
  fl := Calls.fl S
  p := Y.X.lift Y.vet Y.p (fun _ => none) fun _ => none
  Q := Y.Q
  δ := Y.δ
  d0 := Y.d0
  apart := Y.apart
  asks := (Calls.lift_asks _ _ _ _ _ _ _ Y.costs le_rfl).mono fun _ h _ _ _ _ _ _ _ => h
  prog := never_programs _ (Calls.lift_asks _ _ _ _ _ _ _ Y.costs le_rfl)
  sim H := by
    obtain ⟨tr, o, e⟩ := Calls.lift_out _ _ _ _ _ _ _ (runs _ _ _ H)
    rw [e]
    exact ⟨fun _ _ _ _ m => (nomatch ((Prog.good _ _ _ H).2 _ _ (Calls.lift_asks _ _ _ _ _ _ _ Y.costs le_rfl)).2 _ m),
      fun _ m => of_decide_eq_true (List.mem_filter.mp m).2, nofun⟩
/-- The real run against the game on blocks. -/
theorem real : Y.p.val Y.X.μ (fun tr o => ind (Y.Broken tr o)) (fun _ => none) ≤
    Y.game.M.law.P (fun H => Y.game.ledgerGame.Acc H ∧ Y.game.ledgerGame.Three H) + Y.Q * ((Y.Fd + Y.Q : ℕ) / Fintype.card S.Link) := by
  refine (Calls.lifted Y.vet (kk := fun tm o => ind (Y.Bad (Y.ops tm o) o)) (fun _ _ => ind_le_one _) (fun _ _ => ind_nonneg _)
    (fun tr tm o ag => ind_mono fun b => ?_) _ Y.p _ _ [] _ _ Calls.start Y.costs (by simp)).trans
    (add_le_add ((val_tree _ _ _ _ _).ge.trans (Law.P_mono Y.game.M.law fun H (b : Y.Bad (Y.game.ops H) (Y.game.out H)) => ?_)) le_rfl)
  · have : Y.ops tm (Y.vet tr o) = Y.moves tr o := by
      refine List.map_map.trans (List.map_congr_left ?_)
      rintro (_ | b) -
      · rfl
      refine congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr ⟨fun ⟨mo, _, c⟩ => ?_, fun ⟨mo, v, c⟩ => ?_⟩)
      · exact ⟨(Bool.and_eq_true_iff.mp mo).1, of_decide_eq_true (Bool.and_eq_true_iff.mp mo).2, c⟩
      · exact ⟨Bool.and_eq_true_iff.mpr ⟨mo, decide_eq_true v⟩, fun z hz => (Y.acc _ _ (v z hz)).imp fun _ =>
          And.imp_left fun x e he => ag _ _ (x e he), c⟩
    rw [this]; exact b
  obtain ⟨⟨a, r⟩, t⟩ := b
  have c : ∀ {p : List P.Mined → Prop}, p (View.ch ⟨0, (Y.game.chain H).2.1.map fun z => (z.1, fun _ => Y.port Y.d0.2.2.1.2.1),
    [], [], [], []⟩) → p (Y.game.view H).ch := fun h => by simp only [View.ch, Game.view, List.map_map] at h ⊢; exact h
  refine ⟨⟨c a, c (p := fun c => ∀ x ∈ c, Y.G.tx x.f.sd x.f.parts) r.forms, r.log, r.named, r.files⟩, ?_⟩
  simp only [LedgerGame.Three, Game.ledgerGame, View.Sup, View.Dbl, View.Dev, View.ch, Game.view, List.map_map] at t ⊢
  exact t
end Bare
end LoggedLedger
