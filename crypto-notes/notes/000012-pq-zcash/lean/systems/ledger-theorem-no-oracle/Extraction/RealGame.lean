import Extraction.ProgFacts
import Extraction.Sim
import Extraction.Uncut
/-! The authority game with honest approvals, the simulated game as a tree, and the passage from one to the other. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems
open Ledger
variable {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]

/-- The approval type of the ledger L, its honest prover and its simulator. The grinding string is none for g = 0. -/
structure Approver (S : Sys) [Fintype S.Nonce] [Fintype S.Salt] (L : Ledger S.Hash) extends Enc S L where
  id : S.Ty
  (Gb Rc Zc : Type)
  [finG : Fintype Gb] [finR : Fintype Rc] [finZ : Fintype Zc]
  gl : S.Query → Law (Option Gb)
  /-- the law of an answer given g ≠ 0 -/
  fl : S.Query → Law (Gb × S.Ans)
  split : ∀ q g, ((gl q).prod (S.oracle.law q)).E g = (1 - S.oracle.γ q) * (fl q).E (fun z => g (some z.1, z.2)) +
    S.oracle.γ q * (S.oracle.law q).E fun a => g (none, a)
  nl : ℕ → ℕ → Law S.Nonce
  sl : Law S.Salt
  cap : ℕ
  root : (Fin (S.iop id).ℓ → S.Hash) → S.Hash
  stmt : S.Stmt → L.Tx × ℕ
  port : S.Port → S.Hash
  wit : S.Wit → L.Key × S.Hash
  lab : S.lab id = some port
  rel : ∀ X w, (S.iop id).R X w → Approval (port X.2) (wit w)
  /-- the port that an honest approval of o carries -/
  y : L.Note → S.Port
  port_y : ∀ o, port (y o) = o.y
  /-- the honest IOP prover, given the key, the statement and the note -/
  coins : L.Key → S.Stmt → L.Note → Law Rc
  f : Rc → ℕ → S.Sym
  msg : Rc → List (S.Chal × S.Msg) → S.Chal → S.Msg
  /-- after the challenges l, newest first, the prover refuses ρ and tries again. The prover never reaches an l that holds a refused
  challenge, so no can be taken false there. -/
  no : List S.Chal → S.Chal → Prop
  answers : ∀ l, 0 < ((S.iop id).law l.length).P fun ρ => ¬ no l ρ
  /-- the IOP's simulator, given the instance and the challenges -/
  zl : S.Stmt × S.Port → (Fin ((S.iop id).last + 1) → S.Chal) → Law Zc
  zv : S.Stmt × S.Port → (Fin ((S.iop id).last + 1) → S.Chal) → Zc →
    (Fin (S.iop id).last → S.Msg) × (Fin (S.iop id).ℓ → Option S.Sym)
attribute [instance] Approver.finG Approver.finR Approver.finZ

namespace Approver
variable {L : Ledger S.Hash} (A : Approver S L)
@[reducible] def prover : Prover S where
  id := A.id
  Gb := Option A.Gb
  Rc := A.Rc
  Req := {e : L.Key × S.Stmt × L.Note // e.2.2.ak = L.h (.c1 e.1)}
  zero := none
  gl := A.gl
  nl := A.nl
  sl := A.sl
  cap := A.cap
  root := A.root
  x e := e.1.2.1
  y e := A.y e.1.2.2
  coins e := A.coins e.1.1 e.1.2.1 e.1.2.2
  f := A.f
  msg := A.msg
  no := A.no
  answers := A.answers
noncomputable def z (X : S.Stmt × S.Port) (ρ : A.prover.Chals) (g : A.prover.View → ℝ) : ℝ := (A.zl X ρ).E fun r => g (A.zv X ρ r)

variable (S L) in
/-- What the adversary outputs: the transactions, whether the validator's other checks pass (the aggregates and the
ledger's rules), the victim j, the note o, and the record of approval i of tx with the body that the reader returns. -/
structure Claim (U : ℕ) where
  txs : List L.Tx
  ok : Prop
  j : Fin U
  o : L.Note
  π : S.Proof
/-- All parties but the signers: coins (these include G'), queries to G, Approve and Reveal. -/
inductive Foe (U : ℕ) where
  | done (c : Claim S L U)
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Foe U)
  | query (q : S.Query) (next : A.prover.Full → Foe U)
  | approve (j : Fin U) (x : S.Stmt) (o : L.Note) (next : A.prover.Resp → Foe U)
  | reveal (j : Fin U) (next : L.Key → Foe U)
variable (S L) in
/-- The challenger's logs. tries is kept in the simulated game only. -/
structure Logs (U : ℕ) where
  rev : List (Fin U)
  logged : List ((L.Tx × ℕ) × L.Note)
  tries : List (S.Stmt × L.Note × Tau S.Port S.Hash S.Nonce S.Msg)

variable {U : ℕ}
/-- The approval, read as a proof of the approval type, with its label (ak, α(o)). -/
def appr (c : Claim S L U) : S.Proof := {c.π with id := A.id, β := some (A.enc (.c5 c.o.ak c.o.α))}
/-- The ledger is accepted, and Derive accepts the stub of the named approval. -/
def Acc (tb : A.prover.Table) (c : Claim S L U) : Prop :=
  c.ok ∧ ∀ e ∈ (A.appr c).trace, tb e.1 = some (none, e.2)
/-- The reader's body passes Check and Tie. -/
def Read (c : Claim S L U) : Prop := (A.appr c).Check ∧ Tie (A.stmt c.π.x).1 (A.stmt c.π.x).2 (A.port c.π.y)
/-- The part of Thf that concerns the keys and the logs. -/
def Stolen (ak : Fin U → S.Hash) (rev : List (Fin U)) (logged : List ((L.Tx × ℕ) × L.Note)) (c : Claim S L U) : Prop :=
  (A.stmt c.π.x).1 ∈ c.txs ∧ c.o.ak = ak c.j ∧ (A.stmt c.π.x).1.nfs[(A.stmt c.π.x).2]? = some c.o.nf ∧ c.j ∉ rev ∧
    (A.stmt c.π.x, c.o) ∉ logged
def aks (k : Fin U → L.Key) (j : Fin U) : S.Hash := L.h (.c1 (k j))

/-- The game with keys k. A request with ak(o) ≠ ak_j is refused. The event is Thf together with E. -/
noncomputable def play (E : Claim S L U → Prop) (k : Fin U → L.Key) :
    A.Foe U → List (Fin U) → List ((L.Tx × ℕ) × L.Note) → A.prover.Adv
  | .done c, rev, lg => .done fun tb => A.Acc tb c ∧ A.Stolen (aks k) rev lg c ∧ E c
  | .coin n μ nx, rev, lg => .coin n μ fun i => play E k (nx i) rev lg
  | .query q nx, rev, lg => .query q fun a => play E k (nx a) rev lg
  | .approve j x o nx, rev, lg => if h : o.ak = aks k j then
      .approve ⟨(k j, x, o), h⟩ fun r => play E k (nx r) rev ((A.stmt x, o) :: lg) else play E k (nx none) rev lg
  | .reveal j nx, rev, lg => play E k (nx (k j)) (j :: rev) lg
variable [Fintype L.Key] [Nonempty L.Key]
/-- The challenger draws the keys, and the adversary starts from their digests. -/
noncomputable def whole (E : Claim S L U → Prop) (F : (Fin U → S.Hash) → A.Foe U) : A.prover.Adv :=
  .coin _ (Law.uniform _) fun i => A.play E (keyAt i) (F (aks (keyAt i))) [] []
/-- The probability of Thf together with E, when honest provers answer Approve. -/
noncomputable def real (E : Claim S L U → Prop) (F : (Fin U → S.Hash) → A.Foe U) : ℝ :=
  A.prover.val 1 (A.prover.real none) (A.whole E F) fun _ => none

omit [Fintype L.Key] [Nonempty L.Key] in
/-- If no first challenge is refused, a new first-round try passes with probability 2^-b. -/
theorem pass_first (h : ∀ ρ, ¬ A.no [] ρ) (q) : (A.prover.full q).P (A.prover.Pass []) = (1 / 2) ^ S.b q.id q.i := by
  refine (A.split q _).trans ?_
  have a : ∀ z : A.Gb × S.Ans, ind (A.prover.Pass [] (some z.1, z.2)) = 0 := fun z => ind_neg fun p => nomatch p.1
  have b : ∀ z : S.Ans, ind (A.prover.Pass [] (none, z)) = 1 := fun z => ind_pos ⟨rfl, h _⟩
  simp only [a, b, Law.E_const, mul_zero, zero_add, mul_one]; rfl

/-! ### The simulated game -/
abbrev Out (U : ℕ) := Option (Claim S L U) × Logs S L U
abbrev Pg (U : ℕ) := Prog S.Query S.Ans A.Gb (Out (S := S) (L := L) U)
/-- The loop of Sim. It logs its first-round tries, and stops the run on a triple that is in the table. -/
noncomputable def loop (x : S.Stmt) (o : L.Note) (ρ : A.prover.Chals) (v : A.prover.View)
    (k : Logs S L U → Option (Prover.T (S := S) × S.Chal) → A.Pg U) : ℕ → A.prover.St → Logs S L U → A.Pg U
  | 0, _, σ => k σ none
  | n + 1, st, σ => .draw (A.nl st.i n) fun ν =>
      let d := S.D A.id st.i (st.τ ν)
      let q : S.Query := ⟨A.id, st.i, x, d :: st.ds, st.lk⟩
      let σ' : Logs S L U := if st.i = 0 then {σ with tries := (x, o, st.τ ν) :: σ.tries} else σ
      .peek fun tb => if st.i = 0 ∧ ∃ q', tb q' ≠ none ∧ A.prover.Has q' x d then .done (none, σ) else
        .draw (A.prover.full q) fun a => .program q (if A.prover.Pass st.c a then (a.1, a.2.1, ρ st.i) else a) fun a =>
          if A.prover.Pass st.c a then
            if h : st.i < (S.iop A.id).last then
              loop x o ρ v k n ⟨.succ ⟨st.i, h⟩, .next (st.τ ν) (v.1 ⟨st.i, h⟩), d :: st.ds, some a.2.1,
                (a.2.2, v.1 ⟨st.i, h⟩) :: st.c⟩ σ'
            else k σ' (some (st.τ ν, a.2.2))
          else loop x o ρ v k n st σ'
noncomputable def sim (x : S.Stmt) (o : L.Note) (σ : Logs S L U) (k : Logs S L U → A.prover.Resp → A.Pg U) : A.Pg U :=
  .draw A.prover.chals fun ρ => .draw (A.zl (x, A.y o) ρ) fun r => .draw (Law.pi fun _ : A.prover.Pos => A.sl) fun s =>
    .draw (Law.pi fun _ : A.prover.Pos => Law.uniform S.Hash) fun u =>
      let v := A.zv (x, A.y o) ρ r
      let lv := fun p => (v.2 p).elim (u p) fun c => S.h (S.leaf (s p, c))
      A.loop x o ρ v (fun σ z => k σ (z.map fun z => (z.1, lv, fun p => (v.2 p).map (·, s p)))) A.cap
        (A.prover.init (A.y o) (A.root lv)) σ
noncomputable def prog (k : Fin U → L.Key) : A.Foe U → Logs S L U → A.Pg U
  | .done c, σ => .done (some c, σ)
  | .coin n μ nx, σ => .coin n μ fun i => prog k (nx i) σ
  | .query q nx, σ => .ask q fun a => prog k (nx a) σ
  | .approve j x o nx, σ => if o.ak = aks k j then
      A.sim x o {σ with logged := (A.stmt x, o) :: σ.logged} fun σ r => prog k (nx r) σ else prog k (nx none) σ
  | .reveal j nx, σ => prog k (nx (k j)) {σ with rev := j :: σ.rev}

theorem loop_val (f x o ρ v) (k : Logs S L U → _ → A.Pg U) (K) (rev lg) (f0 : ∀ tb σ, f tb (none, σ) = 0)
    (hk : ∀ tr z tb, Prog.val A.prover.full f (k ⟨rev, lg, tr⟩ z) tb = K tb z) (n : ℕ) : ∀ st tr tb,
    Prog.val A.prover.full f (A.loop x o ρ v k n st ⟨rev, lg, tr⟩) tb =
      A.prover.loop x (some 0) (fun i _ _ => ρ i) (fun i _ _ => v.1 i) K n st tb := by
  induction n with
  | zero => intro st tr tb; exact hk _ _ _
  | succ n ih =>
    intro st tr tb
    refine (Prog.val_draw _ _ _ _ _).trans (Law.E_congr _ fun ν => ?_)
    simp only [Prog.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and, Option.getD_some]
    split_ifs with c
    · exact f0 _ _
    all_goals
      rw [Prog.val_draw]
      simp only [Prog.val]
      cases tb _
      · refine Law.E_congr _ fun a => ?_
        simp only [Option.elim_none]
        split_ifs <;> first | exact ih _ _ _ | exact hk _ _ _
      · simp only [Option.elim_some, Law.E_const]
        split_ifs <;> first | exact ih _ _ _ | exact hk _ _ _
def win (k : Fin U → L.Key) (tb : A.prover.Table) (o : Out (S := S) (L := L) U) : Prop :=
  ∃ c, o.1 = some c ∧ A.Acc tb c ∧ A.Stolen (aks k) o.2.rev o.2.logged c ∧ A.Read c
theorem prog_val (k : Fin U → L.Key) (F : A.Foe U) : ∀ rev lg tr tb,
    Prog.val A.prover.full (fun tb o => ind (A.win k tb o)) (A.prog k F ⟨rev, lg, tr⟩) tb =
      A.prover.val 1 (A.prover.sim A.z) (A.play A.Read k F rev lg) tb := by
  induction F with
  | done c => intro rev lg tr tb; simp [prog, play, Prog.val, Prover.val, win]
  | coin n μ nx ih => intro rev lg tr tb; exact Law.E_congr _ fun i => ih i _ _ _ _
  | query q nx ih => intro rev lg tr tb; simp only [prog, play, Prog.val, Prover.val, ih]
  | approve j x o nx ih =>
    intro rev lg tr tb
    simp only [prog, play]
    split_ifs with h
    · simp only [sim, Prog.val_draw, Prover.val, Prover.sim, z, Prover.simLoop]
      refine Law.E_congr _ fun ρ => Law.E_congr _ fun r => Law.E_congr _ fun s => Law.E_congr _ fun u => ?_
      exact A.loop_val _ _ _ _ _ _ _ _ _ (fun _ _ => ind_neg fun ⟨_, h, _⟩ => by cases h) (fun _ _ _ => ih _ _ _ _ _) _ _ _ _
    · exact ih _ _ _ _ _
  | reveal j nx ih => intro rev lg tr tb; exact ih _ _ _ _ _

/-- Every try belongs to a logged request, and the port of the try is that of the note. -/
def Inv (σ : Logs S L U) : Prop := ∀ e ∈ σ.tries, (A.stmt e.1, e.2.1) ∈ σ.logged ∧ A.port e.2.2.port = e.2.1.y
def Le (σ σ' : Logs S L U) : Prop := σ.rev ⊆ σ'.rev ∧ σ.tries ⊆ σ'.tries ∧ (A.Inv σ → A.Inv σ')
theorem Le.trans {A : Approver S L} {a b c : Logs S L U} (h : A.Le a b) (h' : A.Le b c) : A.Le a c :=
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2.1 h'.2.1, fun i => h'.2.2 (h.2.2 i)⟩
theorem le_refl' (σ : Logs S L U) : A.Le σ σ := ⟨List.Subset.refl _, List.Subset.refl _, fun h => h⟩
def Tried (x : S.Stmt) (ds : List S.Dig) (σ : Logs S L U) : Prop :=
  ∃ e ∈ σ.tries, e.1 = x ∧ ds.getLast? = some (S.D A.id 0 e.2.2)
def Fine (σ : Logs S L U) (p : A.Pg U) : Prop :=
  p.Leaves (fun o => A.Le σ o.2) ∧ p.Marks fun q o => A.Tried q.x q.ds o.2
theorem fine_draw {α : Type} [Fintype α] {σ : Logs S L U} {μ : Law α} {nx} (h : ∀ a, A.Fine σ (nx a)) :
    A.Fine σ (.draw μ nx) := ⟨fun _ => (h _).1, fun _ => (h _).2⟩
theorem Fine.from {A : Approver S L} {σ σ' : Logs S L U} {p} (h : A.Fine σ' p) (l : A.Le σ σ') : A.Fine σ p :=
  ⟨h.1.mono (fun _ => l.trans) _, h.2⟩
theorem loop_fine (x o ρ v) (k : Logs S L U → _ → A.Pg U) (hk : ∀ σ z, A.Fine σ (k σ z)) (n : ℕ) : ∀ (st : A.prover.St) σ,
    (A.stmt x, o) ∈ σ.logged → (if st.i = 0 then st.ds = [] ∧ ∀ ν, (st.τ ν).port = A.y o else A.Tried x st.ds σ) →
    A.Fine σ (A.loop x o ρ v k n st σ) := by
  induction n with
  | zero => intro _ _ _ _; exact hk _ _
  | succ n ih =>
    intro st σ lg inv
    refine A.fine_draw fun ν => ?_
    generalize hσ : (if st.i = 0 then ({σ with tries := (x, o, st.τ ν) :: σ.tries} : Logs S L U) else σ) = σ'
    have a : A.Le σ σ' ∧ (A.stmt x, o) ∈ σ'.logged ∧ A.Tried x (S.D A.id st.i (st.τ ν) :: st.ds) σ' ∧
        (if st.i = 0 then st.ds = [] ∧ ∀ ν, (st.τ ν).port = A.y o else A.Tried x st.ds σ') := by
      subst hσ
      split_ifs at inv ⊢ with h0
      · refine ⟨⟨List.Subset.refl _, List.subset_cons_self _ _, fun i => List.forall_mem_cons.mpr ⟨⟨lg, ?_⟩, i⟩⟩, lg,
          ⟨_, List.mem_cons_self, rfl, by rw [inv.1, h0]; rfl⟩, inv⟩
        exact (congrArg A.port (inv.2 ν)).trans (A.port_y o)
      · obtain ⟨e, he, e1, e2⟩ := inv
        exact ⟨A.le_refl' _, lg, ⟨e, he, e1, by simp [List.getLast?_cons, e2]⟩, e, he, e1, e2⟩
    have go : ∀ a : A.prover.Full, A.Fine σ' (if A.prover.Pass st.c a then
        if h : st.i < (S.iop A.id).last then
          A.loop x o ρ v k n ⟨.succ ⟨st.i, h⟩, .next (st.τ ν) (v.1 ⟨st.i, h⟩), S.D A.id st.i (st.τ ν) :: st.ds, some a.2.1,
            (a.2.2, v.1 ⟨st.i, h⟩) :: st.c⟩ σ'
        else k σ' (some (st.τ ν, a.2.2)) else A.loop x o ρ v k n st σ') := fun b => by
      split_ifs
      exacts [ih _ _ a.2.1 (by rw [if_neg (Fin.succ_ne_zero _)]; exact a.2.2.1), hk _ _, ih _ _ a.2.1 a.2.2.2]
    have ite : ∀ (c : Prop) {_ : Decidable c} (p p' : A.Pg U), A.Fine σ p → A.Fine σ p' → A.Fine σ (if c then p else p') :=
      fun c _ p p' h h' => by split_ifs; exacts [h, h']
    have peek : ∀ nx : _ → A.Pg U, (∀ tb, A.Fine σ (nx tb)) → A.Fine σ (.peek nx) :=
      fun nx h => ⟨fun tb => (h tb).1, fun tb => (h tb).2⟩
    refine peek _ fun tb => ite _ _ _ ?_ (A.fine_draw fun _ => ?_)
    · exact ⟨A.le_refl' σ, trivial⟩
    refine ⟨fun b => ((go b).from a.1).1, fun b => ⟨(go b).1.mono (fun z l => ?_) _, (go b).2⟩⟩
    obtain ⟨e, he, e'⟩ := a.2.2.1
    exact ⟨e, l.2.1 he, e'⟩
theorem prog_fine (k : Fin U → L.Key) (F : A.Foe U) : ∀ σ, A.Fine σ (A.prog k F σ) := by
  induction F with
  | done c => exact fun σ => ⟨A.le_refl' σ, trivial⟩
  | coin _ _ _ ih | query _ _ ih => exact fun σ => ⟨fun a => (ih a σ).1, fun a => (ih a σ).2⟩
  | approve j x o nx ih =>
    intro σ
    simp only [prog]
    split_ifs
    · refine Fine.from (A.fine_draw fun ρ => A.fine_draw fun r => A.fine_draw fun s => A.fine_draw fun u =>
        A.loop_fine _ _ _ _ _ (fun _ _ => ih _ _) _ _ _ List.mem_cons_self (by simp [Prover.init, Tau.port])) ?_
      exact ⟨List.Subset.refl _, List.Subset.refl _, fun i e he => ⟨List.mem_cons_of_mem _ (i e he).1, (i e he).2⟩⟩
    · exact ih _ _
  | reveal j nx ih => exact fun σ => (ih _ _).from ⟨List.subset_cons_self _ _, List.Subset.refl _, fun h => h⟩

theorem loop_twin {R} (x o ρ v) (k k' : Logs S L U → _ → A.Pg U) (hk : ∀ σ z, Prog.Twin R (k σ z) (k' σ z)) (n : ℕ) :
    ∀ st σ, Prog.Twin R (A.loop x o ρ v k n st σ) (A.loop x o ρ v k' n st σ) := by
  induction n with
  | zero => intro _ _; exact hk _ _
  | succ n ih =>
    intro st σ
    refine .coin fun _ => .peek fun tb => ?_
    generalize (if st.i = 0 then _ else σ : Logs S L U) = σ'
    split_ifs
    · exact .done _
    all_goals
      refine .coin fun _ => .program fun a => ?_
      split_ifs <;> first | exact ih _ _ | exact hk _ _
/-- Until j is revealed, the simulated game depends on sk_j through ak_j alone. -/
theorem prog_twin {k k' : Fin U → L.Key} (j : Fin U) (h : ∀ j' ≠ j, k j' = k' j') (e : aks k = aks k') (F : A.Foe U) :
    ∀ σ, Prog.Twin (fun o => j ∈ o.2.rev) (A.prog k F σ) (A.prog k' F σ) := by
  induction F with
  | done c => exact fun _ => .done _
  | coin _ _ _ ih => exact fun σ => .coin fun i => ih i σ
  | query _ _ ih => exact fun σ => .ask fun a => ih a σ
  | approve j' x o nx ih =>
    intro σ
    simp only [prog, e]
    split_ifs
    exacts [.coin fun _ => .coin fun _ => .coin fun _ => .coin fun _ => A.loop_twin _ _ _ _ _ _ (fun _ _ => ih _ _) _ _ _, ih _ _]
  | reveal j' nx ih =>
    intro σ
    by_cases c : j' = j
    · subst c
      exact .cut ((A.prog_fine k (nx (k j')) {σ with rev := j' :: σ.rev}).1.mono (fun _ l => l.1 List.mem_cons_self) _)
        ((A.prog_fine k' (nx (k' j')) {σ with rev := j' :: σ.rev}).1.mono (fun _ l => l.1 List.mem_cons_self) _)
    · simp only [prog, h j' c]; exact ih _ _

variable (F : (Fin U → S.Hash) → A.Foe U)
noncomputable def ends (k : Keys L U) : Prog.Ends S.Query S.Ans A.Gb (Out (S := S) (L := L) U) :=
  (A.prog k (F (aks k)) ⟨[], [], []⟩).tree A.fl fun _ => none
/-- The main line of the simulated game: the keys, then the program. -/
noncomputable abbrev simTree : Tree S.Query S.Ans := keyTree fun k => (A.ends F k).1
variable [Inhabited (Claim S L U)]
noncomputable def table (H : (A.simTree F).Run) : A.prover.Table := ((A.ends F (keyAt H.1)).2 H.2).1
noncomputable def out (H : (A.simTree F).Run) : Out (S := S) (L := L) U := ((A.ends F (keyAt H.1)).2 H.2).2.2
/-- Sim did not stop, the ledger is accepted and the reader succeeded. -/
def Passed (tb : A.prover.Table) (o : Out (S := S) (L := L) U) : Prop :=
  o.1 ≠ none ∧ A.Acc tb (o.1.getD default) ∧ A.Read (o.1.getD default)
/-- The approval is selected on a theft outside the three cases that need no witness. -/
noncomputable def sel (ak : Fin U → S.Hash) (o : Out (S := S) (L := L) U) : Finset S.Proof :=
  let c := o.1.getD default
  if A.Stolen ak o.2.rev o.2.logged c ∧ Function.Injective ak ∧ A.port c.π.y = c.o.y ∧
    ¬ ∃ e ∈ o.2.tries, e.1 = c.π.x ∧ S.D A.id 0 e.2.2 = c.π.d 0 then {A.appr c} else ∅
theorem qlog_keys (H : (A.simTree F).Run) : (A.simTree F).qlog H = (A.ends F (keyAt H.1)).1.qlog H.2 := List.map_map
theorem mem_sel {ak o π} (h : π ∈ A.sel (U := U) ak o) : π = A.appr (o.1.getD default) ∧
    A.Stolen ak o.2.rev o.2.logged (o.1.getD default) ∧ Function.Injective ak ∧
    A.port (o.1.getD default).π.y = (o.1.getD default).o.y ∧ ¬ ∃ e ∈ o.2.tries, e.1 = (o.1.getD default).π.x ∧
      S.D A.id 0 e.2.2 = (o.1.getD default).π.d 0 := by
  simp only [sel] at h; split_ifs at h with c; exacts [⟨mem_singleton.mp h, c⟩, absurd h (notMem_empty _)]
noncomputable def game : Game S (A.simTree F) where
  fresh H := A.qlog_keys F H ▸ (machine A.fl _ H.2).1
  Acc H := A.Passed (A.table F H) (A.out F H)
  Reader _ := True
  Sel H := if A.Passed (A.table F H) (A.out F H) then A.sel (aks (keyAt H.1)) (A.out F H) else ∅
  check H a _ π h := by rw [if_pos a] at h; exact (A.mem_sel h).1 ▸ a.2.2.1
  derive H a _ π h := by
    rw [if_pos a] at h
    obtain ⟨rfl, -, -, -, nt⟩ := A.mem_sel h
    rw [A.qlog_keys]
    refine (machine A.fl _ H.2).2 _ a.2.1.2 fun q hq ⟨_, e2, e3⟩ => nt ?_
    obtain ⟨e, he, h1, h2⟩ := Prog.marks A.fl _ (A.prog_fine _ _ _).2 _ H.2 q hq
    exact ⟨e, he, h1.trans e2, Option.some.inj (h2.symm.trans e3)⟩
  firsts H a _ π h π' h' _ := by rw [if_pos a] at h h'; exact (A.mem_sel h).1.trans (A.mem_sel h').1.symm
  label H a _ π h := by
    rw [if_pos a] at h
    obtain ⟨rfl, -, -, py, -⟩ := A.mem_sel h
    have : S.lab (A.appr ((A.out F H).1.getD default)).id = some A.port := A.lab
    unfold Sys.Proof.LabelOK
    rw [this]
    exact ⟨_, rfl, (A.h_eq _).symm.trans py.symm⟩
noncomputable def data : AuthData (A.game F) where
  toEnc := A.toEnc
  stmt := A.stmt
  port := A.port
  wit w := A.wit w
  txs H := ((A.out F H).1.getD default).txs
  j H := ((A.out F H).1.getD default).j
  o H := ((A.out F H).1.getD default).o
  item H := A.stmt ((A.out F H).1.getD default).π.x
  Rev H j := j ∈ (A.out F H).2.rev
  logged H := (A.out F H).2.logged
  tries H := (A.out F H).2.tries
  appr H := A.appr ((A.out F H).1.getD default)
theorem rules : (A.data F).Rules where
  tries H := (Prog.leaves A.fl _ (A.prog_fine _ _ _).1 _ H.2).2.2 fun _ h => nomatch h
  read H th _ := ⟨rfl, th.1.2.2⟩
  rel H w h := A.rel _ w h
  label H := rfl
  select H th pl := by
    simp only [game, sel]
    split_ifs with a b
    exacts [mem_singleton_self _, absurd ⟨th.2, pl⟩ b, absurd th.1 a]
  only H π h _ := by
    simp only [game] at h
    split_ifs at h with a
    exacts [⟨(A.mem_sel h).1, ⟨a, (A.mem_sel h).2.1⟩, (A.mem_sel h).2.2⟩, absurd h (notMem_empty _)]
  blind j i i' h e := by
    have ak : aks (keyAt i) = aks (keyAt i') := funext fun j' => by
      by_cases c : j' = j
      exacts [c ▸ e, congrArg (fun z => L.h (.c1 z)) (h j' c)]
    let G : List (S.Query × S.Ans) → A.prover.Table → Out (S := S) (L := L) U → Finset S.Proof := fun l tb o =>
      if A.Passed tb o ∧ True ∧ ∀ π : S.Proof, π.trace ⊆ l → π.trace.Sublist l then
        (if A.Passed tb o then A.sel (aks (keyAt i')) o else ∅) else ∅
    have s := (A.prog_twin j h ak (F (aks (keyAt i'))) ⟨[], [], []⟩).same A.fl (fun _ => none) G
    have v : ∀ i₀, aks (keyAt i₀) = aks (keyAt i') → ∀ H, @ite _ ((A.data F).Rev ⟨i₀, H⟩ j) (propDecidable _) none
        (some ((A.game F).line.Out ⟨i₀, H⟩)) = Prog.seen (fun o => j ∈ o.2.rev) G (A.ends F (keyAt i₀)) H := fun i₀ e₀ H => by
      refine congrArg (@ite _ _ (propDecidable _) none) (congrArg some ?_)
      simp only [G, ← e₀, ← A.qlog_keys F ⟨i₀, H⟩]
      exact if_congr Iff.rfl rfl rfl
    refine Tree.Same.congr ?_ (v i ak) (v i' rfl)
    have : A.ends F (keyAt i) = (A.prog (keyAt i) (F (aks (keyAt i'))) ⟨[], [], []⟩).tree A.fl fun _ => none := by
      rw [ends, ak]
    exact (this ▸ s : Prog.SameT _ G (A.ends F (keyAt i)) (A.ends F (keyAt i')))

/-- Thf in the simulated main line is Thf with a successful reader when Sim answers Approve. -/
theorem sim_eq : (A.game F).line.law.P (A.data F).Thf =
    A.prover.val 1 (A.prover.sim A.z) (A.whole A.Read F) fun _ => none := by
  refine (Tree.E_coin S.oracle _).trans (sum_congr rfl fun i _ => congrArg _ (Eq.trans (Law.E_congr _ fun H => ?_)
    ((Prog.mean S.oracle A.fl A.prover.full A.split _ _ _).trans (A.prog_val _ _ _ _ _ _))))
  refine congrArg ind (propext ⟨fun th => ⟨_, ?_, th.1.2.1, th.2, th.1.2.2⟩, fun ⟨c, e, h1, h2, h3⟩ => ?_⟩)
  · obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.mp th.1.1
    exact e.trans (congrArg (fun z => some (z.getD default)) e).symm
  · have e' : (A.out F ⟨i, H⟩).1.getD default = c := congrArg (·.getD default) e
    subst e'
    exact ⟨⟨fun n => Option.some_ne_none _ (e.symm.trans n), h1, h3⟩, h2⟩

theorem loop_add {P : Prover S} (x pick msg) {k k1 k2} (h : ∀ tb o, k tb o ≤ k1 tb o + k2 tb o) (n : ℕ) : ∀ st tb,
    P.loop x none pick msg k n st tb ≤ P.loop x none pick msg k1 n st tb + P.loop x none pick msg k2 n st tb := by
  induction n with
  | zero => intro st tb; exact h _ _
  | succ n ih =>
    intro st tb
    refine le_trans (Law.E_mono _ fun ν => ?_) (Law.E_add _ _ _).le
    simp only [ne_eq, not_true_eq_false, false_and, if_false]
    cases tb _
    · refine le_trans (Law.E_mono _ fun a => ?_) (Law.E_add _ _ _).le
      split_ifs <;> first | exact ih _ _ | exact h _ _
    · simp only [Option.elim_some]
      split_ifs <;> first | exact ih _ _ | exact h _ _
theorem play_add (E : Claim S L U → Prop) (k) (F : A.Foe U) : ∀ rev lg tb,
    A.prover.val 1 (A.prover.real none) (A.play (fun _ => True) k F rev lg) tb ≤
      A.prover.val 1 (A.prover.real none) (A.play (fun c => ¬ E c) k F rev lg) tb +
      A.prover.val 1 (A.prover.real none) (A.play E k F rev lg) tb := by
  induction F with
  | done c =>
    intro rev lg tb
    simp only [play, Prover.val, one_mul]
    exact (ind_mono (by tauto)).trans (ind_or _ _)
  | coin n μ nx ih => intro rev lg tb; exact (Law.E_mono _ fun i => ih i _ _ _).trans (Law.E_add _ _ _).le
  | query q nx ih =>
    intro rev lg tb
    simp only [play, Prover.val]
    cases tb q
    exacts [(Law.E_mono _ fun a => ih a _ _ _).trans (Law.E_add _ _ _).le, ih _ _ _ _]
  | approve j x o nx ih =>
    intro rev lg tb
    simp only [play]
    split_ifs
    · exact (Law.E_mono _ fun r => (Law.E_mono _ fun s => loop_add _ _ _ (fun _ _ => ih _ _ _ _) _ _ _).trans
        (Law.E_add _ _ _).le).trans (Law.E_add _ _ _).le
    · exact ih _ _ _ _
  | reveal j nx ih => intro rev lg tb; exact ih _ _ _ _
/-- From the real game to the simulated main line: pay κ, then ζ. -/
theorem to_sim (Z1 : ∀ e ρ g, A.prover.Answered ρ →
      A.z (A.prover.x e, A.prover.y e) ρ g = (A.prover.coins e).E fun r => g (A.prover.view r ρ))
    {κ γ ζ1 : ℝ} (hκ : A.real (fun c => ¬ A.Read c) F ≤ κ)
    (Z2 : |A.prover.val 1 (A.prover.mid A.prover.hashLeaf) (A.whole A.Read F) (fun _ => none) -
      A.prover.val 1 (A.prover.mid fun _ => Law.uniform S.Hash) (A.whole A.Read F) fun _ => none| ≤ γ)
    (Z3 : A.prover.val 0 (A.prover.real (some 1)) (A.whole A.Read F) (fun _ => none) ≤ ζ1) :
    A.real (fun _ => True) F ≤ κ + (ζ1 + γ) + (A.game F).line.law.P (A.data F).Thf := by
  have a : A.real (fun _ => True) F ≤ A.real (fun c => ¬ A.Read c) F + A.real A.Read F :=
    (Law.E_mono _ fun i => A.play_add A.Read (keyAt i) (F (aks (keyAt i))) [] [] _).trans (Law.E_add _ _ _).le
  have b := (abs_le.mp (A.prover.simulation A.z Z1 _ _ Z2 Z3)).2
  rw [← A.sim_eq] at b
  unfold real at *
  linarith
end Approver
end TapeTheorems
