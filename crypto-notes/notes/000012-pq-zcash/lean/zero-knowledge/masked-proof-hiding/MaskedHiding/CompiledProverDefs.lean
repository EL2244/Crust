import MaskedHiding.AdversaryGame
import Reproof.Model
/-! The compiled prover on true coins, Sim, Real and Ideal.  DEFINITIONS ONLY.
Lists are newest first.  A coin is a whole answer of H.  One `Iop` and one `Hsh` belong to one
(format, statement). -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- the least element with p, if any -/
def first {Nn : Type} [LinearOrder Nn] (p : Nn → Prop) : Option Nn :=
  if h : ∃ ν, p ν ∧ ∀ ν' < ν, ¬ p ν' then some h.choose else none

/-- at most k steps.  F answers a step or gives none (no nonce: stop); a new prefix that fails `ok` stops.
Result: state, the answers before the last message, and the answer that failed `ok`, if any. -/
def loop {τ An : Type} (F : τ → List An → τ × Option An) (ok : List An → Prop) :
    ℕ → τ → List An → τ × List An × Option An
  | 0, t, as => (t, as, none)
  | k + 1, t, as => (F t as).2.elim ((F t as).1, as, none) fun a =>
      if ok (a :: as) then loop F ok k (F t as).1 (a :: as) else ((F t as).1, as, some a)

structure Prover (Ω Msg Val J A : Type) where
  mask : Law Ω
  msg : Ω → List Val → Msg
  col : Ω → J → A

/-- m_{≤ i} when fed c_{< i} -/
def Prover.view {Ω Msg Val J A : Type} (P : Prover Ω Msg Val J A) (ω : Ω) (cs : List Val) : List Msg :=
  P.msg ω cs :: fed (P.msg ω) cs

/-- all that does not read H -/
structure Iop (W Ω Msg Val Nn Sn St J A V : Type) [AddCommGroup A] [AddCommGroup V] where
  R : W → Prop                          -- valid inputs
  P : W → Prover Ω Msg Val J A
  Ps : Val → Prover Ω Msg Val J A       -- P* for the coin in an answer
  n : ℕ                                 -- steps 0, ..., n - 1
  s : ℕ                                 -- the step
  opens : List Msg → J → Option A       -- opened columns, read off the messages
  cap : ℕ → Nn → Prop                   -- nonces tried at a step
  pass : List Val → Val → Prop          -- nonce rule
  go : List Val → Prop                  -- early tests
  ps : Val → Prop                       -- passing answers at the step
  y0 : {y // ps y}
  num : ℕ → Sn                          -- step numbers
  nxt : Val → St                        -- next state
  key : Law (V →+ A)
  salt : Law V

/-- record: key, all digests, words, (nonce, answer) list, the answer that failed a test, opened salts -/
abbrev Rcd (Msg Val Nn J A V Z : Type) [AddCommGroup A] [AddCommGroup V] :=
  (V →+ A) × (J → Z) × List Msg × List (Nn × Val) × Option (Nn × Val) × (J → Option V)

/-- all that may read H off the transcript calls: column hashes, first state, absorbed words
(roots, hashes of long words), and what is shown of a record (paths) -/
structure Hsh (Msg Val Nn St Wd J A V Z Rc : Type) [AddCommGroup A] [AddCommGroup V] where
  h : J → A × V → Z
  init : St
  ab : (V →+ A) → (J → Z) → List Msg → (J → Option V) → Wd
  out : Rcd Msg Val Nn J A V Z → Rc

/-- a line with at most one written entry -/
def vw {Nn Val : Type} (w : Option (Nn × Val)) (l : Nn → Val) : Nn → Val :=
  w.elim l fun a => Function.update l a.1 a.2

variable {W Ω Msg Val Nn Sn St Wd J A V Z Rc τ : Type} [AddCommGroup A] [AddCommGroup V]
  [LinearOrder Nn] (I : Iop W Ω Msg Val Nn Sn St J A V) (K : Hsh Msg Val Nn St Wd J A V Z Rc)

/-- least allowed nonce whose answer passes -/
def Iop.search (as : List (Nn × Val)) (l : Nn → Val) : Option (Nn × Val) :=
  (first fun ν => I.cap as.length ν ∧ I.pass (as.map Prod.snd) (l ν)).map fun ν => (ν, l ν)

/-- (state, words, step number) -/
def pt (T : V →+ A) (d : J → Z) (sh : List Msg → J → Option V) (ms : List Msg)
    (as : List (Nn × Val)) : St × Wd × Sn :=
  (as.head?.elim K.init fun a => I.nxt a.2, K.ab T d ms (sh ms), I.num as.length)

/-- a run with words vs, key T, digests d, opened salts sh; G answers the call at a point -/
def exe (vs : List Val → List Msg) (T : V →+ A) (d : J → Z) (sh : List Msg → J → Option V)
    (G : τ → List (Nn × Val) → St × Wd × Sn → τ × Option (Nn × Val)) (t : τ) : Rc × τ :=
  let r := loop (fun t as => G t as (pt I K T d sh (vs (as.map Prod.snd)) as))
    (fun as => I.go (as.map Prod.snd)) I.n t []
  let ms := vs (r.2.1.map Prod.snd)
  (K.out (T, d, ms, r.2.1, r.2.2, sh ms), r.1)

/-- a run as a function of its draws: key, masks, salts -/
def det (P : Prover Ω Msg Val J A) (G : τ → List (Nn × Val) → St × Wd × Sn → τ × Option (Nn × Val))
    (t : τ) (T : V →+ A) (ω : Ω) (s : J → V) : Rc × τ :=
  exe I K (P.view ω) T (fun j => K.h j (P.col ω j + T (s j), s j))
    (fun ms j => (I.opens ms j).map fun _ => s j) G t

variable [Fintype J]
/-- an attempt on true coins -/
def attempt (P : Prover Ω Msg Val J A) (G : τ → List (Nn × Val) → St × Wd × Sn → τ × Option (Nn × Val))
    (t : τ) : Law (Rc × τ) :=
  I.key.bind fun T => P.mask.bind fun ω => (Law.pi fun _ => I.salt).map (det I K P G t T ω)

/-- the prover; O gives the lines of H -/
def prv (O : St × Wd × Sn → Nn → Val) (w : W) : Law (Rc × Unit) :=
  attempt I K (I.P w) (fun t as x => (t, I.search as (O x))) ()

/-- Sim's call on a line l of H; L holds its writes.  At the step the older write in the line is
dropped and y is written at the least passing nonce. -/
def Iop.simG {X : Type} (y : Val) (L : X → Option (Nn × Val)) (as : List (Nn × Val)) (x : X)
    (l : Nn → Val) : (X → Option (Nn × Val)) × Option (Nn × Val) :=
  if as.length = I.s then
    (Function.update L x ((I.search as l).map fun a => (a.1, y)), (I.search as l).map fun a => (a.1, y))
  else (L, I.search as (vw (L x) l))

def Iop.star [Finite Val] : Law {y // I.ps y} := @unif _ _ ⟨I.y0⟩

def sim [Finite Val] (O : St × Wd × Sn → Nn → Val) (L : St × Wd × Sn → Option (Nn × Val)) :
    Law (Rc × (St × Wd × Sn → Option (Nn × Val))) :=
  I.star.bind fun y => attempt I K (I.Ps y) (fun L as x => I.simG y L as x (O x)) L

/-- passing prefixes -/
def Iop.InP : List Val → Prop
  | [] => True
  | y :: cs => InP cs ∧ I.pass cs y ∧ I.go (y :: cs)

/-- the coin of the step, if reached, is y -/
def Iop.Plan (y : Val) : List Val → Prop
  | [] => True
  | c :: cs => Plan y cs ∧ (cs.length = I.s → c = y)

/-- uniform columns; opened columns are the committed ones -/
def Iop.Cols [Finite A] (P : Prover Ω Msg Val J A) : Prop :=
  (∀ j, P.mask.map (fun ω => P.col ω j) = unif A) ∧
  ∀ ω cs j a, I.opens (P.view ω cs) j = some a → P.col ω j = a

/-- premises shared by leaf and top; m is the largest weight of a salt -/
structure Iop.Hyp [Finite A] (m : ℝ) : Prop where
  key : Universal I.key
  salt : ∀ s, I.salt.w s ≤ m
  cols : ∀ w, I.R w → I.Cols (I.P w)
  cols' : ∀ y, I.ps y → I.Cols (I.Ps y)
  lt : I.s < I.n
  num : ∀ i < I.n, ∀ j < I.n, I.num i = I.num j → i = j
  ps : ∀ cs, cs.length = I.s → I.pass cs = I.ps
  /-- the law of the masks on passing prefixes -/
  law : ∀ w y cs, I.R w → I.ps y → I.InP cs → I.Plan y cs → cs.length ≤ I.n →
    (I.P w).mask.map (fun ω => (I.P w).view ω cs) = (I.Ps y).mask.map fun ω => (I.Ps y).view ω cs

/-- step i absorbs wd of the last message alone, and that has mass δ given the earlier messages -/
def Mass (i : ℕ) (δ : ℝ) : Prop := ∃ wd : Msg → Wd,
  (∀ T d m ms o, ms.length = i → K.ab T d (m :: ms) o = wd m) ∧
  ∀ w cs ms u, I.R w → I.InP cs → cs.length = i →
    ((I.P w).mask.Pr fun ω => fed ((I.P w).msg ω) cs = ms ∧ wd ((I.P w).msg ω cs) = u)
      ≤ δ * (I.P w).mask.Pr fun ω => fed ((I.P w).msg ω) cs = ms

/-- the top: the call before the step has mass δ and no ground bits; a next state has mass p -/
def MassTop [Finite Val] [Nonempty Val] (δ p : ℝ) : Prop := ∃ i, I.s = i + 1 ∧ Mass I K i δ ∧
  (∀ cs y, cs.length = i → I.pass cs y) ∧ ∀ st, ((unif Val).Pr fun y => I.nxt y = st) ≤ p

section games
variable {X P0 Out : Type} {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)

/-- points of H: other tags, and transcript calls ((state, words, step number), nonce) -/
abbrev Pts (P0 St Wd Sn Nn : Type) := P0 ⊕ (St × Wd × Sn) × Nn
/-- a request: (format, statement) and a valid input -/
abbrev Rq := Σ x, {w : W x // (I x).R w}

def realO (H : Pts P0 St Wd Sn Nn → Val) (_ : Unit) (q : Rq I) : Law (Rc × Unit) :=
  prv (I q.1) (K (fun p => H (.inl p)) q.1) (fun x ν => H (.inr (x, ν))) q.2.1
/-- H' -/
def rdH (H : Pts P0 St Wd Sn Nn → Val) (L : St × Wd × Sn → Option (Nn × Val)) : Pts P0 St Wd Sn Nn → Val
  | .inl p => H (.inl p)
  | .inr (x, ν) => vw (L x) (fun ν => H (.inr (x, ν))) ν
/-- Sim reads the statement only -/
def simO [Finite Val] (H : Pts P0 St Wd Sn Nn → Val) (L : St × Wd × Sn → Option (Nn × Val)) (x : X) :=
  sim (I x) (K (fun p => H (.inl p)) x) (fun x ν => H (.inr (x, ν))) L

variable [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
def Real (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Out) : Law Out :=
  (unif _).bind fun H => 𝒜.play (fun _ => H) (realO I K H) ()
def Ideal (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Out) : Law Out :=
  (unif _).bind fun H => 𝒜.play (rdH H) (fun L q => simO I K H L q.1) fun _ => none
end games
end MaskedHiding
