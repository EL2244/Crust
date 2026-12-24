import Reproof.Law
/-! IOP, PWI, keys, compiler, Prove, Game WI.
Histories are lists, newest first, so "reads only the past" holds by construction. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law

section Stable
variable {Msg C : Type}
abbrev View (Msg C : Type) := List Msg × List C

/-- view after n rounds of the prover P (coins fixed) against challenge functions S -/
def run (P : List C → Msg) (S : List Msg → C) : ℕ → View Msg C
  | 0 => ([], [])
  | n + 1 => let v := run P S n; (P v.2 :: v.1, S (P v.2 :: v.1) :: v.2)

/-- messages of P when fed the fixed challenge vector -/
def fed (P : List C → Msg) : List C → List Msg
  | [] => []
  | _ :: c => P c :: fed P c

/-- C(m): the challenge vector S assigns to m -/
def chal (S : List Msg → C) : List Msg → List C
  | [] => []
  | m :: ms => S (m :: ms) :: chal S ms

/-- the first i challenges -/
def pre (c : List C) (i : ℕ) : List C := c.drop (c.length - i)
end Stable

/-- An IOP with its honest prover.  Leaf j is sealed after rnd j challenges (j ∈ J_{rnd j + 1}). -/
structure IOP (X W Ω Msg C J A : Type) where
  R : X → W → Prop
  n : ℕ
  rnd : J → ℕ
  coins : X → W → Law Ω
  msg : X → W → Ω → List C → Msg
  leaf : X → W → Ω → List C → J → A
  opened : X → List Msg → List C → J → Prop     -- O_i from (x, m_{≤i}, c_{<i})
  ans : X → List Msg → List C → J → A
  honest : ∀ x w r c j, R x w → rnd j ≤ c.length →
    opened x (msg x w r c :: fed (msg x w r) c) c j →
    ans x (msg x w r c :: fed (msg x w r) c) c j = leaf x w r (pre c (rnd j)) j

variable {X W Ω Msg C J A V Z P : Type}

/-- p_w(v) -/
def IOP.p (I : IOP X W Ω Msg C J A) (x : X) (w : W) (v : View Msg C) : ℝ :=
  (I.coins x w).Pr fun r => fed (I.msg x w r) v.2 = v.1

/-- (PWI) -/
def IOP.PWI (I : IOP X W Ω Msg C J A) (Good : X → View Msg C → Prop) : Prop :=
  ∀ x w w' v, I.R x w → I.R x w' → v.2.length = I.n → Good x v → I.p x w v = I.p x w' v

variable [AddCommGroup A] [AddCommGroup V] [Finite A]

/-- a random additive map T is universal if T s is uniform for each s ≠ 0 -/
def Universal (τ : Law (V →+ A)) : Prop := ∀ s ≠ 0, τ.map (fun T => T s) = unif A

/-- the Hankel matrix T_{i i'} = θ_{i + i'} -/
def hankel {𝕂 : Type} [Field 𝕂] {a e : ℕ} (θ : Fin (a + e - 1) → 𝕂) : (Fin e → 𝕂) →+ (Fin a → 𝕂) :=
  (Matrix.of fun (i : Fin a) (i' : Fin e) => θ ⟨i + i', by omega⟩).mulVecLin

/-- P_{T,u}, the law of the keyed leaf -/
def leafLaw (ϖ : Law V) (h : A × V → Z) (T : V →+ A) (u : A) : Law Z :=
  ϖ.map fun s => h (u + T s, s)

/-- P, the mean law of the keyed leaf -/
def meanLaw (ϖ : Law V) (h : A × V → Z) : Law Z := (unif A).bind fun u => ϖ.map fun s => h (u, s)

/-- record of an attempt: (T, k, d, (v, s_O) or ⊥) -/
abbrev Rec (Msg C J A V Z : Type) [AddCommGroup A] [AddCommGroup V] :=
  (V →+ A) × List A × (J → Option Z) × Option (View Msg C × (J → Option V))

/-- the compiler: arbitrary total functions, the laws of key, shifts and salts, and the cap -/
structure Compiler (X Msg C J A V Z P : Type) [AddCommGroup A] [AddCommGroup V] where
  Good : X → View Msg C → Prop
  h : X → J → A × V → Z
  H : X → (V →+ A) → List A → List Msg → (J → Option Z) → (J → Option V) → C
  Out : X → Rec Msg C J A V Z → Option P
  key : Law (V →+ A)
  shift : Law A
  salt : Law V
  cap : ℕ

/-- state of an attempt: shifts, messages, challenges, (digest, salt) of each sealed leaf -/
structure St (Msg C J A V Z : Type) where
  k : List A
  m : List Msg
  c : List C
  cell : J → Option (Z × V)

def digests (cell : J → Option (Z × V)) : J → Option Z := fun j => (cell j).map Prod.fst
def salts (O : J → Prop) (cell : J → Option (Z × V)) : J → Option V :=
  fun j => if O j then (cell j).map Prod.snd else none

variable [Fintype J] (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P)

/-- the first i rounds with key T, coins r, shifts k and salts s -/
def exec (x : X) (w : W) (T : V →+ A) (r : Ω) (k : ℕ → A) (s : J → V) : ℕ → St Msg C J A V Z
  | 0 => ⟨[], [], [], fun _ => none⟩
  | i + 1 =>
    let st := exec x w T r k s i
    let cell := fun j => if I.rnd j = i
      then some (K.h x j (I.leaf x w r st.c j + k i + T (s j), s j), s j) else st.cell j
    let m := I.msg x w r st.c :: st.m
    ⟨k i :: st.k, m,
      K.H x T (k i :: st.k) m (digests cell) (salts (I.opened x m st.c) cell) :: st.c, cell⟩

def record (x : X) (T : V →+ A) (st : St Msg C J A V Z) : Rec Msg C J A V Z :=
  (T, st.k, digests st.cell, if K.Good x (st.m, st.c)
    then some ((st.m, st.c), salts (I.opened x st.m st.c.tail) st.cell) else none)

/-- one attempt with the key T and salts from the law σ -/
def attemptS (σ : Law (J → V)) (T : V →+ A) (x : X) (w : W) : Law (Rec Msg C J A V Z) := do
  let r ← I.coins x w
  let k ← pi fun _ : Fin I.n => K.shift
  let s ← σ
  pure (record I K x T (exec I K x w T r (fun i => if h : i < I.n then k ⟨i, h⟩ else 0) s I.n))

/-- one attempt with the key T and independent salts -/
def attemptT := attemptS I K (pi fun _ => K.salt)

def Compiler.result (x : X) (rc : Rec Msg C J A V Z) : Option P :=
  if rc.2.2.2 = none then none else K.Out x rc

/-- repeat until a result is not ⊥, up to a cap; returns all records and the result -/
def retry {ρ : Type} (att : Law ρ) (res : ρ → Option P) : ℕ → Law (List ρ × Option P)
  | 0 => pure ([], none)
  | cap + 1 => att.bind fun rc =>
      if res rc = none then (retry att res cap).map fun o => (rc :: o.1, o.2)
      else pure ([rc], res rc)

/-- Prove with the records of all attempts, a fresh key for each attempt -/
def proveAll (x : X) (w : W) : Law (List (Rec Msg C J A V Z) × Option P) :=
  retry (K.key.bind fun T => attemptT I K T x w) (K.result x) K.cap

/-- Prove(x, w) -/
def prove (x : X) (w : W) : Law (Option P) := (proveAll I K x w).map Prod.snd

/-- R bounds the expected number of attempts for every input -/
def AttemptsLe (R : ℝ) : Prop :=
  ∀ x w, I.R x w → ((proveAll I K x w).E fun o => o.1.length) ≤ R

/-- The draws: universal key, salts of min-entropy ℓ (m = 2^-ℓ; uniform salts have
m = 1/|V|), uniform shifts; or any shift law, such as none, for uniform first-round leaves. -/
structure Draws (m : ℝ) : Prop where
  key : Universal K.key
  salt : ∀ s, K.salt.w s ≤ m
  shift : K.shift = unif A ∨ ((∀ j, I.rnd j = 0) ∧
    ∀ x w j, I.R x w → (I.coins x w).map (fun r => I.leaf x w r [] j) = unif A)

/-! Round-by-round knowledge errors.  A transcript lists (prover move, challenge), newest first. -/
def NoBad {Mv C : Type} (Bad : List (Mv × C) → Mv → C → Prop) : List (Mv × C) → Prop
  | [] => True
  | e :: tr => ¬ Bad tr e.1 e.2 ∧ NoBad Bad tr

def RBR {X W Mv C : Type} [Finite C] [Nonempty C] (R : X → W → Prop)
    (Acc : X → List (Mv × C) → Prop) (Ext : X → List (Mv × C) → W) (ε : ℕ → ℝ) : Prop :=
  ∃ Bad : X → List (Mv × C) → Mv → C → Prop,
    (∀ x tr mv, (unif C).Pr (Bad x tr mv) ≤ ε tr.length) ∧
    ∀ x tr, Acc x tr → NoBad (Bad x) tr → R x (Ext x tr)

/-- a move of the encoded IOP: (T, k_i, m_i) and leaves in A × V; only the first T is read -/
abbrev EncMove (Msg J A V : Type) [AddCommGroup A] [AddCommGroup V] :=
  ((V →+ A) × A × Msg) × (J → A × V)
def decode (tr : List (EncMove Msg J A V × C)) : List ((Msg × (J → A)) × C) :=
  let T := tr.getLast?.elim 0 fun e => e.1.1.1
  tr.map fun e => ((e.1.1.2.2, fun j => (e.1.2 j).1 - T (e.1.2 j).2 - e.1.1.2.1), e.2)

/-- a request (x, w⁰, w¹) with both pairs valid -/
def Request {X W : Type} (R : X → W → Prop) := {q : X × (Bool → W) // ∀ b, R q.1 (q.2 b)}

/-- the game with hidden bit b: request (x, w⁰, w¹) is answered by O x w^b -/
def game {X W Ans : Type} {R : X → W → Prop} (Adv : Adversary (Request R) Ans)
    (O : X → W → Law Ans) (Q : ℕ) (b : Bool) : Law Bool :=
  Adv.play (fun q => O q.1.1 (q.1.2 b)) Q []
end Reproofs
