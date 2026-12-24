import Mathlib.Computability.TuringMachine.StackTuringMachine

/-! # The working definitions of the proof

The long proof ends in statements about these elementary definitions: a probability is a fraction of a list of outcomes, and a
circuit is a list of gates. The folder `Paper` restates the results in the terms of Mathlib and the shared library and derives them,
so a reader need not check this file.

Circuits come first, then the assumption, and then the conclusions. Bits are elements of `Fin 2`, so + is XOR and * is AND. -/
namespace ThreeXors
open Classical

/-! ## Bits and probability -/

abbrev Bits (ι : Type) : Type := ι → Fin 2
def append {a b : Nat} (x : Bits (Fin a)) (y : Bits (Fin b)) : Bits (Fin (a + b)) :=
  fun i => if h : i.val < a then x ⟨i, h⟩ else y ⟨i - a, by omega⟩
/-- The tuple g followed by v. -/
def snoc {α : Type} {s : Nat} (g : Fin s → α) (v : α) : Fin (s + 1) → α :=
  fun i => if h : i.val < s then g ⟨i, h⟩ else v
/-- Bit number p of x, or 0 if x is too short. -/
def nth {k : Nat} (x : Bits (Fin k)) (p : Nat) : Fin 2 := if h : p < k then x ⟨p, h⟩ else 0
/-- The number whose binary digits, highest first, are x. -/
def binaryValue {n : Nat} (x : Bits (Fin n)) : Nat := Fin.foldl n (fun s i => 2 * s + (x i).val) 0

/-- A sample space is a list of equally likely outcomes. This one describes n independent draws from l. -/
def tuples {α : Type} (l : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [nofun]
  | n + 1 => (tuples l n).flatMap fun g => l.map (snoc g)
/-- Independent draws from l and from k. -/
def pairs {α β : Type} (l : List α) (k : List β) : List (α × β) := l.flatMap fun a => k.map fun b => (a, b)
/-- A uniform string of n bits. -/
def bits (n : Nat) : List (Bits (Fin n)) := tuples [0, 1] n
/-- The fraction of the outcomes in l that satisfy E. -/
noncomputable def prob {Ω : Type} (l : List Ω) (E : Ω → Prop) : Rat :=
  ((l.filter fun ω => decide (E ω)).length : Rat) / (l.length : Rat)
/-- |p - q| ≤ 1/S. -/
def Close (p q : Rat) (S : Nat) : Prop := p - q ≤ 1 / (S : Rat) ∧ q - p ≤ 1 / (S : Rat)

/-! ## Circuits

Adversaries are non-uniform classical circuits. The size of a circuit is its number of gates of fan-in two. -/

/-- A wire is an input, a constant, or one of s earlier gates. -/
abbrev Wire (ι : Type) (s : Nat) : Type := ι ⊕ Fin 2 ⊕ Fin s
def Wire.val {ι : Type} {s : Nat} (x : Bits ι) (g : Bits (Fin s)) : Wire ι s → Fin 2
  | .inl i => x i
  | .inr (.inl c) => c
  | .inr (.inr j) => g j
/-- Circuits with inputs ι and s gates. -/
inductive Circuit (ι : Type) : Nat → Type
  | nil : Circuit ι 0
  | gate {s : Nat} (C : Circuit ι s) (op : Fin 2 → Fin 2 → Fin 2) (a b : Wire ι s) : Circuit ι (s + 1)
/-- The values of all gates on the input x. -/
def Circuit.gates {ι : Type} (x : Bits ι) : {s : Nat} → Circuit ι s → Bits (Fin s)
  | _, .nil => nofun
  | _, .gate C op a b => snoc (C.gates x) (op (a.val x (C.gates x)) (b.val x (C.gates x)))
/-- f has a circuit of size at most S. -/
def HasCircuit {ι κ : Type} (f : Bits ι → Bits κ) (S : Nat) : Prop :=
  ∃ s, s ≤ S ∧ ∃ (C : Circuit ι s) (out : κ → Wire ι s), ∀ x k, f x k = (out k).val x (C.gates x)
/-- Circuits of size S tell X from Y with advantage at most 1/S. -/
def Indistinguishable {Ω Ω' κ : Type} (l : List Ω) (X : Ω → Bits κ) (l' : List Ω') (Y : Ω' → Bits κ) (S : Nat) : Prop :=
  ∀ A : Bits κ → Bits Unit, HasCircuit A S →
    Close (prob l fun ω => A (X ω) () = 1) (prob l' fun ω => A (Y ω) () = 1) S

/-- Circuits with an oracle. A query gate holds bit j of the oracle's answer to the string on the wires q. -/
inductive OracleCircuit (ι Q R : Type) : Nat → Type
  | nil : OracleCircuit ι Q R 0
  | gate {s : Nat} (C : OracleCircuit ι Q R s) (op : Fin 2 → Fin 2 → Fin 2) (a b : Wire ι s) :
      OracleCircuit ι Q R (s + 1)
  | query {s : Nat} (C : OracleCircuit ι Q R s) (q : Q → Wire ι s) (j : R) : OracleCircuit ι Q R (s + 1)
def OracleCircuit.gates {ι Q R : Type} (O : Bits Q → Bits R) (x : Bits ι) :
    {s : Nat} → OracleCircuit ι Q R s → Bits (Fin s)
  | _, .nil => nofun
  | _, .gate C op a b => snoc (C.gates O x) (op (a.val x (C.gates O x)) (b.val x (C.gates O x)))
  | _, .query C q j => snoc (C.gates O x) (O (fun i => (q i).val x (C.gates O x)) j)
def HasOracleCircuit {ι κ Q R : Type} (A : (Bits Q → Bits R) → Bits ι → Bits κ) (S : Nat) : Prop :=
  ∃ s, s ≤ S ∧ ∃ (C : OracleCircuit ι Q R s) (out : κ → Wire ι s), ∀ O x k, A O x k = (out k).val x (C.gates O x)

/-! ## The assumption

The key has n = 2^u bits. Goldreich's function has m = 2^(u + ⌊u/d⌋) outputs, which is n^(1 + 1/d) rounded down to a
power of two. Each output applies a predicate P to the key bits at k positions. The positions are public, uniform and
independent, so they may repeat. -/

/-- The predicate of the title: three XORs and an AND gate. -/
def triSumAnd (x : Bits (Fin 5)) : Fin 2 := x 0 + x 1 + x 2 + x 3 * x 4
def IsBalanced {k : Nat} (P : Bits (Fin k) → Fin 2) : Prop := prob (bits k) (fun z => P z = 1) = 1 / 2

/-- A bit computed from a public string of p bits and a key of n bits. -/
abbrev KeyedBit (p n : Nat) : Type := Bits (Fin p) → Bits (Fin n) → Fin 2
/-- The string w lists positions of log n bits each. This is the bit of the key K at position number j. -/
def keyBitAt {p n : Nat} (w : Bits (Fin p)) (K : Bits (Fin n)) (j : Nat) : Fin 2 :=
  nth K (binaryValue fun t : Fin n.log2 => nth w (j * n.log2 + t.val))
/-- One output of Goldreich's function, for the tuple of positions w. -/
def outputBit {k : Nat} (P : Bits (Fin k) → Fin 2) (u : Nat) : KeyedBit (k * (2 ^ u).log2) (2 ^ u) :=
  fun w K => P fun i => keyBitAt w K i.val
/-- M outputs under one key. The argument consists of M public strings and the key. -/
def listOutputs {p n : Nat} (F : KeyedBit p n) (M : Nat) (z : Bits (Fin (M * p) ⊕ Fin n)) : Bits (Fin M) :=
  fun c => F (fun i => nth (fun t => z (.inl t)) (c.val * p + i.val)) fun i => z (.inr i)

/-- The size 2^k is at most n^j. -/
def polynomialSize (j u k : Nat) : Prop := k ≤ j * u
/-- The size 2^k is at most 2^(2^⌊u/s⌋), which is 2^Θ(n^(1/s)). -/
def subexponentialSize (s u k : Nat) : Prop := k ≤ 2 ^ (u / s)

/-- **The assumption.** For all large n, no circuit of a size that L allows finds a preimage with probability above
1/2. It is given the uniform hypergraph z and the image of the uniform key K. -/
def GoldreichOneWay {k : Nat} (P : Bits (Fin k) → Fin 2) (d : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → ∀ A : _ → Bits (Fin (2 ^ u)), HasCircuit A (2 ^ j) →
    prob (pairs (bits _) (bits (2 ^ u))) (fun (z, K) =>
      let G := fun K => listOutputs (outputBit P u) (2 ^ (u + u / d)) (Sum.elim z K)
      G (A (Sum.elim z (G K))) = G K) ≤ 1 / 2

/-- The paper's two cases. If the assumption T holds against every polynomial size, then P. If it holds against some
subexponential size, then X. -/
def InBothCases (P X : Prop) (T : (Nat → Nat → Prop) → Prop) : Prop :=
  ((∀ j, T (polynomialSize j)) → P) ∧ ∀ s, 0 < s → T (subexponentialSize s) → X

/-! ## Polynomial time

One of Mathlib's stack machines `Turing.TM2` serves all security parameters. It has stacks K with alphabets Γ, labels Λ and
states σ, and one step runs the statement at the current label. Labels, statements and states are finite, so only
finitely many symbols can ever be pushed. -/

def Finite (α : Type) : Prop := ∃ l : List α, ∀ a, a ∈ l
/-- The input stack is k₀ and the output stack is k₁. -/
structure Machine : Type 1 where
  (K Λ σ : Type) (Γ : K → Type) (finite : Finite K ∧ Finite Λ ∧ Finite σ)
  (prog : Λ → Turing.TM2.Stmt Γ Λ σ) (main : Λ) (init : σ)
  (k₀ k₁ : K) (inp : Bool → Γ k₀) (out : Bool → Γ k₁) (readable : out false ≠ out true)
/-- The label, state and stacks after n steps on the input x. A machine that has halted stays as it is. -/
noncomputable def Machine.after (M : Machine) (x : List Bool) : Nat → Turing.TM2.Cfg M.Γ M.Λ M.σ
  | 0 => ⟨some M.main, M.init, Function.update (fun _ => []) M.k₀ (x.map M.inp)⟩
  | n + 1 => (Turing.TM2.step M.prog (M.after x n)).getD (M.after x n)
def str {n : Nat} (x : Bits (Fin n)) : List Bool := List.ofFn fun i => decide (x i = 1)
/-- Expressions in the security parameter t, which give the lengths of inputs and outputs. -/
inductive Len
  | const (k : Nat) | var | add (a b : Len) | mul (a b : Len) | sub (a b : Len) | div (a : Len) (k : Nat)
  | pow (a : Len) (k : Nat) | log2 (a : Len) | pow2above (a : Len)
def Len.eval (t : Nat) : Len → Nat
  | const k => k | var => t | add a b => a.eval t + b.eval t | mul a b => a.eval t * b.eval t
  | sub a b => a.eval t - b.eval t | div a k => a.eval t / k | pow a k => a.eval t ^ k
  | log2 a => (a.eval t).log2 | pow2above a => 2 ^ ((a.eval t).log2 + 1)
/-- On the input 1^t 0 x, one machine has halted after t^c + c steps with f t x on its output stack. -/
def PolyTime (a b : Nat → Nat) (f : (t : Nat) → Bits (Fin (a t)) → Bits (Fin (b t))) : Prop :=
  ∃ (la lb : Len) (M : Machine) (c : Nat), (∀ t, a t = la.eval t ∧ b t = lb.eval t) ∧ ∀ t x,
    let cfg := M.after (List.replicate t true ++ false :: str x) (t ^ c + c)
    cfg.l = none ∧ cfg.stk M.k₁ = (str (f t x)).map M.out

/-! ## Public-key encryption -/

/-- Encryption of one bit. The secret key is the string ρ of coins from which `key` computes the public key. `enc`
reads the public key, the message and its coins. `dec` reads ρ and a ciphertext, and outputs (accept, message). -/
structure Scheme : Type where
  (coins keyLen encCoins ctLen : Nat)
  key : Bits (Fin coins) → Bits (Fin keyLen)
  enc : Bits (Fin (keyLen + 1 + encCoins)) → Bits (Fin ctLen)
  dec : Bits (Fin (coins + ctLen)) → Bits (Fin (1 + 1))
/-- The ciphertext of the message m, with the coins r. -/
def Scheme.ct (E : Scheme) (m : Bits (Fin 1)) (ρ : Bits (Fin E.coins)) (r : Bits (Fin E.encCoins)) :
    Bits (Fin E.ctLen) :=
  E.enc (append (append (E.key ρ) m) r)
abbrev Scheme.Oracle (E : Scheme) : Type := Bits (Fin E.ctLen) → Bits (Fin (1 + 1))
/-- The probability of output 1 in an adaptive chosen-ciphertext attack with challenge bit b. M sees the public key
and outputs two messages and a state of σ bits. A sees the state and the challenge c. Both may query decryption, but
A's query c is rejected. -/
noncomputable def Scheme.accept (E : Scheme) (σ : Nat)
    (M : E.Oracle → Bits (Fin E.keyLen) → Bits (Fin 2 × Fin 1 ⊕ Fin σ))
    (A : E.Oracle → Bits (Fin σ ⊕ Fin E.ctLen) → Bits Unit) (b : Fin 2) : Rat :=
  prob (pairs (bits E.coins) (bits E.encCoins)) fun (ρ, r) =>
    let y := M (fun q => E.dec (append ρ q)) (E.key ρ)
    let c := E.ct (fun j => y (.inl (b, j))) ρ r
    A (fun q => if q = c then fun _ => 0 else E.dec (append ρ q)) (Sum.elim (fun j => y (.inr j)) c) () = 1
/-- The scheme is S-secure: all keys but a fraction 1/S decrypt every honest ciphertext correctly, and circuits of
size S have advantage at most 1/S in an adaptive chosen-ciphertext attack. -/
def Scheme.CCA (E : Scheme) (S : Nat) : Prop :=
  prob (bits E.coins) (fun ρ => ∃ m r, E.dec (append ρ (E.ct m ρ r)) ≠ append (fun _ => 1) m) ≤ 1 / (S : Rat) ∧
    ∀ σ M A, HasOracleCircuit M S → HasOracleCircuit A S → Close (E.accept σ M A 0) (E.accept σ M A 1) S
/-- There is one polynomial-time scheme that, for every j, is (S j t)-secure for all large security parameters t. -/
def EncryptionExists (S : Nat → Nat → Nat) : Prop := ∃ E : Nat → Scheme,
  PolyTime _ _ (fun t => (E t).key) ∧ PolyTime _ _ (fun t => (E t).enc) ∧ PolyTime _ _ (fun t => (E t).dec) ∧
    ∀ j, ∃ N, ∀ t ≥ N, (E t).CCA (S j t)

/-! ## Indistinguishability obfuscation -/

/-- The value of wire i, on the input x, in the circuit with W wires and the description c. The wires below n are the
inputs. The description has a truth table for each pair (i, j). Wire i starts at 0 and, for each j < i, applies this
truth table to its current value and wire j. -/
def wire {n L : Nat} (W : Nat) (c : Bits (Fin L)) (x : Bits (Fin n)) (i : Nat) : Fin 2 :=
  if h : i < n then x ⟨i, h⟩ else Fin.foldl i (fun v j => nth c (4 * (W * i + j) + 2 * v.val + (wire W c x j).val)) 0
termination_by i

end ThreeXors

namespace CircuitObfuscation
open ThreeXors

/-- Descriptions of circuits with l inputs, t inner wires and t outputs. Every circuit with at most t gates has one; this
is `gate_lists_have_descriptions` in `Paper/Sanity`. -/
abbrev Code (l t : Nat) : Type := Bits (Fin (4 * (l + t + t) ^ 2))
def run {l t : Nat} (c : Code l t) (x : Bits (Fin l)) : Bits (Fin t) := fun o => wire (l + t + t) c x (l + t + o)
/-- `obf` reads a description and coins, and `eval` reads an obfuscated program and an input. -/
structure Obfuscator (l t : Nat) : Type where
  (coins len : Nat)
  obf : Bits (Fin (4 * (l + t + t) ^ 2 + coins)) → Bits (Fin len)
  eval : Bits (Fin (len + l)) → Bits (Fin t)
variable {l t : Nat} (O : Obfuscator l t)
/-- Perfect correctness: the function is kept, for all coins and inputs. -/
def Obfuscator.Keeps : Prop := ∀ (c : Code l t) ρ x, O.eval (append (O.obf (append c ρ)) x) = run c x
/-- The obfuscator is S-secure: obfuscations of two circuits with the same function are indistinguishable. -/
def Obfuscator.Hides (S : Nat) : Prop := ∀ c c' : Code l t, run c = run c' →
  Indistinguishable (bits O.coins) (fun ρ => O.obf (append c ρ)) (bits O.coins) (fun ρ => O.obf (append c' ρ)) S

end CircuitObfuscation

namespace ThreeXors
open CircuitObfuscation

/-- For all coins but a fraction 1/S, the obfuscator is correct on every circuit and every input. -/
def AlmostAlwaysCorrect {l t : Nat} (O : Obfuscator l t) (S : Nat) : Prop :=
  prob (bits O.coins) (fun ρ => ∃ (c : Code l t) (x : Bits (Fin l)), O.eval (append (O.obf (append c ρ)) x) ≠ run c x)
    ≤ 1 / (S : Rat)
/-- There is a polynomial-time obfuscator for circuits with t inputs, gates and outputs that, for all large t, is
2^t-secure and errs on at most a fraction 2^-t of its coins. -/
def ObfuscatorExists : Prop := ∃ (O : (t : Nat) → Obfuscator t t) (N : Nat),
  PolyTime _ _ (fun t => (O t).obf) ∧ PolyTime _ _ (fun t => (O t).eval) ∧
    ∀ t ≥ N, AlmostAlwaysCorrect (O t) (2 ^ t) ∧ (O t).Hides (2 ^ t)

/-- An obfuscator whose two maps also read a common random string. -/
structure ObfuscatorWithSetup (t : Nat) : Type where
  (pub coins len : Nat)
  obf : Bits (Fin (pub + (4 * (t + t + t) ^ 2 + coins))) → Bits (Fin len)
  eval : Bits (Fin (pub + (len + t))) → Bits (Fin t)
def ObfuscatorWithSetup.fix {t : Nat} (U : ObfuscatorWithSetup t) (w : Bits (Fin U.pub)) : Obfuscator t t :=
  ⟨U.coins, U.len, fun z => U.obf (append w z), fun z => U.eval (append w z)⟩
/-- All common random strings but a fraction 2^-t give a perfectly correct and 2^t-secure obfuscator. The circuits and
the distinguisher may depend on the string. -/
def ObfuscatorWithSetupExists : Prop := ∃ (U : (t : Nat) → ObfuscatorWithSetup t) (N : Nat),
  PolyTime _ _ (fun t => (U t).obf) ∧ PolyTime _ _ (fun t => (U t).eval) ∧ ∀ t ≥ N,
    prob (bits (U t).pub) (fun w => ¬(((U t).fix w).Keeps ∧ ((U t).fix w).Hides (2 ^ t))) ≤ 1 / ((2 ^ t : Nat) : Rat)

/-! ## The conclusions -/

/-- The assumption T gives the conclusions of the main theorem.
(a) In the polynomial case, an encryption scheme that is t^j-secure for every j.
(b) In the subexponential case, obfuscators with and without a common random string, and an encryption scheme, all
of them 2^t-secure. -/
def GivesPublicKeys (T : (Nat → Nat → Prop) → Prop) : Prop :=
  InBothCases (EncryptionExists fun j t => t ^ j)
    (ObfuscatorWithSetupExists ∧ ObfuscatorExists ∧ EncryptionExists fun _ t => 2 ^ t) T

end ThreeXors
