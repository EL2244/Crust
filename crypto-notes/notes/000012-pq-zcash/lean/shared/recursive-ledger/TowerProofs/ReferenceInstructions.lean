import TowerProofs.SlotPrograms
/-! Deep terms and instructions of a reference verifier. Definitions only. -/
namespace TowerProofs.ReferenceVerifier
inductive Tm
  | var (n : Nat) | con (c : Q) | add (a b : Tm) | sc (c : Q) (a : Tm) | frob (j : Nat) (a : Tm) | view (m : Array Q) (a : Tm) | div (a b : Tm)
  /-- a b + r; dot marks a committed sum of products -/
  | pair (a b r : Tm) | dot (a : Tm)
  /-- arguments of a table: an entry, a new factor -/
  | ent (a r : Tm) | sep (r : Tm) | tab (t : Nat) (a : Tm)
deriving DecidableEq, Inhabited
def sq : Nat → Q → Q
  | 0, x => x
  | j + 1, x => sq j (x * x)
def ev2 (tv : Nat → List (List Q) → Q) (ρ : Nat → Q) : Tm → Q × List (List Q)
  | .var n => (ρ n, []) | .con c => (c, [])
  | .add a b => ((ev2 tv ρ a).1 + (ev2 tv ρ b).1, []) | .sc c a => (c * (ev2 tv ρ a).1, []) | .frob j a => (sq j (ev2 tv ρ a).1, [])
  | .view m a => (Q.apl (m.getD · 0) (ev2 tv ρ a).1 128, []) | .div a b => ((ev2 tv ρ a).1 * (ev2 tv ρ b).1⁻¹, [])
  | .pair a b r => ((ev2 tv ρ a).1 * (ev2 tv ρ b).1 + (ev2 tv ρ r).1, []) | .dot a => ((ev2 tv ρ a).1, [])
  | .ent a r => (0, ((ev2 tv ρ a).1 :: (ev2 tv ρ r).2.headD []) :: (ev2 tv ρ r).2.tail) | .sep r => (0, [] :: (ev2 tv ρ r).2) | .tab t a => (tv t (ev2 tv ρ a).2, [])
def den (tv : Nat → List (List Q) → Q) (ρ : Nat → Q) (t : Tm) : Q := (ev2 tv ρ t).1
instance : Add Tm := ⟨.add⟩
instance : OfNat Tm 0 := ⟨.con 0⟩
instance : OfNat Tm 1 := ⟨.con 1⟩
abbrev LV := List Tm
def prs (p : List (Tm × Tm)) (c : Tm) : Tm := p.foldr (fun x r => .pair x.1 x.2 r) c
def dot (p : List (Tm × Tm)) (c : Tm := 0) : Tm := .dot (prs p c)
instance : Mul Tm := ⟨fun a b => dot [(a, b)]⟩
def sum (l : LV) : Tm := l.foldr (· + ·) 0
def fr (a : Tm) (j : Nat) : Tm := if j = 0 then a else .frob j a
def ip (a b : LV) (c : Tm := 0) (j : Nat := 0) : Tm := dot ((a.map (fr · j)).zip b) c
def tabT (t : Nat) (f : List LV) : Tm := .tab t (f.foldr (fun l r => l.foldr .ent (.sep r)) 0)
def mat (f : Nat → Q) : Array Q := (Array.range 128).map f
def g (l : LV) (i : Nat) : Tm := l.getD i 0
def sl {α} (l : List α) (a n : Nat) : List α := (l.drop a).take n
/-- first coin = top bit; the first c entries -/
def eqtF : Nat → LV → Nat → LV
  | 0, _, _ => [1]
  | f + 1, r, c => match r with
    | [] => [1]
    | [x] => [x + 1, x].take (max c 1)
    | _ => let lo := r.length / 2; let c := min c (2 ^ r.length); let a := (eqtF f (r.take (r.length - lo)) ((c + 2 ^ lo - 1) / 2 ^ lo)).toArray; let b := (eqtF f (r.drop (r.length - lo)) c).toArray
      (List.range c).map fun i => a.getD (i / 2 ^ lo) 0 * b.getD (i % 2 ^ lo) 0
def eqt (r : LV) (c : Nat := 2 ^ r.length) : LV := eqtF r.length r c
def eql (r : LV) (c : Nat := 2 ^ r.length) : LV := eqt r.reverse c
def pwF (x : Tm) (n : Nat) : Nat → LV
  | 0 => [1]
  | k + 1 => let o := pwF x n k; let y := fr x k; o ++ (o.take (n - o.length)).map (· * y)
def pw (x : Tm) (n : Nat) : LV := pwF x n (n.log2 + 1)
def prod (x : Tm) (l : LV) : Tm := l.foldl (· * ·) x
inductive Ins
  | snd (v n : Nat)
  /-- G ground bits, n coins -/
  | coin (G v n : Nat)
  | com
  /-- the digest of the statement is root nr; its n words are read -/
  | stm (nr v n : Nat)
  | lag (n : Nat)
  /-- columns of nw words at the positions (stratum, bits from the lowest) -/
  | opn (l nw : Nat) (qs : List (Nat × LV)) (v : Nat)
  | chk (t : Tm)
  | nz (t : Tm)
def G (α : Type) := Nat → α × Nat × List Ins
instance : Monad G where
  pure a := fun n => (a, n, [])
  bind x f := fun n => let a := x n; let b := f a.1 a.2.1; (b.1, b.2.1, a.2.2 ++ b.2.2)
def vars (v n : Nat) : LV := (List.range' v n).map .var
def new (n : Nat) (i : Nat → Ins) : G LV := fun v => (vars v n, v + n, [i v])
def say (i : Ins) : G Unit := fun v => ((), v, [i])
def rcv (n : Nat) : G LV := new n (.snd · n)
def raw (b n : Nat) : G LV := new n (.coin b · n)
def ck (p : List (Tm × Tm)) (c : Tm) : G Unit := say (.chk (prs p c))
def dv (a b : Tm) : G Tm := do say (.nz b); pure (.div a b)
/-- n steps i, i + 1, .. -/
def rep {σ} (f : Nat → σ → G σ) : Nat → Nat → σ → G σ
  | 0, _, s => pure s
  | n + 1, i, s => f i s >>= rep f n (i + 1)
def Holds (tv : Nat → List (List Q) → Q) (ρ : Nat → Q) (l : List Ins) : Prop := (∀ t, .chk t ∈ l → den tv ρ t = 0) ∧ ∀ t, .nz t ∈ l → den tv ρ t ≠ 0
end TowerProofs.ReferenceVerifier
