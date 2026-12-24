import PrunedLedger.KemSteps
/-! The pads: one sender's payments against any program, H lazily sampled below N. -/
namespace PrunedLedger.MemoHops
open M Hide Function
inductive Pg | ret (b : Bool) | ask (c : Call) (k : Nat → Pg) | coin (k : Nat → Pg)
def Pg.pr (N : Nat) (b : Bool) : Pg → (Call → Option Nat) → ℚ
  | .ret a, _ => one (a = b) | .coin k, T => avg N fun v => (k v).pr N b T
  | .ask c k, T => match T c with | some v => (k v).pr N b T | none => avg N fun v => (k v).pr N b (update T c (some v))
/-- hon y m: honest code calls G y.1 under a secret key on the other arguments y.2, and masks m with the value -/
inductive R | ret (b : Bool) | ask (c : Call) (k : Nat → R) | coin (k : Nat → R) | hon (y : Nat × List Nat) (m : Nat) (k : Nat → R)
def gc (i : Nat) (a : List Nat) : Call := (.memo, i :: a)
/-- the place of the key: first, after the number of a pad word, after par -/
def pos (i : Nat) : Nat := if i = 24 then 2 else if 15 ≤ i ∨ i ≤ 5 then 1 else 0
def pt (s : Nat) (y : Nat × List Nat) : Call := gc y.1 (y.2.take (pos y.1) ++ s :: y.2.drop (pos y.1))
def R.real (s : Nat) : R → Pg
  | .ret b => .ret b | .ask c k => .ask c fun v => (k v).real s | .coin k => .coin fun v => (k v).real s
  | .hon y m k => .ask (pt s y) fun v => (k (m ^^^ v)).real s
/-- a uniform word in place of each masked value; a repeated point ends the game without b -/
def R.idl (b : Bool) : R → List (Nat × List Nat) → Pg
  | .ret a, _ => .ret a | .ask c k, u => .ask c fun v => (k v).idl b u | .coin k, u => .coin fun v => (k v).idl b u
  | .hon y _ k, u => if y ∈ u then .ret (!b) else .coin fun v => (k v).idl b (y :: u)
/-- public calls write at most q words; masks are words -/
def R.Wr (N : Nat) : R → Nat → Prop
  | .ret _, _ => True | .ask c k, q => c.2.length ≤ q ∧ ∀ v < N, (k v).Wr N (q - c.2.length)
  | .coin k, q => ∀ v < N, (k v).Wr N q | .hon _ m k, q => m < N ∧ ∀ v < N, (k v).Wr N q
/-- the ledger and the adversary; pay returns rcm and the entry of sender sa, field the change field. y.ξ is not read; he, hr, fp are given as words. -/
inductive E | ret (b : Bool) | ask (c : Call) (k : Nat → E) | coin (k : Nat → E)
  | pay (y : Pay) (sa he hr fp ψ pl : Nat) (k : Nat → List Nat → E)
  | field (a par A : Nat) (m : Nat → Nat) (k : List Nat → E)
variable (Q : M.Kem)
/-- Pay.note and Pay.entry under the secret ovk, the field under xk; md: ss is uniform and ct goes to a fresh key -/
def E.code (md : Bool) : E → R
  | .ret b => .ret b | .ask c k => .ask c fun v => (k v).code md | .coin k => .coin fun v => (k v).code md
  | .field a par A m k => .hon (64 * a + 56, [0, par, A]) (m 0) fun w0 => .hon (64 * a + 56, [1, par, A]) (m 1) fun w1 =>
    .hon (64 * a + 56, [2, par, A]) (m 2) fun w2 => .hon (64 * a + 56, [3, par, A]) (m 3) fun w3 => (k [w0, w1, w2, w3]).code md
  | .pay y sa he hr fp ψ pl k => .ask (gc 10 [y.text]) fun t => .coin fun ξ => .ask (gc 9 [ξ, fp, y.v, t, hr]) fun sd =>
    .ask (gc 11 [sd, ψ]) fun rcm => .ask (.own, [rcm, y.pk]) fun κ => .ask (.cm, [κ, ψ, y.v]) fun cm =>
    .hon (64 * sa + 12, [fp, cm, pl]) 0 fun e => .coin fun f => .coin fun u => let c := Q.enc (if md then (Q.gen f).1 else y.ke) e
    .ask (gc 13 [c.1]) fun hc => .ask (gc 14 [if md then u else c.2, he, hc]) fun μ =>
    .hon (64 * sa + 21, [0, hc]) μ fun w4 => .hon (64 * sa + 22, [0, hc, cm]) hr fun w6 =>
    .ask (gc 20 [0, μ]) fun a1 => .ask (gc 20 [1, μ]) fun a2 => .ask (gc 26 [0, μ, cm]) fun a3 =>
    .ask (gc 27 [0, μ, cm]) fun a5 => .ask (gc 23 [0, ξ, hc]) fun a7 => .ask (gc 23 [1, ξ, hc]) fun a8 =>
    .ask (gc 23 [2, ξ, hc]) fun a9 => .ask (gc 23 [3, ξ, hc]) fun a10 => (k rcm [c.1, y.k ^^^ a1, pl ^^^ a2, ξ ^^^ a3, w4,
      y.pk ^^^ a5, w6, y.v ^^^ a7, y.k ^^^ a8, pl ^^^ a9, y.text ^^^ a10]).code md
/-- rcm is uniform and the entry is a filler; hon only watches for a repeated (fp, cm, pl) or hc -/
def E.fill : E → R
  | .ret b => .ret b | .ask c k => .ask c fun v => (k v).fill | .coin k => .coin fun v => (k v).fill
  | .field a par A m k => .hon (64 * a + 56, [0, par, A]) (m 0) fun w0 => .hon (64 * a + 56, [1, par, A]) (m 1) fun w1 =>
    .hon (64 * a + 56, [2, par, A]) (m 2) fun w2 => .hon (64 * a + 56, [3, par, A]) (m 3) fun w3 => (k [w0, w1, w2, w3]).fill
  | .pay y sa _ _ fp ψ pl k => .ask (gc 10 [y.text]) fun _ => .coin fun rcm => .ask (.own, [rcm, y.pk]) fun κ =>
    .ask (.cm, [κ, ψ, y.v]) fun cm => .hon (64 * sa + 12, [fp, cm, pl]) 0 fun e => .coin fun f => let c := (Q.enc (Q.gen f).1 e).1
    .ask (gc 13 [c]) fun hc => .hon (64 * sa + 21, [0, hc]) 0 fun w4 => .hon (64 * sa + 22, [0, hc, cm]) 0 fun w6 =>
    .coin fun w1 => .coin fun w2 => .coin fun w3 => .coin fun w5 => .coin fun w7 => .coin fun w8 => .coin fun w9 =>
    .coin fun w10 => (k rcm [c, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]).fill
/-- at most n payments and q words, 80 a payment and 60 a field -/
def E.Wr (N : Nat) : E → Nat → Nat → Prop
  | .ret _, _, _ => True | .ask c k, n, q => c.2.length ≤ q ∧ ∀ v, (k v).Wr N n (q - c.2.length)
  | .coin k, n, q => ∀ v, (k v).Wr N n q
  | .field _ _ _ m k, n, q => (∀ i, m i < N) ∧ 60 ≤ q ∧ ∀ l, (k l).Wr N n (q - 60)
  | .pay y sa _ hr _ _ pl k, n, q => (∀ m ∈ [y.k, y.pk, y.v, y.text, hr, pl], m < N) ∧ 1 ≤ n ∧ 80 ≤ q ∧
      ∀ r l, (k r l).Wr N (n - 1) (q - 80)
/-- accounts are below U, and no descriptor has two fields -/
def E.Once (U : Nat) : E → List Nat → Prop
  | .ret _, _ => True | .ask _ k, l | .coin k, l => ∀ v, (k v).Once U l | .pay _ a _ _ _ _ _ k, l => a < U ∧ ∀ r e, (k r e).Once U l
  | .field a _ A _ k, l => a < U ∧ A ∉ l ∧ ∀ v, (k v).Once U (A :: l)
/-- many keys: y.1 / 32 names the key (2a ovk, 2a + 1 xk), y.1 % 32 the tag -/
def R.many (σ : Nat → Nat) : R → Pg
  | .ret b => .ret b | .ask c k => .ask c fun v => (k v).many σ | .coin k => .coin fun v => (k v).many σ
  | .hon y m k => .ask (pt (σ (y.1 / 32)) (y.1 % 32, y.2)) fun v => (k (m ^^^ v)).many σ
/-- evaluation on a fixed H and coins -/
def Pg.run (H : Hash Nat) : Pg → List Nat → Bool
  | .ret b, _ => b | .ask c k, l => (k (c.val H)).run H l | .coin k, l => (k (l.headD 0)).run H l.tail
end PrunedLedger.MemoHops
