import PrunedLedger.PaymentPads
/-! Memos alone: payments to G honest keys, with Dec on ciphertexts that were not issued. -/
namespace PrunedLedger.MemoHops
open M Hide Function
variable (Q : M.Kem) (J : Nat → Nat → Nat) (N : Nat) (b : Bool) {G : Nat}
/-- the ledger and the adversary; a payment goes to key i -/
inductive E2 (G : Nat) | ret (b : Bool) | ask (c : Call) (k : Nat → E2 G) | coin (k : Nat → E2 G)
  | dec (i : Fin G) (c : Nat) (k : Nat → E2 G) | pay (i : Fin G) (y : Pay) (sa he hr fp ψ pl : Nat) (k : Nat → List Nat → E2 G)
  | field (a par A : Nat) (m : Nat → Nat) (k : List Nat → E2 G)
variable (ke : Fin G → Nat) (o : Fin G → Nat → Nat)
/-- ke are the keys, o is Dec, l lists the issued ciphertexts -/
def E2.inst : E2 G → List Nat → E
  | .ret b, _ => .ret b | .ask c k, l => .ask c fun v => (k v).inst l | .coin k, l => .coin fun v => (k v).inst l
  | .field a par A m k, l => .field a par A m fun v => (k v).inst l
  | .dec i c k, l => (k (if c ∈ l then 0 else o i c)).inst l
  | .pay i y sa he hr fp ψ pl k, l => .pay { y with ke := ke i } sa he hr fp ψ pl fun r e => (k r e).inst (e.headD 0 :: l)
/-- at most n payments, q words and d calls of Dec -/
def E2.Wr : E2 G → Nat → Nat → Nat → Prop
  | .ret _, _, _, _ => True | .ask c k, n, q, d => c.2.length ≤ q ∧ ∀ v, (k v).Wr n (q - c.2.length) d
  | .coin k, n, q, d => ∀ v, (k v).Wr n q d | .dec _ _ k, n, q, d => 1 ≤ d ∧ ∀ v, (k v).Wr n q (d - 1)
  | .pay _ y sa _ hr _ _ pl k, n, q, d => (∀ m ∈ [y.k, y.pk, y.v, y.text, hr, pl], m < N) ∧ 1 ≤ n ∧ 80 ≤ q ∧
      ∀ r l, (k r l).Wr (n - 1) (q - 80) d
  | .field _ _ _ m k, n, q, d => (∀ i, m i < N) ∧ 60 ≤ q ∧ ∀ l, (k l).Wr n (q - 60) d
def world (A : (Fin G → Nat) → E2 G) (ω : Co G 0 → Nat) : E :=
  (A (kes Q ω)).inst (kes Q ω) (fun i => decJ Q J (ω (.g i)) (ω (.j i))) []
/-- the ideal game reads nothing of a payment: rcm is uniform and the entry is a filler -/
def E.pure : E → Pg
  | .ret b => .ret b | .ask c k => .ask c fun v => (k v).pure | .coin k => .coin fun v => (k v).pure
  | .field _ _ _ _ k => .coin fun w0 => .coin fun w1 => .coin fun w2 => .coin fun w3 => (k [w0, w1, w2, w3]).pure
  | .pay _ _ _ _ _ _ _ k => .coin fun rcm => .coin fun e => .coin fun f => .coin fun w4 => .coin fun w6 => .coin fun w1 =>
    .coin fun w2 => .coin fun w3 => .coin fun w5 => .coin fun w7 => .coin fun w8 => .coin fun w9 => .coin fun w10 =>
      (k rcm [(Q.enc (Q.gen f).1 e).1, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]).pure
/-! IND-CCA and wANO-CCA for adversaries with coins and an H of their own -/
inductive CB | ret (b : Bool) | ask (c : Call) (k : Nat → CB) | coin (k : Nat → CB) | dec (w : Bool) (c : Nat) (k : Nat → CB)
def CB.pg (cs : Nat) (o : Bool → Nat → Nat) : CB → Pg
  | .ret b => .ret b | .ask c k => .ask c fun v => (k v).pg cs o | .coin k => .coin fun v => (k v).pg cs o
  | .dec w c k => (k (if c = cs then 0 else o w c)).pg cs o
def ind' (m : Bool) (B : Nat → Nat → Nat → CB) : ℚ := avg N fun g => avg N fun j => avg N fun e => avg N fun u =>
  let c := Q.enc (Q.gen g).1 e; ((B (Q.gen g).1 c.1 (if m then u else c.2)).pg c.1 fun _ => decJ Q J g j).pr N b fun _ => none
def ano' (m : Bool) (B : Nat → Nat → Nat → CB) : ℚ := avg N fun g => avg N fun j => avg N fun e => avg N fun g' =>
  avg N fun j' => let c := (Q.enc (Q.gen (if m then g' else g)).1 e).1
    ((B (Q.gen g).1 (Q.gen g').1 c).pg c fun w => if w then decJ Q J g' j' else decJ Q J g j).pr N b fun _ => none
/-! the reductions -/
inductive Y (G : Nat) | ret (b : Bool) | ask (c : Call) (k : Nat → Y G) | coin (k : Nat → Y G)
  | dec (i : Fin G) (c : Nat) (k : Nat → Y G) | enc (i : Fin G) (k : Nat × Nat → Y G)
/-- Game 1 -/
def E2.y : E2 G → List (Nat × List Nat) → Y G
  | .ret a, _ => .ret a | .ask c k, u => .ask c fun v => (k v).y u | .coin k, u => .coin fun v => (k v).y u
  | .dec i c k, u => .dec i c fun v => (k v).y u
  | .field a par A _ k, u => if (64 * a + 56, [0, par, A]) ∈ u then .ret (!b) else .coin fun w0 =>
    if (64 * a + 56, [1, par, A]) ∈ (64 * a + 56, [0, par, A]) :: u then .ret (!b) else .coin fun w1 =>
    if (64 * a + 56, [2, par, A]) ∈ (64 * a + 56, [1, par, A]) :: (64 * a + 56, [0, par, A]) :: u then .ret (!b) else .coin fun w2 =>
    if (64 * a + 56, [3, par, A]) ∈ (64 * a + 56, [2, par, A]) :: (64 * a + 56, [1, par, A]) :: (64 * a + 56, [0, par, A]) :: u then .ret (!b) else .coin fun w3 =>
    (k [w0, w1, w2, w3]).y ([3, 2, 1, 0].map (fun i => (64 * a + 56, [i, par, A])) ++ u)
  | .pay i y sa he hr fp ψ pl k, u => .ask (gc 10 [y.text]) fun t => .coin fun ξ => .ask (gc 9 [ξ, fp, y.v, t, hr]) fun sd =>
    .ask (gc 11 [sd, ψ]) fun rcm => .ask (.own, [rcm, y.pk]) fun κ => .ask (.cm, [κ, ψ, y.v]) fun cm =>
    if (64 * sa + 12, [fp, cm, pl]) ∈ u then .ret (!b) else .enc i fun c => .ask (gc 13 [c.1]) fun hc => .ask (gc 14 [c.2, he, hc]) fun μ =>
    if (64 * sa + 21, [0, hc]) ∈ (64 * sa + 12, [fp, cm, pl]) :: u then .ret (!b) else .coin fun w4 =>
    if (64 * sa + 22, [0, hc, cm]) ∈ (64 * sa + 21, [0, hc]) :: (64 * sa + 12, [fp, cm, pl]) :: u then .ret (!b) else .coin fun w6 =>
    .ask (gc 20 [0, μ]) fun a1 => .ask (gc 20 [1, μ]) fun a2 => .ask (gc 26 [0, μ, cm]) fun a3 =>
    .ask (gc 27 [0, μ, cm]) fun a5 => .ask (gc 23 [0, ξ, hc]) fun a7 => .ask (gc 23 [1, ξ, hc]) fun a8 =>
    .ask (gc 23 [2, ξ, hc]) fun a9 => .ask (gc 23 [3, ξ, hc]) fun a10 => (k rcm [c.1, y.k ^^^ a1, pl ^^^ a2, ξ ^^^ a3, w4,
      y.pk ^^^ a5, w6, y.v ^^^ a7, y.k ^^^ a8, pl ^^^ a9, y.text ^^^ a10]).y
        ((64 * sa + 22, [0, hc, cm]) :: (64 * sa + 21, [0, hc]) :: (64 * sa + 12, [fp, cm, pl]) :: u)
def out (m k e f u : Nat) : Nat × Nat := let c := Q.enc (if m = 2 then (Q.gen f).1 else k) e; (c.1, if m = 0 then c.2 else u)
/-- the challenge c is issued at key and rank x; r counts ranks -/
def Y.red (md : Fin G × Nat → Nat) (x : Fin G × Nat) (c : Nat × Nat) : Y G → (Fin G → Nat) → List Nat → CB
  | .ret a, _, _ => .ret a | .ask d k, r, l => .ask d fun v => (k v).red md x c r l
  | .coin k, r, l => .coin fun v => (k v).red md x c r l
  | .dec i d k, r, l => if d ∉ l ∧ i = x.1 then .dec false d fun v => (k v).red md x c r l
      else (k (if d ∈ l then 0 else o i d)).red md x c r l
  | .enc i k, r, l => if (i, r i) = x then (k c).red md x c (update r i (r i + 1)) (c.1 :: l) else .coin fun e => .coin fun f =>
      .coin fun u => (k (out Q (md (i, r i)) (ke i) e f u)).red md x c (update r i (r i + 1)) ((out Q (md (i, r i)) (ke i) e f u).1 :: l)
def red' (A : (Fin G → Nat) → E2 G) (ω : Co G 0 → Nat) (T : List (Fin G × Nat)) (x : Fin G × Nat) (k c ss : Nat) : CB :=
  let ke := update (kes Q ω) x.1 k
  ((A ke).y b []).red Q ke (fun i => decJ Q J (ω (.g i)) (ω (.j i))) (fun y => if y ∈ T then 2 else 0) x (c, ss) 0 []
end PrunedLedger.MemoHops
