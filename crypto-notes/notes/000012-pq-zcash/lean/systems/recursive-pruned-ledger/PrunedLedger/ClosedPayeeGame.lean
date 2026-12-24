import PrunedLedger.MemoGame
import PrunedLedger.PairedMoves
import Mathlib.Data.Nat.Pairing
/-! A sub-case: the game for Adv2 with entries for closed payees and fillers. -/
namespace PrunedLedger.MemoHops
open Hide Function
variable (P : Rows) (S : Setup) (Q : M.Kem) (N par : Nat) {U G : Nat}
/-- output o of plan p goes to key i, with index k, tag at' and a text -/
structure To (G : Nat) where (p o : Nat) (i : Fin G) (k at' text : Nat)
/-- Adv2, with Dec and with entry: on each side the entry of an output, or a filler;
field: the change field of plan p with (k', v'), under the word A that the adversary names as its last descriptor -/
inductive AdvM (U G : Nat) | out (b : Bool) | ask (c : Call) (k : Nat → AdvM U G)
  | boxV (x : Inst) (w : Wit) (D : List Call) (k : AdvM U G) | boxS (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) (k : AdvM U G)
  | look (k : Box → AdvM U G) | move (m : Pair U) (k : Reply → AdvM U G)
  | dec (i : Fin G) (c : Nat) (k : Nat → AdvM U G) | entry (x : Bool → Option (To G)) (k : List Nat → AdvM U G)
  | field (p A : Nat) (x : Bool → Nat × Nat) (k : List Nat → AdvM U G)
/-- a list as one number, and back -/
def encode (l : List Nat) : Nat := ((l.length.pair l.sum).pair (l.foldr (fun x m => x + (l.sum + 1) * m) 0))
def digs (B : Nat) : Nat → Nat → List Nat | 0, _ => [] | n + 1, m => m % B :: digs B n (m / B)
def decode (n : Nat) : List Nat := digs (n.unpair.1.unpair.2 + 1) n.unpair.1.unpair.1 n.unpair.2
/-- a call to the memo code, written as a decoded word (honest code decodes hashes only) -/
def sys (l : List Nat) : M Nat := dec (.w (encode l))
def askCmP : List (Note Nat) → M (Note Nat → Nat)
  | [], k => k fun _ => 0
  | N :: l, k => .ask .own [N.rcm, N.pk] fun κ => .ask .cm [κ, N.ψ, N.v] fun v => askCmP l fun cm => k fun x => if x = N then v else cm x
/-- the words of a payment, then the point of the coin that rcm replaces -/
def To.terms (ke : Fin G → Nat) (E : Env U T) (h : Hon U T) (x : To G) : Option (List T) := h.plans[x.p]?.bind fun e =>
  (e.out E x.o).map fun n => let j := e.q.ins.length + x.o; let he : T := .h .memo [.w 6, .w (ke x.i)]
    let hr : T := .h .memo [.w 7, he, n.pk, .w x.at']
    [.w x.i, .w e.a, .w x.k, n.pk, .w n.v, .w x.text, he, hr, .h .memo [.w 8, .w par, .w x.k, n.pk, hr], n.ψ,
      .w ((order .h (E.K e.a) e.q e.z e.dec).findIdx (·.2 = j))] ++ coinArgs (E.K e.a) e.q e.z 3 j
/-- side2 and gameT in one; l lists the honest ciphertexts, which Dec refuses -/
def gameM (ke : Fin G → Nat) (s : Bool) (rs : List Nat) : AdvM U G → Rec U → Hon U T → Box → List Nat → Play Tag
  | .out b, _, _, _, _ => .ret b
  | .ask c k, R, h, B, l => .ask c.1 c.2 fun v => gameM ke s rs (k v) R h B l
  | .boxV x w D k, R, h, B, l => askAll D fun H => gameM ke s rs k R h (B.addV P H x w D) l
  | .boxS x w D k, R, h, B, l => askAll D fun H => gameM ke s rs k R h (B.addS P S H x w D) l
  | .look k, R, h, B, l => gameM ke s rs (k B) R h B l
  | .move m k, R, h, B, l => askCmP ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t)) fun cm =>
      if (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧ R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P B cm m
      then moveT P S rs h B (m.move s) fun r => gameM ke s rs (k r.1) (R.after m r.1) r.2.1 r.2.2 l else .ret false
  | .dec i c k, R, h, B, l => if c ∈ l then gameM ke s rs (k 0) R h B l else sys [i, c] fun v => gameM ke s rs (k v) R h B l
  | .entry x k, R, h, B, l => each shw (((x s).bind (·.terms par ke (envT S rs) h)).getD []) fun vs => sys vs fun v =>
      let e := decode v; gameM ke s rs (k e) R h B (e.headD 0 :: l)
  | .field p A x k, R, h, B, l => let e := (h.plans[p]?.map fun e => (e.a.1, e.co (envT S rs) 7 2, e.q.w)).getD (0, .w 0, 0)
      shw e.2.1 fun r => sys [e.1, par, A, r, e.2.2, (x s).1, (x s).2] fun v => gameM ke s rs (k (decode v)) R h B l
def playM (A : AdvM U G) (ke : Fin G → Nat) (s : Bool) : Play Tag := each (fun i => dec (sigKey .h (S.sk .h .atom i)))
  (List.range S.nk) fun rs => gameM P S par ke s rs A ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], [], []⟩ []
/-! The play is run as in Hide.real; seeds, z and plan coins lie in the table π, which also keeps the answers of H, so that each
point is asked once. -/
def pub : K Tag Nat → Option Call | .call t a => if t = .co then none else some (t, a) | _ => none
def lookE (c : K Tag Nat) (π : Table Tag) (k : Nat → Table Tag → E2 G) : E2 G := match π c, pub c with
  | some v, _ => k v π | none, some d => .ask d fun v => k v (update π c (some v))
  | none, none => .coin fun v => k v (update π c (some v))
mutual
def evE : T → Table Tag → (Nat → Table Tag → E2 G) → E2 G
  | .w n, π, k => k n π | .atom i, π, k => lookE (.atom i) π k | .h t a, π, k => evEs a π fun vs π => lookE (.call t vs) π k
def evEs : List T → Table Tag → (List Nat → Table Tag → E2 G) → E2 G
  | [], π, k => k [] π | x :: a, π, k => evE x π fun v π => evEs a π fun vs π => k (v :: vs) π
end
def fillE (k : List Nat → E2 G) : E2 G := .coin fun e => .coin fun f => .coin fun w4 => .coin fun w6 => .coin fun w1 =>
  .coin fun w2 => .coin fun w3 => .coin fun w5 => .coin fun w7 => .coin fun w8 => .coin fun w9 => .coin fun w10 =>
    k [(Q.enc (Q.gen f).1 e).1, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]
/-- Dec, a field, a payment (rcm becomes the plan's coin unless that was read before), or a filler -/
def call (π : Table Tag) (k : Nat → Table Tag → E2 G) : List Nat → E2 G
  | [i, c] => if h : i < G then .dec ⟨i, h⟩ c (k · π) else k 0 π
  | [a, par, A, r, w, x, v] => .field a par A ([r, w, x, v].getD · 0 % N) fun e => k (encode e) π
  | i :: sa :: x :: pk :: v :: t :: he :: hr :: fp :: ψ :: pl :: a => if h : i < G then
      .pay ⟨i, h⟩ ⟨x % N, pk % N, 0, 0, 0, v % N, t % N, false⟩ sa he (hr % N) fp ψ (pl % N) fun r e =>
        k (encode e) (update π (.call .co a) (some ((π (.call .co a)).getD r))) else fillE Q fun e => k (encode e) π
  | _ => fillE Q fun e => k (encode e) π
def hd : Play Tag → Table Tag → E2 G
  | .ret b, _ => .ret b | .ask t a k, π => lookE (.call t a) π fun v => hd (k v)
  | .dec (.w n) k, π => call Q N π (fun v => hd (k v)) (decode n)
  | .shw x k, π | .dec x k, π => evE x π fun v => hd (k v)
  | .test x y k, π => evE x π fun u π => evE y π fun v => hd (k (u = v))
def ledger (A : (Fin G → Nat) → AdvM U G) (s : Bool) (ke : Fin G → Nat) : E2 G := hd Q N (playM P S par (A ke) ke s) fun _ => none
/-- the Adv2 adversary that makes fillers from the tape τ and holds the secret keys -/
def AdvM.fix (o : Fin G → Nat → Nat) : AdvM U G → List Nat → List Nat → Adv2 U
  | .out b, _, _ => .out b | .ask c k, l, τ => .ask c fun v => (k v).fix o l τ
  | .boxV x w D k, l, τ => .boxV x w D (k.fix o l τ) | .boxS x w D k, l, τ => .boxS x w D (k.fix o l τ)
  | .look k, l, τ => .look fun B => (k B).fix o l τ | .move m k, l, τ => .move m fun r => (k r).fix o l τ
  | .dec i c k, l, τ => (k (if c ∈ l then 0 else o i c)).fix o l τ
  | .entry _ k, l, e :: f :: w4 :: w6 :: w1 :: w2 :: w3 :: w5 :: w7 :: w8 :: w9 :: w10 :: τ =>
      (k [(Q.enc (Q.gen f).1 e).1, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]).fix o ((Q.enc (Q.gen f).1 e).1 :: l) τ
  | .field _ _ _ k, l, a :: b :: c :: d :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: τ => (k [a, b, c, d]).fix o l τ
  | .entry .., _, _ | .field .., _, _ => .out false
/-- at most n entries and fields -/
def AdvM.Cn : AdvM U G → Nat → Prop
  | .out _, _ => True | .ask _ k, n | .dec _ _ k, n => ∀ v, (k v).Cn n | .boxV _ _ _ k, n | .boxS _ _ _ k, n => k.Cn n
  | .look k, n => ∀ v, (k v).Cn n | .move _ k, n => ∀ v, (k v).Cn n
  | .entry _ k, n | .field _ _ _ k, n => 1 ≤ n ∧ ∀ v, (k v).Cn (n - 1)
end PrunedLedger.MemoHops
