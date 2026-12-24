import Validator.Statement
import Acceptance.Spec
import Hiding.GroupProver
/-! Hiding. The header of the main statement holds here too. READ APART, as the guard: Stmt, Fits, Wit, Rel, Tie, Seat, RelSeat,
More and its paths, cat, stream, sw, portsOf, RelFull. Read also the code of owed
and lax: no clause of Hidden ties owed to V's statements, so Seals rests on that code (junk owed, and a mute closer, pass).
Two pseudorandomness terms stay in the bound: the distance between modes 1 and 2, and the probability of Shadow. Both measure H behind uniform prefixes
(salts; key', then three digests) that are read nowhere else. Testing for Shadow takes 2^29 hashes per release, one for each nonce. Stall, Short, Wide' are collisions of H. The guard's paths are given, so it can be tested.
The simulator is given the ports (y, B, pc, tg, ce), and the statement does not say that they hide anything. They determine the witness, so its meaning rests on sim, expand and all other code
of B being fast and doing no search. A release takes about 2^24 calls; ε is T²/2^250; Seals speaks from T = 2^54 on, so at 2^-74 or more,
of B's closer only. TESTS, not theorems: mode 0 is the prototype's prover (on samples; it retries coins without end, stops at a coin refused four times,
refuses fee 0, blinds 0 or twice); pack, wire give the prototype's bytes; check, chap are the prototype's Derive and Check; wallets' witnesses meet the guard;
wallets load only files that V took; shut seals a payment of the prototype. Fails also pays Shadow. Order, wtxid and Build are not modelled.
Approvals start at mode 2 of press: the hops of G on tn and of H under tk are in no bound of Hidden (Bounds has them for Thf only).
OUTSIDE: quantum readers, tapes made by G from a key, two proofs on one tape, whole calls, time, memory, short wires, the prototype's closer. -/
open Classical
namespace ByteValidator
noncomputable section
instance : Fintype Lot := let _ : Fintype (Fin 2 → Ans) := inferInstance; set_option synthInstance.maxSize 999 in derive_fintype% _
variable {W : Warden} (B : Prover W.Files)
/-- All groups of one octet, in format and tied; low fees and dead anchors are allowed. -/
def Formed (c : Cfg) (fl : W.Files) (J : List Grp) : Prop := ∃ y ∈ J.head?, J.length = min 8 ((y.x.n + 1) / 2 - y.x.g) ∧ ∀ z ∈ J.zipIdx, let x := z.1.x
  let t := fun x : Stmt => (x.ty, x.nx, x.nr, x.pre, x.recs, x.n, x.br, x.step); t x = t y.x ∧ x.g = y.x.g / 8 * 8 + z.2 ∧ x.Fits ∧ x.pid = c.pid ∧
  B.ok fl [x.br, x.step, x.K] ∧ z.1.po < 2 ^ 14464 ∧ (x.p ≠ 1 → z.1.po / 2 ^ 1024 % 2 ^ 1024 = 0) ∧ Tie (fun _ => True) x (portsOf z.1.po)
/-- Request number j runs on coins σ j. Below mode 4 false requests are refused. The prover aborts, under mark 3, if its proof fails its check. Planted strings have tag 26 (pl), which no relation uses.
From mode 3 on a press gets pc alone: the matrix passed makes it the link of blind 0 and word 1. -/
def Hg.play {α β : Type} (n : ℕ) (σ : ℕ → Option (Lot × Luck)) (e : α → ℕ → Q β) : Hg W.Files α → ℕ → Q β
  | out o, j => e o j
  | ask p k, j => .ask p none fun a => (k a).play n σ e j
  | plant d k, j => let s := frame 26 0 d; .ask [] (some ⟨2, [], s, two 12 0 (H s) [], [], none⟩) fun _ => k.play n σ e j
  | prove c fl J k, j => let f := fun y => (k y).play n σ e (j + 1); let x := (J.map (·.x)).headD default
    callQ 1 "nx" x.pre none fun a => ((σ j).filter fun _ => a.out 32 0 = x.nx ∧ Formed B c fl J ∧
      (n < 4 → ∀ y ∈ J, RelFull c (W.hm fl) y.x y.po y.w y.s y.z)).elim (f []) fun L => release B n c fl L.1 J fun y =>
      allQ (.out (y != []) :: J.zipIdx.map fun (z, i) => (B.pack fl (J.map fun y => (y.x, y.po)) y i).bind fun b =>
        if le 1808 z.po <+: b.2.drop 32 then B.check fl {z.x with stub := b.1} b.2 else .out false) (f y) (flag 3 (f []))
  | approve fl q z pc k, j => let f := fun y => (k y).play n σ e (j + 1); let h := W.hm fl
    ((σ j).filter fun _ => B.ok fl [] ∧ (n < 4 → pc = lk h q.k (vk z))).elim (f []) fun L => (if n < 3 then press (W.dev h) (n + 2) h z [] (vk z) L.2 q
      else press (W.dev h) 5 (.zipWith (· ^^^ ·) pc (lk [] (zero 32) [])) [] [] [1] L.2 {q with k := ⟨zero 32, rfl⟩}) fun y =>
      allQ [(B.wire fl q.ty q.m q.g pc y).bind (B.chap fl q.ty q.m q.g pc)] (f y) (flag 3 (f []))
/-- If all bodies and wires pass, on one pc: mark 4, then the closer's bytes are put in. -/
def Prover.shut (c : Cfg) (fl : W.Files) (o : Bundle) : Q (List Str) := allQ (o.2.2.flatMap fun (x, y, z) => B.check fl x y ::
  if x.g < x.R then [B.chap fl o.2.1 x.m x.g ((y.drop 1728).take 112) (x.as, z)] else [])
  (flag 4 ((B.close c fl o).play (·.u.elim0) (.done ∘ B.wrap o.1))) (.done [])
/-- A form with parts hashed, less proofs. -/
def Form.core (f : Form) (s : Signed) : Str := ([le 4 (f.n + 65536 * s.R), le 4 f.l, le 4 f.ex, s.net.drop 32, le 8 (f.vbal % 2 ^ 64).toNat, le 8 f.fee,
  le 2 s.tp.length, s.tp] ++ f.as ++ s.outs ++ s.parts.map (fun p => le 4 p.length ++ fmd p.length p) ++ f.cms.take 1 ++ f.nf).flatten
namespace Play
variable {V : Validator} {T N : ℕ} (P : Play V 0) (ω : Tape T) (τ : Fin N → Tape T)
/-- As eff, but a group's try is set only if its block 0, always drawn, is on zero bits. The finder on groups, on such tapes. -/
def eff' : Tape T := fun j => ((List.ofFn ω).foldl (fun l a => l ++ [fun i => if i = 0 then a i else
  (((P.next l).2.filter fun n => n.u = 1 → clear (P.next l).1 a = a).bind (·.put)).getD a i]) []).getD j (ω j)
def rerun' (j : Fin T) (k : Fin N) : Tape T := P.eff' fun i => if i < j then ω i else if i = j then clear (P.pt ω j) (τ k i) else τ k i
def cover' (j : Fin T) (n : ℕ) : Set ℕ := {p | ∃ k : Fin N, k.1 < n ∧ p ∈ P.want (P.rerun' ω τ j k) false j}
def reads' (j : Fin T) : ℕ := sInf {n | P.want ω false j ⊆ P.cover' ω τ j n ∨ n = N}
def Seen' (s : Str) : Prop := ∃ ω', (ω' = ω ∨ ∃ j k, k.1 < P.reads' ω τ j ∧ ω' = P.rerun' ω τ j k) ∧ P.Known ω' s
def Row' (a : St) : Prop := ∃ x R o, ∃ j : Fin T, ∃ g m₂ m₇ C, P.Ends ω x R ∧ P.Good ω false o ∧ o.pts.head? = some (P.pt ω j) ∧
  o.Msg (P.Known ω) g 1 m₂ ∧ o.Msg (P.Known ω) g 6 m₇ ∧ let S := P.cover' ω τ j (P.reads' ω τ j)
  (∀ p ∈ S, o.Col (P.Seen' ω τ) g p (C p)) ∧ Rows V {p ∈ S | V.keep x.files o m₂ m₇ p (C p)} C a
def Wide' : Prop := Pair (·.take 60) fun s => P.Seen' ω τ s ∨ Spelled 0 (P.Row' ω τ) s
/-- The program's bit; a digest under a key never shown is asked, at any nonce; a prover aborts; a form that V takes, whose core went to no prover, shows
a named word's name or its 62 bytes. -/
def Says : Prop := ∃ o, (P.t.go (.ofFn ω) fun _ => none) = .done o ∧ o.bs = []
def Shadow : Prop := ∃ n j, P.Marks ω n ∧ j < T ∧ (n.u = 0 ∧ (P.pt ω j).drop 68 = n.shade ∨ n.u = 1 ∧ ∃ no < 2 ^ 29,
  ((P.pt ω j).drop 64).take 60 = (H (frame 31 (7 * 2 ^ 40 + 7 * 2 ^ 32 + no) n.shade)).take 60)
def Stall : Prop := Pair (·.take 60) fun s => ∃ n, P.Marks ω n ∧ s = n.c1
def Fails : Prop := ∃ n, P.Marks ω n ∧ n.u = 3
def Stray : Prop := P.Lost ω fun _ _ ch => ∃ z ∈ ch.txs, (∀ n, P.Marks ω n → n.u = 1 → ¬ z.1.core z.2 <+: n.m) ∧
  ∃ n, P.Marks ω n ∧ n.u = 2 ∧ (name (H n.c1) ∈ z.1.nf ++ z.1.as ∨ (H n.c1).take 62 ∈ z.1.cms)
end Play
abbrev Prover.V : Validator := {W.1 with run := B.lax}
/-- A program of T calls and R requests, which picks V's files before it sees V's coins; then e. The mean of f in mode n. -/
structure Scene (W : Warden) where
  (Z : Hg W.Files (Cfg × W.Files × (Coin → Hg W.Files Bundle))) (T R N : ℕ)
variable (X : Scene W) (n : ℕ)
def Scene.avg (e : Cfg → W.Files → Bundle → Q (List Str))
    (f : Play B.V 0 → Q (Cfg × W.Files × Bundle) → Tape X.T → (Fin X.N → Tape X.T) → ℝ) : ℝ :=
  mean fun x : (Coin × (Fin X.R → Lot × Luck)) × Tape X.T × (Fin X.N → Tape X.T) => let σ := ((List.ofFn x.1.2)[·]?); let r := x.1.1
    let t : Q (Cfg × W.Files × Bundle) := .ask [] none fun _ => X.Z.play B n σ (fun (c, fl, A) => (A r).play B n σ fun o _ => .done (c, fl, o)) 0
    let P : Play B.V 0 := ⟨r, nofun, t.bind fun (c, fl, o) => (e c fl o).bind fun bs => .done ⟨c, fl, bs, ⟨[], [], [], [], []⟩⟩⟩
    f P t (P.eff' x.2.1) x.2.2
def Scene.mean (f : Play B.V 0 → Tape X.T → (Fin X.N → Tape X.T) → ℝ) : ℝ := X.avg B n (fun _ _ o => .done o.1) fun P _ => f P
def Scene.pr (E : Play B.V 0 → Tape X.T → Prop) : ℝ := X.mean B n fun P ω _ => if E P ω then 1 else 0
/-- lax takes what V takes, and shows few strings. The distance from Sim; honest proofs, and Sim's on any ports, pass; beside Sim, strays
are as rare as broken supply. -/
def Hides : Prop := (∀ c fl r g bs, ∀ R ∈ W.run c fl r g bs, R ∈ B.lax c fl r g bs) ∧ Reals B.V ∧ Listed B.V ∧ ∀ X : Scene W, 0 < X.N →
  let T : ℝ := X.T; let ε := 64 * (T + 1) ^ 2 / 2 ^ 256; let p := X.pr B; let δ := fun n => 2 * p n Play.Shadow + p n Play.Stall + ε + X.R / 2 ^ 200
  |p 0 Play.Says - p 3 Play.Says| ≤ |p 1 Play.Says - p 2 Play.Says| + δ 1 ∧ p 0 Play.Fails ≤ δ 1 ∧ p 4 Play.Fails ≤ δ 4 ∧
  (X.mean B 4 fun P ω τ => ∑ j, (P.reads' ω τ j : ℝ)) ≤ T / 4 ∧
  p 4 Play.Stray ≤ T / 2 ^ 130 + ε + 1 / 2 ^ 110 + T / (4 * X.N) + p 4 Play.Short + X.mean B 4 fun P ω τ => if P.Wide' ω τ then 1 else 0
/-- What is owed and passes is sealed in 2^54 calls, in any mode, the chain unmoved. -/
def Seals : Prop := ∀ (X : Scene W) n b, (X.avg B n B.shut fun P t ω _ => let l := List.ofFn ω
  if ∃ j c fl o, (j + 2 ^ 54 ≤ X.T ∧ ∃ m ∈ (P.next (l.take j)).2, m.u = 4) ∧ (t.go l fun _ => none) = .done (c, fl, o) ∧
    B.owed b c fl P.r (P.G ω j) o.1 = (o.2.1, o.2.2.map Prod.fst) ∧ ¬ ∃ x R, P.Ends ω x R ∧ (b → R ∈ W.run c fl P.r (P.G ω X.T) x.bs) ∧
    parse c x.bs = parse c o.1 then 1 else 0) ≤ X.T / 2 ^ 128 + 64 * X.T ^ 2 / 2 ^ 256 + 1 / 2 ^ 110
/-- Rows are few. Tests end in 64 calls. If a block z is taken, with room for k seals of 172,000 bytes and their 4-byte lengths, then it is owed with ANY stubs
(column 8) and blank seals (10), on any log that serves the chain and agrees off rounds and seals; stubs move nothing else. -/
def Tame : Prop := (∀ T N (P : Play B.V 0) (ω : Tape T) (τ : Fin N → Tape T), P.Wide' ω τ ∨ {a | P.Row' ω τ a}.encard ≤ 2 ^ 61 ∧
    {s | Spelled 0 (P.Row' ω τ) s}.encard ≤ 2 ^ 61) ∧ (∀ fl J y i s t, (∀ z ∈ J, z.1.Fits) → (B.pack fl J y i).Deep 64 ∧
    (∀ z ∈ J, (B.check fl {z.1 with stub := t} s).Deep 64) ∧ ∀ ty m : Wd 32, (B.wire fl ty m i s y).Deep 64 ∧ ∀ w, (B.chap fl ty m i s w).Deep 64) ∧
  ∀ b c fl r g g' bs z, ∀ u ∈ cols z, ∀ e ∈ B.room c fl r (c.br bs.length).bd, let k := val (u[9]!.take 1); let l := u[10]!.length
    (if b then W.run else B.lax) c fl r g (bs ++ [z]) ≠ none → W.run c fl r g' bs ≠ none → (∀ p, p[0]! < 4 → g' p = g p) →
    z.length + 48 + k * 172004 ≤ e + l → ∃ ty, ∃ xs : List (Stmt × ℕ × ℕ), ∀ s : Wd u[8]!.length, ∃ z',
    z'.take 164 = z.take 164 ∧ cols z' = (u.set 8 s).set 10 (zero k) ∧ z'.length + l ≤ z.length + k + 48 ∧ B.owed b c fl r g' (bs ++ [z']) =
    some (ty, xs.map fun (x, i, j) => {x with stub := (s.1.drop i).take 420, as := (s.1.drop j).take 180})
/-- Files that V takes pass ok at each branch's sizes, and leave room for a seal and full mints beside 2^16 bytes. -/
def Armed : Prop := ∀ c fl r g bs, W.run c fl r g bs ≠ none → B.ok fl [] ∧ ∀ z ∈ (c.b0 :: c.brs).zipIdx,
  (∃ s, B.ok fl [z.2, s, z.1.K] ∧ ∀ i < s, ∃ k, B.ok fl [z.2, i, k]) ∧ ∃ e ∈ B.room c fl r z.1.bd, 2 ^ 16 + 257300 ≤ e
def Hidden : Prop := Hides B ∧ Seals B ∧ Tame B ∧ Armed B
end
end ByteValidator
