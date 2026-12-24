import Ledger.Averages
/-! # P-IND at level UDN with memos in band, generic in the scheme. A type stands for the strings
that parse. Height 0 is Setup's block, L holds the later ones. Query number t names its g, session and address handle.
A list sorted with ties at random is a multiset. The label of a taken string is the string. Not modelled: lower
levels, a quantum A (A is any tree of classical calls). The types do not make an algorithm keyless or blind
to the box. One call sends one upload at most; an unseen Ask or Wake is served for one round. -/
namespace PrivacyGame
/-- W wallet names, ι points of the random function ω, Box the ideal boxes, Up an upload as made, Str as A holds it -/
structure Sig where
  (W ι Box Wal Adr Info Up Str Opn Req Msg Blk Out Call Res : Type) [dW : DecidableEq W] [dι : DecidableEq ι]
  [dA : DecidableEq Adr] [dI : DecidableEq Info] [dS : DecidableEq Str]
attribute [instance] Sig.dW Sig.dι Sig.dA Sig.dI Sig.dS
inductive Hd | given (g : Nat) | rest (u : Nat) | slot (u j : Nat) deriving DecidableEq
inductive Kind | none | block | merged deriving DecidableEq
structure Ver where (s u r f : Nat) deriving DecidableEq                                         -- s session
structure Frm where (u e f : Nat) deriving DecidableEq
variable (G : Sig)
structure Plan where (ins : List (G.Adr × G.Opn)) (outs : List (G.Adr × Nat)) (v : Int) (info : G.Info) (memo txts : List Nat)
structure Made where (up : G.Up) (ops plc : List G.Opn) (rest : G.Adr × G.Opn)  -- in band: plc, the places of the cells
structure Sent where (reqs : List G.Req) (made : Option (Made G))
/-- reads ω, a fresh number for its coins, L, and wallets with all they took; none is fail -/
abbrev Alg (α : Type) := (G.ι → Nat) → Nat → List G.Blk → List (G.Wal × List (G.Adr × G.Opn)) → G.Box →
  Option α × List G.Wal × G.Box
abbrev Keyless (α : Type) := (G.ι → Nat) → List G.Blk → G.Box → α
structure Scheme where
  (box : G.Box) (new : (G.ι → Nat) → List G.Blk → G.W → G.Wal) (addr : Alg G G.Adr) (wake : Alg G (Sent G))
  (pay : Ver → Plan G → Alg G (Sent G)) (redo : Ver → Alg G (Sent G)) (take : G.Adr × G.Opn → Alg G (Nat × Nat))
  (ask : (G.Adr × G.Opn) ⊕ Nat → Nat → Nat → Alg G (Sent G)) (hear : Nat → G.Msg → Alg G (Sent G × Bool))
  (serve : G.Req → Alg G G.Msg) (build : Kind → List (G.Str ⊕ G.Up) → Alg G G.Out)               -- run on no wallet
  (valid : G.Blk → Keyless G Bool) (has : G.Blk → G.Up → Keyless G Bool)
  (hand : G.Up → G.Box → G.Str × G.Box)                     -- A gets an upload, with the ideal proofs in it
  (call : G.Call → Keyless G (G.Res × G.Box))               -- A's own calls to oracles and boxes
inductive Slot | inp (h : Hd) | sealed (a : G.Adr ⊕ Nat) (v : Nat) | opn (a : G.Adr) (v : Nat)
structure Side where                                               -- in band: txt j, the text of slot j, a number
  (w : G.W) (v : Int) (info : G.Info) (memo : List Nat) (slots : List (Slot G)) (txt : Nat → Nat)
inductive Thing | note (h : Hd) | decoy (w : G.W) (d : Nat) | out (u j : Nat) deriving DecidableEq
structure Showing where (lo hi : Nat) (x : Bool → Thing G)                          -- window lo ≤ · < hi
abbrev Bij := Nat → Nat → Nat                        -- β u j is the slot of P1 matched with slot j of P0
inductive Ins | addr (w : G.W) | wake (w : G.W) | pay (u : Nat) (p : Side G) (r f : Nat) | redo (u r f : Nat)
  | ask (lo hi : Nat) (x : Thing G)                                                              -- one side
inductive Query | seen (i : Bool → Ins G) (β : Bij) | unseen (d : Bool) (i : Ins G) | hear (s : Nat) (y : G.Msg)
  | build (k : Kind) (x : Bool → List (G.Str ⊕ Nat)) (β : Bij) | give (a : G.Adr) (x : G.Opn) | block (B : G.Blk)
inductive Ans | refused | fail | addr (a : G.Adr) | took (v t : Nat) | joined (l : List (Nat × Nat))
  | sent (reqs : List G.Req) (x : Option (G.Str ⊕ G.Out)) (opn : Multiset (Nat × (G.Adr × Nat) × G.Opn)) (accepted : Bool)
inductive Adv | out (b : Bool) | call (c : G.Call) (k : G.Res → Adv) | query (q : Query G) (k : Ans G → Adv)
structure Rec where (owner : G.W) (value birth : Nat)
structure Book where
  (adr : List ((G.Adr ⊕ Nat) × G.W)) (notes : List (Hd × Rec G)) (spent : List Hd)
  (pays : List (Nat × Side G)) (vers : List Ver) (seen : List (Nat × List G.W))   -- seen sessions, with their wallets
structure Hist where (pays : List (Nat × (Bool → Side G))) (forms : List Frm) (asks : List (Showing G)) -- named, shown
structure Pub extends Hist G where (t : Nat) (L : List G.Blk) (K : Bool → Book G) (landed : List Nat)
structure Priv where
  (wal : G.W → Option G.Wal) (box : G.Box) (adr : List (Nat × G.Adr))
  (took : List (Hd × G.W × G.Adr × G.Opn)) (ups : List (Ver × Made G))
variable {G} (E vmax : Nat)
def Slot.in? : Slot G → Option Hd | .inp h => h | _ => none
def Slot.out? : Slot G × Nat → Option (Nat × Bool × (G.Adr ⊕ Nat) × Nat)
  | (.sealed a v, j) => some (j, true, a, v) | (.opn a v, j) => some (j, false, .inl a, v) | _ => none
def Side.ins (p : Side G) := p.slots.filterMap Slot.in?
def Side.outs (p : Side G) := p.slots.zipIdx.filterMap Slot.out?                -- slot, sealed, address, value
def Side.rest (p : Side G) (K : Book G) (f : Nat) : Int :=
  (p.ins.map fun h => ((K.notes.lookup h).map (·.value)).getD 0).sum - (p.outs.map (·.2.2.2)).sum - p.v - f
def Ver.form (y : Ver) : Frm := ⟨y.u, y.r / E, y.f⟩
def Ins.ver (t : Nat) : Ins G → Option Ver | .pay u _ r f | .redo u r f => some ⟨t, u, r, f⟩ | _ => none
def Book.add (K : Book G) (t : Nat) (a : G.Adr ⊕ Nat) (i : Ins G) : Book G := { K with
  adr := K.adr ++ (match i with | .addr w => [(a, w)] | _ => [])
  pays := K.pays ++ (match i with | .pay u p .. => [(u, p)] | _ => []), vers := K.vers ++ (i.ver t).toList }
def Book.owners (K : Book G) (l : List Hd) : List G.W := l.filterMap fun h => (K.notes.lookup h).map (·.owner)
def Book.who (K : Book G) : Ins G → List G.W                                -- the wallets held
  | .addr w | .wake w | .ask _ _ (.decoy w _) => [w] | .ask _ _ (.note h) => K.owners [h] | .ask .. => []
  | .pay _ p .. => p.w :: K.owners p.ins | .redo u .. => (K.pays.lookup u).toList.flatMap fun p => p.w :: K.owners p.ins
def Pub.vers (C : Pub G) (d : Bool) : Query G → List Ver                    -- versions seen or named
  | .seen i _ => ((i d).ver C.t).toList
  | .build _ x _ => (x d).filterMap fun z => z.getRight?.bind fun s => (C.K d).vers.find? (·.s = s) | _ => []
def Pub.pre (C : Pub G) (d : Bool) : Query G → Book G | .seen i _ => (C.K d).add C.t (.inr C.t) (i d) | _ => C.K d
def Pub.news (C : Pub G) (q : Query G) := (((C.vers false q).map (·.u)).dedup.filter (· ∉ C.pays.map (·.1))).filterMap
  fun u => ((C.pre false q).pays.lookup u).bind fun p => ((C.pre true q).pays.lookup u).map fun p' => (u, (cond · p' p))
def Pub.add (C : Pub G) (q : Query G) : Hist G where                        -- with the new query counted
  pays := C.pays ++ C.news q
  forms := C.forms ++ match q with | .build .none .. => [] | _ => (C.vers false q).map (·.form E)
  asks := C.asks ++ match q with
    | .seen i _ => (match i false, i true with | .ask lo hi x, .ask _ _ x' => [⟨lo, hi, (cond · x' x)⟩] | _, _ => []) | _ => []
/-! ## Clauses -/
def Ins.common : Ins G → List Nat
  | .addr _ => [0] | .wake _ => [1] | .pay u _ r f => [2, u, r, f] | .redo u r f => [3, u, r, f] | .ask a b _ => [4, a, b]
def Side.common (p : Side G) := (p.slots.length, p.v, p.info, p.memo)
def Pub.P (C : Pub G) (q : Query G) : Bool :=
  (∀ y ∈ C.vers false q, ∃ p ∈ (C.add E q).pays.lookup y.u, (p false).common = (p true).common) && match q with
  | .seen i _ => (i false).common = (i true).common
  | .build k x _ => ((x false).filterMap (·.getLeft?)).Perm ((x true).filterMap (·.getLeft?)) ∧ if k = .none
      then ((C.vers false q).map (·.u)).Perm ((C.vers true q).map (·.u))
      else ((C.vers false q).map (·.form E)).Perm ((C.vers true q).map (·.form E))
  | _ => true
abbrev W1 (K : Book G) (p : Side G) (tip r : Nat) : Prop :=
  r ≤ tip ∧ p.ins.Nodup ∧ ∀ h ∈ p.ins, h ∉ K.spent ∧ ∃ x ∈ K.notes.lookup h, x.birth ≤ r
abbrev W2 (K : Book G) (p : Side G) (f : Nat) : Prop :=
  (∀ o ∈ p.outs, o.2.1 → o.2.2.2 ≤ vmax) ∧ 0 ≤ p.rest K f ∧ p.rest K f + f ≤ vmax
def Side.opn (p : Side G) (j : Nat) : Option (G.Adr × Nat) := match p.slots[j]? with | some (.opn a v) => some (a, v) | _ => none
def Side.name (p : Side G) (u j : Nat) : Thing G := match p.slots[j]? with | some (.inp h) => .note h | _ => .out u j
def Hist.showings (H : Hist G) (β : Bij) : List (Showing G) := H.asks ++ H.forms.flatMap fun y =>
  (H.pays.lookup y.u).toList.flatMap fun p => (List.range (p false).slots.length).map fun j =>
    ⟨y.e, y.e + 2, fun d => (p d).name y.u (if d then β y.u j else j)⟩
abbrev J0 (H : Hist G) (β : Bij) : Prop :=
  ∀ p ∈ H.pays, ((List.range (p.2 false).slots.length).map (β p.1)).Perm (List.range (p.2 true).slots.length)
abbrev J1 (H : Hist G) (β : Bij) : Prop :=
  ∀ p ∈ H.pays, ∀ j < (p.2 false).slots.length, (p.2 false).opn j = (p.2 true).opn (β p.1 j) ∧
    (((p.2 false).opn j).isSome → (p.2 false).txt j = (p.2 true).txt (β p.1 j))                  -- in band
abbrev J2 (H : Hist G) (β : Bij) : Prop := ∀ a ∈ H.showings β, ∀ b ∈ H.showings β,
  max a.lo b.lo < min a.hi b.hi → (a.x false = b.x false ↔ a.x true = b.x true)
abbrev J3 (H : Hist G) (β : Bij) : Prop := ∀ y ∈ H.forms, ∀ z ∈ H.forms, y.u = z.u → y.e ≠ z.e →
  ∀ p ∈ H.pays.lookup y.u, ∀ j < (p false).slots.length,
    ((p false).name y.u j = .out y.u j ↔ (p true).name y.u (β y.u j) = .out y.u (β y.u j))
abbrev J (H : Hist G) (β : Bij) : Prop := J0 H β ∧ J1 H β ∧ J2 H β ∧ J3 H β
def Book.ok (K : Book G) (tip : Nat) (i : Ins G) : Bool := match i with     -- forms, W1, W2 on one side
  | .pay u p r f => (K.pays.lookup u).isNone ∧ (∀ o ∈ p.outs, o.2.1 → (K.adr.lookup o.2.2.1).isSome) ∧
      W1 K p tip r ∧ W2 vmax K p f
  | .redo u r f => ∃ p ∈ K.pays.lookup u, W1 K p tip r ∧ W2 vmax K p f | .ask lo hi _ => lo < hi ∧ K.who i ≠ [] | _ => true
/-- in band: memo is 1^k, k at least the number of outputs; a part of X in every theorem on this game -/
def Ins.room : Ins G → Bool | .pay _ p .. => (∀ x ∈ p.memo, x = 1) ∧ p.outs.length ≤ p.memo.length | _ => true
def inBand : Query G → Bool | .seen i _ => ∀ d, (i d).room | .unseen _ i => i.room | _ => true
/-- X holds the further clauses; Addr and Wake need no J -/
def Pub.allows (X : Pub G → Query G → Bool) (C : Pub G) (q : Query G) : Bool := X C q && C.P E q && match q with
  | .seen i β => (∀ d, (C.K d).ok vmax C.L.length (i d)) ∧ ((i false).common.length = 1 ∨ J (C.add E q) β)
  | .unseen d i => (C.K d).ok vmax C.L.length i
  | .build _ x β => (∀ d, ∀ s ∈ (x d).filterMap (·.getRight?), s ∈ (C.K d).vers.map (·.s)) ∧ J (C.add E q) β
  | .hear s _ => ∀ d, ((C.K d).seen.lookup s).isSome | .give a _ => ∀ d, ((C.K d).adr.lookup (.inl a)).isSome | _ => true
/-! ## Books and history follow queries and answers alone -/
def Side.made (p : Side G) (K : Book G) (u f t : Nat) : List (Hd × Rec G) := (.rest u, ⟨p.w, (p.rest K f).toNat, t⟩) ::
  (p.outs.filter (·.2.1)).filterMap fun o => (K.adr.lookup o.2.2.1).map fun w => (.slot u o.1, ⟨w, o.2.2.2, t⟩)
def Pub.book (C : Pub G) (q : Query G) (a : Ans G) : Pub G := match q, a with
  | .seen i _, .addr a => { C with K := fun d => (C.K d).add C.t (.inl a) (i d) }
  | .seen i _, .sent .. => { C with toHist := C.add E q, K := fun d =>
      { C.pre d q with seen := (C.K d).seen ++ [(C.t, (C.K d).who (i d))] } }
  | .unseen d i, .sent .. => { C with K := Function.update C.K d ((C.K d).add C.t (.inr C.t) i) }
  | .build .., .sent .. => { C with toHist := C.add E q }
  | .give a _, .took v t => { C with K := fun d => { C.K d with
      notes := (C.K d).notes ++ ((C.K d).adr.lookup (.inl a)).toList.map fun w => (.given C.t, ⟨w, v, t⟩) } }
  | .block B, .joined l => { C with L := C.L ++ [B], landed := C.landed ++ l.map (·.1), K := fun d => { C.K d with
      notes := (C.K d).notes ++ l.flatMap fun x =>
        (C.pays.lookup x.1).toList.flatMap fun p => (p d).made (C.K d) x.1 x.2 (C.L.length + 1)
      spent := (C.K d).spent ++ l.flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => (p d).ins } }
  | _, _ => C
def Pub.after (C : Pub G) (q : Query G) (a : Ans G) : Pub G := { C.book E q a with t := C.t + 1 }
/-! ## The challenger runs side b -/
variable (S : Scheme G) (X : Pub G → Query G → Bool) (ω : G.ι → Nat) (b : Bool) (C : Pub G) (σ : Priv G)
def Priv.run {α} (ws : List G.W) (m : Alg G α) : Option α × Priv G :=
  let cur w := (σ.wal w).getD (S.new ω C.L w)
  let r := m ω C.t C.L (ws.map fun w => (cur w, (σ.took.filter (·.2.1 = w)).map (·.2.2))) σ.box
  (r.1, { σ with box := r.2.2, wal := fun w => if w ∈ ws then ((ws.zip r.2.1).lookup w).getD (cur w) else σ.wal w })
def Priv.take (h : Hd) (w : G.W) (x : G.Adr × G.Opn) : Option (Nat × Nat) × Priv G :=
  let r := σ.run S ω C [w] (S.take x); (r.1, { r.2 with took := σ.took ++ r.1.toList.map fun _ => (h, w, x) })
def Priv.res (a : G.Adr ⊕ Nat) : Option G.Adr := a.elim some (σ.adr.lookup ·)
def Priv.find (z : G.Str ⊕ Nat) : Option (G.Str ⊕ Ver × Made G) := z.elim (some <| .inl ·) fun s => (σ.ups.find? (·.1.s = s)).map .inr
def Priv.alg : Ins G → Option (Alg G (Sent G))      -- none: a handle has no address, or no taken string
  | .pay u p r f => (p.ins.mapM fun h => (σ.took.lookup h).map (·.2)).bind fun i =>
      (p.outs.mapM fun o => (σ.res o.2.2.1).map (·, o.2.2.2)).map fun o =>
        S.pay ⟨C.t, u, r, f⟩ ⟨i, o, p.v, p.info, p.memo, p.outs.map (p.txt ·.1)⟩
  | .redo u r f => S.redo ⟨C.t, u, r, f⟩ | .wake _ => S.wake | .ask lo hi (.decoy _ d) => S.ask (.inr d) lo hi
  | .ask lo hi (.note h) => (σ.took.lookup h).map fun x => S.ask (.inl x.2) lo hi | _ => none
def Priv.exec (i : Ins G) := (σ.alg S C i).elim (none, σ) (σ.run S ω C ((C.K b).who i))
def opened (K : Book G) (l : List (Ver × Made G)) := l.flatMap fun x =>
  (K.pays.lookup x.1.u).toList.flatMap fun p => (p.outs.zip x.2.ops).filterMap fun o => (p.opn o.1.1).map (x.1.u, ·, o.2)
def Priv.show (K : Book G) (y : Option Ver) : Option (Sent G × Bool) → Ans G × Priv G
  | none => (.fail, σ)
  | some (x, c) => let l := y.toList.zip x.made.toList; let h := x.made.map (S.hand ·.up σ.box)
    (.sent x.reqs (h.map (.inl ·.1)) (opened K l) c, { σ with box := h.elim σ.box (·.2), ups := σ.ups ++ l })
def land (σ : Priv G) (x : Ver × Made G) : Priv G := (C.pays.lookup x.1.u).elim σ fun p =>       -- in band
  (((p b).outs.zip x.2.plc).filter (·.1.2.1)).foldl (fun σ o => (((C.K b).adr.lookup o.1.2.2.1).bind fun w =>
      (σ.res o.1.2.2.1).map fun a => (σ.take S ω C (.slot x.1.u o.1.1) w (a, o.2)).2).getD σ)
    (σ.take S ω C (.rest x.1.u) (p b).w x.2.rest).2
def answer (q : Query G) : Ans G × Priv G := match q with
  | .seen i _ => (match i b with
    | .addr w => (σ.run S ω C [w] S.addr).map (·.elim .fail .addr) id
    | i => let r := σ.exec S ω b C i; r.2.show S (C.pre b q) (i.ver C.t) (r.1.map (·, false)))
  | .unseen d i => if d ≠ b then (.sent [] none 0 false, σ) else (match i, i.ver C.t with
    | .addr w, _ => let r := σ.run S ω C [w] S.addr
      (.sent [] none 0 false, { r.2 with adr := σ.adr ++ r.1.toList.map (C.t, ·) })
    | _, some y => let r := σ.exec S ω b C i
      (.sent (r.1.elim [] (·.reqs)) none 0 false, { r.2 with ups := σ.ups ++ (r.1.bind (·.made)).toList.map (y, ·) })
    | _, none => let r := σ.exec S ω b C i
      (.sent [] none 0 false, (r.1.elim [] (·.reqs)).foldl (fun σ z => let a := σ.run S ω C [] (S.serve z)
        a.1.elim a.2 fun y => (a.2.run S ω C ((C.K b).who i) (S.hear C.t y)).2) r.2))
  | .build k x _ => ((x b).mapM σ.find).elim (.fail, σ) fun l =>
      let o := opened (C.K b) (l.filterMap (·.getRight?))
      if k = .none then (.sent [] none o false, σ) else (σ.run S ω C [] (S.build k (l.map (·.map id (·.2.up))))).map
        (·.elim .fail fun z => .sent [] (some (.inr z)) o false) id
  | .hear s y => let r := σ.run S ω C (((C.K b).seen.lookup s).getD []) (S.hear s y)
    r.2.show S (C.K b) ((C.K b).vers.find? (·.s = s)) r.1
  | .give a x => ((C.K b).adr.lookup (.inl a)).elim (.refused, σ) fun w =>
      (σ.take S ω C (.given C.t) w (a, x)).map (·.elim .fail fun y => .took y.1 y.2) id
  | .block B => if S.valid B ω C.L σ.box then
      let l := (((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·)).filterMap fun u =>
        σ.ups.find? fun x => x.1.u = u && x.1.form E ∈ C.forms && S.has B x.2.up ω C.L σ.box
      (.joined (l.map fun x => (x.1.u, x.1.f)), l.foldl (land S ω b { C with L := C.L ++ [B] }) σ) else (.fail, σ)
def game : Adv G → Pub G → Priv G → Bool
  | .out b', _, _ => b' | .call c k, C, σ => let r := S.call c ω C.L σ.box; game (k r.1) C { σ with box := r.2 }
  | .query q k, C, σ => let r := if C.allows E vmax X q then answer E S ω b C σ q else (.refused, σ)
    game (k r.1) (C.after E q r.1) r.2
def Pub.init : Pub G := ⟨⟨[], [], []⟩, 0, [], fun _ => ⟨[], [], [], [], [], []⟩, []⟩
def play (A : Adv G) : Bool := game E vmax S X ω b A .init ⟨fun _ => none, S.box, [], [], []⟩
/-- |2 Pr[b' = b] - 1|, for ω uniform below N on the points s -/
def advantage (N : Nat) (s : List G.ι) (A : Adv G) : ℚ := |Hide.Ex N s (fun ω =>
  (if play E vmax S X ω false A = false then 1 else 0) + if play E vmax S X ω true A = true then 1 else 0) - 1|
end PrivacyGame
