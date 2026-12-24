import Game.LiteralDefinition
/-! # The points that a real run and the finder read, with the lists of calls of the scheme -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable (P : Params) (S : PrunedLedger.Scheme Nat) (R : Pubr) {U : Nat} (E : Env U Nat) (b : Bool) (C : Pub (sig U)) (σ : Priv (sig U))
/-- the keys of account a, and its addresses ks -/
def acct (a : Fin U) (ks : List Nat) : List Call := let vr := E.H .key [E.sk a, 4]
  [(.key, [E.sk a, 4]), (.key, [E.sk a, 5]), (.key, [vr, 3])] ++
    ks.flatMap fun k => (.key, [vr, 1, k]) :: (.key, [vr, 2, k]) :: (E.K a).calls E.H k .zero []
def cur (w : Fin U) : Wal U := (σ.wal w).getD ⟨w, 0, [], []⟩
def Wal.keys (w : Wal U) : List Call := acct E w.a (List.range (w.n + 2))
def anchors (H : Hash Nat) (ch : Chain) : List Call := (List.range (ch.length + 1)).flatMap fun ℓ => anchorCalls P H (ch.take ℓ)
def txs (l : List Form) : List Call := l.flatMap (·.eff.calls)
def prover (L : Chain) (y : Ver) (e : Entry U Nat) : List Call := acct E e.a (e.q.ins.map (·.1)) ++
  planCalls P E.H (E.K e.a) e.q e.z e.q.text (e.sig P S E) (fullChain P L) (P.L + 1 + y.r) y.f
def provers (L : Chain) (y : Ver) : List Call := (List.finRange U).flatMap fun w =>
  (((σ.wal w).toList.flatMap (·.plans)).filter (·.1 = y.u)).flatMap (prover P S E L y ·.2)
def taker (L : Chain) (w : Wal U) (x : Nat × Note Nat) : List Call :=
  w.keys E ++ (E.K w.a).calls E.H (w.idx E x.1) x.2 ((shown P (fullChain P L)).map (·.e))
/-- the plan that Pay makes: payer w, signer c -/
def planned (w c : Wal U) (p : Plan (sig U)) : Entry U Nat :=
  let g := (((p.ins.map (·.2.v)).sum : Int) - (p.outs.map (·.2)).sum - p.v).toNat
  ⟨c.a, ⟨p.ins.map fun x => (c.idx E x.1, x.2), p.outs, (Payee.addr w.a 0).get E, g, g, p.v, p.info.1, p.info.2,
    lastEp P R p.info C.L.length, p.memo⟩, E.z C.t, id⟩
def onIns : Ins (sig U) → List Call
  | .addr w => (cur σ w).keys E | .redo u r f => provers P S E σ C.L ⟨C.t, u, r, f⟩
  | .pay u p r f => let c := cur σ (((C.K b).owners p.ins).headD p.w)
    (p.ins.mapM fun h => (σ.took.lookup h).map (·.2)).toList.flatMap fun i =>
    (p.outs.mapM fun o => (σ.res o.2.2.1).map (·, o.2.2.2)).toList.flatMap fun o => (cur σ p.w).keys E ++ c.keys E ++
      if 1 ≤ i.length + o.length then
        prover P S E C.L ⟨C.t, u, r, f⟩ (planned P R E C (cur σ p.w) c ⟨i, o, p.v, p.info, p.memo⟩) else []
  | .ask lo hi (.decoy w d) => (cur σ w).keys E ++ (E.K (cur σ w).a).calls E.H 0 ⟨0, 0, 0, d⟩ (List.range' lo (hi - lo))
  | .ask lo hi (.note h) => ((C.K b).owners [h]).flatMap fun w => (σ.took.lookup h).toList.flatMap fun x =>
    (cur σ w).keys E ++ (E.K (cur σ w).a).calls E.H ((cur σ w).idx E x.2.1) x.2.2 (List.range' lo (hi - lo))
  | _ => []
def onQuery : Query (sig U) → List Call
  | .seen i _ => onIns P S R E b C σ (i b) | .unseen _ i => onIns P S R E b C σ i | .hear _ y => y.1
  | .build _ x _ => txs ((x b).filterMap (·.getLeft?) ++ C.L.flatten ++ σ.ups.map (·.2.up.1))
  | .give a x => ((C.K b).adr.lookup (.inl a)).toList.flatMap fun w => taker P E C.L (cur σ w) (a, x)
  | .block B => anchors P E.H (fullChain P (C.L ++ [B])) ++ txs (C.L ++ [B]).flatten ++ σ.ups.flatMap fun x =>
    (C.pays.lookup x.1.u).toList.flatMap fun p => taker P E (C.L ++ [B]) (cur σ (p b).w) x.2.rest ++
      ((p b).outs.zip x.2.ops).flatMap fun o => ((C.K b).adr.lookup o.1.2.2.1).toList.flatMap fun w =>
        (σ.res o.1.2.2.1).toList.flatMap fun a => taker P E (C.L ++ [B]) (cur σ w) (a, o.2)
def onCall : Own → List Call | .ask c => [c] | .boxV _ _ D | .boxS _ _ D | .free _ _ D => D | .lift .. => []
/-- the finder tries each witness on each cell of the chain, in full if the descriptor before it fits -/
def search (H : Hash Nat) (ws : List Wit) (ch : Chain) : List Call := ch.flatten.flatMap fun Y =>
  (List.range Y.eff.c).flatMap fun j => ws.flatMap fun w => w.prev.calls H ++
    if w.prev.desc H = (Y.inst P 0 j).prev then w.calls P H (Y.inst P 0 j) else []
def pt (c : Call) : K Tag Nat := .call c.1 c.2
variable (X : Pub (sig U) → Query (sig U) → Bool) (ω : K Tag Nat → Nat)
/-- as trace, with all that the run reads -/
def pts : Adv (sig U) → Pub (sig U) → Priv (sig U) → List Wit → List (K Tag Nat)
  | .out _, _, _, _ => []
  | .call c k, C, σ, ws => let r := (scheme (U := U) P S R).call c ω C.L σ.box
    (anchors P (envR (U := U) S ω).H (fullChain P C.L) ++ onCall c).map pt ++
    pts (k r.1) C { σ with box := r.2 } (ws ++ match c with | .boxV _ w _ => [w] | _ => [])
  | .query q k, C, σ, ws => let E : Env U Nat := envR S ω
    let r := if C.allows P.E P.M X q then answer P.E (scheme P S R) ω b C σ q else (.refused, σ)
    let ch := fullChain P (C.after P.E q r.1).L
    .atom (2 * C.t + 1) :: (anchors P E.H (fullChain P C.L) ++ onQuery P S R E b C σ q ++
      (verOf b C.t q).toList.flatMap (provers P S E r.2 C.L) ++ (notes σ q).toList.flatMap fun l =>
        search P E.H ws ch ++ (callsV P E.H (dress P E.H ws ch) ++ l.flatMap (·.calls E.H))).map pt ++
    pts (k r.1) (C.after P.E q r.1) r.2 (ws ++ (verOf b C.t q).toList.flatMap (proved P S ω r.2 C.L))
/-- seeds, coins, and the calls of wallets, nodes, A and the finder -/
def reads (A : Adv (sig U)) : List (K Tag Nat) :=
  (List.finRange U).map (fun a => .atom (2 * a)) ++ pts P S R b X ω A .init ⟨fun _ => none, 0, [], [], []⟩ []
end PrivacyGame.Recursive
