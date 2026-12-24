import LedgerRules.SpanWideChildRows
/-! The text of child verifiers and fold WITH the region's deferred claim (48 variables), for nodes whose children carry no region, for the ids other than null, sgx, rl, fw. -/
namespace LedgerRules.BackendDecider.WideChildrenModel
open LedgerRules.ChainCircuits CompiledCircuits
/-- kind 0 imp, 1 wr, 2 wc and dn, 3 narrow over narrow; fl = least rank of a child -/
def textO (kind fl : Nat) (g : Nd) : M Unit := do
  let ⟨ids, nb, ib, nc, ic, zk⟩ := g; let ng := nb + 2; let pt := 2 * nb + 15 + ib
  [2, 3, 4, 5, 1, 0].forM (note <| .w ·); let own ← (List.range (16 + 3 * pt)).mapM var; let key := (own.drop 2).take 4; let mut C := []; let mut bind := []; let mut v2 := []; let mut Q : List (List E × E × Nat × Nat) := []; let wi := kind = 1 ∨ kind = 2; let pc := 2 * nc + 15 + ic; let nq := if ic < ib then 0 else 1
  if wi then ge own[1]! (← cst 2); ge (← cst 2) own[1]!
  for (pk, j) in ids.zipIdx do
    let o := 1000 * j + 1000; note (.s j); ((if pk.length = 1 then [] else List.range' (o + 500) pk.length) ++ [o + 1]).forM (note <| .w ·); let s ← if pk.length = 1 then pure [1] else (List.range' (o + 500) pk.length).mapM var
    let mix := fun (f : Nat → Nat) => lin 0 ((pk.zip s).map fun (i, b) => ((f i).toUInt64, b)); let id ← mix id; let w ← (List.range' o (58 + 6 * nc + 3 * ic + 3 * nq)).mapM var; eqk w[0]! id
    eqk 1 (← s.tail.foldlM (fun r b => do is [(k r, k b)] Z; xr r b) s[0]!); (← add (w.drop 2) key).forM zero
    if wi then ge own[1]! w[1]!; ge w[1]! (← cst fl)
    if ic < ib then zero w[1]!
    let h ← kh (← csts ka) w; let p' := cut 3 (w.drop 10); let p := p'.take (pc + 1); Q := Q ++ (List.range nq).map fun q => (p.take 48, p'[pc + 1 + q]!, j, q)
    let (c, t) ← ((if kind % 2 = 1 then ver else verW (kind = 2)) (1 :: h ++ [id, w[1]!, 0]) (← (List.range ib).mapM fun b => do pure (k (← mix (· / 2 ^ b % 2))))).run (← start key (2 ^ 54 + 2 ^ 40 + [4, 1, 2, 1][kind]! * 2 ^ 32) w[1]!); note (.s j)
    C := C ++ ((⟨p.take (nc + 2), [], (p.drop (2 * nc + 10)).dropLast, (p.drop (nc + 2)).take nc, (p.drop (2 * nc + 2)).take 8, [], [], p.getLastD Z⟩ : Cl) :: c).map (·, j)
    bind := bind ++ t.st ++ (← xr id (← sc 256 w[1]!)) :: (c.take 1).flatMap (·.v); v2 := v2 ++ (c.drop 1).flatMap (·.v)
  let tr ← start key (6 * 2 ^ 54 + 2 ^ 40) (← xr own[1]! (← sc (2 ^ 20) own[0]!)); let mut pw := []; bind := bind ++ v2
  if zk then
    pw ← news (3 * pt); let a ← kh (← csts (dk "pq shielded testfp" #[])) pw; let t ← (List.range 15).mapM fun _ => word; let w ← news 12; bind := bind ++ t ++ (← kh (← csts (dk "pq shielded testfc" #[])) w)
    for q in [0:4] do is (((t.drop q).map k).zip ((w.drop 4).map k)) (k (← op .xor [w[q]!, a[q]!, t[11 + q]!]))
  let (bind', C', pw', Q') := (bind, C, pw, Q)
  let ((mu, r, t), _) ← (do ab bind' false; let mu ← pows (← ch) (C'.length + Q'.length - 1); pure (mu, ← rounds pt (← dot ((C'.map (·.1.v) ++ Q'.map (·.2.1)).zip mu)) (cut 3 pw')) : N _).run tr
  let br := (r.drop ng).take nb; let sr := r.drop (ng + nb + 8); let e64 ← eqT ((r.drop 8).take 6) 64; let e32 ← eqT (sr.take 5) 32; let b64 ← eqT (br.take 6) 64
  let us ← C.mapM fun (x, j) => do
    note (.s j)
    let a ← if x.z = [] then eqPad x.row (r.take ng) else do
      let l ← (List.range 64).mapM fun i => do div x.s6 (← add x.z (k (← cst (om i).a.toNat)))
      pure ((← eqPad x.row (r.take 8)) ++ (← dot (l.zip e64)) :: (← eqPad [] ((r.take ng).drop 14)))
    let b ← if x.sel = [] then eqPad x.ids sr else do pure ((← dot (x.sel.zip e32)) :: (← eqPad x.ids (sr.drop 5)))
    let c ← if x.blk.length < 64 then eqPad x.blk br else do pure ((← dot (x.blk.zip b64)) :: (← eqPad [] (br.drop 6)))
    let u ← prod (a ++ b ++ c ++ (← eqPad x.wd ((r.drop (ng + nb)).take 8))); note (.s j); pure u
  let s ← dot (us.zip mu); let u ← Q.mapM fun (p, _, j, _) => do note (.s j); let u ← prod (← eqPad p (r.take p.length)); note (.s j); pure u
  let u ← [0].mapM fun q => do (r.drop 48).foldlM (fun u x => mad u x u) (← dot ((((u.zip (mu.drop C.length)).zip Q).filter (·.2.2.2.2 = q)).map (·.1)))
  let (t, y) ← u.foldlM (fun (t, y) u => do let w ← elem; pure (← mad u w t, y ++ w)) (t, [])
  let v ← elem; is [(s, v)] t; (← add (own.drop 10) (r.flatten ++ v ++ y)).forM zero
  let h ← kh (← csts ka) own; modify ({ · with pub := h ++ own.take 2 })
def buildO (kind fl : Nat) (g : Nd) : B := ((textO kind fl g).run { nv := 99000 }).2
def stmO (x : B) : Stm := let p := x.prog; p.stm (p.run ⟨fun _ => [], fun _ => 0, fun _ _ => []⟩ 0 (fun _ _ => ()) ()).regs
end LedgerRules.BackendDecider.WideChildrenModel
