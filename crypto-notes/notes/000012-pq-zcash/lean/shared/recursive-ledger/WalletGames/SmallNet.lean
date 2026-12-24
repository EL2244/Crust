import WalletGames.Game
/-! The six safety games on a small net with no clash, in the kernel: a wallet pays with no alarm, and each of sixteen faults loses the game named. -/
namespace LedgerRules.HushGames.Small
/-- id, inputs, outputs (account, value); output i of x has id 100 x + i -/
abbrev Tx := Nat × List Nat × List (Nat × Nat)
abbrev Blk := Nat × List Tx
instance : DecidableEq Tx := inferInstance
def items (x : Tx) : List (Item Nat) := x.2.2.zipIdx.map fun (o, i) => ⟨100 * x.1 + i, (o.1, o.2, []), 0⟩
def free (c : List Blk) : List (Item Nat) := let t := c.flatMap (·.2); (t.flatMap items).filter fun i => t.all (!·.2.1.contains i.id)
def ins (c : List Blk) (x : Tx) : List (Item Nat) := (free c).filter (x.2.1.contains ·.id)
def takes (c : List Blk) (x : Tx) : Option (Sigs Nat) := let l := ins c x
  if l.length == x.2.1.length && (l.isEmpty || (x.2.2.map (·.2)).sum ≤ (l.map (·.to.2.1)).sum) then some (l.map (·.to.1, x.1)) else none
@[reducible] def net : Net where
  I := Nat; Blk := Blk; Wit := Unit; Hdr := Nat; Tx := Tx; Form := Tx; Key := Nat; Ro := Unit; Pages := Scr Nat; Pf := Unit; Ask := Unit; Call := Unit
  gen := 0; id := (·.1); hdr := (·.1); time _ := 0; work _ := 0; atom _ := true
  ok c b _ := if (b.2.flatMap (·.2.1)).Nodup then (b.2.mapM (takes c)).map (·.flatten) else none
  row _ := 0; txs := (·.2); txid := (·.1); pub _ := 0
  made k _ _ x := (items x).filter (·.to.1 == k); hit _ _ _ x i := x.2.1.contains i.id
  one s _ := 10 * s; many _ := 0; avk := id; accts := 1; nm := id
  fpOf := (·.headD 0); owns k s := s == [k]; cur _ _ := true; can _ _ _ _ _ := true; ripe _ _ _ := true; fits _ _ _ := true; fixed := false
  mine s _ k := k == 10 * s; mac _ _ := 0; secret s _ := [s]; view _ := []; read := some
  tx := id; takes := takes; fee _ := 1; full _ := false; top _ := 1; salt _ := []; count _ := []; shape _ := []; coins x := [x.1]; spends := (·.2.1)
  holds _ _ := true; clash _ := False; lists _ := []; size _ := []; shows _ _ := false
  fin := 100; life := 40; maxIn := 4; gap := 600; pace := 1
inductive Req | key | adr | pay (x : Tx) (till : Nat)
structure St where (c : List Blk := []) (pend : List (Nat × Tx) := [])
/-- the wallet of account 10 (seed 1), with fault f; 0 is none -/
def screen (f : Nat) (s : St) : Out net Unit Req Unit := let l := (free s.c).filter (·.to.1 == 10); let t := s.c.flatMap (·.2); let m := s.pend.filter fun p => t.any (·.1 == p.2.1)
  .show ((s.c.head?.map (·.1)).getD 0) [(10, (if f = 9 then l.tail else l).map fun i => (i.id, i.to.2.1 + (f == 10).toNat))] (if f = 11 then [] else m.map (·.2.1))
    (s.pend.map fun p => (p.1, if f = 12 || m.any (·.1 == p.1) then .paid else .open))
    ((if f = 13 then l.tail else l).map (fun i => (i.id, [i.to])) ++ m.map fun p => (p.2.1, (p.2.2.2.filter (·.1 != 10)).map fun o => (o.1, o.2 + (f == 14).toNat, [])))
@[reducible] def prog (f : Nat) : Prog net where
  St := St; File := Unit; Adv := Unit; Msg := List Blk; Get := Unit; Req := Req; Rep := Unit; Job := Unit
  boot _ _ _ _ := ({}, [.ask 0 0 .key])
  step s _ _
    | .net _ _ _ c => ({ s with c }, []) | .look => (s, [screen f s]) | .tick => (s, if f = 5 then [.serv 1 ()] else [])
    | .act id (.addr ..) .. => (s, [.ask 0 id .adr])
    | .act id (.pay y ..) .. => if f != 4 && s.pend.any (·.1 == id) then (s, []) else
      match (free s.c).find? fun i => i.to.1 == 10 && s.pend.all (!·.2.2.1.contains i.id) with
      | none => (s, [])
      | some i => let to := (y.to.map fun t => (if f = 2 then 70 else t.1, t.2.1 + 5 * (f == 1).toNat)) ++ if f = 15 then [(70, 5)] else []
        let x : Tx := (50 + s.pend.length, [i.id], to ++ [(10, i.to.2.1 - (to.map (·.2)).sum - 1)])
        ({ s with pend := (id, x) :: s.pend }, List.replicate (1 + (f == 6).toNat) (.ask 0 id (.pay x (y.till + 9 * (f == 3).toNat))))
    | .rep _ (.pay x _) (some _) => (s, [.send 0 x]) | _ => (s, [])
  disk _ := ([], ()); adv0 := (); tip s := (s.c.head?.map (·.1)).getD 0
  dev s q _ := match q with
    | .key => some (.one 0 (10 * s + (f == 7).toNat), (), if f = 16 then [(10 * s, 60)] else []) | .adr => let a := 10 * s + (f == 8).toNat; some (.addr (10 * s) a [a] (true, 0), (), [])
    | .pay x t => let to := (x.2.2.filter fun o => o.1 != 10 * s && (f != 15 || o.1 != 70)).map fun o => (if f = 2 then 20 else o.1, o.2 - 5 * (f == 1).toNat, [])
      some (.pay { src := 10 * s, to, out := 0, cap := 1, till := t, lab := some (true, 0) } 0, (), [(10 * s, x.1)])
  about | .pay x _ => x.1 | _ => 0
  ins | .pay x _ => x.2.1 | _ => []
  ros _ := none; tags _ := []; reqW _ := []; repW _ := []; gave _ := []; jobTx _ := 0
  serve c _ := (c.map (·.1), [], c); news c := (c.map (·.1), c); bound := (19, 16)
/-- seed 1 pays, seed 2 (account 20) is paid -/
def E : Env net := ⟨[1, 2], []⟩
def b1 : Blk := (1, [(1, [], [(10, 30), (10, 40)])])
def toBob (till : Nat) : Act Nat := .pay { src := 10, to := [(20, 9, [])], out := 0, cap := 1, till, strs := [[20]] } false false none
/-- two notes arrive; the host starts, shows an address, is told to pay 9, is told again, and what it sent is mined in b2 -/
def play {f} (b2 : Blk) (till := 9) : List (Move (prog f)) := [.wait 5, .mine 0 b1 (), .boot 0 0 none 0 0 (.inr []) none none [0] 0, .press 0 0 false, .net 0 0 [1] [] [b1] 0, .look 0 0, .tick 0 0,
  .act 0 (.inl (.addr 10 0)) true 0, .press 1 0 false, .act 0 (.inl (toBob till)) true 0, .press 2 0 false, .reply 0 0 2 0, .look 0 0, .act 0 (.inr 1) false 0, .press 3 0 false,
  .mine 1 b2 (), .net 0 0 [2] [] [b2, b1] 0, .look 0 0]
def paid : Tx := (50, [100], [(20, 9), (10, 20)])
/-- the block that the faulty wallet's signatures allow -/
def blk : Nat → Blk
  | 1 => (2, [(50, [100], [(20, 14), (10, 15)])]) | 2 => (2, [(50, [100], [(70, 9), (10, 20)])]) | 4 => (2, [paid, (51, [101], [(20, 9), (10, 30)])])
  | 15 => (2, [(50, [100], [(20, 9), (70, 5), (10, 15)])]) | 16 => (2, [paid, (60, [101], [(70, 40)])]) | _ => (2, [paid])
theorem pays : (run E (play (f := 0) (blk 0))).any (fun w : World (prog 0) => w.alarm.isEmpty && (mined w.best).contains 50 && !(w.pressed 50).isEmpty) = true := by decide +kernel
/-- 1 pays more than shown, 2 pays another payee, 3 asks for a later expiry, 4 plans a repeat anew, 5 queries a service unasked, 6 asks twice, 7 names another key, 8 shows another address,
    9 hides a note, 10 raises a value, 11 omits a spend, 12 shows paid at once, 13 omits a receipt's line, 14 alters a payment's line,
    15 pays a payee that it does not show, 16 signs with no payment shown -/
def faults : List (Nat × Game) := [(1, .loss), (2, .loss), (3, .consent), (4, .once), (5, .consent), (6, .consent), (7, .keys), (8, .keys), (9, .show), (10, .show), (11, .show), (12, .show), (13, .told), (14, .told), (15, .loss), (16, .loss)]
def rings (f : Nat) (g : Game) : Bool := ((List.range 19).filterMap fun n => run E ((play (f := f) (blk f)).take n)).any fun w => w.now == 5 && w.alarm.contains g
theorem lost : ∀ x ∈ faults, ∀ calls, ¬ Meets (prog x.1) calls x.2 := fun x m _ h => by
  have : faults.all (fun x => rings x.1 x.2) = true := by decide +kernel
  obtain ⟨w, u, v⟩ := List.any_eq_true.1 (List.all_eq_true.1 this x m)
  obtain ⟨n, -, u⟩ := List.mem_filterMap.1 u
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at v
  exact h E _ w (by decide) (Nat.lt_of_le_of_lt (List.length_take_le' ..) (show 18 < _ by decide)) u (by rw [v.1]; decide) v.2
end LedgerRules.HushGames.Small
#print axioms LedgerRules.HushGames.Small.pays
#print axioms LedgerRules.HushGames.Small.lost
