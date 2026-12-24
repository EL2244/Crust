import FlatLookup.ApprovalsMarked
import FlatLookup.ByteNodeScene
/-! The node of ByteNodeScene, with its toy KEM, cipher and signatures, and a payer of kind 1 that has one KEM key (the theorem allows a shared account).
    The hypotheses of bytes_marked hold, and it shows that the spend of the note worth 90 is marked. -/
namespace LedgerRules.Safe.MarkedSpendScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo LedgerRules.Safe.NodeL List Fam
set_option maxRecDepth 100000
variable (o : Ops W4) (F : Fam o P0 H0)
def pr (x : Pr W4) (ys : List (ChainCircuits.Payee W4)) := pressL o (F.at' x.t) 2 x.sd (readsGap o) ((X1 o).chk o (F.at' x.t) 1 ys) x.c x.en none false x.q (sec o x.q)
def send (s : Sc) (r : PS.Ask W4) (fee : Nat) : Option Sc := do
  let t := s.cl.length; let (p, ys) ← (X1 o).build o (F.at' t) (F.Au t) 1 low (fun _ => true) (au o) (vr o) (P0.x t) r
  let lg ← [0, 2].mapM fun i => do
    let sd ← (sds o)[i]?; let c ← enrol o P0 (KL o) 2 2 sd (RQ o); let x : Pr W4 := ⟨t, sd, c.1, c.2, p.q⟩
    pure (x, ys, (← pr o F x ys).1.1.2.2)
  let u ← ChainCircuits.prove o (F.at' t) (upH H0 (F.h t)) (s.ar o F) (fun j => (pakV o (au o) (vr o) j).nk) p (if t = 0 then (F.Au t).sign o p.tmp p.tmp else (pol o).rows o 2 2 [0, 2]) fee t
  pure ⟨(lbC.enc ([sec o p.q], []), [u.1], []) :: s.cl, u.2.filterMap (fun | .own f w => some (t, f, w) | _ => none) ++ s.ws, lg ++ s.lg, if t = 0 then o.H DomainTagNumber.key [p.tmp] else s.tk⟩
def fnd (s : Sc) := (X1 o).found o P0 1 (au o) (vr o) (kem o) (rows s.bl) []
def tale : Option Sc := do
  let s ← send o F {} ⟨[], [], -100, 10, 90, { coin := 2 }, (readsGap o).dig (100, [2], [], []), o.num (77 : Nat)⟩ 3
  send o F s ⟨((fnd o s).filter (·.nt.v > 15)).map fun g => ((0, g.j), g.nt), [], 0, 5, 85, {}, .z, o.num (78 : Nat)⟩ 2
variable (s : Sc)
def hon : Safe.Hon W4 := ⟨(fnd o s).map fun g => ((pakV o (au o) (vr o) g.j, g.nt), pol o), s.lg.map fun l => ((l.1.t, l.1.c.key), au o, l.1.q)⟩
def D1 := clear1 F s.ch ++ (stmtC (o := o) F.at' LQ s.ch ++ ([] ++ (hon o s).calls 2 F (s.ch.length / P0.E + 1))) ++ (UQ s.acc).flatMap (cl1 2 F)
def pressOk : Bool := !((pol o).ks.map (·.1)).contains s.tk && s.lg.all fun l => (pr o F l.1 l.2.1).isSome && l.1.c.avk o 2 l.1.sd == au o && l.1.c.view o l.1.sd == vr o &&
  l.2.2.all fun y => y == (l.1.c.key, l.1.q.msg o P0) && l.1.q.tau == none
def scanOk : Bool := (rows s.bl).any fun b => ((X1 o).scan o P0 1 (au o) (vr o) b.2).any fun g => (rows s.bl).any fun c => files o P0 H0 (nk o P0 (au o) (vr o) g) c && c.1 == 1
def okN (t : List (Safe.Call W4) → BT W4) : Bool := (runQ o F s.acc (LbQ o) s.cl).isSome && clean o o.H (t (D1 o F s)) (D1 o F s) && clean o o.H (t (EQ o F s.acc)) (EQ o F s.acc) &&
  wsOk o F s && pressOk o F s && scanOk o s
variable {s}
theorem pak_au {W} [DecidableEq W] {o : Ops W} {a v j} : (pakV o a v j).au = a := rfl
theorem node_gives {t} (h : okN oQ FF s t = true) : ∃ c ∈ rows s.bl, c.1 = 1 ∧ (X1 oQ).marked oQ P0 (au oQ) (vr oQ) c.2 = true := by
  simp only [okN, wsOk, pressOk, scanOk, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨r, n1⟩, n2⟩, tr⟩, tk, lg⟩, b, mb, g, mg, c, mc, fd, c1⟩ := h
  have n1 := clean_nc n1; have n2 := clean_nc n2
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have an : AcceptedN _ _ _ _ _ _ _ _ s.ch _ := runQ_ok r
  have al : AllTrue FF (Ver s.acc) (UQ s.acc) := fun i e m y q => by
    obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
    exact (tr x mx).1.imp fun _ v => ⟨v.1, fun y m => of_decide_eq_true (v.2 y m)⟩
  have kn : Knows oQ (FF).at' LQ (chkQ oQ s.acc) (prtQ oQ FF s.acc) s.ch (Ans oQ (UQ s.acc) LQ) := fun ⟨i, _, _⟩ _ k y m => by
    obtain ⟨x, mx, q⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨rfl, q⟩ := q
    exact ⟨.inr x.2, mem_map_of_mem mx, rfl, q, fun _ _ e => by simpa [e] using (tr x mx).2⟩
  have fr : Fresh s.ch := (lane1_fresh P0_ok.on an.split.2).2.1
  have pv {l} (m : l ∈ s.lg) : ∃ ls out, (X1 oQ).chk oQ ((FF).at' l.1.t) 1 l.2.1 (au oQ) (vr oQ) l.1.q = some ls ∧
      ChainCircuits.sign oQ ((FF).at' l.1.t) byWord (fun _ _ => true) (au oQ) l.1.q = some out := by
    obtain ⟨⟨⟨e, a⟩, v⟩, _⟩ := lg l m
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 e
    have p := (pressN_inv _ _ _ _ _ ((FF).ok l.1.t).on (pressL_inv _ _ _ _ _ (((FF).ok l.1.t).on _) e).1).1
    simp only [ChainCircuits.press, Option.bind_eq_bind, Option.bind_eq_some_iff, a, v] at p
    obtain ⟨_, _, _, ck, _, _, _, sg, _⟩ := p; exact ⟨_, _, ck, sg⟩
  refine ⟨c, mc, c1, (brk (brk (bytes_marked okF al (B := []) nofun an (F := X1 oQ) Nat.one_ne_zero (hon := hon oQ s) ⟨forall_mem_map.2 fun y m => ⟨?_, pak_au.symm⟩,
    forall_mem_map.2 fun l m => let ⟨_, _, _, e⟩ := pv m; ⟨byWord, _, _, _, e, rfl⟩⟩ (forall_mem_map.2 fun l m _ => let ⟨_, _, e, _⟩ := pv m; ⟨_, _, e⟩) (fun _ _ => fr) fun _ => kn)
    n2 (Subset.refl _)) n1 (Subset.refl _) b mb g mg _ (mem_map_of_mem (mem_append_left _ (mem_flatMap.2 ⟨b, mb, mg⟩))) c mc fd).resolve_right fun ⟨_, _, l, _, ne, _, k⟩ => ?_⟩
  · obtain ⟨_, _, u⟩ := mem_flatMap.1 ((mem_append.1 m).resolve_right nofun); exact (scan_sound P0_ok.on u).1
  · obtain ⟨i, mi⟩ := exists_mem_of_ne_nil _ ne
    obtain ⟨y, p, v | ⟨_, u, v⟩, no⟩ := k i mi
    · exact tk (mem_map.2 ⟨y, mem_of_getElem? p, v⟩)
    · obtain ⟨l, ml, rfl⟩ := mem_map.1 u
      obtain ⟨e, z⟩ := (lg l ml).2 _ v
      exact no _ (mem_map_of_mem ml) (congrArg Prod.fst e).symm z (congrArg Prod.snd e).symm
#guard (tale oQ FF).any fun s => okN oQ FF s (tabOf oQ.H)
end LedgerRules.Safe.MarkedSpendScene
#print axioms LedgerRules.Safe.MarkedSpendScene.node_gives
