import TowerProofs.ModelParameters
import SealedCellLedger.PaidChainInstance
/-! A toy in which all hypotheses of fit_anchored hold together: a chain with one payment, whose cell is vouched for by a block proof over a cut, a list and a leaf.
The cipher and the signature check are toys, and each verifier takes its statement in clear, draws no coin and tests the rule of its step on one fixed list of calls. -/
set_option maxRecDepth 100000
namespace SealedCell
open TowerField Leaf
variable {E : Env} {H : String → List K → Dg}
abbrev Env.on (E : Env) (H : String → List K → Dg) : Env := { E with H := H }
abbrev Env.Same (E : Env) (H : String → List K → Dg) (l : List Qy) : Prop := ∀ q ∈ l, ev (E.on H) q = ev E q
local notation "E'" => Env.on E H
theorem com2_same {d m s} (a : E.Same H (com2Q E d m s)) : com2 E' d m s = com2 E d m s ∧ ev E' (com2 E d m s) = ev E (com2 E d m s) :=
  ⟨by rw [com2, a _ (.tail _ (.head _))]; rfl, a _ (.head _)⟩
theorem climb_same {d x p} : ∀ n, E.Same H (climbQ E d x p n) → climb E' d x p n = climb E d x p n ∧ climbQ E' d x p n = climbQ E d x p n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, a => by
    simp only [Env.Same, climbQ, List.range_succ, List.map_append, List.forall_mem_append, List.map_singleton, List.forall_mem_singleton] at a ⊢
    have := climb_same n a.1
    exact ⟨by rw [climb, this.1, a.2, climb], by rw [this.1]; exact congrArg (· ++ _) this.2⟩
theorem act_same {A : Act} {nf} (a : E.Same H (A.Q E nf)) : A.Q E' nf = A.Q E nf ∧ ∀ {rt cm u u'}, Step E rt nf cm A u u' → Step E' rt nf cm A u u' := by
  simp only [Env.Same, Act.Q, Note.Q, List.forall_mem_append, List.forall_mem_cons] at a
  obtain ⟨⟨⟨⟨⟨⟨a1, a2, -⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := a
  have b5 := com2_same a5; have b4 := com2_same a4; have b3 := com2_same a3; have b6 := com2_same a6
  have c1 : A.n.pkM E' = A.n.pkM E := by rw [Note.pkM, b5.1, b5.2, Note.pkM]
  have c2 : A.n.cmIn E' = A.n.cmIn E := by rw [Note.cmIn, c1, b4.1, b4.2, Note.cmIn]
  have c3 : A.n.lamQ E' = A.n.lamQ E := by rw [Note.lamQ, c2, b3.1, b3.2, Note.lamQ]
  have c4 : A.n.lam E' = A.n.lam E := by rw [Note.lam, c3, a2, Note.lam]
  have c5 : A.n.nfQ E' = A.n.nfQ E := by rw [Note.nfQ, c4]; rfl
  have c6 := fun z : A.n.val ≠ 0 => climb_same _ (by rwa [if_neg z] at a7)
  refine ⟨?_, fun s => ⟨by rw [Note.nf, c5, a1]; exact s.S1, or_iff_not_imp_left.2 fun z => ?_, by rw [b6.1, b6.2]; exact s.O, s.B⟩⟩
  · simp only [Act.Q, Note.Q, com2Q, c1, c2, c3, c4, c5, b3.1, b4.1, b5.1, b6.1]
    split; exacts [rfl, by rw [(c6 ‹_›).2]]
  · rw [c4]; exact (c6 z).1.trans (s.S2.resolve_left z)
/-- the relation of a cell reads the hash only at the inputs that it lists -/
theorem cell_same {r x w} (f : x.first = true) (l : x.last = true) (a : E.Same H (EQ E r x w)) (c : ERel E r x w) : EQ E' r x w = EQ E r x w ∧ ERel E' r x w := by
  simp only [Env.Same, EQ, f, l, if_true, List.forall_mem_append, List.forall_mem_cons, List.mem_flatMap, List.mem_range] at a
  obtain ⟨⟨⟨⟨⟨-, a0⟩, a1⟩, am, ar⟩, g0, g1, g2, -⟩, -⟩ := a
  have row : ∀ j < r, (w.row j).pol E' = (w.row j).pol E ∧ rowQ E' (w.row j) = rowQ E (w.row j) ∧
      climb E' pn (ev E' (plQ (w.row j).kd (w.row j).uw)) (w.row j).path 4 = climb E pn (ev E (plQ (w.row j).kd (w.row j).uw)) (w.row j).path 4 := fun j h => by
    have : E.Same H (rowQ E (w.row j)) := fun q m => ar q ⟨j, h, m⟩
    simp only [Env.Same, rowQ, List.forall_mem_append, List.forall_mem_singleton] at this
    have u := com2_same this.1.1; have v := climb_same _ this.2
    exact ⟨(congrArg _ u.1).trans u.2, by rw [rowQ, this.1.2, v.2]; exact congrArg (fun z => [z, _] ++ _ ++ _) u.1, by rw [this.1.2, v.1]⟩
  have e1 : ev E' (cvQ E' w.g1 w.s1) = _ := g1
  have e2 : ev E' (cvQ E' w.g2 w.s2) = _ := g2
  refine ⟨?_, c.pos, ?_, (act_same a0).2 c.act0, (act_same a1).2 c.act1, by simpa only [l, if_true] using c.fin, c.own, c.lo, c.hi, c.ends,
    fun j h => by rw [(row j h).2.2, am]; exact c.rows j h, ⟨c.chain.1, fun j h => by rw [(row j (by omega)).1, (row _ h).1]; exact c.chain.2 j h⟩,
    by rw [(row _ c.pick0.1).1]; exact c.pick0, by rw [(row _ c.pick1.1).1]; exact c.pick1⟩
  · simp only [EQ, f, l, if_true, (act_same a0).1, (act_same a1).1, e1, e2]
    rw [List.flatMap_congr fun j m => (row j (List.mem_range.1 m)).2.1]; rfl
  · have := c.start; simp only [f, if_true] at this ⊢; rw [e1, e2, g0]; exact this
end SealedCell

namespace OneProof.Paid
open TowerProofs BlakeCipher SlotProgramsModel ModelParams SealedCell
open TowerField (K)
open SealedCell.Paid (w mask P acct mix)
open Leaf (Dg Z n64)
attribute [-instance] finI finK finD

def fd (i : Fin 2) : Q × Q := (Q.of i, 0)
theorem fd_inj : Function.Injective fun i => (fd i).1 := fun i j e => Fin.ext (of_inj (by omega) (by omega) e)
noncomputable abbrev π : BlakeCipher.Par := par fd fd_inj
noncomputable abbrev H : HP π := hp fd fd_inj fun _ => Z
/-- the toy digest of a call, constant on bundles -/
def F (z : Rows.In) : Rows.D := cvI (SealedCell.Paid.dg (z.ct.d :: (if z.ct.c.toNat < 2 ^ 16 then z.cv.l else [z.ct.c]) ++ z.m0.l ++ z.m1.l))
def g (z : Rows.In) : Rows.Out := (outp z.cv).symm ⟨F z, F z⟩
noncomputable def h (z : Rows.In) : Cell π := (fun _ => ⟨F z, F z⟩, fun _ => let u := (sq π z fun _ => ⟨F z, F z⟩).elim id id; ⟨F u, F u⟩)
theorem F_own (z) : F (BlakeCipher.own π z).1 = F z := by
  unfold BlakeCipher.own; split_ifs with a b
  · simp only [F, if_pos a.2.1]; rfl
  · simp only [F, if_neg (not_lt.2 (srt_bun π b.1))]
  · rfl
noncomputable def E : Env := ⟨fun d l => cvD ((H.prog (d, l)).run g), (·.1), fun a b c _ => (a, b, c), fun k _ _ => k = acct.kd 0 ∨ k = acct.kd 1, 1, 4⟩

noncomputable section
/-- a minted note of value 100 and a dummy; change of 60, a payment of 35 and a fee of 5 -/
def n0 : Note := ⟨acct.pol E, acct.nk, w 4, w 5, w 6, 0, 100, 0, 0, true, acct.snk, mask 7, mask 8⟩
def n1 : Note := { n0 with rho := w 9, amt := 0, mode := false }
def o0 : Out := ⟨60, w 50, ev E (com2 E "pk" (n0.pkM E) n0.sbl), mask 51, true, n0.bl, n0.sbl⟩
def o1 : Out := ⟨35, w 52, w 53, mask 54, false, Z, mask 0⟩
def cmOf (o : Out) (nf : Dg) : Dg := ev E (com2 E "cm" (cmM o.v nf o.rcm o.pk) o.s)
def tx : Tx := ⟨⟨[⟨n0.nf E, n1.nf E, cmOf o0 (n0.nf E), cmOf o1 (n1.nf E), Z, ev E (fgQ (ev E (cvQ E 0 (mask 60))) (ev E (cvQ E 0 (mask 61))))⟩], 8192, 0, 0, 0, [], 0⟩, 0, Z, Z⟩
def lay (i : Nat) : Dg := if i = 0 then n0.lam E else ev E emptyQ
def root : Dg := tree E 4 lay 0
def x : Ctx := .replicate 8203 (root, Z)
def d : EStmt := (tx.ds P x)[0]
def signer (j : Nat) : Sg := ⟨true, j = 0, 2, acct.kr E, acct.kd j, acct.uw j, fun l => (j.testBit l, ktree E (fun i => ev E (acct.leaf i)) l ((j / 2 ^ l ^^^ 1) * 2 ^ l)), fun _ => 0, acct.s⟩
def wit : EWit := ⟨⟨n0, fun l => (false, tree E l lay (2 ^ l)), o0.v, o0.rcm, o0.pk, o0.s⟩, ⟨n1, fun _ => (false, Z), o1.v, o1.rcm, o1.pk, o1.s⟩,
  0x4000000000000000 - 5, 0x4000000000000000 + 35, 0x4000000000000000, 0, 0, 1, mask 60, mask 61, mask 0, mask 0, 0, false, false, signer, (· + 1), 1, 1⟩
/-- the item of the cell, its list, the cut that keeps it, and the block's coin -/
def agg : Qy := ("agg", aggM [] (ev E d.Q))
def y : Dg := ev E agg
def lst : Qy := (nm 1, flat [y])
def cut : Qy := (nm 256, (ev E lst).l ++ [1, 0, 0, 0])
def blk : Qy := ("list", flat [y])
def gam : Qy := (nm 768, (ev E blk).l ++ (ev E cut).l ++ (flat [] ++ []))
def parts : List (List Qy) := [emptyQ :: n0.lamQ E :: treeQ E 4 lay 0, EQ E 2 d wit, tx.Q E P x, [agg, lst, cut, blk, gam]]
def L : List Rows.In := parts.flatten.flatMap fun q => ((H.prog q).calls g).map (·.1)
end

theorem facts : (∀ a ∈ L, (F a).a ≠ 0xBB67AE856A09E667#64 ∧ (F a).c ≠ 0 ∧ ∀ b ∈ L, (F a).a = (F b).a ∨ a.ct.c.toNat / 65536 % 65536 = 768 ∧ b.ct.c.toNat / 65536 % 65536 = 768 → a = b) ∧
    ∀ q ∈ parts.flatten, 0 < q.2.length + (dn q.1).isNone.toNat ∧ q.2.length ≤ 128 ∧ (q.2.length % 2 = 0 ∨ dn q.1 = none) := by decide +kernel
theorem cell : ERel E 2 d wit := by
  have c : ∀ j < 2, climb E pn (ev E (plQ (wit.row j).kd (wit.row j).uw)) (wit.row j).path 4 = (wit.row j).kr := by decide +kernel
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun j l => ⟨c j l, ?_⟩, ⟨rfl, fun j l => ?_⟩, ?_, ?_⟩
  rotate_left 15
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [.inl rfl, .inr rfl]
  · obtain rfl : j = 0 := by omega
    decide +kernel
  all_goals decide +kernel
theorem checks : (tx.cells ≠ [] ∧ tx.cells.length ≤ 32 ∧ tx.pub.natAbs < 2 ^ 51 ∧ 4 * tx.phi P x < 2 ^ 51) ∧
    (tx.h % 8 = 0 ∧ (∀ k, P.del k ≤ tx.h) ∧ tx.h + 11 ≤ x.length ∧ x.length ≤ tx.h + 64) ∧ (nfs tx.cells).Nodup := by decide +kernel

open Classical
def registry : Regy (Fin 2) := ⟨![.r1, .x 0], ![1, 2], fun _ => 1, fun _ => 1, ![.dig 0, .ct], {1}⟩
noncomputable abbrev c : Cfg := { cfg [] 2 with ψ := none }
noncomputable abbrev M : Modes (sig π) (Gt Unit) := H.modes (fun a b c _ => .ret (a, b, c)) (·.1) (fun _ => E.Vf) 1 4 fun _ => P
noncomputable def G : List (Gt Unit) := L.map fun z => ((z, g z), ())
def Has (B : Log Rows.In (Cell π)) : Prop := ∀ u ∈ G, prim π B u.1
def Is (B : Log Rows.In (Cell π)) (d : String) (m : List K) (y : Dg) : Prop := H.dom (d, m) ∧ (H.prog (d, m)).Runs (prim π B) (cvI y)
/-- the rules of the leaf, the list and the cut follow from the calls G -/
def Leaf (y : Dg) : Prop := ∀ h B Iss, (∀ e, B e → h e.1 = e.2) → Has B → c.Item (M.env h Iss) (M.Q h B) y
def List1 (S : List Dg) : Prop := S.length = 1 ∧ ∀ B, Has B → registry.Rel c (Is B) (fun _ _ => False) Leaf 0 S
def Node : Fin 2 → List Dg → Prop := ![List1, fun S => S.length = 3 ∧ ∀ B, Has B → registry.Rel c (Is B) (fun _ S => 1 < 2 ∧ List1 S) Leaf 1 S]
@[reducible] noncomputable def b : Build π 1024 Unit where
  N := nf fd fd_inj id Function.injective_id (fun _ _ => []) fun _ _ => .inl 0
  H := H
  c := c
  R := registry
  α := List Dg
  W := Unit
  p f := .send 12 fun m => let S := (List.range (2 * f + 1)).map (half (gd m)); if Node f S then .ret S else .rej
  st := id
  E _ _ _ := ()
  Valid f S _ := Node f S
  gates _ _ := G
  L := ⟨Empty, Unit, Unit, Unit, Unit, ⟨Unit, fun _ _ _ _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ => id, fun _ => id, id, nofun, nofun, id, nofun⟩,
    nofun, nofun, nofun, nofun, nofun⟩
  lst := nofun
  V _ := True
  nfm a b c _ := .ret (a, b, c)
  T := (·.1)
  Vf _ := E.Vf
  alg := 1
  depth := 4
  par _ := P
  D0 := ∅
noncomputable abbrev κ : FamilyFormats.Par := ⟨false, 63, {ivD 0}, 0⟩
@[reducible] noncomputable def l : KL κ (Gt Unit) := ⟨⟨Unit, fun _ => ivD 0, fun _ _ _ => rfl, fun _ => Finset.mem_singleton_self _, fun _ => 1, fun _ i => i, fun _ _ => 0, fun _ _ => 1⟩,
  Dg, Unit, fun _ => .send 1 fun a => if Leaf ⟨a 0, a 1, a 2, a 3⟩ then .ret ⟨a 0, a 1, a 2, a 3⟩ else .rej, fun _ _ _ => (), fun _ _ => True, fun _ y _ => Leaf y, fun _ _ => G, id, ∅⟩
def Nm (_ : Log Rows.In (Cell π)) (_ : Unit → Prop) (n : ℕ) (f : Fin 2) (S : List Dg) : Prop := registry.rank f < n ∧ Node f S
theorem has {B Iss} (n : (b.on l).sys.Fn B Iss) (i : ∀ u ∈ G, Iss u) : Has B := fun u m => n.iss u (i u m)
theorem fit : Fit H c registry.auto := ⟨⟨nm_ok (hd := []) (r := 2) _ _ (by omega), fun k => nm_ok (hd := []) (r := 2) _ _ (by rcases k with f | f | _ | _ <;> first | (fin_cases f <;> simp [Regy.shape, registry]) | simp)⟩,
    show dn "list" = none by decide, nm_ok (hd := []) (r := 2) _ _ (by omega), fun k m => by
      obtain ⟨f, a, rfl⟩ := Finset.mem_image.1 m; cases Finset.mem_singleton.1 a; simp [Regy.st, Regy.top, Regy.size, Regy.shape, registry]⟩
theorem rows {B Vt} (a : Has B) : ∀ f S, Node f S → registry.Rel c (Is B) (Nm B Vt (registry.rank f)) Leaf f S
  | 0, _, v => v.2 B a
  | 1, _, v => v.2 B a
theorem safe_if {A B C α ε p} {_ : Fintype B} [Decidable p] {Φ T} {a : α} (k : p → Φ T a) : (if p then .ret a else .rej : IOP A B C α).Safe ε Φ T := by
  split; exacts [k ‹_›, trivial]
theorem typed (f) : registry.WT f ∧ registry.WS f := by fin_cases f <;> simp [Regy.WT, Regy.WS, Regy.shape, Regy.size, registry]
theorem hyp (ε) : Build.HypM b l (fun _ _ => []) (fun _ => Leaf) (fun f _ => registry.rank f) Nm ε := by
  refine ⟨fun f _ => ?_, fun _ _ => ?_, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ f a _ n v i _ => ?_, fun h B Iss _ _ _ e n v i => ?_,
    fun f => (typed f).1, fun f => (typed f).2, fit⟩
  · exact safe_if (Φ := fun _ a => Node f a) id
  · exact safe_if (Φ := fun _ a => True → Leaf a) fun k _ => k
  · exact rows (has n i) f a v
  · exact v h B Iss e (has n i)

theorem is {B} (a : Has B) (i : Fin 4) (q) (m : q ∈ parts[i]) : Is B q.1 q.2 (ev E q) := by
  replace m : q ∈ parts.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem _, m⟩
  have : ∀ {α} (p : OP Rows.In Rows.Out α), ∀ e ∈ p.calls g, e = (e.1, g e.1) := fun p => by
    induction p with
    | ret => nofun
    | ask x k ih => exact List.forall_mem_cons.2 ⟨rfl, ih _⟩
  have k := facts.2 q m
  refine ⟨?_, OP.runs_of_calls g (H.prog q) fun e u => ?_⟩
  · show match dn q.1 with | none => q.2.length ≤ 128 * 2 ^ 32 | some _ => 0 < q.2.length ∧ q.2.length % 2 = 0 ∧ q.2.length / 2 ≤ 65536
    generalize dn q.1 = o at k; cases o <;> simp at k ⊢ <;> omega
  · rw [this _ e u]; exact a ((e.1, g e.1), ()) (List.mem_map.2 ⟨e.1, List.mem_flatMap.2 ⟨q, m, List.mem_map.2 ⟨e, u, rfl⟩⟩, rfl⟩)
theorem leaf : Leaf y := fun h B Iss e a => by
  have i := fun j q m => Build.Is.is (b := b) (Iss := Iss) e _ _ _ (is a j q m)
  have s := cell_same (H := (M.env h Iss).H) rfl rfl (fun q m => (i 1 q m).2.symm) cell
  exact ⟨[], _, rfl, i 3 agg (.head _), .inl ⟨d, wit, s.2, fun q m => (i 1 q (show q ∈ EQ E 2 d wit from s.1 ▸ m)).1, (i 1 _ (.head _)).2⟩⟩
theorem list1 : List1 [y] := ⟨rfl, fun _ _ => ⟨Z, [[y]], rfl, rfl, List.forall_mem_singleton.2 ⟨_, rfl, leaf⟩⟩⟩
noncomputable def prod : Dg := let u := c.fp (ev E gam) [y]; dg u.re u.im
theorem top : Node 1 [ev E gam, ev E cut, prod] := ⟨rfl, fun _ a => ⟨_, [[_, _]], rfl, rfl, List.forall_mem_singleton.2
  ⟨[y], _, _, _, ⟨by decide, list1⟩, rfl, is a 3 lst (.tail _ (.head _)), ⟨_, is a 3 cut (.tail _ (.tail _ (.head _))), φD_dg _ _⟩, rfl⟩⟩⟩

/-- the table: the cells of all calls in L -/
noncomputable def tab : Finset (Rows.In × Cell π) := (L.map fun z => ((BlakeCipher.own π z).1, h (BlakeCipher.own π z).1)).toFinset
theorem mem {e} (m : e ∈ tab) : ∃ z ∈ L, ((BlakeCipher.own π z).1, h (BlakeCipher.own π z).1) = e := List.mem_map.1 (List.mem_toFinset.1 m)
theorem hh : ∀ e ∈ tab, h e.1 = e.2 := fun _ m => by obtain ⟨_, _, rfl⟩ := mem m; rfl
theorem held : Has (· ∈ tab) := List.forall_mem_map.2 fun z m => ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem m), rfl, by
  show Rows.Out.mk _ _ = _; rw [F_own, g, Equiv.apply_symm_apply]⟩
theorem col : ¬ (sig π).Col (· ∈ tab) := fun ⟨_, _, m, m', n, _, e⟩ => by
  obtain ⟨z, a, rfl⟩ := mem m; obtain ⟨z', a', rfl⟩ := mem m'
  cases (facts.1 z a).2.2 z' a' (.inl (congrArg (·.a) ((F_own z).symm.trans (Eq.trans e (F_own z'))))); exact n rfl
theorem zero : ∀ e ∈ tab, ¬ Zero π e := fun _ m => by
  obtain ⟨z, a, rfl⟩ := mem m
  have := facts.1 z a; rw [← F_own] at this
  rintro (⟨-, e⟩ | ⟨-, e⟩)
  · exact this.2.1 (congrArg (·.c) e)
  · rcases Finset.mem_union.1 e with e | e <;> obtain ⟨i, -, e⟩ := Finset.mem_image.1 e
    exacts [this.2.1 ((congrArg (·.c) e).symm.trans rfl), this.1 ((congrArg (·.a) e).symm.trans rfl)]
theorem env (Iss) : M.env h Iss = E := by
  have : ∀ {α} (p : OP Rows.In Rows.Out α), (lift π p).run h = p.run g := fun p => by
    induction p with
    | ret => rfl
    | ask z k ih => simp only [lift, OP.run, h, F_own]; exact ih _
  have bd : ∀ {α β} (p : OP Rows.In Rows.Out α) (f : α → β), (p.bind fun a => .ret (f a)).run g = f (p.run g) := fun p f => by
    induction p with
    | ret => rfl
    | ask z k ih => exact ih _
  exact congrArg E.on (funext₂ fun d m => (this _).trans (bd _ _))
theorem extra : ∀ e ∈ tab, ¬ Extra π c registry.auto ((sig π).Reach (· ∈ tab) ((sig π).W e.1)) e := fun e m ⟨_, s, z, t, dn, p, tp, A, ms, r1, r2, _, _, n, _⟩ => by
  have Ft := fit
  have nh := fun e m k => zero e m (.inr k)
  have i := fun q m => Build.Is.is (b := b) (Iss := fun _ => True) hh _ _ _ (is held 3 q m)
  have rk : ∀ z, srt π (BlakeCipher.own π z).1.ct = .dig 768 → z.ct.c.toNat / 65536 % 65536 = 768 := fun z k => by
    have : ∀ t, srt π t = .dig 768 → t.c.toNat / 65536 % 65536 = 768 := fun t k => by
      unfold srt at k; simp only [gs] at k; split_ifs at k; exact Srt.dig.inj k
    have := this _ k
    unfold BlakeCipher.own at this; split_ifs at this; exacts [absurd this (show ¬ 0 / 65536 % 65536 = 768 by decide), this, this]
  obtain ⟨u, z', t', -, m', -, dn', s', -, hz, -⟩ := gam_is Ft nh (i gam (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  obtain ⟨v, a, rfl⟩ := mem m; obtain ⟨v', a', rfl⟩ := mem m'
  cases (facts.1 v a).2.2 v' a' (.inr ⟨rk _ s, rk _ s'⟩)
  cases show z :: t = z' :: t' from (links π).mode.uniq col ((links π).mode.mono (fun _ => Sig.Reach.mem) dn) dn'
  obtain ⟨f, k, rfl⟩ := Finset.mem_image.1 tp; cases Finset.mem_singleton.1 k
  cases flat_inj ((r1.mono fun _ => Sig.Reach.mem).uniq col (hz.1 ▸ list_is Ft (i blk (.tail _ (.tail _ (.tail _ (.head _)))))))
  cases (r2.mono fun _ => Sig.Reach.mem).uniq col (hz.2 ▸ cut_reads Ft nh 7 (.mid 1) _ [y]
    ⟨_, [[y]], i cut (.tail _ (.tail _ (.head _))), .cons ⟨by decide, _, [], i lst (.tail _ (.head _)), .nil, rfl⟩ .nil, rfl⟩)
  exact n (.refl _)
theorem fn : (b.on l).sys.Fn (· ∈ tab) (· ∈ G) :=
  ⟨⟨h, hh⟩, nofun, held, col, zero, fun _ _ m m' s => by rw [← hh _ m'] at *; rw [← hh _ m] at *; simp only [h] at s ⊢; rw [s]; rfl, extra⟩
theorem good (ε) : ¬ Build.RbPointer b l ε (tab.disjSum ∅) := by
  rw [Build.RbPointer, Finset.toLeft_disjSum, Finset.toRight_disjSum]
  rintro (((k | ⟨e, m, ⟨-, k⟩ | k | k⟩) | ⟨_, _, _, _, _, ⟨_, _, _, _, _, k, _⟩, _⟩) | k)
  · exact col k
  · revert k; generalize (b.on l).sys.t.sep e.1 = i; cases i
    · rintro ⟨_, _, k, _⟩; exact k
    · rintro ⟨_, _, _, _, _, -, k⟩; simp only [NF.norm] at k; split at k <;> exact k
  · exact zero e m k
  · exact extra e m k
  · cases k
  · exact Sig.not_rb_empty k

noncomputable def st (n : Nat) : Led := ⟨.replicate (n + 1) (root, Z), [n0.lam E], [], 100, 0, 0, []⟩
theorem inQ (i : Fin 4) : All (M.Q h (· ∈ tab)) parts[i] := fun q m => (Build.Is.is (b := b) (Iss := fun _ => True) hh _ _ _ (is held i q m)).1
theorem blocks {Γ Ev} : ∀ n < 8203, Accepted Γ E (M.Q h (· ∈ tab)) P Ev (st n)
  | 0, _ => .close (carry := 0) [(100, ev E (com2 E "cm" (n0.cmIn E) n0.srcm))] 0 lay Z .init (by decide) (by decide) (by decide) (by decide)
      (fun i => by unfold lay; split; exacts [.inl (.head _), .inr rfl]) (inQ 0)
  | n + 1, k => by
    have := Accepted.close (Γ := Γ) (Ev := Ev) (carry := 0) [] 0 lay Z (blocks n (by omega)) (by simp [st]; omega) (by decide) nofun (by simp [st, P])
      (fun i => by unfold lay; split; exacts [.inl (.head _), .inr rfl]) (List.forall_mem_cons.2 ⟨inQ 0 _ (.head _), fun q m => inQ 0 q (.tail _ (.tail _ m))⟩)
    rwa [st, List.replicate_succ']
/-- All hypotheses of fit_anchored, on a chain with one payment whose cell rests on an accepted cut, list and leaf. -/
theorem paid (ε) : let D := tab.disjSum (∅ : Finset (FamilyFormats.St × FamilyFormats.Cell κ)); let B := (· ∈ D.toLeft); let Vt := fun _ : Unit => True
    Build.HypM b l (fun _ _ => []) (fun _ => Leaf) (fun f _ => registry.rank f) Nm ε ∧ ¬ Build.RbPointer b l ε D ∧ (∀ e ∈ D.toLeft, h e.1 = e.2) ∧ (b.on l).sys.Fn B (· ∈ G) ∧
    (∀ k f S, Nm B Vt k f S → ∃ tr a, registry.rank f < k ∧ b.N.fmt.Acc B f (b.N.ver b.p f) [] tr a ∧ b.st a = S ∧ (b.Valid f a () → (∀ u ∈ b.gates f (), u ∈ G) ∧ ∀ v ∈ ([] : List Unit), Vt v)) ∧
    (∀ u, Leaf u → ∃ f tr a, l.N.fmt.Acc (· ∈ D.toRight) f (FamilyFormats.up (l.p f)) [] tr a ∧ l.Tru f a ∧ l.lst a = u ∧ (l.Valid f a () → ∀ u ∈ l.gates f (), u ∈ G)) ∧
    (∀ f S, Node f S → ∃ k, Nm B Vt k f S) ∧ Leaf y ∧ Node 0 [y] ∧ (b.on l).Vouch B Node (fun _ => False) y ∧
    ∃ s, (b.on l).Chain B Node Leaf h (· ∈ G) s ∧ s.acc = [(x, tx)] ∧ s.pool = 95 := by
  simp only [Finset.toLeft_disjSum]
  have v : ∀ Lf, (b.on l).Vouch (· ∈ tab) Node Lf y := fun _ => .block (κ := (1 : Fin 2)) (L := [y]) (kw := []) (Finset.mem_singleton_self _) (show 1 ≤ 2 ^ 24 by decide)
    (is held 3 blk (.tail _ (.tail _ (.tail _ (.head _))))) (is held 3 gam (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (φD_dg _ _) (.inl ⟨.inl rfl, rfl, top⟩) (.head _)
  refine ⟨hyp ε, good ε, hh, fn, fun k f S ⟨a, n⟩ => ⟨[.msg (S.map cvI)], S, a, .send ?_, rfl, fun _ => ⟨fun _ => id, nofun⟩⟩,
    fun u n => ⟨(), [.msg fun i => u.l.getD i 0], u, .send ?_, trivial, rfl, fun _ _ => id⟩, fun _ _ n => ⟨_, Nat.lt_succ_self _, n⟩, leaf, list1, v _, ?_⟩
  · have : (List.range (2 * f + 1)).map (half (gd (((S.map cvI).flatMap Rows.D.l).take 12))) = S := match f, S, n with
      | 0, [_], _ | 1, [_, _, _], _ => rfl
    simp only [NF.norm, this, if_pos n]; exact .ret
  · show Fmt.Acc _ _ _ (FamilyFormats.up (if Leaf u then .ret u else .rej)) _ _ _
    rw [if_pos n]; exact .ret
  · unfold Build.Chain; rw [show (b.on l).sys.m.env h _ = E from env _]
    exact ⟨_, .tx tx (blocks 8202 (by decide)) ⟨checks.1, checks.2.1, List.forall_mem_singleton.2 (.prem ⟨_, y, rfl, is held 3 agg (.head _), v _⟩), fun n => (n rfl).elim, inQ 2⟩
      checks.2.2 fun _ _ => .sem fun _ _ => List.not_mem_nil, rfl, by decide +kernel⟩
/-- so that chain has witnesses -/
theorem witnessed : ∃ s, (b.on l).sys.Wit h (· ∈ (tab.disjSum (∅ : Finset (FamilyFormats.St × FamilyFormats.Cell κ))).toLeft) (· ∈ G) s ∧ s.acc = [(x, tx)] :=
  have ⟨a1, a2, a3, a4, a5, a6, a7, _, _, _, s, a8, a9, _⟩ := paid (1 / 2 ^ 132)
  ⟨s, Build.fit_anchored a1 a2 a3 a4 a5 a6 a7 a8, a9⟩
#print axioms paid
#print axioms witnessed
end OneProof.Paid
