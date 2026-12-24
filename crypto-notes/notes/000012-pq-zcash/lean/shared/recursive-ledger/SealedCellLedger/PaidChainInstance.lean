import TowerProofs.LedgerHandover
import SealedCellLedger.EndToEndCorollaries
/-! A chain with one payment by a 2-of-3 account, under a toy hash: the hypotheses of main, no_theft and Accepted.reach hold together. -/
set_option maxRecDepth 100000
namespace SealedCell.Paid
open TowerField Leaf TowerProofs

/-- a toy hash that ignores its key: cubes modulo 2^255 - 19 -/
def mix (l : List K) : Nat := l.foldl (fun a w => (a + w.toNat + 1) ^ 3 % (2 ^ 255 - 19)) 1
def dg (l : List K) : Dg := let n := mix l; ⟨n64 n, n64 (n / 2 ^ 64), n64 (n / 2 ^ 128), n64 (n / 2 ^ 192)⟩
def w (n : Nat) : Dg := ⟨n64 n, 0, 0, 0⟩
def mask (n : Nat) : Mask := (w n, Z, Z)
def E0 : Env := ⟨fun _ => dg, (·.1), fun a b c _ => (a, b, c), fun _ _ _ => True, 1, 4⟩
def P : Par := ⟨fun _ => 1, fun _ => 100, ![32, 1216, 8192], fun e => dg ((nfs e.cells ++ cms e.cells ++ e.cells.map (·.lk)).flatMap D.l ++ [n64 e.h, n64 e.xin, n64 e.xout]),
  fun k m h => dg (n64 k :: m.l ++ h.l), fun _ => mask 0⟩
def acct : Acct := ⟨2, 3, fun i => w (10 + i), fun i => w (20 + i), fun i => w (30 + i), mask 1, 2, w 2, mask 3⟩
/-- a minted note of value 100, and a dummy -/
def n0 : Note := ⟨acct.pol E0, acct.nk, w 4, w 5, w 6, 0, 100, 0, 0, true, acct.snk, mask 7, mask 8⟩
def n1 : Note := { n0 with rho := w 9, amt := 0, mode := false }
/-- change of 60 and a payment of 35; the fee is 5 -/
def o0 : Out := ⟨60, w 50, ev E0 (com2 E0 "pk" (n0.pkM E0) n0.sbl), mask 51, true, n0.bl, n0.sbl⟩
def o1 : Out := ⟨35, w 52, w 53, mask 54, false, Z, mask 0⟩
def cmOf (o : Out) (nf : Dg) : Dg := ev E0 (com2 E0 "cm" (cmM o.v nf o.rcm o.pk) o.s)
def gate : List Qy := [fgQ (ev E0 (cvQ E0 0 (mask 60))) (ev E0 (cvQ E0 0 (mask 61))), cvQ E0 0 (mask 60), cvQ E0 0 (mask 61)]
def tx : Tx := ⟨⟨[⟨n0.nf E0, n1.nf E0, cmOf o0 (n0.nf E0), cmOf o1 (n1.nf E0), Z, ev E0 gate[0]⟩], 8192, 0, 0, 0, [], 0⟩, 0, Z, Z⟩
def lay (i : Nat) : Dg := if i = 0 then n0.lam E0 else ev E0 emptyQ
def root : Dg := tree E0 4 lay 0
def x : Ctx := .replicate 8203 (root, Z)
def d : EStmt := (tx.ds P x)[0]
def signer (j : Nat) : Sg := ⟨true, j = 0, 2, acct.kr E0, acct.kd j, acct.uw j, fun l => (j.testBit l, ktree E0 (fun i => ev E0 (acct.leaf i)) l ((j / 2 ^ l ^^^ 1) * 2 ^ l)), fun _ => 0, acct.s⟩
def wit : EWit := ⟨⟨n0, fun l => (false, tree E0 l lay (2 ^ l)), o0.v, o0.rcm, o0.pk, o0.s⟩, ⟨n1, fun _ => (false, Z), o1.v, o1.rcm, o1.pk, o1.s⟩,
  0x4000000000000000 - 5, 0x4000000000000000 + 35, 0x4000000000000000, 0, 0, 1, mask 60, mask 61, mask 0, mask 0, 0, false, false, signer, (· + 1), 1, 1⟩
/-- key 0 is leaked and signs anything, key 1 signs this payment, key 2 signs nothing -/
def E : Env := { E0 with Vf := fun k m _ => k = acct.kd 0 ∨ k = acct.kd 1 ∧ m = ev E0 (wit.msgQ d) }
def agg : Qy := ("agg", (ev E d.Q).l)
def parts : List (List Qy) := [emptyQ :: n0.lamQ E :: treeQ E 4 lay 0, EQ E 2 d wit, tx.Q E P x, acct.qs E, [agg]]
def inputs : List (List K) := parts.flatten.map (·.2)
def Q (q : Qy) : Prop := q.2 ∈ inputs
theorem inQ (i : Fin 5) : All Q parts[i] := fun _ m => List.mem_map_of_mem (List.mem_flatten.2 ⟨_, List.getElem_mem _, m⟩)

theorem inj : Inj E Q :=
  have h : ∀ a ∈ inputs, (dg a).a ≠ 0 ∧ ∀ b ∈ inputs, (dg a).a = (dg b).a → a = b := by decide +kernel
  ⟨fun a b _ e => (h _ a).2 _ b (congrArg D.a e), fun a _ e => (h _ a).1 (congrArg D.a e)⟩

theorem cell : ERel E 2 d wit := by
  have c : ∀ j < 2, climb E pn (ev E (plQ (wit.row j).kd (wit.row j).uw)) (wit.row j).path 4 = (wit.row j).kr := by decide +kernel
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun j l => ⟨c j l, ?_⟩, ⟨rfl, fun j l => ?_⟩, ?_, ?_⟩
  rotate_left 15
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [.inl rfl, .inr ⟨rfl, rfl⟩]
  · obtain rfl : j = 0 := by omega
    decide +kernel
  all_goals decide +kernel
theorem obj : ObjE E Q 2 (ev E d.Q) := .inl ⟨d, wit, cell, inQ 1, rfl⟩

def st (n : Nat) : Led := ⟨.replicate (n + 1) (root, Z), [n0.lam E], [], 100, 0, 0, []⟩
theorem blocks : ∀ n < 8203, Reach E P Q 2 (st n)
  | 0, _ => .close (carry := 0) [(100, ev E (com2 E "cm" (n0.cmIn E) n0.srcm))] 0 lay Z .init (by decide) (by decide) (by decide) (by decide)
      (fun i => by unfold lay; split; exacts [.inl (.head _), .inr rfl]) (inQ 0)
  | n + 1, l => by
    have := Reach.close (carry := 0) [] 0 lay Z (blocks n (by omega)) (by simp [st]; omega) (by decide) nofun (by simp [st, P])
      (fun i => by unfold lay; split; exacts [.inl (.head _), .inr rfl]) (List.forall_mem_cons.2 ⟨inQ 0 _ (.head _), fun q m => inQ 0 q (.tail _ (.tail _ m))⟩)
    rwa [st, List.replicate_succ']
theorem checks : (tx.cells ≠ [] ∧ tx.cells.length ≤ 32 ∧ tx.pub.natAbs < 2 ^ 51 ∧ 4 * tx.phi P x < 2 ^ 51) ∧
    (tx.h % 8 = 0 ∧ (∀ k, P.del k ≤ tx.h) ∧ tx.h + 11 ≤ x.length ∧ x.length ≤ tx.h + 64) ∧ (nfs tx.cells).Nodup := by decide +kernel
theorem paid : ∃ s, Reach E P Q 2 s ∧ s.acc = [(x, tx)] ∧ s.filed = nfs tx.cells ∧ s.pool = 95 :=
  ⟨_, .tx tx (blocks 8202 (by decide)) ⟨checks.1, checks.2.1, List.forall_mem_singleton.2 obj, fun n => (n rfl).elim, inQ 2⟩ checks.2.2 fun _ _ => List.not_mem_nil, rfl, rfl, by decide +kernel⟩
/-- The hypotheses of main. -/
theorem ex : Inj E Q ∧ ∃ s, Reach E P Q 2 s ∧ s.acc = [(x, tx)] ∧ s.pool = 95 := have ⟨s, a, b, _, c⟩ := paid; ⟨inj, s, a, b, c⟩

def press : Press := ⟨acct.kd 1, [acct], tx.toEff, 0, Z, 1, 1, fun _ => n0, fun _ => n1, fun _ => o0, fun _ => o1, 0, 0, acct⟩
instance (q) : Decidable (Q q) := inferInstanceAs (Decidable (_ ∈ _))
theorem press_ok : press.OK E P Q := by
  have one : ∀ {i}, press.mask.testBit i → i = 0 := fun b => (Nat.testBit_one_eq_true_iff_self_eq_zero.1 b)
  refine ⟨by decide +kernel, fun i c b e => ?_, fun _ c e => ?_, by decide +kernel, ⟨.head _, fun i b => one b ▸ ⟨fun _ => ⟨rfl, by decide +kernel⟩, nofun⟩⟩, fun _ => by decide +kernel,
    ⟨_, .head _, 1, by decide, rfl⟩, List.forall_mem_singleton.2 (inQ 3)⟩
  · cases one b; cases e
    exact ⟨⟨by decide +kernel, rfl, _, .head _, rfl⟩, ⟨by decide +kernel, rfl, _, .head _, rfl⟩, ⟨by decide +kernel, rfl⟩, by decide +kernel, rfl⟩
  · cases e; exact ⟨mask 60, mask 61, by decide +kernel, rfl⟩
/-- The hypotheses of no_theft, for the minted note, with one member leaked. -/
theorem ex_theft : Inj E Q ∧ ∃ s, Reach E P Q 2 s ∧ Opens E Q n0 ∧ n0.nf E ∈ s.filed ∧ n0.pol = acct.pol E ∧ All Q (acct.qs E) ∧ [0].length < acct.t.toNat ∧
    ∀ u ∈ s.acc, ∀ j < acct.n, j ∉ [0] → Honest E P Q [press] (fun _ => False) (acct.kd j) u.1 u.2 := by
  obtain ⟨s, r, ac, fl, -⟩ := paid
  refine ⟨inj, s, r, by decide +kernel, fl ▸ .head _, rfl, inQ 3, by decide, ac ▸ List.forall_mem_singleton.2 fun j l n => ⟨fun m _ v => .inl ⟨_, .head _, ?_⟩,
    List.forall_mem_singleton.2 fun k e => ⟨?_, rfl, ?_⟩, fun _ => id⟩⟩
  · have k : ∀ j < 3, acct.kd j = acct.kd 0 → j ∈ [0] := by decide
    obtain ⟨a, rfl⟩ := v.resolve_left fun e => n (k j l e)
    exact ⟨a.symm, press_ok, by decide +kernel⟩
  all_goals revert k; decide +kernel

/-- one kind of digest, over a cell fact; nothing is assumed of hashed coins -/
def schema : Schema := ⟨fun _ => "agg", fun _ m => [.e (ofL m)], fun _ _ => True, 2⟩
theorem digest_true : (Fact.dig 0 (ev E agg)).True schema E Q := .dig (inQ 4 _ (.head _)) rfl (List.forall_mem_singleton.2 (.e obj))
/-- The hypotheses of Accepted.reach: a joiner accepts the payment on a digest that holds the cell fact. -/
theorem ex_accepted : let Ev := fun f => f = .dig 0 (ev E agg) ∨ f = .pure fun E Q => Reach E P Q 2 (st 8202)
    Inj E Q ∧ schema.Ax E Q ∧ (∀ f, Ev f → f.True schema E Q) ∧ ∃ s, Accepted schema E Q P Ev s ∧ s.acc = [(x, tx)] :=
  ⟨inj, trivial, by rintro _ (rfl | rfl); exacts [digest_true, .pure (blocks 8202 (by decide))], _, .tx tx (.join (.prem (.inr rfl)))
    ⟨checks.1, checks.2.1, List.forall_mem_singleton.2 (.unpack (.prem (.inl rfl)) (inQ 4 _ (.head _)) (.head _)), fun n => (n rfl).elim, inQ 2⟩
    checks.2.2 fun _ _ => .sem fun _ _ => List.not_mem_nil, rfl⟩
#print axioms ex
#print axioms ex_theft
#print axioms ex_accepted
end SealedCell.Paid
