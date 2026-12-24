import SealedCellSteps.MaskBinding
/-! Branch changes: verifier, alg, tree depth, fee unit, pin offsets, sighash and Ex may change with the height; H, T and the nf mask are fixed. The specification also fixes the pin offsets and Ex. A branch here has one alg. -/
namespace SealedCell
open TowerField Leaf
structure Br where
  Vf : Dg → Dg → (Nat → K) → Prop
  (alg depth : Nat)
  par : Par
def Env.at (E : Env) (b : Br) : Env := { E with Vf := b.Vf, alg := b.alg, depth := b.depth }
/-- as Reach; the anchor block h and the mining block have one branch -/
inductive ReachB (E : Env) (br : Nat → Br) (Q : Qy → Prop) (A : Nat → Dg → Prop) : Led → Prop
  | init : ReachB E br Q A {}
  | tx {s} (tx : Tx) {P} : ReachB E br Q A s → P = (br s.ctx.length).par → br tx.h = br s.ctx.length → tx.OK (E.at (br s.ctx.length)) P Q (A s.ctx.length) s.ctx →
      (nfs tx.cells).Nodup → (∀ y ∈ nfs tx.cells, y ∉ s.filed) → ReachB E br Q A { s with
        leaves := s.leaves ++ (outQ (tx.rung P s.ctx) (cms tx.cells)).map (ev E), filed := s.filed ++ nfs tx.cells,
        pool := s.pool - (tx.out P s.ctx + tx.rung P s.ctx), ext := s.ext + tx.pub, fees := s.fees + (tx.phi P s.ctx + tx.rung P s.ctx), acc := s.acc ++ [(s.ctx, tx)] }
  | openOnly {s} (xin xout : Nat) : ReachB E br Q A s → xout ≤ xin → ReachB E br Q A { s with ext := s.ext + xout - xin, fees := s.fees + xin - xout }
  | close {s} (mints : List (Nat × Dg)) (xout : Nat) (lay : Nat → Dg) (hash : Dg) {b} : ReachB E br Q A s → b = br s.ctx.length → s.ctx.length < 2 ^ 64 → mints.length ≤ 16 → (∀ m ∈ mints, m.1 < 2 ^ 51) →
      (xout : Int) + ((mints.map (·.1)).sum : Nat) ≤ b.par.subsidy s.ctx.length + s.fees →
      (∀ i, lay i ∈ s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E) ∨ lay i = ev E emptyQ) → All Q (emptyQ :: (mintQ s.ctx.length 0 mints ++ treeQ (E.at b) b.depth lay 0)) →
      ReachB E br Q A { s with
        ctx := s.ctx ++ [(tree (E.at b) b.depth lay 0, hash)], leaves := s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E),
        pool := s.pool + ((mints.map (·.1)).sum : Nat), ext := s.ext + xout, fees := 0 }
variable {E : Env} {br : Nat → Br} {Q : Qy → Prop} {A : Nat → Dg → Prop}
theorem Inj.at (J : Inj E Q) (b) : Inj (E.at b) Q := ⟨J.inj, J.nz⟩
theorem ReachB.inv (J : Inj E Q) {s} (r : ReachB E br Q A s) : (∃ ns, DI0 E Q s ns) ∧ (∀ h < s.ctx.length, Root (E.at (br h)) Q s.leaves (s.ctx.getD h (Z, Z)).1) ∧
    (s.filed.Nodup ∧ s.filed = s.acc.flatMap (nfs ·.2.cells)) ∧ (0 ≤ s.fees ∧ s.pool + s.ext + s.fees ≤ (((List.range s.ctx.length).map fun t => (br t).par.subsidy t).sum : Nat)) ∧
    ∀ a ∈ s.acc, a.1 <+: s.ctx ∧ a.2.OK (E.at (br a.1.length)) (br a.1.length).par Q (A a.1.length) a.1 := by
  induction r with
  | init => exact ⟨⟨[], rfl, by simp, rfl, by simp, by simp⟩, by simp⟩
  | openOnly _ _ _ _ ih => obtain ⟨⟨ns, I⟩, R, n, b, a⟩ := ih; exact ⟨⟨ns, I.filed, I.src, I.pool, I.tags, I.worth⟩, R, n, by simp only; omega, a⟩
  | @close s m x lay h _ _ e c1 c2 c3 c4 c5 q ih =>
    obtain ⟨⟨ns, I⟩, R, n, b, a⟩ := ih; subst e; simp only [All, List.forall_mem_cons, List.forall_mem_append] at q
    refine ⟨⟨ns, I.close J c1 c2 c3 q.2.1⟩, fun k l => ?_, n, ?_, fun u m => ⟨(a u m).1.trans (List.prefix_append _ _), (a u m).2⟩⟩
    · simp only [List.length_append, List.length_singleton] at l
      by_cases z : k < s.ctx.length
      · simpa [List.getD, List.getElem?_append_left z] using (R k z).up _
      · obtain rfl : k = s.ctx.length := by omega
        simp only [List.getD, List.getElem?_concat_length, Option.getD_some]; exact ⟨q.1, _, rfl, q.2.2, c5⟩
    · simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
  | @tx s t _ _ e eb o f1 f2 ih =>
    obtain ⟨⟨ns, I⟩, R, n, b, a⟩ := ih; subst e; have c2 := o.c2
    obtain ⟨ms, K⟩ := DI0.tx (x := 0) (y := 0) (z := []) (J.at _) (⟨I.filed, I.src, I.pool, I.tags, I.worth⟩ : DI0 (E.at _) Q s ns) o (eb ▸ R _ (by omega)) f1 f2
    exact ⟨⟨ms, K.filed, K.src, K.pool, K.tags, K.worth⟩, fun k m => (R k m).up _, ⟨List.nodup_append.2 ⟨n.1, f1, fun a m b k e => f2 b k (e ▸ m)⟩, by simp [n.2]⟩, by simp only [Tx.out]; omega,
      List.forall_mem_append.2 ⟨a, List.forall_mem_singleton.2 ⟨List.prefix_rfl, o⟩⟩⟩
theorem supplyB (J : Inj E Q) {s} (r : ReachB E br Q A s) : Exact E Q s ∧ s.pool + s.ext ≤ (((List.range s.ctx.length).map fun t => (br t).par.subsidy t).sum : Nat) :=
  have ⟨⟨_, I⟩, _, n, b, _⟩ := r.inv J; ⟨I.exact J n.1, by omega⟩
theorem coverB (J : Inj E Q) {s} (r : ReachB E br Q (fun t => ObjA (E.at (br t)) Q) s) : s.filed = s.acc.flatMap (nfs ·.2.cells) ∧
    ∀ a ∈ s.acc, a.1 <+: s.ctx ∧ ∃ L, Cover (E.at (br a.1.length)) (br a.1.length).par Q a.1 a.2 L :=
  have ⟨_, _, n, _, a⟩ := r.inv J; ⟨n.2, fun u m => ⟨(a u m).1, cover (J.at _) (a u m).2⟩⟩
theorem ReachB.acc {s} (r : ReachB E br Q A s) : ∀ a ∈ s.acc, ∀ q ∈ outQ (a.2.rung (br a.1.length).par a.1) (cms a.2.cells), ev E q ∈ s.leaves := by
  induction r with
  | init => simp
  | tx t _ e _ _ _ _ ih => subst e; exact List.forall_mem_append.2 ⟨fun a m q n => List.mem_append_left _ (ih a m q n), List.forall_mem_singleton.2 fun q n => List.mem_append_right _ (List.mem_map_of_mem n)⟩
  | openOnly _ _ _ _ ih => exact ih
  | close _ _ _ _ _ _ _ _ _ _ _ _ ih => exact fun a m q n => List.mem_append_left _ (ih a m q n)
theorem ktree_at (b) {f} : ∀ k o, ktree (E.at b) f k o = ktree E f k o ∧ ktreeQ (E.at b) f k o = ktreeQ E f k o
  | 0, _ => ⟨rfl, rfl⟩
  | k+1, _ => by simp only [ktree, ktreeQ, ktree_at b k]; exact ⟨rfl, trivial⟩
theorem Acct.at (a : Acct) {b : Br} (e : n64 b.alg = n64 E.alg) : a.pol (E.at b) = a.pol E ∧ a.qs (E.at b) = a.qs E := by
  have k := ktree_at (E := E) b (f := fun i => ev E (a.leaf i)) 4 0
  have m : polM (E.at b) a.t (a.kr (E.at b)) = polM E a.t (a.kr E) := by rw [polM, polM, ← e]; exact congrArg (_ ++ D.l ·) k.1
  exact ⟨by rw [Acct.pol, m]; rfl, by rw [Acct.qs, m]; exact congrArg (_ ++ · ++ _) k.2⟩
/-- one transaction, under the rules of any branch: a note of an account enrolled under E's algorithm needs an honest press -/
theorem theft_at (J : Inj E Q) {b : Br} {x N log att} {tx : Tx} {a : Acct} {leak : List Nat} (t : tx.OK (E.at b) b.par Q (ObjA (E.at b) Q) x) (o : Opens E Q N) (n : N.nf E ∈ nfs tx.cells)
    (e : N.pol = a.pol E) (q : All Q (a.qs E)) (l : leak.length < a.t.toNat) (H : ∀ j < a.n, j ∉ leak → Honest (E.at b) b.par Q log att (a.kd j) x tx) :
    ∃ M, ∃ p ∈ log, p.OK (E.at b) b.par Q ∧ p.On b.par x tx M ∧ (∃ i c, M.1.testBit i ∧ tx.cells[i]? = some c ∧ (N.nf E = c.nf0 ∨ N.nf E = c.nf1)) ∧
      (∃ j < a.n, j ∉ leak ∧ p.key = a.kd j) ∧ ∃ r ∈ p.refs, r.pol (E.at b) = a.pol E ∧ M.2.val ≤ r.kmax := by
  obtain ⟨L, C⟩ := cover (J.at b) t
  obtain ⟨c, mc, n'⟩ := List.mem_flatMap.1 n; obtain ⟨i, il, ec⟩ := List.getElem_of_mem mc; obtain ⟨M, mM, z⟩ := (C.cover i).1 il
  have ec : tx.cells[i]? = some c := by simp [il, ec]
  have n' : N.nf E = c.nf0 ∨ N.nf E = c.nf1 := by simpa using n'
  have g : n64 b.alg = n64 E.alg := by
    obtain ⟨_, _, _, _, _, a1, a2, -⟩ := (C.met M mM).2.2 i c z ec N o n'
    have q := q; simp only [All, Acct.qs, List.forall_mem_append] at q
    exact (List.cons.inj (J.com2 q.1.1 a1 (e.symm.trans a2))).1.symm
  obtain ⟨ep, eq⟩ := a.at (E := E) g
  obtain ⟨I, -, -, i3, i4⟩ := authority (J.at b) C mM z ec o n' (e.trans ep.symm) (eq ▸ q) H
  obtain ⟨j, jI, jl⟩ := i3 l; obtain ⟨p, p1, p2, p3, p4, p5⟩ := (i4 j jI).2 jl
  exact ⟨M, p, p1, p3, p4, ⟨i, c, z, ec, n'⟩, ⟨j, (i4 j jI).1, jl, p2⟩, ep ▸ p5⟩
/-- no_theft across branches. Presses, other signed digests and honesty are those of the branch at the height where each transaction is mined. -/
theorem no_theftB (J : Inj E Q) {s N} {log : Nat → List Press} {att : Nat → Dg → Prop} {a : Acct} {leak : List Nat} (r : ReachB E br Q (fun t => ObjA (E.at (br t)) Q) s) (o : Opens E Q N) (f : N.nf E ∈ s.filed)
    (e : N.pol = a.pol E) (q : All Q (a.qs E)) (l : leak.length < a.t.toNat)
    (H : ∀ u ∈ s.acc, ∀ j < a.n, j ∉ leak → Honest (E.at (br u.1.length)) (br u.1.length).par Q (log u.1.length) (att u.1.length) (a.kd j) u.1 u.2) :
    ∃ u ∈ s.acc, let b := br u.1.length; ∃ p ∈ log u.1.length, p.OK (E.at b) b.par Q ∧ p.eff = u.2.toEff ∧ (∃ i c, p.mask.testBit i ∧ u.2.cells[i]? = some c ∧ (N.nf E = c.nf0 ∨ N.nf E = c.nf1)) ∧
      (∃ j < a.n, j ∉ leak ∧ p.key = a.kd j) ∧ (∃ r ∈ p.refs, r.pol (E.at b) = a.pol E ∧ p.k.val ≤ r.kmax) ∧
      (s.ctx[p.eff.h - b.par.del p.k]?.map (·.2)) = some p.hash ∧ u.1.length ≤ (p.eff.h - b.par.del p.k) + b.par.del p.k + 64 := by
  obtain ⟨-, -, ⟨-, fl⟩, -, ac⟩ := r.inv J; rw [fl] at f
  obtain ⟨u, m, n⟩ := List.mem_flatMap.1 f; obtain ⟨⟨y, pre⟩, t⟩ := ac u m; obtain ⟨-, w3, w1, w2⟩ := t.c2
  obtain ⟨M, p, p1, p3, ⟨o1, o2, o3, o4⟩, c, k, p5⟩ := theft_at J t o n e q l (H u m)
  have hl : u.2.h - (br u.1.length).par.del M.2 < u.1.length := by omega
  refine ⟨u, m, p, p1, p3, o1, o3 ▸ c, k, o2 ▸ p5, ?_, by rw [o1]; show _ ≤ u.2.h - _ + _ + _; omega⟩
  rw [o4, o1, o2, ← pre, List.getElem?_append_left hl]; simp [List.getD, hl]
/-- cost across branches -/
theorem costB (J : Inj E Q) {s u M} {p : Press} (r : ReachB E br Q A s) (m : u ∈ s.acc) : let b := br u.1.length
    p.OK (E.at b) b.par Q → p.On b.par u.1 u.2 M → p.b = u.2.unit b.par u.1 →
    p.taken E Q u.2 - p.returned E b.par Q u.1 u.2 ≤ p.named + p.share + p.cap ∧ p.cap ≤ 3 * u.2.phi b.par u.1 ∧ p.share = p.sum (fun _ => 2 * u.2.unit b.par u.1) + on p.head ((3 + u.2.nX) * u.2.unit b.par u.1 : Nat) ∧
    ∀ i c, p.mask.testBit i → u.2.cells[i]? = some c → Lands (E.at b) Q s (p.o0 i) p.home c.nf0 (if i = 0 then u.2.rung b.par u.1 else 0) ∧ Lands (E.at b) Q s (p.o1 i) p.home c.nf1 0 := fun h o z =>
  have t := ((r.inv J).2.2.2.2 u m).2; have ⟨a, b, c⟩ := cost0 (J.at _) t h o z; ⟨a, b, c, fun _ _ => lands (J.at _) t (r.acc u m) h o⟩
/-- one branch is an instance -/
theorem Reach.toB {P A s} (r : Reach E P Q A s) : ReachB E (fun _ => ⟨E.Vf, E.alg, E.depth, P⟩) Q (fun _ => A) s := by
  induction r with
  | init => exact .init
  | tx t _ a b c ih => exact .tx t ih rfl rfl a b c
  | openOnly a b _ c ih => exact .openOnly a b ih c
  | close a b c d _ e f g h i j ih => exact .close a b c d ih rfl e f g h i j
end SealedCell
