import SealedCellSteps.ExactSupply
/-! The ledger with one rule left out. Blake3Chain.lean shows that each variant loses. -/
namespace SealedCell
open TowerField Leaf
/-- S2, the range of an output, B, the test that a nullifier is new, and P's opening of rk -/
inductive Rule | none | member | range | balance | fresh | tie deriving DecidableEq
variable (E : Env) (P : Par) (Q : Qy → Prop) (A : Dg → Prop) (r : Rule)
structure StepX (rt nf cm : Dg) (A : Act) (u u' : K) : Prop where
  S1 : A.n.nf E = nf ∧ A.n.v.toNat < 2 ^ 51 ∧ A.n.amt.toNat < 2 ^ 51 ∧ if A.n.mode then A.n.v = 0 else A.n.amt.toNat ≤ A.n.v.toNat
  S2 : r = .member ∨ A.n.val = 0 ∨ climb E nt (A.n.lam E) A.path E.depth = rt
  O : cm = ev E (com2 E "cm" (cmM A.v' nf A.rcm' A.pk') A.s') ∧ (r = .range ∨ A.v'.toNat < 2 ^ 51)
  B : r = .balance ∨ (u'.toNat + A.v'.toNat) % 2 ^ 64 = (u.toNat + A.n.val) % 2 ^ 64
structure PRelX (x : Stmt) (w : PWit) : Prop where
  start : if x.first then w.u0 = 0x4000000000000000 - x.out ∧ x.lkIn = ev E (fgQ (ev E (cvQ E w.g1 w.s1)) (ev E (cvQ E w.g2 w.s2))) ∧
      w.g1.toNat ≤ w.a0.v'.toNat ∧ w.g2.toNat ≤ w.a0.v'.toNat else x.lkIn = ev E (cvQ E w.u0 w.sIn)
  act0 : StepX E r x.rt x.nf0 x.cm0 w.a0 w.u0 w.u1
  act1 : StepX E r x.rt x.nf1 x.cm1 w.a1 w.u1 w.u2
  rk : r = .tie ∨ x.rk = ev E (com2 E "rk" (w.a0.n.pol.l ++ w.a1.n.pol.l) w.srk)
  fin : if x.last then w.u2 = 0x4000000000000000 else x.lkOut = ev E (cvQ E w.u2 w.sOut)
/-- a run of the ledger, then one bare transaction that is checked without rule r -/
inductive Lax : Led → Prop
  | tx {s} (tx : Tx) : Reach E P Q A s → (tx.cells ≠ [] ∧ tx.cells.length ≤ 32 ∧ tx.pub.natAbs < 2 ^ 51 ∧ 4 * tx.phi P s.ctx < 2 ^ 51) →
      (tx.h % 8 = 0 ∧ (∀ k, P.del k ≤ tx.h) ∧ tx.h + 11 ≤ s.ctx.length ∧ s.ctx.length ≤ tx.h + 64) →
      (∀ d ∈ tx.ds P s.ctx, ∃ w, PRelX E r d w ∧ All Q (PQ E d w)) → A (ev E (tx.aQ E P s.ctx)) → (tx.j ≠ 0 → ∀ c ∈ tx.cells.head?, c.lk = ev E (tx.tokQ E P s.ctx)) → All Q (tx.Q E P s.ctx) →
      (nfs tx.cells).Nodup → (r = .fresh ∨ ∀ y ∈ nfs tx.cells, y ∉ s.filed) → Lax { s with
        leaves := s.leaves ++ (outQ (tx.rung P s.ctx) (cms tx.cells)).map (ev E), filed := s.filed ++ nfs tx.cells,
        pool := s.pool - (tx.out P s.ctx + tx.rung P s.ctx), ext := s.ext + tx.pub, fees := s.fees + (tx.phi P s.ctx + tx.rung P s.ctx), acc := s.acc ++ [(s.ctx, tx)] }
/-- the event form of inflation: distinct leaves, opened, with unfiled nullifiers, worth more than the pool -/
def Inflated (s : Led) : Prop := ∃ ns : List Note, (ns.map (·.lam E)).Nodup ∧ (∀ N ∈ ns, Opens E Q N ∧ N.lam E ∈ s.leaves ∧ N.nf E ∉ s.filed) ∧ s.pool < ((ns.map (·.val)).sum : Nat)
variable {E P Q A}
/-- with no rule left out, this is the ledger -/
theorem Lax.reach {s} (h : Lax E P Q A .none s) : Reach E P Q A s := by
  obtain ⟨t, r, c1, c2, p, a, k, q, n, f⟩ := h
  have s : ∀ {a b c d e f}, StepX E .none a b c d e f → Step E a b c d e f := fun s => ⟨s.S1, s.S2.resolve_left nofun, ⟨s.O.1, s.O.2.resolve_left nofun⟩, s.B.resolve_left nofun⟩
  exact .tx t r ⟨c1, c2, .inl ⟨fun d m => have ⟨w, x, y⟩ := p d m; .inl ⟨d, w, ⟨x.start, s x.act0, s x.act1, x.rk.resolve_left nofun, x.fin⟩, y, rfl⟩, a⟩, k, q⟩ n (f.resolve_left nofun)
/-- inflation gives a collision under one key, or a zero under st or td, among the evaluated inputs -/
theorem inflation {s} (r : Reach E P Q A s) (h : Inflated E Q s) :
    (∃ p q, Q p ∧ Q q ∧ p.1 = q.1 ∧ p.2 ≠ q.2 ∧ ev E p = ev E q) ∨ ∃ q, Q q ∧ (q.1 = "st" ∨ q.1 = "td") ∧ ev E q = Z :=
  (inj_or E Q).resolve_left fun J => have ⟨ns, a, b, c⟩ := h; absurd ((supply J r).solvent ns a b) (by omega)
end SealedCell
