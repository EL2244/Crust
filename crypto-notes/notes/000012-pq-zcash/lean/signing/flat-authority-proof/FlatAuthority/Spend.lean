import FlatAuthority.Complete
import SealedCellSteps.Liveness
/-! SealedCell.can_spend with a single flat proof, for a quorum of t <= r signers. -/
namespace SealedCell.Flat
open TowerField Leaf
variable {E : Env} {P : Par} {Q : Qy → Prop} {r : Nat}

/-- The member, path and signature of a signer. -/
def rowOf (g : Sg) : Row := ⟨g.kd, g.uw, g.path, g.sig⟩
theorem row_ok {g : Sg} {msg} (a : g.act) (q : All Q (g.Q E)) (c : climb E pn (ev E (plQ g.kd g.uw)) g.path 4 = g.kr) (v : E.Vf g.kd msg g.sig) :
    (rowOf g).OK E Q g.kr msg ∧ All Q (com2Q E "pol" (polM E g.t g.kr) g.spol) := by
  simp only [All, Sg.Q, a, if_true, List.forall_mem_append, List.forall_mem_singleton] at q
  exact ⟨⟨c, v, q.1.2, q.2⟩, q.1.1⟩

/-- The converse of Lemma I', at the root that a validator computes for a transaction. -/
theorem tx_obj {tx : Tx} {x} {G : List Group} (r16 : r ≤ 16) (ne : G ≠ []) (o : ∀ g ∈ G, g.OK E Q (tx.m P x) tx.rks)
    (d : G.Pairwise fun g g' => g'.mask &&& g.mask = 0) (n : (G.map Group.size).sum ≤ r)
    (u : (union G 0).toNat = 2 ^ tx.cells.length - 1) (q : All Q (tx.Q E P x)) : Obj E Q r (ev E (tx.aQ E P x)) := by
  simp only [All, Tx.Q, List.forall_mem_append, List.forall_mem_cons] at q
  obtain ⟨q1, q2, q3, q4, -⟩ := q.1.1.2
  have := complete_obj r16 ne o d n
  rw [u] at this
  exact this (List.forall_mem_cons.2 ⟨q1, List.forall_mem_cons.2 ⟨q2, List.forall_mem_cons.2 ⟨q4, List.forall_mem_singleton.2 q3⟩⟩⟩)

/-- Every hash input of P, of A and of the validator for the request s. -/
def spendQ (E : Env) (P : Par) (s : Spend) (x : Ctx) : List Qy :=
  PQ E (s.d E P x) (s.w E P x) ++ [msgQ ((s.tx E P x).m P x s.k) 1] ++ com2Q E "rk" ((s.a.pol E).l ++ (s.a.pol E).l) Spend.z ++
    ((s.j :: s.I).flatMap fun i => (s.sg E (s.msg E P x) i true).Q E) ++ (s.tx E P x).Q E P x

theorem one_cell (s : Spend) {x} (q : All Q (spendQ E P s x)) (r16 : r ≤ 16) (n : s.a.n ≤ 16) (t : s.a.t.toNat ≤ r)
    (I1 : s.I.length + 1 = s.a.t.toNat) (I2 : (s.j :: s.I).Pairwise (· < ·))
    (sign : ∀ i ∈ s.j :: s.I, i < s.a.n ∧ E.Vf (s.a.kd i) (s.msg E P x) (s.sign i (s.msg E P x)))
    (p : s.N.pol = s.a.pol E ∧ s.D.pol = s.a.pol E) : Obj E Q r (ev E ((s.tx E P x).aQ E P x)) := by
  simp only [All, spendQ, List.forall_mem_append, List.forall_mem_singleton] at q
  obtain ⟨⟨⟨⟨-, qm⟩, qr⟩, qs⟩, qt⟩ := q
  have row := fun i (m : i ∈ s.j :: s.I) => Spend.row (E := E) (msg := s.msg E P x) true n (sign i m).1
  have ok := fun i (m : i ∈ s.j :: s.I) => row_ok (Q := Q) (g := s.sg E (s.msg E P x) i true) rfl
    (fun y z => qs y (List.mem_flatMap.2 ⟨i, m, z⟩)) (row i m).2 (sign i m).2
  exact tx_obj (G := [⟨1, s.k, [⟨s.a.t, s.a.kr E, s.a.s, (s.j :: s.I).map fun i => rowOf (s.sg E (s.msg E P x) i true)⟩]⟩]) r16 (by simp)
    (List.forall_mem_singleton.2 ⟨show 1 < 2 ^ 32 by omega, by simp, qm,
      List.forall_mem_singleton.2 ⟨by simpa using I1, by simp,
        List.pairwise_map.2 (I2.imp_of_mem fun {a b} u v l => by
          have x := (row a u).1; have y := (row b v).1
          simp only [rowOf]; omega),
        fun a m => have ⟨i, u, e⟩ := List.mem_map.1 m; e ▸ (ok i u).1, (ok _ (.head _)).2⟩, fun i b => by
        obtain rfl : i = 0 := by have := bit_lt (n := 1) (m := 1) (by omega) b; omega
        exact ⟨_, .head _, _, .head _, Spend.z,
          show ev E (com2 E "rk" (s.N.pol.l ++ s.D.pol.l) Spend.z) = _ by rw [p.1, p.2]; rfl, qr⟩⟩)
    (by simp) (by simpa [Group.size, I1] using t) (by simp [union, Spend.tx]) qt

/-- N is under root(h), unspent and worth the fee, D is a fresh dummy, and t <= r members sign. Then the ledger accepts
the base design's transaction for this request, on any set of hash inputs that holds those of the run so far and spendQ. -/
theorem can_spend {s} (R : Reach E P Q (Obj E Q r) s) (u : Spend) (q : All Q (spendQ E P u s.ctx))
    (r16 : r ≤ 16) (n : u.a.n ≤ 16) (t : u.a.t.toNat ≤ r) (I1 : u.I.length + 1 = u.a.t.toNat) (I2 : (u.j :: u.I).Pairwise (· < ·))
    (sign : ∀ i ∈ u.j :: u.I, i < u.a.n ∧ E.Vf (u.a.kd i) (u.msg E P s.ctx) (u.sign i (u.msg E P s.ctx)))
    (c2 : u.h % 8 = 0 ∧ (∀ k, P.del k ≤ u.h) ∧ u.h + 11 ≤ s.ctx.length ∧ s.ctx.length ≤ u.h + 64) (b : 20 * P.b s.ctx.length < 2 ^ 51)
    (rt : climb E nt (u.N.lam E) u.path E.depth = (s.ctx.getD u.h (Z, Z)).1) (p : u.N.pol = u.a.pol E ∧ u.D.pol = u.a.pol E)
    (d : u.D.v = 0 ∧ u.D.amt = 0 ∧ u.D.mode = false)
    (v : u.N.v.toNat < 2 ^ 51 ∧ u.N.amt.toNat < 2 ^ 51 ∧ if u.N.mode then u.N.v = 0 else u.N.amt.toNat ≤ u.N.v.toNat) (fee : 5 * P.b s.ctx.length ≤ u.N.val)
    (new : u.N.nf E ∉ s.filed ∧ u.D.nf E ∉ s.filed ∧ u.N.nf E ≠ u.D.nf E) :
    ∃ s', Reach E P Q (Obj E Q r) s' ∧ s'.acc = s.acc ++ [(s.ctx, u.tx E P s.ctx)] := by
  have vl : u.N.val < 2 ^ 51 := by unfold Note.val; split <;> omega
  have ph : (u.tx E P s.ctx).phi P s.ctx = 5 * P.b s.ctx.length := congrArg (5 * ·) (Nat.mul_one _)
  have ou : (u.tx E P s.ctx).out P s.ctx = (5 * P.b s.ctx.length : Nat) := ph ▸ Int.zero_add _
  have u0 := a2 (o := (u.tx E P s.ctx).out P s.ctx) (by omega)
  have ev' : (u.v P s.ctx).toNat = _ := nn (by omega)
  have tp : (0x4000000000000000 : K).toNat = 2 ^ 62 := by decide
  have B : (0x4000000000000000 : K).toNat + (u.v P s.ctx).toNat = ((0x4000000000000000 : K) - .ofInt 64 ((u.tx E P s.ctx).out P s.ctx)).toNat + u.N.val := by omega
  have W : PRel E (u.d E P s.ctx) (u.w E P s.ctx) := ⟨(if_pos rfl).mpr ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩,
    ⟨⟨rfl, v⟩, .inr rt, ⟨rfl, show (u.v P s.ctx).toNat < _ by omega⟩, congrArg (· % 2 ^ 64) B⟩,
    ⟨⟨rfl, by simp [Spend.w, d]⟩, .inl (by simp [Spend.w, Note.val, d]), ⟨rfl, show (0 : K).toNat < _ by decide⟩, by simp [Spend.w, Note.val, d]⟩, rfl, (if_pos rfl).mpr rfl⟩
  have o := one_cell u q r16 n t I1 I2 sign p
  simp only [All, spendQ, List.forall_mem_append] at q
  exact ⟨_, .tx (u.tx E P s.ctx) R ⟨⟨nofun, show 1 ≤ 32 by omega, show 0 < _ by omega, by omega⟩, c2,
    .inl ⟨List.forall_mem_singleton.2 (.inl ⟨_, _, W, q.1.1.1.1, rfl⟩), o⟩, fun c => absurd rfl c, q.2⟩
    (by simp [Spend.tx, nfs, new]) (by simp [Spend.tx, nfs, new]), rfl⟩
end SealedCell.Flat
#print axioms SealedCell.Flat.complete_obj
#print axioms SealedCell.Flat.complete_empty
#print axioms SealedCell.Flat.can_spend
