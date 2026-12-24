import SealedCellLedger.SelfAuthorisedCell
/-! Consensus on digests, native nullifier set. -/
namespace SealedCell
open TowerField Leaf
/-- rk: a nonce that rules read only through the sighash -/
structure Cl where (nf0 nf1 cm0 cm1 rk lk : Dg) deriving Inhabited
/-- the signed body -/
structure Eff where
  cells : List Cl
  (h xin xout nX : Nat)
  rest : List K
  /-- signed fee exponent -/
  e : Nat
structure Tx extends Eff where
  j : Fin 3
  (seed sib : Dg)
structure Par where
  /-- fee unit of the branch of height t -/
  b : Nat → Nat
  subsidy : Nat → Nat
  /-- pin offsets: 32, 1216, 8192 -/
  del : Fin 3 → Nat
  /-- sighash, m_k = mp k m (block hash), Ex of a gate seed: any functions -/
  sh : Eff → Dg
  mp : Fin 3 → Dg → Dg → Dg
  exg : Dg → Mask
/-- per height: (root of the note tree, block hash) -/
abbrev Ctx := List (Dg × Dg)
def nfs (l : List Cl) : List Dg := l.flatMap fun c => [c.nf0, c.nf1]
def cms (l : List Cl) : List Dg := l.flatMap fun c => [c.cm0, c.cm1]
def stmt (rt : Dg) (out : K) (m : Fin 3 → Dg) (i : Nat) (c : Cl) (l : List Cl) : EStmt :=
  ⟨i == 0, l.isEmpty, n64 (2 ^ i), if i = 0 then out else 0, rt, c.nf0, c.nf1, c.cm0, c.cm1, c.lk, (l.head?.map (·.lk)).getD Z, m⟩
def stmts (rt : Dg) (out : K) (m : Fin 3 → Dg) : Nat → List Cl → List EStmt
  | _, [] => []
  | i, c :: l => stmt rt out m i c l :: stmts rt out m (i + 1) l
variable (E : Env) (P : Par)
namespace Tx
variable (tx : Tx) (x : Ctx)
def pub : Int := (tx.xout : Int) - tx.xin
def unit : Nat := P.b x.length * 2 ^ tx.e
def phi : Nat := (4 * tx.cells.length + 1 + tx.nX) * tx.unit P x
def out : Int := tx.pub + tx.phi P x
def rung : Nat := (2 ^ tx.j.val - 1) * tx.phi P x
def m (k : Fin 3) : Dg := P.mp k (P.sh tx.toEff) (x.getD (tx.h - P.del k) (Z, Z)).2
def ds : List EStmt := stmts (x.getD tx.h (Z, Z)).1 (.ofInt 64 (tx.out P x)) (tx.m P x) 0 tx.cells
def gQ : Qy := cvQ E (n64 (tx.rung P x)) (P.exg tx.seed)
def tokQ : Qy := if tx.j = 1 then fgQ (ev E (tx.gQ E P x)) tx.sib else fgQ tx.sib (ev E (tx.gQ E P x))
end Tx
def outQ (amt : Nat) : List Dg → List Qy
  | [] => []
  | c :: l => leafQ c 0 (n64 amt) 0 0 :: l.map (leafQ · 0 0 0 0)
def mintQ (t : Nat) : Nat → List (Nat × Dg) → List Qy
  | _, [] => []
  | j, (mu, c) :: l => leafQ c 1 (n64 mu) (n64 t) (n64 j) :: mintQ t (j + 1) l
def emptyQ : Qy := ("leaf", [])
def tree : Nat → (Nat → Dg) → Nat → Dg
  | 0, f, o => f o
  | k+1, f, o => ev E ("nt", (tree k f o).l ++ (tree k f (o + 2 ^ k)).l)
def treeQ : Nat → (Nat → Dg) → Nat → List Qy
  | 0, _, _ => []
  | k+1, f, o => ("nt", (tree E k f o).l ++ (tree E k f (o + 2 ^ k)).l) :: (treeQ k f o ++ treeQ k f (o + 2 ^ k))
def Tx.Q (tx : Tx) (x : Ctx) : List Qy := (tx.ds P x).map (·.Q) ++
  (if tx.j = 0 then [] else [tx.tokQ E P x, tx.gQ E P x]) ++ outQ (tx.rung P x) (cms tx.cells)
/-- the checks c1, c2, c3, tok at height x.length; the pool test is not assumed. -/
structure Tx.OK (Q : Qy → Prop) (A : Nat) (x : Ctx) (tx : Tx) : Prop where
  c1 : tx.cells ≠ [] ∧ tx.cells.length ≤ 32 ∧ tx.pub.natAbs < 2 ^ 51 ∧ 4 * tx.phi P x < 2 ^ 51
  c2 : tx.h % 8 = 0 ∧ (∀ k, P.del k ≤ tx.h) ∧ tx.h + 11 ≤ x.length ∧ x.length ≤ tx.h + 64
  /-- A = the number r of signer rows -/
  c3 : ∀ d ∈ tx.ds P x, ObjE E Q A (ev E d.Q)
  tok : tx.j ≠ 0 → ∀ c ∈ tx.cells.head?, c.lk = ev E (tx.tokQ E P x)
  q : All Q (tx.Q E P x)
structure Led where
  ctx : Ctx := []
  (leaves filed : List Dg := [])
  (pool ext fees : Int := 0)
  /-- accepted transactions with the chain below their block -/
  acc : List (Ctx × Tx) := []
inductive Reach (Q : Qy → Prop) (A : Nat) : Led → Prop
  | init : Reach Q A {}
  | tx {s} (tx : Tx) : Reach Q A s → tx.OK E P Q A s.ctx → (nfs tx.cells).Nodup → (∀ y ∈ nfs tx.cells, y ∉ s.filed) →
      Reach Q A { s with
        leaves := s.leaves ++ (outQ (tx.rung P s.ctx) (cms tx.cells)).map (ev E), filed := s.filed ++ nfs tx.cells,
        pool := s.pool - (tx.out P s.ctx + tx.rung P s.ctx), ext := s.ext + tx.pub, fees := s.fees + (tx.phi P s.ctx + tx.rung P s.ctx), acc := s.acc ++ [(s.ctx, tx)] }
  | openOnly {s} (xin xout : Nat) : Reach Q A s → xout ≤ xin → Reach Q A { s with ext := s.ext + xout - xin, fees := s.fees + xin - xout }
  /-- coinbase and end of block; lay = any placement of leaves and empties; the block hash is free; carry = fees left to later blocks -/
  | close {s} {carry : Nat} (mints : List (Nat × Dg)) (xout : Nat) (lay : Nat → Dg) (hash : Dg) : Reach Q A s → s.ctx.length < 2 ^ 64 → mints.length ≤ 16 → (∀ m ∈ mints, m.1 < 2 ^ 51) →
      (xout : Int) + ((mints.map (·.1)).sum : Nat) + carry ≤ P.subsidy s.ctx.length + s.fees →
      (∀ i, lay i ∈ s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E) ∨ lay i = ev E emptyQ) → All Q (emptyQ :: (mintQ s.ctx.length 0 mints ++ treeQ E E.depth lay 0)) →
      Reach Q A { s with
        ctx := s.ctx ++ [(tree E E.depth lay 0, hash)], leaves := s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E),
        pool := s.pool + ((mints.map (·.1)).sum : Nat), ext := s.ext + xout, fees := carry }
variable {E P} {Q : Qy → Prop} {A : Nat}
theorem stmts_pos {rt out m} : ∀ i cs, i + List.length cs ≤ 32 → ∀ d ∈ stmts rt out m i cs, d.pos.toNat < 2 ^ 32
  | _, [], _ => by simp [stmts]
  | i, c :: l, h => List.forall_mem_cons.2 ⟨by
      have := Nat.pow_lt_pow_right (a := 2) (m := i) (n := 32) (by omega) (by simp at h; omega)
      show (n64 _).toNat < _; rw [nn (by omega)]; exact this, stmts_pos _ l (by simp at h; omega)⟩
theorem stmts_mem {rt out m} : ∀ i cs t c, cs[t]? = some c → stmt rt out m (i + t) c (List.drop (t + 1) cs) ∈ stmts rt out m i cs
  | _, [], _, _, h => by simp at h
  | i, _ :: l, 0, c, h => by cases h; exact .head _
  | i, _ :: l, t + 1, c, h => .tail _ (by have := stmts_mem (rt := rt) (out := out) (m := m) (i + 1) l t c h; rwa [Nat.add_assoc, Nat.add_comm 1] at this)
/-- every fact of an accepted transaction has a witness on the validator's own arguments -/
theorem Tx.OK.facts (J : Inj E Q) {x tx} (h : Tx.OK E P Q A x tx) : ∀ d ∈ tx.ds P x, ∃ w, ERel E A d w ∧ All Q (EQ E A d w) := fun d m =>
  (h.c3 d m).inv J (stmts_pos _ _ (by have := h.c1.2.1; omega) d m) (h.q _ (by simp only [Tx.Q, List.mem_append]; exact .inl (.inl (List.mem_map_of_mem m))))
theorem Reach.nodup {s} (r : Reach E P Q A s) : s.filed.Nodup ∧ s.filed = s.acc.flatMap (nfs ·.2.cells) := by
  induction r with
  | init => exact ⟨.nil, rfl⟩
  | tx t _ _ n f ih => exact ⟨List.nodup_append.2 ⟨ih.1, n, fun a m b n e => f b n (e ▸ m)⟩, by simp [ih.2]⟩
  | openOnly _ _ _ _ ih => exact ih
  | close _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
theorem Reach.acc {s} (r : Reach E P Q A s) : ∀ a ∈ s.acc, a.1 <+: s.ctx ∧ Tx.OK E P Q A a.1 a.2 ∧ ∀ q ∈ outQ (a.2.rung P a.1) (cms a.2.cells), ev E q ∈ s.leaves := by
  induction r with
  | init => simp
  | tx t _ o _ _ ih => exact List.forall_mem_append.2 ⟨fun a m => ⟨(ih a m).1, (ih a m).2.1, fun q n => List.mem_append_left _ ((ih a m).2.2 q n)⟩,
      List.forall_mem_singleton.2 ⟨List.prefix_rfl, o, fun q n => List.mem_append_right _ (List.mem_map_of_mem n)⟩⟩
  | openOnly _ _ _ _ ih => exact ih
  | close _ _ _ _ _ _ _ _ _ _ _ ih => exact fun a m => ⟨(ih a m).1.trans (List.prefix_append _ _), (ih a m).2.1, fun q n => List.mem_append_left _ ((ih a m).2.2 q n)⟩
theorem Reach.books {s} (r : Reach E P Q A s) : 0 ≤ s.fees ∧ s.pool + s.ext + s.fees ≤ (((List.range s.ctx.length).map P.subsidy).sum : Nat) := by
  induction r with
  | init => simp
  | tx t _ _ _ _ ih => simp only [Tx.out]; omega
  | openOnly _ _ _ _ ih => simp only; omega
  | close _ _ _ _ _ _ _ _ c _ _ ih => simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
end SealedCell
