import CellSpec.TransactionBalance
/-! The cell relation has witnesses, on the real hashes and for every parameter set. A 2-of-n account spends a note of 1,000 in two cells:
outputs of 600 and 300, and 100 to the transparent pool. One key signs in each cell, so the quorum crosses the link.
All keys, masks, salts, paths and the sighash are arbitrary. The digests are named and never evaluated. -/
namespace Cell.Honest
open TowerField Leaf
/-- a key, its upgrade word and a signature -/
structure Signer where
  (ak uw : Dg)
  sig : Nat → K
/-- b gives the account's secrets, the note's path and the upper siblings of the key tree; rho gives the predecessors -/
structure Plan where
  b : Act
  rho : Nat → Dg
  (k0 k1 fill : Signer)
  (sh fillMsg : Dg)
  salt : Mask
variable (P : Par) (q : Plan)
def sc : Scope := ⟨0, 3, 72, 32⟩
def msg : Dg := H P "msg" (q.sh.l ++ sc.l)
def leafOf (k : Signer) : Dg := H P "pl" (k.ak.l ++ k.uw.l)
/-- k signs at leaf 0 or 1, beside k' -/
def signs (A : Act) (k k' : Signer) (right : Bool) : Act :=
  { A with act := true, ak := k.ak, uw := k.uw, sig := k.sig, msg := msg P q, bit := fun l => l == 0 && right, sib := fun l => if l = 0 then leafOf P k' else q.b.sib l }
def kr : Dg := H P "pn3" ((H P "pn2" ((H P "pn1" ((H P "pn0" ((leafOf P q.k0).l ++ (leafOf P q.k1).l)).l ++ (q.b.sib 1).l)).l ++ (q.b.sib 2).l)).l ++ (q.b.sib 3).l)
def pol : Dg := H P "pol" ([n64 P.alg, 2] ++ (kr P q).l)
def idle (a : Nat) (v v' : K) : Act :=
  { q.b with t := 2, kr := kr P q, v, rho := q.rho a, mode := false, amt := 0, v', sc, sw := a == 0, act := false, ak := q.fill.ak, sig := q.fill.sig, msg := q.fillMsg }
def A : Nat → Act
  | 0 => signs P q (idle P q 0 1000 600) q.k0 q.k1 false
  | 2 => signs P q (idle P q 2 0 300) q.k1 q.k0 true
  | a => idle P q a 0 0
def root : Dg := node P ((A P q 0).lam P) q.b.path P.depth
def st : Nat → State
  | 0 => closed (2 ^ 62 - 100)
  | 1 | 2 => ⟨2 ^ 62 + 300, true, sc, pol P q, 1, 1⟩
  | 3 => ⟨2 ^ 62, true, sc, pol P q, 0, 2⟩
  | _ => closed (2 ^ 62)
def nf (a : Nat) : Dg := (A P q a).nf P
def cm (a : Nat) : Dg := cmOf P (A P q a).v' (nf P q a) (A P q a).rcm' (A P q a).srcm' (A P q a).pk'
def lk : Dg := link P q.salt (st P q 2)
def x (i : Nat) : Stmt K := ⟨n64 P.kind, n64 i, 2, 8, 32, 100, root P q, q.sh, nf P q (2 * i), nf P q (2 * i + 1), cm P q (2 * i), cm P q (2 * i + 1),
  if i = 0 then Z else lk P q, if i = 0 then lk P q else Z, 0, 0⟩
def u (i : Nat) : Wit := ⟨st P q (2 * i), st P q (2 * i + 1), st P q (2 * i + 2), A P q (2 * i), A P q (2 * i + 1), q.salt, q.salt, Z, Z⟩
variable {P q} {Vf : Dg → Dg → (Nat → K) → Prop}
/-- two signatures on the message of the range, and a filler -/
def Signed (P : Par) (q : Plan) (Vf : Dg → Dg → (Nat → K) → Prop) : Prop :=
  Vf q.k0.ak (msg P q) q.k0.sig ∧ Vf q.k1.ak (msg P q) q.k1.sig ∧ Vf q.fill.ak q.fillMsg q.fill.sig
/-- the verifier that accepts these three triples and nothing else -/
theorem signed_exact : Signed P q fun a m σ => (a, m, σ) ∈ [(q.k0.ak, msg P q, q.k0.sig), (q.k1.ak, msg P q, q.k1.sig), (q.fill.ak, q.fillMsg, q.fill.sig)] := by simp [Signed]
theorem pol_eq : ∀ a < 4, (A P q a).pol P = pol P q
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
theorem key0 : (A P q 0).knode P 4 = kr P q := rfl
theorem key2 : (A P q 2).knode P 4 = kr P q := rfl
theorem step (s : Signed P q Vf) (i a) (ha : a < 4) : Step P Vf (x P q i) a (nf P q a) (cm P q a) (A P q a) (st P q a) (st P q (a + 1)) := by
  have m : a = 0 → Member P P.depth ((A P q a).lam P) (A P q a).path (x P q i).root := by rintro rfl; rfl
  have k : (A P q a).act → (A P q a).knode P 4 = (A P q a).kr := by interval_cases a; exacts [fun _ => key0, nofun, fun _ => key2, nofun]
  refine ⟨⟨?_, ?_, rfl, ?_⟩, (em (a = 0)).elim (fun z => .inr (m z)) fun z => .inl ?_, ⟨rfl, ?_⟩, ?_, ?_, ⟨?_, fun c => ⟨?_, ?_, k c, ?_⟩⟩, ?_, ?_⟩ <;> (try rw [pol_eq a ha]) <;> clear m k <;>
    interval_cases a <;> simp_all [Signed, A, signs, idle, st, sc, x, msg, scOf, need1, need2, last1, last2, closed, Act.val, Act.idx, Scope.ok]
theorem rel (s : Signed P q Vf) : ∀ i < 2, Rel P Vf (x P q i) (u P q i)
  | 0, _ => ⟨by simp [x], by simp [x, u, st, closed], step s 0 0 (by omega), step s 0 1 (by omega), by simp [x, u, lk]⟩
  | 1, _ => ⟨by simp [x], by simp [x, u, lk, st, sc, State.ok, Scope.ok], step s 1 2 (by omega), step s 1 3 (by omega), by simp [x, u, st, closed]⟩
theorem words (d : Dg) (c : K) : let y := (([1] ++ d.l ++ [c]).getD · 0); (⟨y 1, y 2, y 3, y 4⟩ : Dg) = d := rfl
/-- Each cell is accepted under the digest of its statement. -/
theorem accept (s : Signed P q Vf) (i) (hi : i < 2) : Accept P Vf (([1] ++ (Hstmt P (x P q i).l).l ++ [n64 P.id]).getD · 0) (x P q i) (u P q i) :=
  ⟨rel s i hi, .inl (words ..), rfl, rfl, rfl⟩
/-- The hypotheses of cells_run hold, and its collision case does not occur. -/
theorem run (s : Signed P q Vf) : ∃ nf cm, Run P Vf 4 (x P q 0) nf cm (actOf (u P q)) (stOf (u P q)) := by
  refine ⟨_, _, (cells_run 2 (by omega) (x P q) (u P q) (fun i hi => ⟨rel s i hi, ?_, rfl, rfl, rfl, rfl, rfl⟩) fun i hi => ?_).resolve_right ?_⟩
  · interval_cases i <;> rfl
  · obtain rfl : i = 0 := by omega
    simp [x]
  · rintro ⟨i, hi, c⟩; obtain rfl : i = 0 := by omega
    simp [Col, u] at c
end Cell.Honest
namespace Cell
/-- Each action has an action of the run, with its scope and its policy, whose key is at a leaf of that action's key tree
and whose signature the verifier accepts on the message for the sighash and the scope. -/
theorem Run.signed {P Vf n y nf cm A st} (r : Run P Vf n y nf cm A st) (a) (ha : a < n) : ∃ b < n, scOf (A b) (st b) = scOf (A a) (st a) ∧
    (A b).pol P = (A a).pol P ∧ (A b).knode P 4 = (A b).kr ∧ Vf (A b).ak (H P "msg" (y.sh.l ++ (scOf (A a) (st a)).l)) (A b).sig := by
  obtain ⟨-, -, hi, -, -, b, -, -, t, l, L, e, g, -⟩ := r.quorum a ha
  cases L with
  | nil => simp at e; omega
  | cons c L => obtain ⟨⟨g1, g2, g3, g4, g5⟩, -⟩ := g c (by simp); exact ⟨c, by omega, (r.tile a ha).1 c g1 g2, g3, g5, g4⟩
end Cell
#print axioms Cell.Honest.accept
#print axioms Cell.Honest.run
#print axioms Cell.Run.signed
