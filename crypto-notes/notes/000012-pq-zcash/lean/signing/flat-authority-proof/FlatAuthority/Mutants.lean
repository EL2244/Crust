import FlatAuthority.Toy
/-! Each of the fourteen clauses is needed: with any one deleted, a witness passes for a fact whose meaning is false,
at r = 4 and, for all clauses but the one on j >= r, at r = 16. -/
set_option maxRecDepth 100000
namespace SealedCell.Flat.Toy
open TowerField Leaf SealedToy

/-- Clause k is deleted, and some witness without a collision passes although the meaning of b fails. -/
def Loses (r : Nat) (k : Clause) : Prop := ∃ E Q w, Inj E Q ∧ (∀ k' ≠ k, Holds E r w k') ∧ All Q (w.Q E r) ∧ ¬ PartT E Q (w.cov r).toNat (w.M E) (w.R E)

def ms (k : Fin 3) : Dg := dg (400 + k)
def rkIn (a : Dg) : List Qy := com2Q E "rk" (a.l ++ a.l) (mk 8)
def rkOf (l : List Dg) (i : Nat) : Dg := (l.map fun a => ev E (com2 E "rk" (a.l ++ a.l) (mk 8))).getD i Z
theorem met_of {E Q cov m rk} (J : Inj E Q) (h : PartT E Q cov (ev E (scQ m)) (ev E (rQ rk))) (q : Q (scQ m)) (q' : Q (rQ rk)) (i) (b : cov.testBit i) :
    ∃ M : Nat × Fin 3, M.1 < 2 ^ 32 ∧ M.1.testBit i ∧ Q (mq m M) ∧ ∀ j (a : Dg) s, M.1.testBit j → All Q (com2Q E "rk" (a.l ++ a.l) s) →
      rk j = ev E (com2 E "rk" (a.l ++ a.l) s) → Met E Q (ev E (mq m M)) a := by
  obtain ⟨T, t, f⟩ := PartT.authorized J h q q'
  obtain ⟨M, x, y⟩ := (t.cover i).1 b
  refine ⟨M, (f M x).1, y, (f M x).2.1, fun j a s z u e => ?_⟩
  obtain ⟨p0, p1, s, u1, u2, m0, -⟩ := (f M x).2.2 j z
  exact (l_inj (J.com2 u u1 (e.symm.trans u2))).1 ▸ m0
theorem mask_eq {E Q m M a n} (J : Inj E Q) (x : Q (mq m M)) (y : Q (msgQ a n)) (l : M.1 < 2 ^ 32) (l' : n < 2 ^ 32)
    (e : ev E (mq m M) = ev E (msgQ a n)) : M.1 = n :=
  n64_inj (by omega) (by omega) (List.cons.inj (l_inj (J.inj x y rfl e)).2).1

/-! A 3-of-3 account C funds cell 0. All three members signed the empty mask in class 0, but only seats 1 and 2
signed mask {0}, in class 1. The attacker's account B signs anything. -/
def aC : Acct := ⟨3, 3, fun i => dg (10 + i), fun i => dg (20 + i), fun i => dg (30 + i), mk 3, 1, dg 100, mk 100⟩
def V (kd msg : Dg) (_ : Nat → K) : Prop := kd = dg 50 ∨ msg = ev E (msgQ (ms 0) 0) ∨ (kd ≠ dg 10 ∧ msg = ev E (msgQ (ms 1) 1))
abbrev E1 : Env := { E with Vf := V }
instance : Decidable (E1.Vf a b c) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
def base : List Qy := msgQ (ms 0) 0 :: rkIn (aC.pol E) ++ aC.qs E
def C (i : Nat) (nw nm : Bool) := seat aC i 1 1 nw nm
def C0 (i : Nat) (nw nm : Bool) := seat aC i 0 0 nw nm
def B (nm : Bool) := seat aB 0 1 1 true nm
def w4 (c : List (Check × K)) (cells : List (Fin 16)) : Wit := wit ms (rkOf [aC.pol E]) c (cells.map (·, mk 8))
theorem theft1 {r k} (c cells) (h : (∀ k' ∈ clauses, k' ≠ k → Holds E1 r (w4 c cells) k') ∧ (w4 c cells).cov r = 1 ∧
    noClash (base ++ (w4 c cells).Q E1 r).eraseDups = true) : Loses r k := by
  have J := inj_of h.2.2 V
  refine ⟨E1, _, w4 c cells, J, all_clauses h.1, fun _ => List.mem_append_right _, fun p => ?_⟩
  rw [h.2.1] at p
  obtain ⟨M, l, b, q, f⟩ := met_of J p (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))) (List.mem_append_right _ (.tail _ (.tail _ (.head _)))) 0 rfl
  obtain ⟨-, I, i1, i2, i3⟩ := quorum (a := aC) J (fun _ m => List.mem_append_left _ (.tail _ (List.mem_append_right _ m)))
    (f 0 (aC.pol E) (mk 8) b (fun _ m => List.mem_append_left _ (.tail _ (List.mem_append_left _ m))) rfl)
  have z : 0 ∈ I := Classical.byContradiction fun n => by
    have := pigeon I [1, 2] i2 fun i m => by
      have : i < 3 := (i3 i m).1
      have : i ≠ 0 := fun e => n (e ▸ m)
      simp; omega
    have : I.length = 3 := i1
    simp at *; omega
  obtain ⟨-, s, v | v | v⟩ := i3 0 z
  · exact absurd v (by decide)
  · rw [mask_eq J q (.head _) l (by omega) v] at b; simp at b
  · exact v.1 rfl

theorem theft {k} (c cells) (h : ∀ r ∈ [4, 16], (∀ k' ∈ clauses, k' ≠ k → Holds E1 r (w4 c cells) k') ∧ (w4 c cells).cov r = 1 ∧
    noClash (base ++ (w4 c cells).Q E1 r).eraseDups = true) : Loses 4 k ∧ (k ≠ .high → Loses 16 k) :=
  ⟨theft1 c cells (h 4 (by decide)), fun _ => theft1 c cells (h 16 (by decide))⟩

/-! Overlapping masks: B signed {0, 1} and funds cell 0, D signed {1} and funds cell 1. -/
def aD : Acct := ⟨1, 1, fun i => dg (80 + i), fun i => dg (90 + i), fun i => dg (70 + i), mk 4, 0, dg 200, mk 200⟩
def V2 (kd msg : Dg) (_ : Nat → K) : Prop := msg = ev E (msgQ (ms 0) (if kd = dg 50 then 3 else 2))
abbrev E2 : Env := { E with Vf := V2 }
instance : Decidable (E2.Vf a b c) := inferInstanceAs (Decidable (_ = _))
def wD : Wit := wit ms (rkOf [aB.pol E, aD.pol E]) [(seat aB 0 3 0 true true, 1), (seat aD 0 2 0 true true, 1), (seat aD 0 2 0 true false, 1)] [(0, mk 8), (1, mk 8)]
theorem overlap : ∀ r ∈ [4, 16], Loses r .disjoint := by
  have h : ∀ r ∈ [4, 16], (∀ k ∈ clauses, k ≠ .disjoint → Holds E2 r wD k) ∧
      All (· ∈ wD.Q E2 4 ++ aB.qs E ++ aD.qs E) (wD.Q E2 r) ∧ (wD.cov r).toNat.testBit 0 := by decide +kernel
  intro r hr
  have J := inj_of (L := wD.Q E2 4 ++ aB.qs E ++ aD.qs E) (by decide +kernel) V2
  refine ⟨E2, _, wD, J, all_clauses (h r hr).1, (h r hr).2.1, fun p => ?_⟩
  obtain ⟨M, l, b, q, f⟩ := met_of J p (by decide +kernel) (by decide +kernel) 0 (h r hr).2.2
  have one : ∀ a : Acct, a.n = 1 → a.t = 1 → All (· ∈ wD.Q E2 4 ++ aB.qs E ++ aD.qs E) (a.qs E) → Met E2 (· ∈ wD.Q E2 4 ++ aB.qs E ++ aD.qs E) (ev E2 (mq wD.m M)) (a.pol E) →
      V2 (a.kd 0) (ev E2 (mq wD.m M)) fun _ => 0 := fun a n t q h => by
    obtain ⟨-, I, i1, -, i3⟩ := quorum (a := a) J q h
    obtain ⟨i, m⟩ := List.exists_mem_of_length_pos (l := I) (by rw [i1, t]; decide)
    obtain ⟨u, s, v⟩ := i3 i m; obtain rfl : i = 0 := by omega
    exact v
  have v0 := one aB rfl rfl (by decide +kernel) (f 0 (aB.pol E) (mk 8) b (by decide +kernel) rfl)
  have e : M.1 = 3 := mask_eq (a := ms 0) J q (by decide +kernel) l (by omega) v0
  have v1 := one aD rfl rfl (by decide +kernel) (f 1 (aD.pol E) (mk 8) (by rw [e]; rfl) (by decide +kernel) rfl)
  exact absurd (v0.symm.trans v1) (by decide +kernel)

/-! A pointer past the list selects the zero policy, which nothing meets. -/
def wZ : Wit := wit ms (rkOf [Z]) [(B true, 1), (B false, 1)] [(15, mk 8)]
theorem past : Loses 4 .high := by
  have J := inj_of (L := wZ.Q E1 4) (by decide +kernel) V
  refine ⟨E1, _, wZ, J, all_clauses (by decide +kernel), fun _ m => m, fun p => ?_⟩
  obtain ⟨M, -, b, -, f⟩ := met_of J p (by decide +kernel) (by decide +kernel) 0 (by decide +kernel)
  obtain ⟨_, _, _, _, _, -, e, -⟩ := f 0 Z (mk 8) b (by decide +kernel) rfl
  exact nz _ e.symm

theorem needed : ∀ k, Loses 4 k ∧ (k ≠ .high → Loses 16 k)
  | .sig => theft [(C 0 true true, 1), (C 1 false false, 2), (C 2 false false, 3), (C 2 true false, 1)] [2] (by decide +kernel)
  | .first => theft [(C 1 false false, 3), (B true, 1), (B false, 1)] [0] (by decide +kernel)
  | .newPolicy => theft [(C0 0 true true, 1), (C 1 false true, 2), (C 2 false false, 3), (C 2 true false, 1)] [2] (by decide +kernel)
  | .disjoint => ⟨overlap 4 (by decide), fun _ => overlap 16 (by decide)⟩
  | .sameMask => theft [(C0 0 true true, 1), (C 1 false false, 2), (C 2 false false, 3), (B true, 1), (B false, 1)] [2] (by decide +kernel)
  | .restart => theft [(C 1 true true, 3), (C 1 true false, 1)] [0] (by decide +kernel)
  | .samePolicy => theft [(B true, 1), (C 1 false false, 2), (C 2 false false, 3), (C 2 true false, 1)] [2] (by decide +kernel)
  | .rise => theft [(C 1 true true, 1), (C 2 false false, 2), (C 2 false false, 3), (C 2 true false, 1)] [2] (by decide +kernel)
  | .step => theft [(C 1 true true, 1), (C 2 false false, 3), (C 2 true false, 1)] [1] (by decide +kernel)
  | .cover => theft [(B true, 1), (B false, 1)] [] (by decide +kernel)
  | .opens => theft [(B true, 1), (B false, 1)] [0] (by decide +kernel)
  | .count => theft [(C 1 true true, 1), (C 1 true false, 1)] [0] (by decide +kernel)
  | .inMask => theft [(C0 0 true true, 1), (C0 1 false false, 2), (C0 2 false false, 3), (B true, 1), (B false, 1)] [2] (by decide +kernel)
  | .high => ⟨past, fun h => absurd rfl h⟩
end SealedCell.Flat.Toy
#print axioms SealedCell.Flat.Toy.needed
#print axioms SealedCell.Flat.Toy.ex_two
