import WordProgramProof.RowChecker
import WordProgramProof.LinearRows
/-! Rows of a program that passes the check give the row relation on real BLAKE3 compressions. -/
namespace TowerProofs.SlotPrograms
open LedgerRules.ChainCircuits
variable {x : ℕ → W}
def tv (x : ℕ → W) (t : ℕ × ℕ × W) : W := (x t.1).rotateLeft t.2.1 &&& t.2.2
def Fm.ev (x : ℕ → W) (f : Fm) : W := f.1 ^^^ xor (f.2.map (tv x))
theorem xor_cons (a l) : xor (a :: l) = a ^^^ xor l := rfl
theorem rotl_get (x : W) (r) {p} (h : p < 64) : (x.rotateLeft r).getLsbD p = x.getLsbD ((p + 64 - r % 64) % 64) := by
  rw [← BitVec.rotateLeft_mod_eq_rotateLeft, ← rotl_bit x (Nat.mod_lt r (by omega)) (Nat.mod_lt (p + 64 - r % 64) (by omega))]; congr 1; omega
theorem rotr_get (x : W) {p} (h : p < 64) : (x.rotateRight 1).getLsbD p = x.getLsbD ((p + 1) % 64) := by
  rw [← rotr_bit x (Nat.mod_lt (p + 1) (by omega))]; congr 1; omega
open Lean Elab Tactic in
/-- every bit becomes a Bool; then all cases -/
elab "bcs" : tactic => do
  for _ in [0:12] do
    let g ← getMainGoal
    if let some e := (← instantiateMVars (← g.getType)).find? fun e => e.isAppOfArity ``BitVec.getLsbD 3 && !e.hasLooseBVars then
      let (f, g) ← g.generalize #[{ expr := e }]; replaceMainGoal [(← g.revert f).2]
  evalTactic (← `(tactic| decide))
macro "bits" : tactic => `(tactic| (refine BitVec.eq_of_getLsbD_eq fun i h => ?_; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, rotl_get _ _ h, rotr_get _ h, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero]; bcs))
theorem ev_ins (t) : ∀ l, xor ((ins t l).map (tv x)) = xor (l.map (tv x)) ^^^ tv x t
  | [] => BitVec.xor_comm ..
  | s :: l => by
    unfold ins; split
    · next e => simp only [List.map_cons, xor_cons, tv, e.1, e.2]; bits
    · simp only [List.map_cons, xor_cons, ev_ins t l, BitVec.xor_assoc]
theorem ev_x (f g : Fm) : (f.x g).ev x = f.ev x ^^^ g.ev x := by
  have a : ∀ l : List (ℕ × ℕ × W), xor ((l.filter (·.2.2 ≠ 0)).map (tv x)) = xor (l.map (tv x)) := fun l => by
    induction l with
    | nil => rfl
    | cons t l ih => by_cases e : t.2.2 = 0 <;> simp_all [xor_cons, tv]
  have b : ∀ l : List (ℕ × ℕ × W), xor ((l.foldr ins f.2).map (tv x)) = xor (f.2.map (tv x)) ^^^ xor (l.map (tv x)) := fun l => by
    induction l with
    | nil => exact BitVec.xor_zero.symm
    | cons t l ih => simp only [List.foldr_cons, ev_ins, ih, List.map_cons, xor_cons]; bits
  simp only [Fm.ev, Fm.x, a, b]; bits
theorem ev_rot (f : Fm) (k M) : (f.rot k M).ev x = (f.ev x).rotateLeft k &&& M := by
  have : ∀ l : List (ℕ × ℕ × W), xor ((l.map fun t => (t.1, (t.2.1 + k) % 64, t.2.2.rotateLeft k &&& M)).map (tv x)) = (xor (l.map (tv x))).rotateLeft k &&& M := fun l => by
    induction l with
    | nil => simp only [List.map_nil, xor, List.foldr_nil]; bits
    | cons t l ih =>
      simp only [List.map_cons, xor_cons, ih, tv]
      refine BitVec.eq_of_getLsbD_eq fun i h => ?_
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, rotl_get _ _ h, rotl_get _ _ (Nat.mod_lt (i + 64 - k % 64) (show 0 < 64 by omega)),
        show ((i + 64 - k % 64) % 64 + 64 - t.2.1 % 64) % 64 = (i + 64 - (t.2.1 + k) % 64 % 64) % 64 by omega]; bcs
  simp only [Fm.ev, Fm.rot, this]; bits
theorem ev0 : Fm.ev x (0, []) = 0#64 := BitVec.xor_self
theorem ev_zero {f g : Fm} (h : f.x g = (0, [])) : f.ev x = g.ev x := BitVec.xor_eq_zero_iff.1 (by rw [← ev_x, h, ev0])
/-- The adder row: both lanes add -/
theorem add2 {z p q : W} (h : ((z ^^^ q) &&& M1) &&& ((z ^^^ p) &&& M1) = ((z ^^^ p ^^^ q) &&& M1) ^^^ (z ^^^ p ^^^ q).rotateRight 1) {o} (ho : o = 0 ∨ o = 32) :
    z.extractLsb' o 32 = p.extractLsb' o 32 + q.extractLsb' o 32 := by
  have m : ∀ l < 64, M1.getLsbD l = decide (l % 32 ≠ 31) := by decide
  have b := fun l (u : l < 64) => congrArg (·.getLsbD l) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and] at b
  have c : ∀ l < 32, (z.getLsbD (o + l) ^^ p.getLsbD (o + l) ^^ q.getLsbD (o + l)) = BitVec.carry l (p.extractLsb' o 32) (q.extractLsb' o 32) false := fun l => by
    induction l with
    | zero =>
      have := b ((o + 63) % 64) (by omega)
      rw [m _ (by omega), rotr_get _ (by omega), decide_eq_false (by omega), show ((o + 63) % 64 + 1) % 64 = o + 0 by omega] at this
      simp only [BitVec.getLsbD_xor, BitVec.carry_zero] at this ⊢; intro _; revert this; bcs
    | succ l ih =>
      intro u; have := b (o + l) (by omega)
      rw [m _ (by omega), rotr_get _ (by omega), decide_eq_true (by omega), show (o + l + 1) % 64 = o + (l + 1) by omega] at this
      rw [BitVec.carry_succ, ← ih (by omega)]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', show l < 32 by omega, decide_true, Bool.true_and, Bool.atLeastTwo] at this ⊢; revert this; bcs
  refine BitVec.eq_of_getLsbD_eq fun i u => ?_
  rw [BitVec.getLsbD_add u, ← c i u]; simp only [BitVec.getLsbD_extractLsb', u, decide_true, Bool.true_and]; bcs
/-- lane o of the form is v -/
def R (x : ℕ → W) (o : ℕ) (f : O) (v : UInt32) : Prop := ∀ g, f = some g → (g.ev x).extractLsb' o 32 = v.toBitVec
variable {o : ℕ} {f g : O} {v w : UInt32}
theorem R.xo (a : R x o f v) (b : R x o g w) : R x o (xO f g) (v ^^^ w) := fun _ e => by
  cases f <;> cases g <;> cases e; rw [ev_x, BitVec.extractLsb'_xor, a _ rfl, b _ rfl]; rfl
variable (ho : o = 0 ∨ o = 32)
include ho
theorem R.r {k} (hk : k = 16 ∨ k = 12 ∨ k = 8 ∨ k = 7) (a : R x o f v) : R x o (rO f k) (ByteBridge.ror v (.ofNat k)) := fun _ e => by
  cases f <;> cases e
  have m : ∀ l < 64, (mk k).getLsbD l = decide (l % 32 < 32 - k) := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  rw [show (ByteBridge.ror v (.ofNat k)).toBitVec = v.toBitVec.rotateRight k by rcases hk with rfl | rfl | rfl | rfl <;> rfl, ← a _ rfl, ev_x, ev_rot, ev_rot]
  refine BitVec.eq_of_getLsbD_eq fun i u => ?_
  have n : o + i < 64 := by omega
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_extractLsb', u, decide_true, Bool.true_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, rotl_get _ _ n, m _ n, n]
  split
  · rw [decide_eq_true (by omega), decide_eq_true (by omega), show (o + i + 64 - (64 - k) % 64) % 64 = o + (k % 32 + i) by omega]; simp
  · rw [decide_eq_false (by omega), decide_eq_true (by omega), show (o + i + 64 - (32 - k) % 64) % 64 = o + (i - (32 - k % 32)) by omega]; simp
omit ho
namespace Prog
variable {P : Prog} {y u : ℕ → W}
theorem ev_atom (t) : (P.atom t).ev (P.env y u) = (P.env y u t.1).rotateLeft t.2.r &&& .ofNat 64 t.2.m0 := by
  unfold atom; split
  · simp [Fm.ev, xor, tv]
  · simp only [Fm.ev, List.map_nil, xor, List.foldr_nil, env]; rw [if_neg (by omega), if_neg ‹_›, if_neg (by omega), if_neg ‹_›]; exact BitVec.xor_zero
theorem ops : ∀ l, adder l = true → let x := P.env y u; let z := (P.part 15 l).ev x; let p := (P.part 14 l).ev x; let q := (P.part 13 l).ev x; let s := fun a => xor (l.map fun t => t.2.w a (x t.1))
    s 0 = (z ^^^ q) &&& M1 ∧ s 1 = (z ^^^ p) &&& M1 ∧ s 2 = ((z ^^^ p ^^^ q) &&& M1) ^^^ (z ^^^ p ^^^ q).rotateRight 1
  | [], _ => by simp only [part, List.foldr_nil, ev0, List.map_nil]; decide
  | t :: l, h => by
    simp only [adder, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b, c⟩ := ops l h.2
    simp only [part] at a b c
    simp only [List.map_cons, xor_cons, a, b, c, part, List.foldr_cons]
    simp only [Pc.w, h.1.2.1, h.1.2.2, BitVec.and_allOnes]
    rcases h.1.1 with e | e | e <;> simp only [e, Nat.reduceEqDiff, if_true, if_false, ev_x, ev_atom, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBNe, true_and, false_and, Bool.false_eq_true] <;>
      generalize BitVec.rotateLeft _ _ &&& _ = s <;> refine ⟨?_, ?_, ?_⟩ <;> bits
variable (H : P.Holds y u)
include H ho
theorem add {n} (a : R (P.env y u) o f v) (b : R (P.env y u) o g w) : R (P.env y u) o (P.aO n f g) (v + w) := fun z e => by
  simp only [aO, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨r, m, p, rfl, q, rfl, ⟨c, d, k⟩, rfl⟩ := e
  have := H r (List.mem_of_getElem? m); obtain ⟨s0, s1, s2⟩ := ops (P := P) (y := y) (u := u) _ c
  simp only [pcs, List.map_flatMap, List.map_map, Function.comp_def] at s0 s1 s2
  simp only [op, s0, s1, s2] at this
  rw [pcs, add2 this ho, ← pcs, ← ev_zero d, ← ev_zero k, a _ rfl, b _ rfl]; rfl
theorem gF_ok {n a b c d p q a' b' c' d' p' q'} (A : R (P.env y u) o a a') (B : R (P.env y u) o b b') (C : R (P.env y u) o c c') (D : R (P.env y u) o d d') (X : R (P.env y u) o p p') (Y : R (P.env y u) o q q') :
    let s := P.gF n a b c d p q; let t := ByteBridge.gU a' b' c' d' p' q'; R (P.env y u) o s.1 t.1 ∧ R (P.env y u) o s.2.1 t.2.1 ∧ R (P.env y u) o s.2.2.1 t.2.2.1 ∧ R (P.env y u) o s.2.2.2 t.2.2.2 := by
  have a1 := add ho H (n := n + 1) (add ho H (n := n) A B) X; have d1 := (D.xo a1).r ho (.inl rfl); have c1 := add ho H (n := n + 2) d1 C; rw [UInt32.add_comm] at c1
  have b1 := (B.xo c1).r ho (.inr (.inl rfl)); have a3 := add ho H (n := n + 4) (add ho H (n := n + 3) a1 b1) Y; have d2 := (d1.xo a3).r ho (.inr (.inr (.inl rfl)))
  have c2 := add ho H (n := n + 5) d2 c1; rw [UInt32.add_comm] at c2
  exact ⟨a3, (b1.xo c2).r ho (.inr (.inr (.inr rfl))), c2, d2⟩
structure RS (x : ℕ → W) (o : ℕ) (s : SF) (t : ByteBridge.S) : Prop where
  v0 : R x o s.v0 t.v0
  v1 : R x o s.v1 t.v1
  v2 : R x o s.v2 t.v2
  v3 : R x o s.v3 t.v3
  v4 : R x o s.v4 t.v4
  v5 : R x o s.v5 t.v5
  v6 : R x o s.v6 t.v6
  v7 : R x o s.v7 t.v7
  v8 : R x o s.v8 t.v8
  v9 : R x o s.v9 t.v9
  v10 : R x o s.v10 t.v10
  v11 : R x o s.v11 t.v11
  v12 : R x o s.v12 t.v12
  v13 : R x o s.v13 t.v13
  v14 : R x o s.v14 t.v14
  v15 : R x o s.v15 t.v15
attribute [local irreducible] gF ByteBridge.gU in
theorem rnds_ok : ∀ j n s m s' m', RS (P.env y u) o s s' → RS (P.env y u) o m m' → RS (P.env y u) o (P.rndsF j n s m) (ByteBridge.rnds j s' m')
  | 0, _, _, _, _, _, S, _ => S
  | j + 1, n, _, _, _, _, s, m => by
    refine rnds_ok j _ _ _ _ _ ?_ ⟨m.v2, m.v6, m.v3, m.v10, m.v7, m.v0, m.v4, m.v13, m.v1, m.v11, m.v12, m.v5, m.v9, m.v14, m.v15, m.v8⟩
    have a := gF_ok ho H (n := n) s.v0 s.v4 s.v8 s.v12 m.v0 m.v1; have b := gF_ok ho H (n := n + 6) s.v1 s.v5 s.v9 s.v13 m.v2 m.v3
    have c := gF_ok ho H (n := n + 12) s.v2 s.v6 s.v10 s.v14 m.v4 m.v5; have d := gF_ok ho H (n := n + 18) s.v3 s.v7 s.v11 s.v15 m.v6 m.v7
    have e := gF_ok ho H (n := n + 24) a.1 b.2.1 c.2.2.1 d.2.2.2 m.v8 m.v9; have f := gF_ok ho H (n := n + 30) b.1 c.2.1 d.2.2.1 a.2.2.2 m.v10 m.v11
    have g := gF_ok ho H (n := n + 36) c.1 d.2.1 a.2.2.1 b.2.2.2 m.v12 m.v13; have h := gF_ok ho H (n := n + 42) d.1 a.2.1 b.2.2.1 c.2.2.2 m.v14 m.v15
    exact ⟨e.1, f.1, g.1, h.1, h.2.1, e.2.1, f.2.1, g.2.1, g.2.2.1, h.2.2.1, e.2.2.1, f.2.2.1, f.2.2.2, g.2.2.2, h.2.2.2, e.2.2.2⟩
theorem out_ok {n i a b} (k : P.out n i f g = true) (A : R (P.env y u) o f a) (B : R (P.env y u) o g b) (C : R (P.env y u) o (some (0, [(n + 8 + i, 32, LO), P.pu (8 + i)])) v) : a ^^^ b = v := by
  have z : R (P.env y u) o (some (0, [])) 0 := fun _ e => by cases e; rw [ev0]; rcases ho with rfl | rfl <;> rfl
  have := (z _ rfl).symm.trans (((A.xo B).xo C).xo (add ho H (n := 336 + i) z z) _ (of_decide_eq_true k))
  exact UInt32.toBitVec_inj.1 (BitVec.xor_eq_zero_iff.1 (by simpa using this.symm))
omit ho H
theorem lo_pk (l h) : (ByteBridge.pk l h).toBitVec.extractLsb' 0 32 = l.toBitVec ∧ (ByteBridge.pk l h).toBitVec.extractLsb' 32 32 = h.toBitVec := by
  rw [ByteBridge.pk_eq]; exact ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩
theorem un_pk (l h) : ByteBridge.lo (ByteBridge.pk l h) = l ∧ ByteBridge.hi (ByteBridge.pk l h) = h := ⟨UInt32.toBitVec_inj.1 ((ByteBridge.lo_eq _).trans (lo_pk l h).1), UInt32.toBitVec_inj.1 ((ByteBridge.hi_eq _).trans (lo_pk l h).2)⟩
theorem pk_un (z : W) : ByteBridge.pk ⟨z.extractLsb' 0 32⟩ ⟨z.extractLsb' 32 32⟩ = ⟨z⟩ := UInt64.toBitVec_inj.1 (by rw [ByteBridge.pk_eq]; exact BitVec.extractLsb'_append_extractLsb' (w := 32) (len := 32))
theorem halves (z : W) : (z.rotateLeft 32 &&& LO).extractLsb' 0 32 = z.extractLsb' 32 32 ∧ (z.rotateLeft 32 &&& LO).extractLsb' 32 32 = 0#32 ∧
    ∀ j < 2, (z.rotateLeft (32 - 32 * j) &&& ~~~LO).extractLsb' 0 32 = 0#32 ∧ (z.rotateLeft (32 - 32 * j) &&& ~~~LO).extractLsb' 32 32 = z.extractLsb' (32 * j) 32 := by
  have m : ∀ l < 32, LO.getLsbD (0 + l) = true ∧ LO.getLsbD (32 + l) = false := by decide
  refine ⟨?_, ?_, fun j l => ⟨?_, ?_⟩⟩ <;> refine BitVec.eq_of_getLsbD_eq fun i u => ?_ <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, m i u, u, rotl_get _ _ (show 0 + i < 64 by omega), rotl_get _ _ (show 32 + i < 64 by omega), show 32 + i < 64 by omega, decide_true,
      Bool.true_and, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, BitVec.getLsbD_zero] <;> congr 1 <;> omega
attribute [local irreducible] rndsF ByteBridge.rnds out in
/-- ROWS => RELATION: ask = the low lanes of the 16 input words, al = the high lanes of the first 8 -/
theorem check_sound {n k c c'} (h : P.check n k = true) (H : P.Holds y (pubR c c')) : RowRel k (decW c) (decW c') (lane y 0 n) (lane y 0 (n + 8)) (lane y 32 n) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨n1, n2, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  generalize ex : P.env y (pubR c c') = x
  have e1 : ∀ i < 16, x (n + i) = y (n + i) := fun i l => ex ▸ if_pos (by omega)
  have e2 : ∀ i < 16, tv x (P.pu i) = (pubR c c' (i / 2)).rotateLeft (32 - 32 * (i % 2)) &&& ~~~LO := fun i l => by rw [← ex, tv, pu, env, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have M : ∀ j, ∀ i < 16, R x j (some (0, [(n + i, 0, BitVec.allOnes 64)])) ⟨(y (n + i)).extractLsb' j 32⟩ := fun j i l _ e => by
    cases e; simp only [Fm.ev, xor, tv, e1 i l, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.and_allOnes]; simp [BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]
  have T : ∀ l h, R x 0 (two l h) l ∧ R x 32 (two l h) h := fun l h => ⟨fun _ e => by cases e; simp [Fm.ev, xor, lo_pk], fun _ e => by cases e; simp [Fm.ev, xor, lo_pk]⟩
  have C : ∀ v, ∀ i < 8, R x 0 (some ((ByteBridge.pk v 0).toBitVec, [P.pu i])) v ∧ R x 32 (some ((ByteBridge.pk v 0).toBitVec, [P.pu i])) ⟨(pubR c c' (i / 2)).extractLsb' (32 * (i % 2)) 32⟩ := fun v i l => by
    constructor <;> intro _ e <;> cases e <;> simp [Fm.ev, xor, e2 i (by omega), BitVec.extractLsb'_xor, lo_pk, (halves _).2.2 (i % 2) (by omega)]
  have U : ∀ i < 8, R x 0 (some (0, [(n + 8 + i, 32, LO), P.pu (8 + i)])) ⟨(y (n + 8 + i)).extractLsb' 32 32⟩ ∧ R x 32 (some (0, [(n + 8 + i, 32, LO), P.pu (8 + i)])) ⟨(pubR c c' ((8 + i) / 2)).extractLsb' (32 * ((8 + i) % 2)) 32⟩ := fun i l => by
    have := e1 (8 + i) (by omega); rw [← Nat.add_assoc] at this
    constructor <;> intro _ e <;> cases e <;> simp only [Fm.ev, xor, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, e2 (8 + i) (by omega)] <;>
      simp [tv, this, BitVec.extractLsb'_xor, (halves _).1, (halves _).2.1, (halves _).2.2 _ (Nat.mod_lt _ two_pos)]
  have m : ∀ j, RS x j (m0 n) (ByteBridge.un (lane y j n) (lane y j (n + 8))) := fun j => by
    simp only [ByteBridge.un, lane, un_pk, Nat.add_assoc]
    exact ⟨M j 0 (by omega), M j 1 (by omega), M j 2 (by omega), M j 3 (by omega), M j 4 (by omega), M j 5 (by omega), M j 6 (by omega), M j 7 (by omega), M j 8 (by omega), M j 9 (by omega), M j 10 (by omega), M j 11 (by omega), M j 12 (by omega), M j 13 (by omega), M j 14 (by omega), M j 15 (by omega)⟩
  subst ex
  have a := rnds_ok (.inl rfl) H 7 0 (P.s0 k) _ (ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ ⟨(C _ 0 (by omega)).1, (C _ 1 (by omega)).1, (C _ 2 (by omega)).1, (C _ 3 (by omega)).1, (C _ 4 (by omega)).1, (C _ 5 (by omega)).1, (C _ 6 (by omega)).1, (C _ 7 (by omega)).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1⟩ (m 0)
  have b := rnds_ok (.inr rfl) H 7 0 (P.s0 k) _ (ByteBridge.un (decW c) ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 0⟩) _ (by
    have q : ∀ z : W, ByteBridge.lo ⟨z⟩ = ⟨z.extractLsb' 0 32⟩ ∧ ByteBridge.hi ⟨z⟩ = ⟨z.extractLsb' 32 32⟩ := fun z => ⟨UInt32.toBitVec_inj.1 (ByteBridge.lo_eq _), UInt32.toBitVec_inj.1 (ByteBridge.hi_eq _)⟩
    simp only [ByteBridge.un, decW, q]
    exact ⟨(C _ 0 (by omega)).2, (C _ 1 (by omega)).2, (C _ 2 (by omega)).2, (C _ 3 (by omega)).2, (C _ 4 (by omega)).2, (C _ 5 (by omega)).2, (C _ 6 (by omega)).2, (C _ 7 (by omega)).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2⟩) (m 32)
  have ek : ByteBridge.cmp 0 (ByteBridge.lf 64 10) k (lane y 0 n) (lane y 0 (n + 8)) = lane y 32 (n + 8) := by
    simp only [ByteBridge.cmp, out_ok (.inl rfl) H h0 a.v0 a.v8 (U 0 (by omega)).1, out_ok (.inl rfl) H h1 a.v1 a.v9 (U 1 (by omega)).1, out_ok (.inl rfl) H h2 a.v2 a.v10 (U 2 (by omega)).1, out_ok (.inl rfl) H h3 a.v3 a.v11 (U 3 (by omega)).1, out_ok (.inl rfl) H h4 a.v4 a.v12 (U 4 (by omega)).1, out_ok (.inl rfl) H h5 a.v5 a.v13 (U 5 (by omega)).1, out_ok (.inl rfl) H h6 a.v6 a.v14 (U 6 (by omega)).1, out_ok (.inl rfl) H h7 a.v7 a.v15 (U 7 (by omega)).1]; rfl
  rw [RowRel, ek, step]
  simp only [ByteBridge.cmp, out_ok (.inr rfl) H h0 b.v0 b.v8 (U 0 (by omega)).2, out_ok (.inr rfl) H h1 b.v1 b.v9 (U 1 (by omega)).2, out_ok (.inr rfl) H h2 b.v2 b.v10 (U 2 (by omega)).2, out_ok (.inr rfl) H h3 b.v3 b.v11 (U 3 (by omega)).2, out_ok (.inr rfl) H h4 b.v4 b.v12 (U 4 (by omega)).2, out_ok (.inr rfl) H h5 b.v5 b.v13 (U 5 (by omega)).2, out_ok (.inr rfl) H h6 b.v6 b.v14 (U 6 (by omega)).2, out_ok (.inr rfl) H h7 b.v7 b.v15 (U 7 (by omega)).2]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, pk_un]; rfl
#print axioms check_sound
end Prog
end TowerProofs.SlotPrograms
