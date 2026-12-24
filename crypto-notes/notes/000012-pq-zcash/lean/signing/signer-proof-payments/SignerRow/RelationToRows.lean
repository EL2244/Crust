import RowVerifier.FixedProgram
import WordProgramProof.RelationToRows
/-! RELATION => ROWS for eb64: the signer's trace meets the rows of a program that passes the second test. -/
namespace TowerProofs.SlotPrograms.Prog
open LedgerRules.ChainCircuits
variable (P : Prog) (o : ℕ) (k c : W4)
/-- THE TRACE on ask = (a0, a1) and al -/
def traceB (a0 a1 al : W4) : ℕ → W := let tk := ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1; let u := encW (ByteBridge.cmp 0 (ByteBridge.lf 64 10) c al tk)
  P.grow (pubR u u) (fun i => ((ByteBridge.un al tk).l.getD (i - o) 0 ++ (ByteBridge.un a0 a1).l.getD (i - o) 0 : BitVec (32 + 32))) 332
def outT (i : ℕ) (a b : O) : Bool := xO (xO (xO a b) (some (0, [(o + 8 + i, 32, LO), P.pu i]))) (P.zO (332 + i)) = some (0, [])
/-- THE SECOND TEST: 332 adder rows in triangular form, 8 ties, nothing else -/
def fullB : Bool := let x := sums k c; let A : Prog := { P with rows := P.rows.take 332 }; let Q : Prog := { P with cst := P.cst ++ x }; let s := (A.pad x).rndsF 7 0 (sB k c) (m0 o)
  ((P.rows.length = 340 ∧ 332 ≤ o ∧ o + 16 ≤ P.NW ∧ P.NP = 4) && (List.range 332).all fun n => let l := P.pcs (P.row n)
    adder l && ((P.part 14 l).2 ++ (P.part 13 l).2 ++ ((P.part 15 l).x (wd n)).2).all fun t => t.1 < n ∨ 332 ≤ t.1) && (A.padOk x && P.rows.all (·.all (·.1 < P.NW + P.NP + P.cst.length))) &&
  (Q.outT o 0 s.v0 s.v8 && Q.outT o 1 s.v1 s.v9 && Q.outT o 2 s.v2 s.v10 && Q.outT o 3 s.v3 s.v11 && Q.outT o 4 s.v4 s.v12 && Q.outT o 5 s.v5 s.v13 && Q.outT o 6 s.v6 s.v14 && Q.outT o 7 s.v7 s.v15)
variable {P o k c}
theorem outT_row {y u n i f g} (h : P.outT n i f g = true) (z : ∀ o, o = 0 ∨ o = 32 → ∃ a b, R (P.env y u) o f a ∧ R (P.env y u) o g b ∧ R (P.env y u) o (some (0, [(n + 8 + i, 32, LO), P.pu i])) (a ^^^ b)) {r} (m : P.rows[332 + i]? = some r) :
    P.op 0 (P.env y u) r &&& P.op 1 (P.env y u) r = P.op 2 (P.env y u) r := by
  have h := of_decide_eq_true h
  rw [xO, Option.bind_eq_some_iff] at h; obtain ⟨s, e, h⟩ := h
  simp only [zO, m, Option.bind_some, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, ⟨c, rfl⟩, h⟩ := h
  obtain ⟨s0, s1, s2⟩ := ops8 (P := P) (y := y) (u := u) _ c
  have v : ∀ o, o = 0 ∨ o = 32 → (s.ev (P.env y u)).extractLsb' o 32 = 0#32 := fun o ho => by obtain ⟨a, b, A, B, C⟩ := z o ho; simpa using ((A.xo B).xo C) _ e
  have : s.ev (P.env y u) = 0#64 := BitVec.eq_of_getLsbD_eq fun j l => by
    have := congrArg (·.getLsbD (j % 32)) (v (j / 32 * 32) (by omega))
    simpa [show j % 32 < 32 by omega, show j / 32 * 32 + j % 32 = j by omega] using this
  rw [← ev_x, ← ev_zero h, this] at s2
  simp only [pcs, List.map_flatMap, List.map_map, Function.comp_def] at s0 s1 s2
  simp only [op, s0, s1, s2]; simp [BitVec.rotateRight_def]
variable (h : P.fullB o k c = true) (a0 a1 al : W4)
include h
attribute [local irreducible] rndsF outT padOk grow in
theorem traceB_in : let y := P.traceB o k c a0 a1 al; (lane y 0 o = a0 ∧ lane y 0 (o + 8) = a1) ∧ lane y 32 o = al ∧ lane y 32 (o + 8) = ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1 := by
  simp only [fullB, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : ∀ u x i, P.grow u x 332 (o + i) = x (o + i) := fun u x i => (grow_eq (n := 0) 332 (by omega)).trans (by rw [grow])
  refine ⟨lane_un _ _ _ _ _ fun i _ => ?_, lane_un _ _ _ _ _ fun i _ => ?_⟩ <;> rw [traceB, e, Nat.add_sub_cancel_left]
  exacts [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
attribute [local irreducible] rndsF ByteBridge.rnds outT padOk sums in
/-- every ask, al has words that meet the rows -/
theorem traceB_holds {u} (eu : ∀ i < 4, u i = (encW (ByteBridge.cmp 0 (ByteBridge.lf 64 10) c al (ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1))).l.getD i 0) : P.Holds (P.traceB o k c a0 a1 al) u := by
  obtain ⟨⟨i0, i1⟩, i2, i3⟩ := traceB_in h a0 a1 al
  simp only [fullB, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true, List.mem_range, List.mem_append] at h
  obtain ⟨n0, n3, n1, n2, t, pk, lt, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  generalize ec : ByteBridge.cmp 0 _ c al _ = c' at eu
  obtain ⟨x0, ey⟩ : ∃ x, P.traceB o k c a0 a1 al = P.grow (pubR (encW c') (encW c')) x 332 := ⟨_, by rw [← ec, traceB]⟩
  generalize P.traceB o k c a0 a1 al = y at *
  have H : ({ P with rows := P.rows.take 332 } : Prog).Holds y (pubR (encW c') (encW c')) := fun r m => by
    obtain ⟨n, l, rfl⟩ := List.getElem_of_mem m
    have l' : n < 332 := by simp at l; omega
    have er : (P.rows.take 332)[n] = P.row n := by rw [List.getElem_take, row, List.getD_eq_getElem]
    have g : ∀ f : Fm, (∀ t ∈ f.2, t.1 < n ∨ 332 ≤ t.1) → f.ev (P.env y (pubR (encW c') (encW c'))) = f.ev (P.env (P.grow (pubR (encW c') (encW c')) x0 n) (pubR (encW c') (encW c'))) := fun f q => ev_congr fun t m => by
      have := q t m; simp only [env, ey]; rw [show 332 = n + (332 - n) by omega, grow_eq _ (by omega)]
    have v : P.env y (pubR (encW c') (encW c')) n = P.grow (pubR (encW c') (encW c')) x0 (n + 1) n := by rw [env, if_pos (by omega), ey, show 332 = n + 1 + (331 - n) by omega, grow_eq _ (by omega)]
    rw [grow, Function.update_self, ← g _ fun _ m => (t n l').2 _ (.inl (.inl m)), ← g _ fun _ m => (t n l').2 _ (.inl (.inr m)), ← g _ fun _ m => (t n l').2 _ (.inr m), ev_x, ev_wd, ← BitVec.xor_assoc, eq_comm, ← BitVec.xor_eq_zero_iff, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_eq_zero_iff] at v
    refine er ▸ row_of (P := P) (t n l').1 ?_
    rintro _ (rfl | rfl) <;> simp only [← v]
    exacts [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
  have : P.env y u = P.env y (pubR (encW c') (encW c')) := funext fun i => by
    simp only [env]; split; rfl; split; swap; rfl
    rw [eu _ (by omega), pubR, List.getD_append _ _ _ _ (by show _ < 4; omega)]
  rw [Holds, this]
  have H' := pad_holds pk H
  generalize ex : (P.pad (sums k c)).env y (pubR (encW c') (encW c')) = x
  have e1 : ∀ i < 16, x (o + i) = y (o + i) := fun i l => ex ▸ if_pos (show _ < P.NW by omega)
  have e2 : ∀ i < 8, tv x (P.pu i) = (pubR (encW c') (encW c') (i / 2)).rotateLeft (32 - 32 * (i % 2)) &&& ~~~LO := fun i l => by rw [← ex, tv, pu, env_pad, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have M : ∀ j, ∀ i < 16, R x j (some (wd (o + i))) ⟨(y (o + i)).extractLsb' j 32⟩ := fun j i l _ e => by cases e; rw [ev_wd, e1 i l]
  have T : ∀ l h, R x 0 (two l h) l ∧ R x 32 (two l h) h := fun l h => ⟨fun _ e => by cases e; simp [Fm.ev, xor, lo_pk], fun _ e => by cases e; simp [Fm.ev, xor, lo_pk]⟩
  have U : ∀ i < 8, R x 0 (some (0, [(o + 8 + i, 32, LO), P.pu i])) ⟨(y (o + 8 + i)).extractLsb' 32 32⟩ ∧ R x 32 (some (0, [(o + 8 + i, 32, LO), P.pu i])) ⟨(pubR (encW c') (encW c') (i / 2)).extractLsb' (32 * (i % 2)) 32⟩ := fun i l => by
    have := e1 (8 + i) (by omega); rw [← Nat.add_assoc] at this
    constructor <;> intro _ e <;> cases e <;> simp only [Fm.ev, xor, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, e2 i l] <;>
      simp [tv, this, BitVec.extractLsb'_xor, (halves _).1, (halves _).2.1, (halves _).2.2 _ (Nat.mod_lt _ two_pos)]
  have m : ∀ j, RS x j (m0 o) (ByteBridge.un (lane y j o) (lane y j (o + 8))) := fun j => by
    simp only [ByteBridge.un, lane, un_pk, Nat.add_assoc]
    exact ⟨M j 0 (by omega), M j 1 (by omega), M j 2 (by omega), M j 3 (by omega), M j 4 (by omega), M j 5 (by omega), M j 6 (by omega), M j 7 (by omega), M j 8 (by omega), M j 9 (by omega), M j 10 (by omega), M j 11 (by omega), M j 12 (by omega), M j 13 (by omega), M j 14 (by omega), M j 15 (by omega)⟩
  subst ex
  have a := rnds_ok (.inl rfl) H' 7 0 (sB k c) _ (ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ ⟨(T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1, (T _ _).1⟩ (m 0)
  have q : ∀ z : UInt64, ByteBridge.lo z = ⟨z.toBitVec.extractLsb' 0 32⟩ ∧ ByteBridge.hi z = ⟨z.toBitVec.extractLsb' 32 32⟩ := fun z => ⟨UInt32.toBitVec_inj.1 (ByteBridge.lo_eq _), UInt32.toBitVec_inj.1 (ByteBridge.hi_eq _)⟩
  have b := rnds_ok (.inr rfl) H' 7 0 (sB k c) _ (ByteBridge.un c ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, ByteBridge.lf 64 10⟩) _ (by
    simp -implicitDefEqProofs only [sB, ByteBridge.un]
    exact ⟨(T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2, (T _ _).2⟩) (m 32)
  rw [i0, i1] at a; rw [i2, i3] at b
  have j := congrArg (ByteBridge.un · c') i3; have j' := congrArg (ByteBridge.un · c') ec
  generalize ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1 = tk at b j'
  simp only [ByteBridge.un.eq_1 _ c', lane, ByteBridge.cmp, un_pk, ByteBridge.S.mk.injEq, and_true] at j j'
  simp only [q c'.a, q c'.b, q c'.c, q c'.d] at j'
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7⟩ := j; obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := j'
  intro r m
  obtain ⟨n, l, rfl⟩ := List.getElem_of_mem m
  by_cases s : n < 332
  · exact H _ (List.mem_take_iff_getElem.2 ⟨n, by omega, rfl⟩)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt s)
  have : i < 8 := by omega
  simp only [op_congr (x := P.env y _) (x' := (P.pad (sums k c)).env y (pubR (encW c') (encW c'))) (r := P.rows[332 + i]) fun t n => by
    have := lt _ m t n; rw [env_pad, env]; split; rfl; split; rfl; rw [List.getD_append _ _ _ _ (by omega)]]
  interval_cases i
  · exact outT_row h0 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v0, a.v8, j0 ▸ (U 0 (by omega)).1⟩, ⟨_, _, b.v0, b.v8, k0 ▸ (U 0 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact outT_row h1 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v1, a.v9, j1 ▸ (U 1 (by omega)).1⟩, ⟨_, _, b.v1, b.v9, k1 ▸ (U 1 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact outT_row h2 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v2, a.v10, j2 ▸ (U 2 (by omega)).1⟩, ⟨_, _, b.v2, b.v10, k2 ▸ (U 2 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact outT_row h3 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v3, a.v11, j3 ▸ (U 3 (by omega)).1⟩, ⟨_, _, b.v3, b.v11, k3 ▸ (U 3 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact outT_row h4 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v4, a.v12, j4 ▸ (U 4 (by omega)).1⟩, ⟨_, _, b.v4, b.v12, k4 ▸ (U 4 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact outT_row h5 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v5, a.v13, j5 ▸ (U 5 (by omega)).1⟩, ⟨_, _, b.v5, b.v13, k5 ▸ (U 5 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact outT_row h6 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v6, a.v14, j6 ▸ (U 6 (by omega)).1⟩, ⟨_, _, b.v6, b.v14, k6 ▸ (U 6 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
  · exact outT_row h7 (by rintro _ (rfl | rfl); exacts [⟨_, _, a.v7, a.v15, j7 ▸ (U 7 (by omega)).1⟩, ⟨_, _, b.v7, b.v15, k7 ▸ (U 7 (by omega)).2⟩]) (List.getElem?_eq_getElem l)
#print axioms traceB_holds
end TowerProofs.SlotPrograms.Prog
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules.ChainCircuits TowerProofs.SlotPrograms
/-- the signer's words for u = H_202(al, H_201(ask)) -/
theorem full {P : TowerProofs.SlotPrograms.Prog} {n net chw u} (h : P.fullB n (tagCv net chw 201) (tagCv net chw 202) = true) (a0 a1 al) (e : ∀ i < 4, u i = (encW (hashT net chw 202 [al, hashT net chw 201 [a0, a1]])).l.getD i 0) :
    P.Holds (P.traceB n (tagCv net chw 201) (tagCv net chw 202) a0 a1 al) u := by
  rw [hashT_short _ _ (by simp) (by simp), hashT_short _ _ (by simp) (by simp)] at e; exact Prog.traceB_holds h a0 a1 al e
#print axioms full
-- the test passes with the tags in order and fails with them swapped
#guard (eb64.fullB 332 (tagCv 1 chid 201) (tagCv 1 chid 202), eb64.fullB 332 (tagCv 1 chid 202) (tagCv 1 chid 201)) == (true, false)
end CompiledCircuits.BlakeRowVerifier
