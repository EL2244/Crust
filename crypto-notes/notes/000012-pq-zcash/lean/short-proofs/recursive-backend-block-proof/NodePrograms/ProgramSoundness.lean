import NodePrograms.RowPolynomials
/-! Soundness side of seal_circuit_import. -/
set_option linter.deprecated false
namespace NodeLayerPrograms
open TowerField RowChecker CompiledCircuits Leaf LayoutChecks
open TowerProofs (Q)
section
variable {α : Type} (f : Nat → Nat → Nat → D α → D α → D α → D α) (z : α) (n : Nat) (m : Nat → α)
def quad4 (o : Nat) : D α := let g := fun i => if i < n then m i else z; ⟨g o, g (o + 1), g (o + 2), g (o + 3)⟩
def go : Nat → Nat → D α → D α
  | _, 0, s => s
  | i, c + 1, s => go (i + 1) c (f (i / 16) (8 * min 8 (n - 8 * i)) (16 + (i % 16 == 0).toNat + 2 * (c == 0).toNat) s (quad4 z n m (8 * i)) (quad4 z n m (8 * i + 4)))
def kh (k : D α) : D α := f 0 64 28 k (go f z n m 0 16 k) (go f z n m 16 ((n + 7) / 8 - 16) k)
end
abbrev Cf := K → K → Dg → Dg → Dg → Dg × Dg
def fV (c : Cf) (t l fl : Nat) (k p q : Dg) : Dg := (c (n64 t) (n64 (l + 2 ^ 32 * fl)) k p q).1
variable (D : Nat → List (Nat × K)) (ad : Nat → Bool) (v : Nat → K)
def wit (x : Nat) : K := if fr ad x then alu (dv D v (256 * (x / 256) + 188)) (dv D v (256 * (x / 256) + 189)) (x % 256) else dv D v x
theorem wit_sub : ∀ l, nf ad l = true → lcv (wit D ad v) l = lcv v (LayoutChecks.sub D l)
  | [], _ => rfl
  | e :: l, h => by
    simp only [nf, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [LayoutChecks.sub, List.flatMap_cons, lcv_append, lcv_scale, kl_kT, lcv_cons, wit_sub l h.2, wit, h.1]; rfl
theorem dot_ok : ∀ ps : List (Lc × Lc), ps.all (fun p => nf ad p.1 && nf ad p.2) = true →
    dotv (wit D ad v) ps = dotv v (ps.map fun p => (LayoutChecks.sub D p.1, LayoutChecks.sub D p.2))
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, dotv, dotv, dot_ok l h.2, wit_sub D ad v _ h.1.1, wit_sub D ad v _ h.1.2]
theorem wit_lo {x} (h : x % 256 < 190) : wit D ad v x = dv D v x := if_neg (by simp [fr]; omega)
theorem d4_ext {z : Nat → K} {o} {d : Dg} (h : ∀ j < 4, z (o + j) = d.l[j]!) : d4 z o = d :=
  Leaf.D.ext (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) (h 3 (by omega))
theorem bitK_inj {a b} (h : bitK a = bitK b) : a = b := by revert a b; decide
theorem all_range {p : Nat → Bool} {n} (h : (List.range n).all p = true) (i) (e : i < n := by omega) : p i = true := List.all_eq_true.1 h i (List.mem_range.2 e)
variable {D ad} {P : Pg} {W : Nat → Q} {inv : Array Q} {Lg} (S : Sat P W Lg) {has : RowChecker.Row → Bool} (hh : ∀ r, has r = true → r.Holds (val W inv)) {c0 : Nat}
theorem hv_ok (x i) : lcv (val W inv) (hv x i) = kT (hf (i % 2) (W x[i / 2]!)) := by
  rw [hv, lcv_var, val_at (by omega), atom, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
include S in
theorem cst_ok (a) : lcv (val W inv) (cst a) = kT a := by rw [cst, lcv_cons, val0 S.one, RowChecker.kT_mul]; simp
include hh
theorem eqv {j l} (e : has ⟨[], kl (D j) ++ l⟩ = true) : dv D (val W inv) j = (lcv (val W inv) l).c0 := congrArg _ ((holds_eq _ _ _).1 (hh _ e))
include S
theorem blk_ok {b} (hc : c0 ≤ P.ca.size) (h : blkOk P D ad has c0 b = true) : let z := blk (wit D ad (val W inv)) b
    BK Lg z ∧ (1 ≤ b ∧ b ≤ c0 → ∃ hi, Lg (ctr P P.ca[b - 1]!).1 (ctr P P.ca[b - 1]!).2 (d4 z 176) (d4 z 168) (d4 z 172) (d4 z 184) hi) := by
  intro z
  have z1 : ∀ j < 190, dv D (val W inv) (256 * b + j) = z j := fun j e => (wit_lo _ _ _ (by omega)).symm
  have zk : ∀ j, lcv (val W inv) (kl (D j)) = kT (dv D (val W inv) j) := fun _ => kl_kT ..
  have pv : ∀ {j} i, i < 64 → okb (kl (D j)) = true → lcv (val W inv) (pl isb i (kl (D j))) = kT (bitK ((dv D (val W inv) j).getLsbD i)) :=
    fun _ e a => pl_val a e
  rw [blkOk, Bool.and_eq_true] at h
  obtain ⟨ha, h⟩ := h
  have al : Block.AluRel z := by
    have z0 : ∀ j < 256, z j = if j = 192 || !ad b && decide (190 ≤ j ∧ j < 192) then alu (z 188) (z 189) j else dv D (val W inv) (256 * b + j) := fun j e => by
      rw [← z1 188, ← z1 189] <;> try omega
      simp only [z, blk, wit, fr, show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega]
    cases c : ad b
    · unfold Block.AluRel Block.cin
      rw [z0 190, z0 191, z0 192, c] <;> try omega
      exact alu_ok _ _
    simp only [c, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ha z0
    obtain ⟨⟨a1, a2⟩, a3⟩ := ha
    have bt : ∀ j, 188 ≤ j → j < 192 → ∀ i < 64, lcv (val W inv) (pl isb i (kl (D (256 * b + j)))) = kT (bitK ((z j).getLsbD i)) := fun j p q i e => by
      rw [pv i e (List.all_eq_true.1 a1 j (List.mem_range'_1.2 ⟨p, q⟩)), z0 j (by omega), if_neg (by simp; omega)]
    have cr := (Word.carry_iff (z 188) (z 189) (Block.cin z) (fun i => if i < 64 then (z 190).getLsbD i else (z 191).getLsbD 0) 64).1 ⟨by
      have := (holds_eq _ _ _).1 (hh _ a2)
      rw [bt, bt] at this <;> try omega
      exact bitK_inj (RowChecker.kT_inj this), fun i l => by
      have := (holds_mul _ _ _ _).1 (hh _ (Bool.and_eq_true_iff.1 (all_range a3 i)).2)
      have y : lcv (val W inv) (if i < 63 then pl isb (i + 1) (kl (D (256 * b + 190))) else pl isb 0 (kl (D (256 * b + 191)))) =
          kT (bitK (if i + 1 < 64 then (z 190).getLsbD (i + 1) else (z 191).getLsbD 0)) := by
        split
        · rw [bt, if_pos] <;> omega
        · rw [bt, if_neg] <;> omega
      rw [lcv_append, lcv_append, lcv_append, y, bt, bt, bt] at this <;> try omega
      simp only [RowChecker.kT_add, ← bitK_xor, RowChecker.kT_mul] at this
      have := RowChecker.kT_inj this
      simp only [l, ite_true]
      revert this
      generalize ((z 188).getLsbD i ^^ _) = p; generalize ((z 189).getLsbD i ^^ _) = q; generalize ((z 190).getLsbD i ^^ _) = r
      cases p <;> cases q <;> cases r <;> simp [bitK]⟩
    refine ⟨BitVec.eq_of_getLsbD_eq fun i l => ?_, ?_, fun i l => ?_, by rw [z0 192 (by omega)]; rfl⟩
    · rw [BitVec.getLsbD_add_add_bool l, ← cr i (by omega), if_pos l, BitVec.getLsbD_xor, BitVec.getLsbD_xor, Bool.xor_assoc]
    · simpa [BitVec.carry, Nat.mod_eq_of_lt (z 188).isLt, Nat.mod_eq_of_lt (z 189).isLt, -BitVec.getLsbD_eq_getElem] using cr 64 (by omega)
    · by_cases e : i < 64
      · have := (holds_eq _ _ _).1 (hh _ ((Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 (all_range a3 i)).1).resolve_left (by simp; omega)))
        rw [bt] at this <;> try omega
        exact bitK_inj (b := false) (RowChecker.kT_inj this)
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
  clear_value z
  split at h
  swap
  · next c =>
    have : z 167 = 0#64 := (z1 167 (by omega)).symm.trans (eqv hh h)
    exact ⟨⟨fun p => by simp [this] at p, fun u _ p => by simp [this] at p, al⟩, fun e => absurd e c⟩
  next c =>
  have cl := S.calls P.ca[b - 1]! (by rw [getElem!_pos P.ca _ (by omega)]; exact Array.getElem_mem _)
  simp only [Bool.and_eq_true] at h
  generalize P.ca[b - 1]! = x at *
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩ := h
  have sel : ∀ {i j l}, i < 64 → j < 190 → has ⟨[(pl isb i (kl (D (256 * b + 167))), kl (D (256 * b + j)) ++ l)], []⟩ = true →
      (z 167).getLsbD i = true → z j = (lcv (val W inv) l).c0 := fun p q e y => by
    have := (holds_mul _ _ _ _).1 (hh _ e)
    rw [pv _ p r2, z1 _ (by omega), y, show kT (bitK true) = one from rfl, one_fmul, lcv_append, zk, z1 _ q] at this
    exact congrArg T.c0 ((fadd_eq _ _).1 this.symm)
  have w : ∀ u < 12, inW u < 190 := by decide
  have i1 : ∀ u < 12, z (inW u) = hf (u % 2) (W x[u / 2]!) := fun u e => by
    rw [← z1 _ (w u e), eqv hh (Bool.and_eq_true_iff.1 (all_range r4 u)).1, hv_ok]; rfl
  have o1 : ∀ u < 4, z (184 + u) = hf ((12 + u) % 2) (W x[(12 + u) / 2]!) ^^^ hf ((16 + u) % 2) (W x[(16 + u) / 2]!) := fun u e => by
    rw [← z1 _ (by omega), eqv hh (Bool.and_eq_true_iff.1 (all_range r5 u)).1, lcv_append, hv_ok, hv_ok]; rfl
  have o2 : (z 167).getLsbD 63 = true → ∀ u < 4, z (180 + u) = hf ((16 + u) % 2) (W x[(16 + u) / 2]!) ^^^ hf (u % 2) (W x[u / 2]!) := fun y u e => by
    rw [sel (by omega) (by omega) (Bool.and_eq_true_iff.1 (all_range r5 u)).2 y, lcv_append, hv_ok, hv_ok]; rfl
  rw [← (Leaf.D.ext (i1 0 (by omega)) (i1 1 (by omega)) (i1 2 (by omega)) (i1 3 (by omega)) : d4 z 176 = dg (W x[0]!) (W x[1]!)),
    ← (Leaf.D.ext (i1 4 (by omega)) (i1 5 (by omega)) (i1 6 (by omega)) (i1 7 (by omega)) : d4 z 168 = dg (W x[2]!) (W x[3]!)),
    ← (Leaf.D.ext (i1 8 (by omega)) (i1 9 (by omega)) (i1 10 (by omega)) (i1 11 (by omega)) : d4 z 172 = dg (W x[4]!) (W x[5]!)),
    ← show d4 z 184 = dg (W x[6]! + W x[8]!) (W x[7]! + W x[9]!) by
      simp only [dg, hf_add]; exact Leaf.D.ext (o1 0 (by omega)) (o1 1 (by omega)) (o1 2 (by omega)) (o1 3 (by omega))] at cl
  refine ⟨⟨fun _ => ⟨dg (W x[8]! + W x[0]!) (W x[9]! + W x[1]!), ?_, fun y => ?_⟩, fun u e y => ?_, al⟩, fun _ => ⟨_, cl⟩⟩
  · convert cl using 1
    · rw [← z1 _ (by omega), eqv hh r1, cst_ok S]; rfl
    refine BitVec.eq_of_getLsbD_eq fun i e => ?_
    have := all_range r3 i
    rw [BitVec.getLsbD_and]
    split at this
    · next y =>
      have := (holds_eq _ _ _).1 (hh _ this)
      rw [pv _ e r2, cst_ok S, z1 _ (by omega)] at this
      rw [y, bitK_inj (RowChecker.kT_inj this), Bool.and_true]
    · next y => rw [Bool.eq_false_iff.2 y, Bool.and_false]; exact ((Bool.not_eq_true' _).mp this).symm
  · simp only [dg, hf_add]; exact Leaf.D.ext (o2 y 0 (by omega)) (o2 y 1 (by omega)) (o2 y 2 (by omega)) (o2 y 3 (by omega))
  · exact (sel (by omega) (by omega) (Bool.and_eq_true_iff.1 (all_range r4 u)).2 y).trans (z1 _ (w u e))
theorem hdr_ok {cf : Cf} {ka n id rk} (h : hdrOk P D has c0 ka n id rk = true) {w} (hw : ∀ x, x % 256 < 190 → dv D (val W inv) x = w x)
    (cl : ∀ b, 1 ≤ b → b ≤ c0 → (cf (ctr P P.ca[b - 1]!).1 (ctr P P.ca[b - 1]!).2 (d4 w (256 * b + 176)) (d4 w (256 * b + 168)) (d4 w (256 * b + 172))).1 =
      d4 w (256 * b + 184)) : let m := fun i => w (mc (c0 - (n + 7) / 8) i)
    kh (fV cf) 0 n m ka = d4 w 169 ∧ m 0 = n64 id ∧ m 1 = n64 rk ∧ (∀ j < 4, m (2 + j) = n64 P.pre[j]!) ∧
      ∀ j < (if P.G = 0 then n - 6 else 4), m (6 + j) = hf (j % 2) (W (1 + j / 2)) := by
  intro m
  have hm : ∀ i, m i = w (mc (c0 - (n + 7) / 8) i) := fun _ => rfl
  clear_value m
  simp only [hdrOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
  generalize hn : (n + 7) / 8 = nh at *
  generalize e0 : c0 - nh = h0 at *
  have mm : ∀ i, dv D (val W inv) (mc h0 i) = m i := fun i => (hw _ (by unfold mc; omega)).trans (hm i).symm
  have key : ∀ b, ((List.range 4).all fun j => has ⟨[], kl (D (256 * b + (176 + j))) ++ cst ka.l[j]!⟩) = true → d4 w (256 * b + 176) = ka :=
    fun b e => d4_ext fun j p => by rw [← hw _ (by omega), Nat.add_assoc, eqv hh (all_range e j), cst_ok S]; rfl
  have cp : ∀ a b, a % 256 < 180 → ((List.range 4).all fun j => has ⟨[], kl (D (a + j)) ++ kl (D (256 * b + (184 + j)))⟩) = true →
      d4 w a = d4 w (256 * b + 184) := fun a b p e => by
    have : ∀ j < 4, w (a + j) = w (256 * b + 184 + j) := fun j q => by
      rw [← hw _ (by omega), ← hw _ (by omega), Nat.add_assoc]; exact eqv hh (all_range e j)
    exact Leaf.D.ext (this 0 (by omega)) (this 1 (by omega)) (this 2 (by omega)) (this 3 (by omega))
  have q : ∀ i < nh, ∀ o ≤ 4, quad4 0 n m (8 * i + o) = d4 w (256 * (h0 + i) + (168 + o)) := fun i p o r => by
    have : ∀ j < 4, (if 8 * i + o + j < n then m (8 * i + o + j) else 0) = w (256 * (h0 + i) + (168 + o) + j) := fun j s => by
      rw [show 256 * (h0 + i) + (168 + o) + j = mc h0 (8 * i + o + j) by unfold mc; omega]
      split
      · exact hm _
      · rw [← hm, ← mm, eqv hh (List.all_eq_true.1 a2 _ (List.mem_range'_1.2 (by omega)))]; rfl
    exact Leaf.D.ext (this 0 (by omega)) (this 1 (by omega)) (this 2 (by omega)) (this 3 (by omega))
  have g : ∀ c i, (i + c = 15 ∨ 16 ≤ i ∧ i + c + 1 = nh) → go (fV cf) 0 n m i (c + 1) (d4 w (256 * (h0 + i) + 176)) = d4 w (256 * (h0 + i + c) + 184) := fun c => by
    have st : ∀ c i, (i + c = 15 ∨ 16 ≤ i ∧ i + c + 1 = nh) → go (fV cf) 0 n m i (c + 1) (d4 w (256 * (h0 + i) + 176)) =
        go (fV cf) 0 n m (i + 1) c (d4 w (256 * (h0 + i) + 184)) := fun c i e => by
      have := cl (h0 + i) (by omega) (by omega)
      rw [of_decide_eq_true (Bool.and_eq_true_iff.1 (all_range a1 i)).1, show (i == 15 || i == nh - 1) = (c == 0) by
        rw [Bool.eq_iff_iff]; simp; omega] at this
      rw [go, ← this, q i (by omega) 4 le_rfl, show quad4 0 n m (8 * i) = _ from q i (by omega) 0 (by omega)]; rfl
    induction c with
    | zero => exact fun i e => st 0 i e
    | succ c ih =>
      intro i e
      have := (Bool.and_eq_true_iff.1 (all_range a1 (i + 1))).2
      rw [if_neg (by omega)] at this
      rw [st _ i e, ← show _ = d4 w (256 * (h0 + i) + 184) from cp _ _ (by omega) this, ih (i + 1) (by omega), show h0 + (i + 1) + c = h0 + i + (c + 1) by omega]
  have k : ∀ i, i = 0 ∨ i = 16 → d4 w (256 * (h0 + i) + 176) = ka := fun i e => key _ (by
    have := (Bool.and_eq_true_iff.1 (all_range a1 i)).2
    rwa [if_pos e] at this)
  refine ⟨?_, (mm _).symm.trans ((eqv hh b1).trans (by rw [cst_ok S]; rfl)), (mm _).symm.trans ((eqv hh b2).trans (by rw [cst_ok S]; rfl)),
    fun j e => (mm _).symm.trans ((eqv hh (all_range b3 j)).trans (by rw [cst_ok S]; rfl)), fun j e => (mm _).symm.trans ((eqv hh (all_range b4 j e)).trans ?_)⟩
  · have g1 := g 15 0 (by omega)
    have g2 := g (nh - 17) 16 (by omega)
    rw [k _ (by omega)] at g1 g2
    have := cl c0 (by omega) le_rfl
    rw [a3, key _ a4, cp _ _ (by omega) a5, cp _ _ (by omega) a6, ← cp _ _ (by omega) a7] at this
    rw [kh, g1, hn, show nh - 16 = nh - 17 + 1 by omega, g2, show h0 + 16 + (nh - 17) = c0 - 1 by omega]
    exact this
  · rw [lcv_var, val_at (by omega), atom, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
omit hh
theorem has_ok {tp md zz} (k : okT P inv tp = true) (hz : ∀ i, zz i = true → val W inv i = 0#64) :
    ∀ r, hasB 0 isb (inK (table P inv tp zz md) (index (table P inv tp zz md))) r = true → r.Holds (val W inv) :=
  hasB_ok (val0 S.one) val_b fun p e => by
    simp only [inK, Bool.and_eq_true, decide_eq_true_eq] at e
    refine of_canon e.1 ?_
    rcases List.mem_cons.1 (List.mem_toArray.1 (Array.mem_of_getElem? e.2)) with z | z
    · rw [z]; rfl
    · obtain ⟨r, -, z⟩ := List.mem_flatMap.1 z
      exact polys_ok (okT_ok k).1 S (okT_ok k).2 hz r _ z
/-- Words that meet the program give the block checks, w 168 = 1 and (glueC c).Sat on circuit c, public words (h, id, rank, 0), h = kh(m), m = (id, rank, P.pre[0..3], ...);
from index 6, m holds the halves hf of W (1 + j / 2), for n - 6 entries if P.G = 0 and 4 otherwise -/
theorem seal_circuit_import {cf : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → cf t lf k p q = (lo, hi)) {tp md c ka id rk}
    (h : implies P inv tp D ad c0 md c ka id rk = true) : let w := wit D ad (val W inv); let n := 10 + na P; let m := fun i => w (mc (c0 - (n + 7) / 8) i)
    (w 168 = 1#64 ∧ (∀ b < wd c 7, BK Lg (blk w b)) ∧ (glueC c).Sat w) ∧ w 173 = n64 id ∧ w 174 = n64 rk ∧ w 175 = 0 ∧
    kh (fV cf) 0 n m ka = d4 w 169 ∧ m 0 = n64 id ∧ m 1 = n64 rk ∧ (∀ j < 4, m (2 + j) = n64 P.pre[j]!) ∧
      ∀ j < (if P.G = 0 then n - 6 else 4), m (6 + j) = hf (j % 2) (W (1 + j / 2)) := by
  intro w n m
  simp only [implies, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k, c1⟩, c2⟩, a1⟩, a2⟩, a3⟩, a4⟩, r⟩, b⟩, h⟩ := h
  have hh := has_ok (md := md) (zz := fun _ => false) S k nofun
  have E : ∀ {j a}, j < 190 → hasB _ _ _ ⟨[], kl (D j) ++ cst a⟩ = true → w j = a := fun p e =>
    (wit_lo _ _ _ (by omega)).trans ((eqv hh e).trans (by rw [cst_ok S]; rfl))
  have B := fun i e => blk_ok S hh c1 (all_range b i e)
  refine ⟨⟨E (by omega) a1, fun i e => (B i e).1, (rowsG_iff _ _).1 fun x y => ?_⟩, E (by omega) a2, E (by omega) a3, E (by omega) a4,
    hdr_ok S hh h (fun x e => (wit_lo _ _ _ e).symm) fun i p q => ?_⟩
  · have := List.all_eq_true.1 r x y
    simp only [Bool.and_eq_true] at this
    exact (dot_ok _ _ _ _ this.1.1).trans ((hh _ this.2).trans (wit_sub _ _ _ _ this.1.2).symm)
  · obtain ⟨_, e⟩ := (B i (by omega)).2 ⟨p, q⟩
    exact congrArg Prod.fst (hL _ _ _ _ _ _ _ e)
end NodeLayerPrograms
#print axioms NodeLayerPrograms.seal_circuit_import
