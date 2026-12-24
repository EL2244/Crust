import BlakeMatrices.Block
/-! Uniqueness and existence of the derived words. -/
set_option linter.unusedSimpArgs false
namespace Block
open Bits BlakeCompression GeneratorSemantics
/-- words the block derives: 0..165 (sums, majorities), the output words 184..187, word 190, the carry word 191 (its carry-in bit 1 is an input) and the and-word 192 -/
def derived (j : Nat) : Prop := j < 166 ∨ (184 ≤ j ∧ j < 188) ∨ j = 190 ∨ j = 191 ∨ j = 192
theorem word_of_halves (z z' : Nat → BitVec 64) (j) (h0 : half z (2*j) = half z' (2*j)) (h1 : half z (2*j+1) = half z' (2*j+1)) : z j = z' j := by
  unfold half at h0 h1
  rw [show 2*j/2 = j by omega, show 2*j%2 = 0 by omega] at h0
  rw [show (2*j+1)/2 = j by omega, show (2*j+1)%2 = 1 by omega] at h1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases a : i < 32
  · have := congrArg (·.getLsbD i) h0; simpa [a, -BitVec.getLsbD_eq_getElem] using this
  · have := congrArg (·.getLsbD (i-32)) h1
    simpa [show i - 32 < 32 by omega, show 32 + (i-32) = i by omega, -BitVec.getLsbD_eq_getElem] using this
def uq (p : Nat) : Nat := if p < 312 then p else p + (p - 312) / 5
theorem P_uq (p) (h : p < 332) : P (uq p) = .var p ∧ uq p < 336 := by
  unfold P uq; split
  · simp_all; omega
  · rw [if_neg (by omega), if_neg (by omega)]; exact ⟨by congr 1; omega, by omega⟩
theorem in_eq {z z' : Nat → BitVec 64} (hin : ∀ j, 168 ≤ j → j < 180 → z j = z' j) (ht : z 166 = z' 166)
    (hl : z 167 &&& 0x010000ff000000ff#64 = z' 167 &&& 0x010000ff000000ff#64) :
    halves z 352 8 = halves z' 352 8 ∧ halves z 336 16 = halves z' 336 16 ∧ iv z = iv z' ∧ half z 334 &&& 0xff#32 = half z' 334 &&& 0xff#32 ∧ half z 335 &&& 0xff#32 = half z' 335 &&& 0xff#32 := by
  have hh : ∀ q n, 336 ≤ q → q + n ≤ 360 → halves z q n = halves z' q n := by
    intro q n a b; unfold halves; rw [List.map_inj_left]; intro x hx
    rw [List.mem_range'_1] at hx; unfold half; rw [hin _ (by omega) (by omega)]
  refine ⟨hh _ _ (by omega) (by omega), hh _ _ (by omega) (by omega), ?_, ?_, ?_⟩
  · have := congrArg (·.getLsbD 56) hl
    simp only [BitVec.getLsbD_and, show (0x010000ff000000ff#64).getLsbD 56 = true by decide, Bool.and_true] at this
    unfold iv oneBit; rw [this]
  · have := congrArg (BitVec.extractLsb' 0 32) hl
    simp only [BitVec.extractLsb'_and] at this; exact this
  · have := congrArg (fun x => BitVec.extractLsb' 32 32 x &&& 0xff#32) hl
    simp only [BitVec.extractLsb'_and, BitVec.and_assoc] at this; exact this
/-- Two solutions with the same inputs (message, key, tweak, the used bits of the length/flags word, adder inputs, carry in) agree on every derived word. -/
theorem unique (z z' : Nat → BitVec 64) (h : Sat z) (h' : Sat z') (hin : ∀ j, 168 ≤ j → j < 180 → z j = z' j) (ht : z 166 = z' 166)
    (hl : z 167 &&& 0x010000ff000000ff#64 = z' 167 &&& 0x010000ff000000ff#64)
    (hx : z 188 = z' 188) (hy : z 189 = z' 189) (hc : cin z = cin z') : ∀ j, derived j → z j = z' j := by
  obtain ⟨t, o, -, a1, a2, a3, a4⟩ := (sat_iff z).1 h
  obtain ⟨t', o', -, b1, b2, b3, b4⟩ := (sat_iff z').1 h'
  obtain ⟨e1, e2, e3, e4, e5⟩ := in_eq hin ht hl
  unfold TraceRel at t t'; unfold HashRel at o o'
  rw [m0_val, s0_val] at t t'
  rw [e1, e2, e3, e4, e5, ht, ← t'] at t
  rw [e1, e2, e3, e4, e5, ht, ← o'] at o
  unfold pv at t; unfold halves at o; rw [List.map_inj_left] at t o
  have tp : ∀ p, p < 332 → half z p = half z' p := by
    intro p hp; have := t (uq p) (by rw [List.mem_range'_1]; have := (P_uq p hp).2; omega)
    rwa [(P_uq p hp).1, val, val, hv_half _ _ (by omega), hv_half _ _ (by omega)] at this
  rintro j (d | d | rfl | rfl | rfl)
  · exact word_of_halves _ _ _ (tp _ (by omega)) (tp _ (by omega))
  · exact word_of_halves _ _ _ (o _ (by rw [List.mem_range'_1]; omega)) (o _ (by rw [List.mem_range'_1]; omega))
  · rw [hx, hy, hc, ← b1] at a1; exact (BitVec.xor_right_inj _).1 a1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases c0 : i = 0
    · subst c0; rw [a2, b2, hx, hy, hc]
    by_cases c1 : i = 1
    · subst c1; exact hc
    · rw [a3 i (by omega), b3 i (by omega)]
  · rw [a4, b4, hx, hy]

theorem stepV_len (m s t) : (stepV m s t).length = s.length := by simp [stepV]
theorem rd_set (s : List W) (i j v) : rd (s.set i v) j = if i = j ∧ i < s.length then v else rd s j := by
  unfold rd; simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases a : i = j
  · subst a; by_cases b : i < s.length <;> simp [b]
  · simp [a]
theorem st_other (m s t j) (h : t.a ≠ j ∧ t.b ≠ j ∧ t.c ≠ j ∧ t.d ≠ j) : rd (stepV m s t) j = rd s j := by
  simp only [stepV, rd_set (j := j), h.1, h.2.1, h.2.2.1, h.2.2.2, false_and, if_false]
def T0 (m s t) := rd (stepT m s t) 0
def T1 (m s t) := rd (stepT m s t) 1
def T2 (m s t) := rd (stepT m s t) 2
theorem stepT_eq (m s t) : stepT m s t = [T0 m s t, T1 m s t, T2 m s t] := rfl
theorem st_a (m s t) (h : t.b ≠ t.a ∧ t.c ≠ t.a ∧ t.d ≠ t.a) (l : t.a < s.length) : rd (stepV m s t) t.a = T1 m s t := by
  simp only [stepV, rd_set (j := t.a), h.1, h.2.1, h.2.2, l, false_and, if_false, and_self, if_true]; rfl
theorem st_c (m s t) (h : t.b ≠ t.c) (l : t.c < s.length) : rd (stepV m s t) t.c = T2 m s t := by
  rw [stepV, rd_set, if_neg (fun x => h x.1), rd_set, if_pos ⟨rfl, by simpa using l⟩]; rfl
theorem round_len (s m) : (round s m).length = s.length := by simp only [round_eq, tab, List.foldl, stepV_len]
attribute [local irreducible] stepV T0 T1 T2 in
theorem last_round (s m) (l : s.length = 16) : ∀ i, i < 4 → rd (round s m) i = rd (runT m tab s) (28 + 6*i) ∧ rd (round s m) (i+8) = rd (runT m tab s) (29 + 6*((i+2)%4)) := by
  intro i hi
  simp only [round_eq, tab, List.foldl, runT, stepT_eq]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  constructor
  · rcases this with rfl | rfl | rfl | rfl <;> (repeat rw [st_other _ _ _ _ (by decide)]) <;>
      exact (st_a _ _ _ (by decide) (by simp only [stepV_len, l]; decide)).trans rfl
  · rcases this with rfl | rfl | rfl | rfl <;> (repeat rw [st_other _ _ _ _ (by decide)]) <;>
      exact (st_c _ _ _ (by decide) (by simp only [stepV_len, l]; decide)).trans rfl
theorem allT_last (n) : ∀ s m, s.length = 16 → ∀ i, i < 4 → rd (rounds (n+1) s m) i = rd (allT (n+1) s m) (48*n + (28 + 6*i)) ∧ rd (rounds (n+1) s m) (i+8) = rd (allT (n+1) s m) (48*n + (29 + 6*((i+2)%4))) := by
  induction n with
  | zero => intro s m l i hi; simpa only [rounds, allT, List.append_nil, Nat.mul_zero, Nat.zero_add] using last_round s m l i hi
  | succ n ih =>
    intro s m l i hi
    have e : ∀ k, rd (allT (n+1+1) s m) (48*(n+1) + k) = rd (allT (n+1) (round s m) (permute m)) (48*n + k) := by
      intro k; rw [allT]; unfold rd
      have hl : (runT m tab s).length = 48 := by rw [runT_len]; rfl
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
      congr 2; omega
    rw [e, e, rounds]; exact ih _ _ (by rw [round_len, l]) i hi
theorem allT_len (n) : ∀ s m, (allT n s m).length = 48 * n := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro s m; rw [allT, List.length_append, ih, runT_len, show tab.length = 16 from rfl]; omega
def pack (f : Nat → W) (j : Nat) : BitVec 64 := f (2*j+1) ++ f (2*j)
theorem half_pack (z f q) (h : z (q/2) = pack f (q/2)) : half z q = f q := by
  unfold half; rw [h]; unfold pack
  have : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases this with a | a
  · rw [a, show 2*(q/2) = q by omega]; exact BitVec.extractLsb'_append_eq_right
  · rw [a, show 2*(q/2)+1 = q by omega]; exact BitVec.extractLsb'_append_eq_left
/-- Completeness: any inputs that meet the selector condition extend to a solution. -/
theorem complete (z0 : Nat → BitVec 64) (hs : SelRel z0) : ∃ z, Sat z ∧ (∀ j, ¬ derived j → z j = z0 j) ∧ cin z = cin z0 := by
  let T := allT 7 (s0.map (val z0)) (m0.map (val z0))
  let S := rounds 7 (s0.map (val z0)) (m0.map (val z0))
  let f : Nat → W := fun q => if q < 332 then rd T (uq q) else rd S (q-368) ^^^ rd S (q-368+8)
  let co := decide ((z0 188).toNat + (z0 189).toNat + (cin z0).toNat ≥ 2 ^ 64)
  let z : Nat → BitVec 64 := fun j => if j < 166 ∨ (184 ≤ j ∧ j < 188) then pack f j
    else if j = 190 then z0 188 ^^^ z0 189 ^^^ (z0 188 + z0 189 + (BitVec.ofBool (cin z0)).setWidth 64)
    else if j = 191 then BitVec.ofNat 64 (co.toNat + 2 * (cin z0).toNat)
    else if j = 192 then z0 188 &&& z0 189 else z0 j
  have same : ∀ j, ¬ derived j → z j = z0 j := by
    intro j h; unfold derived at h
    simp only [z]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have sm : ∀ j, (166 ≤ j ∧ j < 184) ∨ j = 188 ∨ j = 189 → z j = z0 j := fun j h => same j (by unfold derived; omega)
  have z191 : z 191 = BitVec.ofNat 64 (co.toNat + 2 * (cin z0).toNat) := rfl
  have hc : cin z = cin z0 := by
    rw [cin, z191]; cases co <;> cases cin z0 <;> rfl
  have hf : ∀ q, q < 332 ∨ (368 ≤ q ∧ q < 376) → half z q = f q := fun q h => half_pack z f q (by simp only [z]; rw [if_pos (by omega)])
  obtain ⟨e1, e2, e3, e4, e5⟩ := in_eq (z := z) (z' := z0) (fun j a b => sm j (by omega)) (sm _ (by omega)) (by rw [sm 167 (by omega)])
  have es : s0.map (val z) = s0.map (val z0) := by rw [s0_val, s0_val, e1, e3, e4, e5, sm 166 (by omega)]
  have em : m0.map (val z) = m0.map (val z0) := by rw [m0_val, m0_val, e2]
  refine ⟨z, (sat_iff z).2 ⟨?_, ?_, ?_, ?_⟩, same, hc⟩
  · unfold TraceRel; rw [es, em]
    have lT : T.length = 336 := allT_len _ _ _
    apply List.ext_getElem (by rw [pv_len]; exact lT.symm)
    intro q h1 h2; rw [pv_len] at h1
    have : T[q] = rd T q := by simp [rd, List.getD_eq_getElem?_getD, lT, h1]
    refine Eq.trans ?_ this.symm
    simp only [pv, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    unfold P; split
    · rw [val, hv_half _ _ (by omega), hf _ (by omega)]; simp only [f, uq]; rw [if_pos (by omega), if_pos (by omega)]
    split
    · generalize hi : ((q - 312) / 6 + 2) % 4 = i
      have L := allT_last 6 (s0.map (val z0)) (m0.map (val z0)) rfl i (by omega)
      rw [val, val, val, hv_half _ _ (by omega), hv_half _ _ (by omega), hf _ (by omega), hf _ (by omega)]
      simp only [f, uq]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      rw [show 368 + i - 368 = i by omega, show 316 + 5*i + (316 + 5*i - 312)/5 = 48*6 + (28 + 6*i) by omega]
      rw [show 48*6 + (29 + 6*((i+2)%4)) = q by omega] at L
      show rd S i ^^^ rd S (i+8) ^^^ rd T _ = rd T q
      rw [show rd S i = rd T _ from L.1, show rd S (i+8) = rd T q from L.2, BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rw [val, hv_half _ _ (by omega), hf _ (by omega)]; simp only [f, uq]; rw [if_pos (by omega), if_neg (by omega)]
      congr 1; omega
  · unfold HashRel compressIV
    have := s0_val z; simp only [] at this ⊢
    rw [← this, ← m0_val, es, em]
    rw [show halves z 368 8 = (List.range 8).map (fun i => half z (368+i)) from rfl, List.map_inj_left]
    intro i hi; rw [List.mem_range] at hi
    rw [hf _ (by omega)]; simp only [f]; rw [if_neg (by omega), show 368 + i - 368 = i by omega]
  · intro u hu; rw [sm 167 (by omega), sm _ (by omega), sm (inW u) (by unfold inW; split <;> omega)]; exact hs u hu
  · unfold AluRel; rw [hc, sm 188 (by omega), sm 189 (by omega)]
    refine ⟨?_, ?_, ?_, rfl⟩
    · show _ ^^^ (z0 188 ^^^ z0 189 ^^^ _) = _
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rw [z191]; show _ = co; cases co <;> cases cin z0 <;> rfl
    · intro i hi; rw [z191, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow, Bool.and_false]
      have : 2^2 ≤ 2^i := Nat.pow_le_pow_right (by omega) hi
      cases co <;> cases cin z0 <;> simp <;> omega
/-- Words from 166 on that meet the hash, selector and adder relations extend to a solution. -/
theorem extend (z0 : Nat → BitVec 64) (o' : HashRel z0) (hs : SelRel z0) (ha : AluRel z0) : ∃ z, Sat z ∧ ∀ j, 166 ≤ j → z j = z0 j := by
  obtain ⟨z, h, same, hc⟩ := complete z0 hs
  have sm : ∀ j, (166 ≤ j ∧ j < 184) ∨ j = 188 ∨ j = 189 → z j = z0 j := fun j h => same j (by unfold derived; omega)
  obtain ⟨-, o, -, a1, a2, a3, a4⟩ := (sat_iff z).1 h
  obtain ⟨b1, b2, b3, b4⟩ := ha
  obtain ⟨e1, e2, e3, e4, e5⟩ := in_eq (z := z) (z' := z0) (fun j a b => sm j (by omega)) (sm _ (by omega)) (by rw [sm 167 (by omega)])
  have hx := sm 188 (by omega); have hy := sm 189 (by omega)
  unfold HashRel at o o'
  rw [e1, e2, e3, e4, e5, sm 166 (by omega), ← o'] at o
  unfold halves at o; rw [List.map_inj_left] at o
  refine ⟨z, h, fun j hj => Classical.byCases (p := derived j) ?_ (same j)⟩
  rintro (d | d | rfl | rfl | rfl)
  · omega
  · exact word_of_halves _ _ _ (o _ (by rw [List.mem_range'_1]; omega)) (o _ (by rw [List.mem_range'_1]; omega))
  · rw [hx, hy, hc, ← b1] at a1; exact (BitVec.xor_right_inj _).1 a1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases c0 : i = 0
    · subst c0; rw [a2, b2, hx, hy, hc]
    by_cases c1 : i = 1
    · subst c1; exact hc
    · rw [a3 i (by omega), b3 i (by omega)]
  · rw [a4, b4, hx, hy]
end Block
#print axioms Block.unique
#print axioms Block.complete
