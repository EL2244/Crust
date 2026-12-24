import CellSpec.WideCarryBlock
import CircuitAlgebra.WitnessTapes
namespace Wide
open BlakeCompression Bits
def Ok (l : List R3) : Prop := ∀ r ∈ l, r.1 &&& r.2.1 = r.2.2
theorem ad_eq (x y o : W) (h : (x ^^^ o <<< 1) &&& (y ^^^ o <<< 1) = o ^^^ o <<< 1) : ad x y o = x + y := by
  have c : ∀ i < 32, (o <<< 1).getLsbD i = BitVec.carry i x y false := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      intro hi; have := congrArg (·.getLsbD i) h; simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, ih (by omega)] at this
      rw [BitVec.carry_succ, BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_false (by omega), Nat.add_sub_cancel]; revert this
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases o.getLsbD i <;> cases BitVec.carry i x y false <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_add hi, ad, BitVec.getLsbD_xor, BitVec.getLsbD_xor, c i hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl
theorem gW_ok {p a b c d x y o} (h : Ok (gW p a b c d x y o).2) : Ok p.2 ∧ (gW p a b c d x y o).1 = g p.1 a b c d x y := by
  simp only [gW, hg, Ok, List.forall_mem_cons, row] at h ⊢; obtain ⟨h5, h4, h3, h2, h1, h0, h⟩ := h
  refine ⟨h, ?_⟩; rw [ad_eq _ _ _ h5, ad_eq _ _ _ h4, ad_eq _ _ _ h3, ad_eq _ _ _ h2, ad_eq _ _ _ h1, ad_eq _ _ _ h0]; rfl
variable (z : Nat → BitVec 64)
theorem round_ok {p m k} (h : Ok (roundW z p m k).2) : Ok p.2 ∧ (roundW z p m k).1 = round p.1 m := by
  unfold roundW at h ⊢; have h7 := gW_ok h; have h6 := gW_ok h7.1; have h5 := gW_ok h6.1; have h4 := gW_ok h5.1
  have h3 := gW_ok h4.1; have h2 := gW_ok h3.1; have h1 := gW_ok h2.1; have h0 := gW_ok h1.1
  refine ⟨h0.1, ?_⟩; dsimp only; rw [h7.2, h6.2, h5.2, h4.2, h3.2, h2.2, h1.2, h0.2]; rfl
theorem rounds_ok (n) : ∀ k p m, Ok (roundsW z n k p m).2 → Ok p.2 ∧ (roundsW z n k p m).1 = rounds n p.1 m := by
  induction n with
  | zero => exact fun _ _ _ h => ⟨h, rfl⟩
  | succ n ih => intro k p m h; have a := ih _ _ _ h; have b := round_ok z a.1; exact ⟨b.1, by rw [roundsW, a.2, b.2]; rfl⟩
/-- the carry block computes the same hash and selection relations as the narrow block -/
theorem wide_sound (h : Sat z) : Block.HashRel z ∧ Block.SelRel z := by
  refine ⟨?_, fun u hu b => ?_⟩
  · have e : (fin z).1 = _ := (rounds_ok z 7 0 _ _ h.1).2
    have o : ∀ i < 8, half z (368 + i) = rd (fin z).1 i ^^^ rd (fin z).1 (i + 8) := fun i hi => BitVec.xor_eq_zero_iff.1 (h.2.2 i hi).1
    have iv : ∀ i < 4, ivW z i = rd (Block.iv z) i := by intro i hi; unfold ivW Block.iv Block.oneBit; split <;> interval_cases i <;> rfl
    rw [iv 0 (by omega), iv 1 (by omega), iv 2 (by omega), iv 3 (by omega)] at e
    unfold Block.HashRel compressIV; refine Eq.trans ?_ (congrArg (fun s => (List.range 8).map fun i => rd s i ^^^ rd s (i + 8)) e)
    generalize (fin z).1 = s at o
    simp only [halves, List.range, List.range.loop, List.range', List.map, ← o 0 (by omega), ← o 1 (by omega), ← o 2 (by omega), ← o 3 (by omega), ← o 4 (by omega), ← o 5 (by omega), ← o 6 (by omega), ← o 7 (by omega)]
  · have := h.2.1 u hu; simp only [selA, selB, b, if_true, BitVec.allOnes_and] at this; exact BitVec.xor_eq_zero_iff.1 this
/-- If bit 56 of word 167 is set, words 190 to 193 hold the second half of the output. -/
theorem wide_high (h : Sat z) (one : (z 167).getLsbD 56 = true) : halves z 380 8 = (List.range 8).map fun i => rd (rounds 7 (halves z 352 8 ++ IV.take 4 ++
    [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) (halves z 336 16)) (i + 8) ^^^ rd (halves z 352 8) i := by
  have e : (fin z).1 = _ := (rounds_ok z 7 0 _ _ h.1).2
  simp only [ivW, one, if_true] at e
  refine Eq.trans ?_ (congrArg (fun s => (List.range 8).map fun i => rd s (i + 8) ^^^ rd (halves z 352 8) i) e)
  have o : ∀ i < 8, half z (380 + i) = rd (fin z).1 (i + 8) ^^^ half z (352 + i) := fun i hi => (BitVec.xor_eq_zero_iff.1 (h.2.2 i hi).2).trans (BitVec.xor_comm ..)
  generalize (fin z).1 = s at o
  simp only [halves, List.range, List.range.loop, List.range', List.map, o 0 (by omega), o 1 (by omega), o 2 (by omega), o 3 (by omega), o 4 (by omega), o 5 (by omega), o 6 (by omega), o 7 (by omega)]
  rfl
/-! The words that the prover derives from the inputs 166 to 183: carries and both halves of the output. -/
def carry (x y : W) : W := x &&& y ||| (x ^^^ y) &&& (x ^^^ y ^^^ (x + y))
/-- the three carry words of half a mixing step, and the new state -/
def halfG (s : List W) (a b c d : Nat) (m : W) (n1 n2 : Nat) : List W × List W :=
  let t := rd s a + rd s b; let s1 := s.set a (t + m); let s2 := s1.set d ((rd s1 d ^^^ rd s1 a).rotateRight n1); let s3 := s2.set c (rd s2 c + rd s2 d)
  (s3.set b ((rd s3 b ^^^ rd s3 c).rotateRight n2), [carry (rd s a) (rd s b), carry t m, carry (rd s2 c) (rd s2 d)])
/-- half-rounds h, h + 1, ..: the last state, and for each half-round and column its six carry words -/
def carries : Nat → Nat → List W → List W → List W × List (List W)
  | 0, _, s, _ => (s, [])
  | n+1, h, s, m =>
    let r := (List.range 4).foldl (fun (p : List W × List (List W)) c =>
      let e := h % 2; let b := 4 + (c + e) % 4; let k := 8 + (c + 2 * e) % 4; let d := 12 + (c + 3 * e) % 4
      let u := halfG p.1 c b k d (rd m (8 * e + 2 * c)) 16 12; let v := halfG u.1 c b k d (rd m (8 * e + 2 * c + 1)) 8 7
      (v.1, p.2 ++ [u.2 ++ v.2])) (s, [])
    let t := carries n (h + 1) r.1 (if h % 2 = 1 then permute m else m); (t.1, r.2 ++ t.2)
def fill : List (BitVec 64) :=
  let t := carries 14 0 (halves z 352 8 ++ [ivW z 0, ivW z 1, ivW z 2, ivW z 3, half z 332, half z 333, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) (halves z 336 16)
  let f (q : Nat) : W := if q < 332 then rd (t.2.getD (4 * (q / 24) + q % 4) []) (q / 4 % 6) else if q < 368 then half z q else if q < 376 then rd t.1 (q - 368) ^^^ rd t.1 (q - 360)
    else if q < 380 then rd (t.2.getD (q - 324) []) 5 else if q < 388 then half z (q - 28) ^^^ rd t.1 (q - 372) else half z q
  (List.range 256).map fun j => f (2 * j + 1) ++ f (2 * j)
instance : Decidable (Sat z) := by unfold Sat; infer_instance
/-- the call that hashes the empty string -/
def emptyCall : List (BitVec 64) := fill fun j => if j = 167 then 0x100000b00000000 else if 176 ≤ j then (RowChecker.unflat IV).getD (j - 176) 0 else 0
/-- The model has a solution, whose output is the published digest of the empty string. It has none once bit 0 of word 40, a carry bit, is flipped. -/
theorem wide_solution : Sat (emptyCall.getD · 0) ∧ (emptyCall.drop 184).take 4 = [0xa6a1f9f5b94913af, 0x49c9dc36ea4d40a0, 0xb712c1adc925cb9b, 0x62321fe4ca939acc] ∧
    ¬ Sat ((emptyCall.modify 40 (· ^^^ 1)).getD · 0) := by decide +kernel
end Wide
#print axioms Wide.wide_sound
#print axioms Wide.wide_high
#print axioms Wide.wide_solution
