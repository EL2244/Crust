import ShannonKEM.Specification.DecoderCircuit.OnePolynomial
import ShannonKEM.Background.Circuits.HashCalls
import ShannonKEM.Background.Circuits.Remainders
import ShannonKEM.DecryptionFailures.RandomCoding.IndependentBlocks
/-! This file builds circuits for the message code and bounds their numbers of gates. By `sentCost`,
at most `sentG` gates compute the slots that a message selects. The main result, `readCost`, gives,
under conditions on the parameters of the code, a circuit of at most `readG` gates that returns the
message whenever `Decodable` holds for it. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon Sum
variable {X : Type} {W : Wires X} {h p u b n e e' cs lm : ℕ}
/-- Shifting and adding takes `3 h` gates for each bit of the multiplier. -/
theorem shiftAndAddV : ∀ (k : ℕ) (W : Wires X) (f : X → ℕ) (a : X → Symbol h), ShannonKEM.Num k W f → HasV W a → Cost (k * (h * 3)) W (vec fun x => shiftAndAdd p k (f x) (a x))
  | 0, _, _, _, _, _ => .done (HasV.vec fun _ => .const 0)
  | k + 1, W, f, a, hf, ha => by
    refine (((Cost.vec (v := fun x => timesX p (a x)) fun i => Has.op (fun u v => (if i.1 = 0 then 0 else u) + if p.testBit i then v else 0) (Gates.has_bit ha _) (Gates.has_bit ha _)).next
      (shiftAndAddV k _ _ _ hf.half fun i => .new ⟨i, rfl⟩)).next (Cost.vec fun i => (C1.op (m := 0) (· + ·) (C1.op (m := 0) (fun s v => if s = 1 then v else 0)
        (ShannonKEM.Num.low fun j => (hf j).old) (ha i).old.c1) (Has.c1 (.new ⟨i, rfl⟩))).congr fun x => ?_)).le (by rw [Nat.card_fin, Nat.succ_mul k]; omega)
    simp only [bit_one, shiftAndAdd, Pi.add_apply]; split <;> rfl
/-- So a product in the field takes `3 h²` gates. -/
theorem mulV {f : X → ℕ} {a : X → Symbol h} (hf : ShannonKEM.Num h W f) (ha : HasV W a) :
    Cost (h * (h * 3)) W (vec fun x => mul p (f x) (a x)) := by
  simpa only [mul_eq_shiftAndAdd] using shiftAndAddV (p := p) h W f a hf ha
/-- One more than the remainder of a `k`-bit number modulo a constant. -/
theorem residueSuccV {N : ℕ} (N0 : 0 < N) (hN : N ≤ 2 ^ h) (k : ℕ) {z : X → ℕ → Bit} (hz : HasV W z) :
    Cost (k * (h * 5 + 7) + h * 2) W (vec (bnum h fun x => 1 + toNumber (z x) k % N)) :=
  ((Gates.residue N0 hN k z hz).next (addc h 1 _ (fun _ => False) _ (fun i => .new ⟨i.castSucc, rfl⟩) (.const _))).out
    fun g ⟨i, q⟩ => .inl ⟨i, by simpa only [bnum, ite_false, Nat.add_zero, Nat.add_comm 1] using q⟩
/-- The cost of turning 32 hashed bits into a nonzero multiplier. -/
theorem facV (h0 : 0 < h) {z : X → ℕ → Bit} (hz : HasV W z) : Cost (h * 162 + 224) W (vec (bnum h fun x => 1 + toNumber (z x) 32 % (2 ^ h - 1))) :=
  (residueSuccV (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))) (Nat.sub_le _ 1) 32 hz).le (by omega)
/-- The slot in one component is an additive function of the two symbols, which bounds its cost. -/
theorem slotV (c : ℕ) {a : X → Symbol h} {v : X → Symbol u} (ha : HasV W a) (hv : HasV W v) : Cost (b * ((h + u) * 2)) W (vec fun x => slot b p (a x) (v x) c) :=
  (linear (fun z : Fin h ⊕ Fin u → Bit => slot b p (z ∘ inl) (z ∘ inr) c) (fun z z' => by
    show slot b p ((z ∘ inl) + (z' ∘ inl)) ((z ∘ inr) + (z' ∘ inr)) c = _
    simp only [slot, ← ReedSolomon.ev_add, bit_add]
    exact congrArg _ (funext fun d => funext fun x => by simp only [Pi.add_apply]; split <;> rfl)) (v := fun x => Sum.elim (a x) (v x)) fun | inl j => ha j | inr j => hv j).le
    (by simp only [Nat.card_sum, Nat.card_fin]; exact Nat.le_refl _)
/-- Clipping a distance to an interval takes 210 gates. -/
theorem clampV {lo clip : ℕ} {d : X → ℕ} (hd : ShannonKEM.Num 15 W d) (bd : ∀ x, d x < 2 ^ 15) (ok : lo < 2 ^ 15 ∧ clip < 2 ^ 15) : Cost 210 W (vec (bnum 15 fun x => max lo (min clip (d x)))) :=
  (muxv (f := fun x => min clip (d x)) hd (numc clip) (fun x => ⟨bd x, ok.2⟩) hd (numc clip) fun x => by split <;> omega).bind fun V _ t =>
    muxv (hasV t) (numc lo) (fun x => ⟨by omega, ok.1⟩) (numc lo) (hasV t) fun x => by split <;> omega
attribute [local irreducible] Level.gates Level.Wins
/-- This gives a circuit that decodes the polynomial described by `L`, when the metric of a symbol
costs at most `cs` gates. -/
theorem oneCost (L : Level) {m : ℕ} (ok : L.Small n m e) (lin : Lin e (L.codeword (n := n))) {d : X → Fin n → Symbol L.h → ℕ} {pd : X → Fin n → Symbol L.h} (hp : HasM W pd)
    (sc : ∀ (V : Wires X), (∀ {g}, Has W g → Has V g) → ∀ i (a : X → Symbol L.h), HasV V a → Cost cs V (vec (bnum 15 fun x => max L.lo (min L.clip (d x i (a x)))))) :
    ∃ r : X → Fin L.k → Symbol L.h, (∀ x c, L.Wins (fun i a => max L.lo (min L.clip (d x i a))) (pd x) c → r x = c) ∧ Cost (n * 2 ^ L.h * cs + L.gates n cs) W (ent r) := by
  obtain ⟨r, a, c⟩ := levelCost L ok.1 lin (W := ShannonKEM.both W fun w => ∃ v : Fin n × Symbol L.h, vec (bnum 15 fun x => max L.lo (min L.clip (d x v.1 v.2))) w)
    (s := fun x i a => max L.lo (min L.clip (d x i a))) (fun i a j => .new ⟨(i, a), j, rfl⟩) (fun _ _ _ => by omega) (pd := pd) (fun i j => (hp i j).old) fun V up => sc V fun q => up q.old
  have c := (Cost.all _ fun v : Fin n × Symbol L.h => sc W id v.1 (fun _ => v.2) fun _ => .const _).next c
  rw [Nat.card_prod, Nat.card_fin, size_sy] at c
  exact ⟨r, a, c⟩
variable (C : MessageCode) {w T : X → ℕ → ℕ → Bit} {y : X → ℕ → Bit}
/-- These wires carry the multipliers of all inner blocks. -/
def facs (w : X → ℕ → ℕ → Bit) : Wires X := fun g => ∃ i : Fin C.n, ShannonKEM.both (vec (bnum C.first.h fun x => 1 + toNumber (fun j => C.blockStream (w x) i (32 + j)) 32 % (2 ^ C.first.h - 1)))
  (vec (bnum C.second.h fun x => 1 + toNumber (fun j => C.blockStream (w x) i (64 + j)) 32 % (2 ^ C.second.h - 1))) g
/-- The gates for the multipliers of all inner blocks. -/
def MessageCode.facG : ℕ := C.n * ((C.first.h + C.second.h) * 162 + 448)
/-- The gates that turn a pair of symbols into the slots of one inner block. -/
def MessageCode.pairG : ℕ := C.first.h * (C.first.h * 3) + C.second.h * (C.second.h * 3) + C.G * (C.b * ((C.first.h + C.second.h) * 2))
/-- The multipliers are computed from the strings hashed from the tag. -/
theorem facsV (ok : 0 < C.first.h ∧ 0 < C.second.h) (hw : HasM W w) : Cost C.facG W (facs C w) :=
  (Cost.all _ fun _ => (facV ok.1 fun _ => hw _ _).both (facV ok.2 fun _ => hw _ _)).le (by rw [Nat.card_fin]; exact Nat.mul_le_mul_left _ (by omega))
/-- Given the multipliers, a circuit applies them to a pair of symbols and computes the slots that it
selects. -/
theorem pairV (hf : ∀ g, facs C w g → Has W g) (i : Fin C.n) {a : X → Symbol C.first.h} {v : X → Symbol C.second.h} (ha : HasV W a) (hv : HasV W v) : Cost C.pairG W (ent fun x (c : Fin C.G) =>
    slot C.b C.p (times C.first (toNumber (fun j => C.blockStream (w x) i (32 + j)) 32) (a x)) (times C.second (toNumber (fun j => C.blockStream (w x) i (64 + j)) 32) (v x)) c) :=
  (((mulV (fun j => hf _ ⟨i, .inl ⟨j, rfl⟩⟩) ha).both (mulV (fun j => hf _ ⟨i, .inr ⟨j, rfl⟩⟩) hv)).next
    (Cost.all _ fun c : Fin C.G => slotV c (fun j => .new (.inl ⟨j, rfl⟩)) fun j => .new (.inr ⟨j, rfl⟩))).le (by rw [Nat.card_fin]; exact Nat.le_refl _)
/-- This bounds the number of gates that compute the numbers of the selected slots. -/
def MessageCode.sentG : ℕ := C.facG + (C.n * C.first.h * (C.first.k * C.first.h * 2) + C.n * C.second.h * (C.second.k * C.second.h * 2)) + C.n * C.pairG
/-- The circuit for the selected slots computes the multipliers, the two codewords, and then the slots
of each inner block. -/
theorem sentCost (ok : 0 < C.first.h ∧ 0 < C.second.h) {μ : X → Fin lm → Bit} (hw : HasM W w) (hm : HasV W μ) :
    Cost C.sentG W (ent fun x (j : Fin (C.n * C.G)) (i : ℕ) => bit ((C.selectedSlot (w x) (μ x) j).testBit i = true)) := by
  have o (L : Level) (off) := addCost (w := L.codeword (n := C.n)) (fun c c' i => ReedSolomon.ev_add _ c c') (c := fun x => L.coef off (μ x)) fun _ _ => Gates.has_bit hm _
  refine ((((facsV C ok hw).both ((o C.first 0).both (o C.second (C.first.h * C.first.k)))).next (Cost.all _ fun i => pairV C (fun _ q => .new (.inl q)) i
    (fun j => .new (.inr (.inl ⟨i, j, rfl⟩))) fun j => .new (.inr (.inr ⟨i, j, rfl⟩)))).out (HasM.ent fun j i => ?_)).le (by rw [Nat.card_fin]; exact Nat.le_refl _)
  simp only [MessageCode.selectedSlot, MessageCode.slotNumber, Nat.testBit_two_pow_mul_add _ (Numerals.val_lt _)]
  split
  · exact .inl ⟨(Basic.rp j).1, (Basic.rp j).2, ⟨i, ‹_›⟩, funext fun x => (num_bit _ _ i ‹_›).trans (dite_eq_left ‹_›)⟩
  · exact .const _
/-- The gates for a look-up in a table of `2 ^ h` numbers of 15 bits. -/
def lookG (h : ℕ) : ℕ := 2 ^ h * (h * 2) + 15 * (2 ^ h * 2)
/-- This bounds the number of gates that decode the message. -/
def MessageCode.readG : ℕ := let c := C.first.h * (C.first.h * 3) + lookG C.first.h; let c' := C.pairG + (C.G * (lookG C.b + 90) + 210)
  C.facG + C.n * (C.G * 2 ^ C.b) * (C.l * 32) + (C.n * 2 ^ C.first.h * ((2 ^ C.second.h + 1) * (C.G * 90 + 105) + 210) + (C.n * 2 ^ C.first.h * c + C.first.gates C.n c +
    (C.n * C.first.h * (C.first.k * C.first.h * 2) + (C.n * 2 ^ C.second.h * c' + C.second.gates C.n c'))))
/-- A circuit returns every decodable message. It computes the distance of each slot from the received
bits, decodes the first polynomial, and with its symbols decodes the second. -/
theorem readCost (oU : C.first.Small C.n (C.G * C.l) e) (oL : C.second.Small C.n (C.G * C.l) e') (ok : lm ≤ C.first.h * C.first.k + C.second.h * C.second.k)
    (lU : Lin e (C.first.codeword (n := C.n))) (lL : Lin e' (C.second.codeword (n := C.n))) (wh : Whole C.second.h C.second.poly) (hw : HasM W w) (hT : HasM W T) (hy : HasV W y) :
    ∃ Q : X → Fin lm → Bit, (∀ x μ, C.Decodable (w x) (T x) (y x) μ → Q x = μ) ∧ Cost C.readG W (vec Q) := by
  let sd (i : Fin C.n) (c : Fin C.G) (v : Symbol C.b) (x) := hammingDist
    (fun t : Fin C.l => T x (2 ^ C.b * (i * C.G + c) + val v) t + w x (2 ^ C.b * (i * C.G + c) + val v) t)
    fun t : Fin C.l => y x ((i * C.G + c) * C.l + t)
  have bd (i x) (v : Fin C.G → Symbol C.b) : (∑ c, sd i c (v c) x) < 2 ^ 15 := Nat.lt_of_le_of_lt (tot_bd fun _ => hammingDist_le_card_fintype.trans_eq (Fintype.card_fin _)) oU.2.1.1
  let rw (i a x v) := ∑ c, sd i c (slot (h := C.first.h) (u := C.second.h) C.b C.p a v c) x
  let s0 (i a x) := max C.first.lo (min C.first.clip (⨅ j, rw i a x j))
  let V0 : Wires X := ShannonKEM.both W (ShannonKEM.both (facs C w) fun g => ∃ v : Fin C.n × Fin C.G × Symbol C.b, vec (bnum 15 (sd v.1 v.2.1 v.2.2)) g)
  let V1 : Wires X := ShannonKEM.both V0 fun g => ∃ v : Fin C.n × Symbol C.first.h, vec (bnum 15 (s0 v.1 v.2)) g
  have hs (i c v) : ShannonKEM.Num 15 V0 (sd i c v) := fun j => .new (.inr ⟨(i, c, v), j, rfl⟩)
  have c0 := Cost.all (W := W) (n := C.l * (1 + 0 + 1 + 15 * 2)) (fun v : Fin C.n × Fin C.G × Symbol C.b => vec (bnum 15 (sd v.1 v.2.1 v.2.2))) fun v => by
    simp only [sd, hammingDist, card_filter_eq_card_subtype]
    exact cnv _ _ fun t => C1.op (m := 0) (fun a b => bit (a ≠ b)) ((hT _ _).op (· + ·) (hw _ _)) (hy _).c1
  have c1 := Cost.all (W := V0) (n := (2 ^ C.second.h + 1) * (C.G * 90 + 105) + 210) (fun v : Fin C.n × Symbol C.first.h => vec (bnum 15 (s0 v.1 v.2))) fun ⟨i, a⟩ => by
    obtain ⟨s, s1, s2⟩ := best (L := 15) (W := V0) (0 : Symbol C.second.h) (fun v x => rw i a x v) (fun _ _ => Fin.elim0) (fun _ _ => bd ..) fun v =>
      (totv (c := 0) _ _ fun c => .done (hs i c _).vec).out (HasV.vec fun | inl j => .inl ⟨j, rfl⟩ | inr j => j.elim0)
    have q (x) : ⨅ j, rw i a x j = rw i a x (s x) := le_antisymm (ciInf_le' _ _) (le_ciInf (s1 x))
    simp only [s0, q]
    exact (s2.next (clampV (fun j => .new ⟨inl j, rfl⟩) (fun _ => bd ..) oU.2.1.2)).le (by rw [size_sy, Nat.card_fin])
  have onto (g) : Function.Surjective (times C.second g) := by
    have := Nat.mod_lt g (Nat.sub_pos_of_lt (Nat.one_lt_two_pow oL.2.2.ne'))
    unfold times
    simp only [mul_eq_shiftAndAdd]
    exact Finite.surjective_of_injective <|
      (injective_iff_map_eq_zero (AddMonoidHom.mk' _ (mul_ad _ _))).2 fun a => wh _ a (by omega) (by omega)
  obtain ⟨r, r1, c2⟩ := oneCost (W := V1) C.first oU lU (d := fun x i a => ⨅ j, C.distance (w x) (T x) (y x) i a j) (pd := fun x i j => C.blockStream (w x) i (C.second.h + j))
    (fun _ _ => (hw _ _).old.old) fun V up i a ha => ((mulV (p := C.first.poly) (fun j => up (.old (.new (.inl ⟨i, .inl ⟨j, rfl⟩⟩)))) ha).next
      (lookV (fun j => .new ⟨j, rfl⟩) (s0 i) fun v j => (up (.new ⟨(i, v), j, rfl⟩)).old)).out fun g ⟨j, q⟩ => .inl ⟨j, q.trans (funext fun x =>
        congrArg (fun z => bit ((max C.first.lo (min C.first.clip z)).testBit j = true)) ((onto _).iInf_comp (rw i _ x)))⟩
  obtain ⟨t, t1, c4⟩ := oneCost (W := ShannonKEM.both (ShannonKEM.both V1 (ent r)) (ent fun x => C.first.codeword (n := C.n) (r x))) C.second oL lL (d := fun x i => C.distance (w x) (T x) (y x) i (C.first.codeword (r x) i))
    (pd := fun x i j => C.blockStream (w x) i j) (fun _ _ => (hw _ _).old.old.old.old) fun V up i a ha =>
      (pairV C (fun _ q => up (.old (.old (.old (.new (.inl q)))))) i (fun j => up (.new ⟨i, j, rfl⟩)) ha).next
        ((totv _ _ fun c => lookV (fun j => .new ⟨c, j, rfl⟩) (sd i c) fun v j => (up (hs i c v j).old.old.old).old).next (clampV (fun j => .new ⟨j, rfl⟩) (fun _ => bd ..) oL.2.1.2))
  refine ⟨fun x j => if j < C.first.h * C.first.k then C.first.bit (fun q => r x q.1 q.2) (j - 0) else C.second.bit (fun q => t x q.1 q.2) (j - C.first.h * C.first.k), fun x μ q => funext fun j => ?_,
    (((facsV C ⟨oU.2.2, oL.2.2⟩ hw).both c0).next (c1.next (c2.next ((wordCost lU fun i j => .new ⟨i, j, rfl⟩).next (c4.next (m := 0) (.done (HasV.vec fun j => ?_))))))).le ?_⟩
  · have a := r1 x _ q.1
    simp only [a, t1 x (C.secondPolynomial μ) (by rw [a]; exact q.2)]
    split
    · exact C.first.bit_eq oU.2.2 μ 0 j (by omega)
    · exact C.second.bit_eq oL.2.2 μ _ j (by omega)
  · split
    · exact C.first.has_bit (fun q => .old (.old (.new ⟨q.1, q.2, rfl⟩))) _
    · exact C.second.has_bit (fun q => .new ⟨q.1, q.2, rfl⟩) _
  · simp only [Nat.card_prod, Nat.card_fin, size_sy, MessageCode.readG, lookG, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.le_refl]
end ShannonKEM.Slots
