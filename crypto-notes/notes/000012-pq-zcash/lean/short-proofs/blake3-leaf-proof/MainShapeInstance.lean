import RoundErrors
import VerifierCompleteness
import BlockRelation
/-! The main shape over a field of 2^192 elements, with the block matrices of the prototype: the hypotheses of
shape_sound_zk hold together, a valid table holds BLAKE3 calls and is accepted, and the zero table is not. -/
open Finset Classical LeafProofGame
namespace CorrAgreeCount

theorem mon_val {F : Type} [Field F] : ∀ k (x : F) c, mon k x c = x ^ valC k c 0
  | 0, _, _ => (pow_zero _).symm
  | k + 1, x, c => by
      rw [mon, valC, mon_val k, pow_add, pow_mul]
      split_ifs <;> simp

/-- A field of 2^192 elements with a subfield K of 2^64 elements, whose words have bits in the basis 1, x, .., x^63. -/
theorem field_exists : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (K : Subfield F) (x : F)
    (bits : F → Cube 6 → F), Fintype.card F = q ∧ Nat.card K = 2 ^ 64 ∧ x ∈ K ∧ Indep (mon 6 x) ∧
    (∀ a i, IsBit (bits a i)) ∧ ∀ a ∈ K, ∑ i, bits a i * mon 6 x i = a := by
  let F := GaloisField 2 192
  let K := GaloisField 2 64
  have dK : Module.finrank (ZMod 2) K = 64 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨φ⟩ : Nonempty (K →ₐ[ZMod 2] F) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [dK, GaloisField.finrank 2 (by norm_num)]; norm_num)
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  have dim : pb.dim = 64 := pb.finrank.symm.trans dK
  let ι : Cube 6 → Fin pb.dim := fun c => ⟨valC 6 c 0, by
    have := (valC_lt 1 0 6 c).2 one_pos; omega⟩
  have hι : Function.Bijective ι := (Fintype.bijective_iff_surjective_and_card ι).2 ⟨fun j => by
    obtain ⟨c, e⟩ := pos_surj 6 [] j (by have := j.2; simp; omega)
    exact ⟨c, Fin.ext e⟩, by rw [card_cube, Fintype.card_fin, dim]; norm_num⟩
  let b := pb.basis.reindex (Equiv.ofBijective ι hι).symm
  have hb : ∀ c, φ (b c) = mon 6 (φ pb.gen) c := fun c => by simp [b, ι, mon_val]
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have comb : ∀ e : Cube 6 → ZMod 2,
      ∑ i, algebraMap (ZMod 2) F (e i) * mon 6 (φ pb.gen) i = φ (∑ i, e i • b i) := fun e => by
    simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, hb]
  letI : Fintype F := Fintype.ofFinite F
  refine ⟨F, inferInstance, inferInstance, inferInstance, φ.toRingHom.fieldRange, φ pb.gen,
    fun a i => algebraMap (ZMod 2) F (b.repr (Function.invFun φ a) i), ?_, ?_, ⟨_, rfl⟩, fun e he h0 i => ?_,
    fun a i => ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 192 (by norm_num)
  · rw [← GaloisField.card 2 64 (by norm_num)]
    exact (Nat.card_congr φ.toRingHom.rangeRestrictFieldEquiv.toEquiv).symm
  · have : ∀ i, ∃ z : ZMod 2, algebraMap (ZMod 2) F z = e i := fun i =>
      (he i).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
    choose z hz using this
    have h1 : φ (∑ i, z i • b i) = 0 := by
      rw [← comb, ← h0]; exact sum_congr rfl fun i _ => by rw [hz, mul_comm]
    rw [← hz, Fintype.linearIndependent_iff.mp b.linearIndependent z ((map_eq_zero φ).mp h1) i, map_zero]
  · rcases bit (b.repr (Function.invFun φ a) i) with h | h <;> simp [IsBit, h]
  · rintro _ ⟨a, rfl⟩
    rw [comb, b.sum_repr]
    exact Function.invFun_eq ⟨a, rfl⟩

def level0 : Lv := ⟨6, 12, 48, 18, 40135, 4845, 23739, 73756337⟩
def level1 : Lv := ⟨4, 12, 28, 19, 7657, 3453, 51740, 114505573⟩

def toCube : ∀ k, ℕ → Cube k
  | 0, _ => ()
  | k + 1, n => (n % 2 = 1, toCube k (n / 2))

theorem valC_add : ∀ k c e, valC k c e = valC k c 0 + 2 ^ k * e
  | 0, _, _ => by simp [valC]
  | k + 1, c, e => by rw [valC, valC, valC_add k c.2 e]; ring

theorem valC_split {n} : ∀ {a} (c : Cube (n + a)) e, valC (n + a) c e = valC a (lo c) (valC n (hi c) e)
  | 0, _, _ => rfl
  | _ + 1, c, e => congrArg (fun v => (if c.1 then 1 else 0) + 2 * v) (valC_split c.2 e)

section
open Block
variable {F P : Type} [Field F] [Fintype F] [CharP F 2] [Fintype P] (x : F) (bits : F → Cube 6 → F) (node : Fin 64 → F)
  (rt : ℕ → F → F) (pos : Cube 11 × Cube 2 ≃ P)

noncomputable def word (a : BitVec 64) : F := ∑ i : Cube 6, ind (a.getLsbD (valC 6 i 0)) * mon 6 x i

/-- Word 167 of a hash call: length 64, flags 27 and the constant bit, with no selector set. -/
def control : BitVec 64 := 0x0100001b00000040#64

/-- The row and position of word j of block b. -/
def place (b : Cube 11) (j : ℕ) : Cube 6 × P := (toCube 6 (j / 4), pos (b, toCube 2 j))

/-- The weights that read one word of the table. -/
noncomputable def pick (a : Cube 6 × P) (η : Cube 6) (p : P) : F := if (η, p) = a then 1 else 0

theorem ip_pick (W : Cube 6 → P → F) (a) : ip W (pick a) = W a.1 a.2 := by
  rw [ip, ← Fintype.sum_prod_type' fun η p => W η p * pick a η p]
  exact (sum_eq_single a (fun _ _ h => mul_eq_zero_of_right _ (if_neg h)) (by simp)).trans
    ((congrArg _ (if_pos rfl)).trans (mul_one _))

/-- The linear constraint on block b, outside the zone and in the first table: word 167 is the control word times
word 168 of block 64. -/
noncomputable def wire (l : Fin 2) (b : Cube 11) : Cube 6 → P → F :=
  if l = 0 ∧ 64 ≤ valC 11 b 0 then pick (place pos b 167) + word x control • pick (place pos (toCube 11 64) 168) else 0

/-- The relation of the main shape for a circuit of hash calls that are not wired to each other: the exported block
matrices, a zone of 64 blocks, the statement (1, 0, .., 0) in words 168 to 175 of block 64, no lane constraints, and
linear constraints that make word 167 of each block outside the zone the control word times the statement's 1. -/
noncomputable def blockRel : Rel F P 6 :=
  ⟨62, 3, 3, 2, 11, 2, 6, 31, 2, node, fixpt 6 x, pos, fun b => 64 ≤ valC 11 b 0, mat Dump.A, mat Dump.B, mat Dump.C,
    0, 0, 0, fun l c => wire x pos l (hi (a := 2) c),
    fun j => (toCube 6 (42 + valC 3 j 0 / 4), pos (toCube 11 64, toCube 2 (valC 3 j 0))),
    fun j => if valC 3 j 0 = 0 then 1 else 0, bits, mon 6 x, fun j i => rt j (mon 6 x i), 0⟩

/-- In a valid table the words of every block satisfy the block relation. -/
theorem blockRel_sat (hb : ∀ a i, IsBit (bits a i)) (W) (h : (blockRel x bits node rt pos).Valid W) (b) :
    Sat (words ((blockRel x bits node rt pos).z W b)) :=
  (bits_iff_sat (k := 6 + 6 + 2) rfl _ _ (words_spec rfl _ fun y => by
    unfold Rel.z; split_ifs; exacts [hb _ _, .inl rfl])).1 fun i w1 w2 => h.1 i w1 w2 b

/-- The table whose block b holds the words z b. -/
noncomputable def table (z : Cube 11 → ℕ → BitVec 64) (η : Cube 6) (p : P) : F :=
  word x (z (pos.symm p).1 (valC 2 (pos.symm p).2 (valC 6 η 0)))

theorem word_mem (K : Subfield F) (hx : x ∈ K) (a) : word x a ∈ K :=
  K.sum_mem fun i _ => K.mul_mem (by unfold ind; split_ifs; exacts [K.one_mem, K.zero_mem])
    (mon_val 6 x i ▸ K.pow_mem hx _)

theorem enc_mem (c : Code F P) (K : Subfield F) (f) (hf : ∀ p, f p ∈ K) (y) (hg : ∀ p, c.gen y p ∈ K) : c.enc f y ∈ K :=
  K.sum_mem fun p _ => K.mul_mem (hf p) (hg p)

theorem bits_word (K : Subfield F) (hx : x ∈ K) (hi : Indep (mon 6 x)) (hb : ∀ a i, IsBit (bits a i))
    (hs : ∀ a ∈ K, ∑ i, bits a i * mon 6 x i = a) (a i) : bits (word x a) i = ind (a.getLsbD (valC 6 i 0)) := by
  have ib : ∀ b, IsBit (ind (F := F) b) := fun b => by cases b <;> simp [IsBit, ind]
  have := hi (fun i => bits (word x a) i + ind (a.getLsbD (valC 6 i 0))) (fun i => (hb _ _).add (ib _)) (by
    simp only [mul_comm (mon 6 x _), add_mul, sum_add_distrib]
    rw [hs _ (word_mem x K hx a)]; exact CharTwo.add_self_eq_zero _) i
  exact CharTwo.add_eq_zero.mp this

/-- The output words of a block are BLAKE3's compression of its key, message and tweak, at length 64 and flags 27. -/
def HashCall (z : ℕ → BitVec 64) : Prop :=
  Bits.halves z 368 8 = BlakeCompression.compress (Bits.halves z 352 8) (Bits.halves z 336 16) (z 166) 64#32 27#32

/-- In a valid table every block outside the zone holds a hash call. -/
theorem blockRel_hash (K : Subfield F) (hx : x ∈ K) (hi : Indep (mon 6 x)) (hb : ∀ a i, IsBit (bits a i))
    (hs : ∀ a ∈ K, ∑ i, bits a i * mon 6 x i = a) (W) (h : (blockRel x bits node rt pos).Valid W) (b : Cube 11)
    (nz : 64 ≤ valC 11 b 0) : HashCall (words ((blockRel x bits node rt pos).z W b)) := by
  have one : W (toCube 6 42) (pos (toCube 11 64, toCube 2 168)) = 1 := h.2.2.2 (false, false, false, ())
  obtain ⟨c, hc⟩ : ∃ c : Cube (11 + 2), LeafProofGame.hi (n := 11) (a := 2) c = b := ⟨(false, false, b), rfl⟩
  have all : ∀ (l : Fin 2) (c : Cube (11 + 2)), ip W (wire x pos l (LeafProofGame.hi (n := 11) (a := 2) c)) = 0 :=
    fun l c => h.2.2.1 l c
  have lin := all 0 c
  rw [hc, wire, if_pos ⟨rfl, nz⟩, ip_add, ip_smul, ip_pick, ip_pick] at lin
  have ctl : W (toCube 6 41) (pos (b, toCube 2 167)) = word x control :=
    (CharTwo.add_eq_zero.mp lin).trans ((congrArg _ one).trans (mul_one _))
  have sat := blockRel_sat x bits node rt pos hb W h b
  obtain ⟨z, hz⟩ : ∃ z, z = words ((blockRel x bits node rt pos).z W b) := ⟨_, rfl⟩
  have spec : ∀ y : Cube (6 + 6 + 2), (blockRel x bits node rt pos).z W b y = ind (Bits.col z (valC (6 + 6 + 2) y 0)) :=
    hz ▸ words_spec (k := 6 + 6 + 2) rfl _ fun y => by unfold Rel.z; split_ifs; exacts [hb _ _, .inl rfl]
  rw [← hz] at sat ⊢
  have e : z 167 = control := BitVec.eq_of_getLsbD_eq fun i lt => by
    obtain ⟨c, (rfl : valC 6 c 0 = i)⟩ := pos_surj 6 [] i (by simpa using lt)
    obtain ⟨y, h1, h2, h3⟩ : ∃ y : Cube (6 + 6 + 2), lo (n := 6 + 6) y = toCube 2 167 ∧
        lo (n := 6) (LeafProofGame.hi (n := 6 + 6) y) = toCube 6 41 ∧
        LeafProofGame.hi (n := 6) (LeafProofGame.hi (n := 6 + 6) y) = c :=
      ⟨(true, true, true, false, false, true, false, true, c), rfl, rfl, rfl⟩
    have v : valC (6 + 6 + 2) y 0 = 167 + 256 * valC 6 c 0 := by
      rw [valC_split, valC_split, h1, h2, h3, valC_add 2, valC_add 6 (toCube 6 41),
        show valC 2 (toCube 2 167) 0 = 3 by decide, show valC 6 (toCube 6 41) 0 = 41 by decide]
      omega
    have s : bits (W (lo (n := 6) (LeafProofGame.hi (n := 6 + 6) y)) (pos (b, lo (n := 6 + 6) y)))
        (LeafProofGame.hi (n := 6) (LeafProofGame.hi (n := 6 + 6) y)) = _ := (if_pos nz).symm.trans (spec y)
    rw [h1, h2, h3, ctl, bits_word x bits K hx hi hb hs, Bits.col, v, show (167 + 256 * valC 6 c 0) % 256 = 167 by omega,
      show (167 + 256 * valC 6 c 0) / 256 = valC 6 c 0 by omega] at s
    revert s
    cases control.getLsbD _ <;> cases (z 167).getLsbD _ <;> simp [ind]
  have := hash_sound z sat (by rw [e]; decide)
  rwa [show Bits.half z 334 = (z 167).extractLsb' 0 32 from rfl, show Bits.half z 335 = (z 167).extractLsb' 32 32 from rfl,
    e] at this

/-- Conversely, blocks that satisfy the block relation and hold the control word, with the statement in block 64, make
a valid table. -/
theorem blockRel_table (K : Subfield F) (hx : x ∈ K) (hi : Indep (mon 6 x)) (hb : ∀ a i, IsBit (bits a i))
    (hs : ∀ a ∈ K, ∑ i, bits a i * mon 6 x i = a) (z) (hz : ∀ b, Sat (z b)) (hc : ∀ b, z b 167 = control)
    (hp : ∀ j < 8, z (toCube 11 64) (168 + j) = if j = 0 then 1#64 else 0#64) :
    (blockRel x bits node rt pos).Valid (table x pos z) := by
  have bw := bits_word x bits K hx hi hb hs
  have w1 : word x 1#64 = 1 := by
    have : ∀ i : Cube 6, (1#64).getLsbD (valC 6 i 0) = decide (i = toCube 6 0) := by decide
    simp only [word, this, ind, decide_eq_true_eq, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    exact (sum_eq_single _ (fun _ _ h => if_neg h) (by simp)).trans
      ((if_pos rfl).trans ((mon_val 6 x (toCube 6 0)).trans (pow_zero x)))
  have tp : ∀ η b l, table x pos z η (pos (b, l)) = word x (z b (valC 2 l (valC 6 η 0))) := fun _ _ _ => by
    rw [table, Equiv.symm_apply_apply]
  have i0 : ip (table x pos z) 0 = 0 := by simp [ip]
  refine ⟨fun i w1 w2 (b : Cube 11) => ?_, fun _ _ => sum_eq_zero fun _ _ => mul_eq_zero_of_right _
    ((congrArg₂ (· + ·) (mul_eq_zero_of_left i0 _) i0).trans (add_zero _)), fun l c => ?_, fun (j : Cube 3) => ?_⟩
  · by_cases h : 64 ≤ valC 11 b 0
    · refine (bits_iff_sat (k := 6 + 6 + 2) rfl (z b) _ fun y => ?_).2 (hz b) i w1 w2
      refine (if_pos h).trans ?_
      show bits (table x pos z (lo (n := 6) (LeafProofGame.hi (n := 6 + 6) y)) (pos (b, lo (n := 6 + 6) y)))
        (LeafProofGame.hi (n := 6) (LeafProofGame.hi (n := 6 + 6) y)) = _
      have a := (valC_lt 1 0 2 (lo (n := 6 + 6) y)).2 one_pos
      have c := (valC_lt 1 0 6 (lo (n := 6) (LeafProofGame.hi (n := 6 + 6) y))).2 one_pos
      rw [tp, bw, Bits.col, valC_split, valC_split, valC_add 2 _ (valC 6 _ (valC 6 _ 0)),
        valC_add 6 _ (valC 6 _ 0), valC_add 2 _ (valC 6 _ 0)]
      generalize valC 2 _ 0 = l at a ⊢
      generalize valC 6 (lo _) 0 = e at c ⊢
      generalize valC 6 _ 0 = i
      rw [show (l + 2 ^ 2 * (e + 2 ^ 6 * i)) % 256 = l + 2 ^ 2 * e by omega,
        show (l + 2 ^ 2 * (e + 2 ^ 6 * i)) / 256 = i by omega]
    · have : ∀ y, (blockRel x bits node rt pos).z (table x pos z) b y = 0 := fun y => if_neg h
      simp [Rel.bc, this]
  · show ip _ (wire x pos l (LeafProofGame.hi (n := 11) (a := 2) c)) = 0
    unfold wire
    split_ifs
    · rw [ip_add, ip_smul, ip_pick, ip_pick]
      have a : ∀ b, table x pos z (place pos b 167).1 (place pos b 167).2 = word x control := fun b =>
        (tp _ _ _).trans (congrArg _ (hc b))
      have o : table x pos z (place pos (toCube 11 64) 168).1 (place pos (toCube 11 64) 168).2 = 1 :=
        (tp _ _ _).trans ((congrArg _ (hp 0 (by norm_num))).trans w1)
      rw [a, o, mul_one]; exact CharTwo.add_self_eq_zero _
    · exact i0
  · have e : ∀ j : Cube 3, valC 2 (toCube 2 (valC 3 j 0)) (valC 6 (toCube 6 (42 + valC 3 j 0 / 4)) 0) = 168 + valC 3 j 0
        ∧ valC 3 j 0 < 8 := by decide
    refine (tp (toCube 6 (42 + valC 3 j 0 / 4)) _ _).trans ?_
    show _ = ite (valC 3 j 0 = 0) _ _
    rw [(e j).1, hp _ (e j).2]
    split_ifs
    · exact w1
    · simp [word, ind]
end

/-- At the main shape the hypotheses hold for blockRel, whose valid tables hold hash calls. One commitment is accepted.
The zero table is not, under any mask row, and under one mask row, which is far from the code, no table is. -/
theorem main_shape_instance : ShapeOK 128 11 1 512 [level0, level1] ∧
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (w : ∀ v : Lv, Fin v.t × Fin (2 ^ v.d) → F)
      (K : Subfield F) (x : F) (bits : _) (node : _) (rt : _) (pos : _),
      let R : Rel F (Idx (11 + 8 - ksum [level0, level1]) ([level1].map (·.k))) level0.k := blockRel x bits node rt pos
      let g := iopZK (sched 11 512 w [level0, level1]) ([level1].map (·.k)) R
      (Fintype.card F = q ∧ Nat.card K = 2 ^ 64 ∧ x ∈ K) ∧ (∀ u ∈ [level0, level1], Function.Injective (w u)) ∧
      R.Good ∧ Sized R 11 ∧
      (∀ a ∈ K, ∑ i, R.bits a i * R.β i = a) ∧ (∀ x, w level0 x ∈ K) ∧
      (∀ W, R.Valid W → ∀ b : Cube 11, 64 ≤ valC 11 b 0 → HashCall (Block.words (R.z W b))) ∧
      ∀ pad pad8, (∃ u uG, (∀ i x, u i x ∈ K) ∧ 1 / 2 ^ 37 ≤ val (g pad pad8 u uG)) ∧
        (∀ uG, val (g pad pad8 0 uG) ≤ 62 / 2 ^ 128) ∧
        ∃ uG, ∀ u, (∀ i x, u i x ∈ K) → val (g pad pad8 u uG) ≤ 62 / 2 ^ 128 := by
  refine ⟨shape9, ?_⟩
  obtain ⟨F, _, _, _, K, x, bits, hq, hK, hxK, hx, hb, hs⟩ := field_exists
  have emb : ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2 ^ 64 → Nonempty (I ↪ K) := fun I _ h =>
    Function.Embedding.nonempty_of_card_le (by rwa [← Nat.card_eq_fintype_card (α := K), hK])
  have hw : ∀ v : Lv, ∃ w : Fin v.t × Fin (2 ^ v.d) → K, v.n ≤ 2 ^ 64 → Function.Injective w := fun v => by
    by_cases h : v.n ≤ 2 ^ 64
    · obtain ⟨e⟩ := emb (Fin v.t × Fin (2 ^ v.d)) (by simpa [Lv.n] using h)
      exact ⟨e, fun _ => e.injective⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using hw
  obtain ⟨node⟩ := emb (Fin 64) (by simp)
  have root : ∀ (j : ℕ) (a : F), ∃ c, c ^ 2 ^ j = a := fun j =>
    Finite.surjective_of_injective (iterateFrobenius F 2 j).injective
  choose rt hrt using root
  have x1 : 1 + x ≠ 0 := fun h => by
    obtain rfl : x = 1 := by linear_combination h - two0 (F := F)
    have := hx (fun _ => 1) (fun _ => .inr rfl) (by
      simp only [mon_val, one_pow, mul_one, sum_const, card_univ, nsmul_eq_mul]
      rw [card_cube, Nat.cast_pow, Nat.cast_ofNat, two0]; simp) (false, false, false, false, false, false, ())
    exact one_ne_zero this
  let pos : Cube 11 × Cube 2 ≃ Cube 4 × Cube 9 := Fintype.equivOfCardEq (by simp only [Fintype.card_prod, card_cube]; norm_num)
  have inj : ∀ u ∈ [level0, level1], Function.Injective fun i => (w u i : F) := fun u hu => by
    refine Subtype.val_injective.comp (hw u ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> decide
  have good : (blockRel x bits (fun i => node i) rt pos).Good :=
    ⟨Subtype.val_injective.comp node.injective, indep_fixpt 6 x x1 hx, fun _ _ _ _ => Block.mat_bit ..,
      fun _ _ _ _ => Block.mat_bit .., fun _ _ _ _ => Block.mat_bit .., hb, card_cube 6, hx, fun _ _ => hrt _ _⟩
  refine ⟨F, inferInstance, inferInstance, inferInstance, fun v i => w v i, K, x, bits, fun i => node i, rt, pos,
    ⟨hq, hK, hxK⟩, inj, good, ⟨rfl, rfl, rfl, rfl, rfl⟩, hs, fun i => (w _ i).2,
    blockRel_hash x bits (fun i => node i) rt pos K hxK hx hb hs,
    fun pad pad8 => ⟨?_, fun uG => ?_, fun y => (w level0 y : F) ^ 8192, fun u hu => ?_⟩⟩
  · obtain ⟨z, hz, same, -⟩ := Block.complete (fun j => if j = 167 then control else if j = 168 then 1#64 else 0#64)
      fun u hu h => absurd h ((by decide : ∀ u < 12, ¬ control.getLsbD (57 + u / 2) = true) u hu)
    have hV := blockRel_table x bits (fun i => node i) rt pos K hxK hx hb hs (fun _ => z) (fun _ => hz)
      (fun _ => same _ (by unfold Block.derived; omega)) fun j hj => by
        rw [same _ (by unfold Block.derived; omega), if_neg (by omega)]; simp
    have ne : ∀ (l : List Lv) ks, Nonempty (Fin (parOf 512 (fun v i => (w v i : F)) l ks).t →
        Fin (parOf 512 (fun v i => (w v i : F)) l ks).s) := fun l ks => by
      induction l with
      | nil => exact ⟨id⟩
      | cons v r ih => rw [parOf]; split_ifs; exacts [⟨fun _ => ⟨0, Nat.two_pow_pos _⟩⟩, ih]
    refine ⟨_, _, fun i y => ?_, iopZK_complete (sched 11 512 (fun v i => (w v i : F)) [level0, level1]) (ne _) _ _ good _ hV
      (fun _ p hp => absurd ?_ hp) (fun _ _ => hs _ (word_mem x K hxK _)) pad pad8 0 (zero_mem _)⟩
    · exact enc_mem _ K _ (fun _ => word_mem x K hxK _) y fun p => ten_mem K 9 [4] _ (w level0 y).2 p
    · exact (valC_lt 512 _ 4 p.1).2 ((valC_lt 1 0 9 p.2).2 one_pos)
  · refine (shape_value_zk shape9 hq _ inj _ good ⟨rfl, rfl, rfl, rfl, rfl⟩ K hs (fun i => (w _ i).2) pad pad8 0 uG
      (fun _ _ => K.zero_mem) fun W _ _ h0 hV => ?_).trans (le_of_eq (by congr 1))
    have := hV.2.2.2 (false, false, false, ())
    rw [h0 _ rfl] at this
    exact zero_ne_one this
  · refine (shape_value_zk shape9 hq _ inj _ good ⟨rfl, rfl, rfl, rfl, rfl⟩ K hs (fun i => (w _ i).2) pad pad8 u _
      hu fun _ G ⟨S, hS, h⟩ _ _ => ?_).trans (le_of_eq (by congr 1))
    obtain ⟨p, d, e, -⟩ := ten_rep (F := F) 9 [4] G
    have dp : p.natDegree < 8192 := (d 8192 fun i hi => (h (.inr ())).1 i (not_lt.mpr hi)).elim
      (fun z => by rw [z]; simp) id
    have dq : (Polynomial.X ^ 8192 - p).natDegree = 8192 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
        Polynomial.natDegree_X_pow]
    have := poly_roots _ (fun z => by rw [z] at dq; simp at dq) _ dq.le (S.image fun y => (w level0 y : F)) fun a ha => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, e]
      exact sub_eq_zero.2 ((h (.inr ())).2 y hy).symm
    exact absurd (le_trans (show 40135 ≤ _ from hS)
      ((card_image_of_injective S (inj level0 (by simp))).symm.trans_le this)) (by norm_num)

#print axioms blockRel_sat
#print axioms blockRel_hash
#print axioms blockRel_table
#print axioms main_shape_instance
end CorrAgreeCount
