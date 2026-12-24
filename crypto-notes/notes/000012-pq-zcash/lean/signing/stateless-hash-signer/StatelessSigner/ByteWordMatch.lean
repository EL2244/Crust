import StatelessSigner.WordParameters
import StatelessSigner.WholeInputParameters
/-! The instance on bytes and the instance on words have the same parameters, under little-endian words. -/
open Finset BigOperators
namespace HashSigs.WordVerifier
open TowerField Leaf ChainSigSet LedgerRules.ChainCircuits ConcreteParams
def v2 (x : By 16) : L K := (n64 (wd x 0), n64 (wd x 1))
def v4 (x : By 32) : Dg := ⟨n64 (wd x 0), n64 (wd x 1), n64 (wd x 2), n64 (wd x 3)⟩
def cw (γ : Word) : K := n64 γ
def adW' : Addr Word → Addr K
  | .chain l α i p => .chain l α i p | .leaf0 l α => .leaf0 l α | .node l j β => .node l j β
  | .dg l α γ => .dg l α (cw γ) | .fnode I i j β => .fnode I i j β | .fkey I => .fkey I
theorem wd_bit {n} (x : By n) (i b) (hb : b < 64) (h : 8 * i + b / 8 < n) :
    (n64 (wd x i)).getLsbD b = (x ⟨8 * i + b / 8, h⟩).1.testBit (b % 8) := by
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv fun j : Fin 8 =>
    if h : 8 * i + j < n then x ⟨8 * i + j, h⟩ else 0) ⟨b / 8, by omega⟩
  rw [Equiv.symm_apply_apply, ← wd_def, dif_pos h] at this
  rw [this, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    n64, BitVec.getLsbD_ofNat]
  simp only [hb, Nat.mod_lt b (show 8 > 0 by omega), decide_true, Bool.true_and]
  congr 1; omega
theorem n64_inj {a b} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : n64 a = n64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [n64, BitVec.toNat_ofNat] at this; omega
theorem v2_bij : Function.Bijective v2 := (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => by
  refine wd_inj fun i hi => n64_inj (wd_lt _ _) (wd_lt _ _) ?_
  have : i < 2 := by omega
  interval_cases i
  exacts [congrArg Prod.fst h, congrArg Prod.snd h], by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, card_K]; norm_num⟩
theorem v4_bij : Function.Bijective v4 := (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => by
  refine wd_inj fun i hi => n64_inj (wd_lt _ _) (wd_lt _ _) ?_
  have : i < 4 := by omega
  interval_cases i
  exacts [congrArg D.a h, congrArg D.b h, congrArg D.c h, congrArg D.d h], by
  simp only [Fintype.card_fun, Fintype.card_fin, card_Dg]; norm_num⟩
theorem m_tr (o) : lo (v4 o) = v2 (first o) := by
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun b hb => ?_) (BitVec.eq_of_getLsbD_eq fun b hb => ?_) <;>
    exact (wd_bit o _ b hb (by omega)).trans (wd_bit (first o) _ b hb (by omega)).symm
theorem m_digit (y) {i} (hi : i < 64) : ChainSigSet.digit (v2 y) i = ConcreteParams.digit y i := by
  simp only [ChainSigSet.digit, v2, ConcreteParams.digit, bit, wd_bit y 0 i hi (by omega), wd_bit y 1 i hi (by omega),
    dif_pos (show i / 8 < 16 by omega), dif_pos (show (64 + i) / 8 < 16 by omega)]
  simp only [Nat.mul_zero, Nat.zero_add, show (64 + i) / 8 = 8 * 1 + i / 8 by omega, show (64 + i) % 8 = i % 8 by omega]
theorem win_iff (y : L K) (n) : ∀ i, ChainSigSet.win 71 y i (∑ j ∈ range i, ChainSigSet.digit y j) n = true ↔
    (∑ j ∈ range (i + n), ChainSigSet.digit y j = 71 ∧ ∀ m, i ≤ m → m < i + n → 0 < ChainSigSet.digit y m →
      ChainSigSet.base 71 (∑ j ∈ range (m + 1), ChainSigSet.digit y j - 1) ≤ m ∧
      m < ChainSigSet.base 71 (∑ j ∈ range (m + 1), ChainSigSet.digit y j - 1) + 15) := by
  induction n with
  | zero => intro i; simp only [ChainSigSet.win, beq_iff_eq, Nat.add_zero]; exact ⟨fun h => ⟨h, by omega⟩, And.left⟩
  | succ n ih =>
    intro i
    rw [ChainSigSet.win, ← sum_range_succ, Bool.and_eq_true, ih, show i + 1 + n = i + (n + 1) by omega]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨b, fun m h1 h2 h3 => ?_⟩
      rcases h1.eq_or_lt with rfl | h
      · exact a.resolve_left (by omega)
      · exact c m h h2 h3
    · rintro ⟨b, c⟩
      exact ⟨(Nat.eq_zero_or_pos _).imp_right (c i le_rfl (by omega)), b, fun m h => c m (by omega)⟩
theorem m_win (y) : par.win (v2 y) = ConcreteParams.par.win y := by
  have s : ∀ n ≤ 64, ∑ j ∈ range n, ChainSigSet.digit (v2 y) j = ∑ j ∈ range n, ConcreteParams.digit y j :=
    fun n hn => sum_congr rfl fun j hj => m_digit y (by have := mem_range.1 hj; omega)
  have b : ∀ j, ChainSigSet.base 71 j = ConcreteParams.base j := fun j => by unfold ChainSigSet.base ConcreteParams.base; rw [Nat.mul_comm]
  apply Bool.eq_iff_iff.2
  have w := win_iff (v2 y) 64 0
  rw [sum_range_zero, Nat.zero_add] at w
  simp only [par, ConcreteParams.par]
  rw [Bool.and_eq_true, w, sumOk, beq_iff_eq, sum_digit, ConcreteParams.win, decide_eq_true_iff, s 64 le_rfl,
    ← and_assoc, and_self]
  refine and_congr_right fun _ => forall_congr' fun m => ?_
  simp only [Nat.zero_le, true_imp_iff, Nat.zero_add, mem_range, b]
  refine forall_congr' fun hm => ?_
  rw [m_digit y hm, s (m + 1) hm]
theorem bits_low (n x) (h : x < 2 ^ n) : ofBits (low n x) = x := by
  induction n generalizing x with
  | zero => simp [low, ofBits] at *; omega
  | succ n ih =>
    have := ih (x / 2) (by rw [pow_succ] at h; omega)
    simp only [low, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.testBit_succ,
      bits_cons, Nat.testBit_zero] at this ⊢
    rw [this]; rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e] <;> omega
theorem m_idx (D) : par.idx (v4 D) = ConcreteParams.par.idx D := by
  have : bitsOf (n64 (wd D 0)) = low 64 (wd D 0) := List.map_congr_left fun i hi => by
    rw [n64, BitVec.getLsbD_ofNat, decide_eq_true (List.mem_range.1 hi), Bool.true_and]
  show ofBits (bitsOf (n64 (wd D 0))) = _
  rw [this, bits_low _ _ (wd_lt _ _), wd_def]
  show _ = (finFunctionFinEquiv (parts D).1).1
  congr 2; funext j
  rw [dif_pos (by omega)]; simp [parts]
theorem m_lf (D) {i} (hi : i < 23) : par.lf (v4 D) i = ConcreteParams.par.lf D i := by
  have : ((fb (v4 D)).drop (8 * i)).take 8 = low 8 (D ⟨8 + i, by omega⟩) := by
    refine List.ext_getElem (by simp [fb_len, low]; omega) fun b h1 h2 => ?_
    have hb : b < 8 := by simpa [low] using h2
    simp only [List.getElem_take, List.getElem_drop, low, List.getElem_map, List.getElem_range, fb,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_append, bitsOf, List.length_map,
      List.length_range, v4]
    split_ifs <;> rw [wd_bit D _ _ (by omega) (by omega)] <;>
      exact congrArg₂ (fun (a : Fin 32) r => (D a).1.testBit r) (Fin.ext (by simp only; omega)) (by omega)
  show ofBits _ = _
  rw [this, bits_low _ _ (Fin.is_lt _)]
  simp only [ConcreteParams.par, dif_pos hi, parts]
theorem m_search : par.search = ConcreteParams.par.search.map cw := by
  show WordVerifier.upto _ = (ConcreteParams.upto _).map cw
  generalize 2 ^ 24 = n
  rw [WordVerifier.upto_def, ConcreteParams.upto_def, List.map_map, List.range_eq_range']
  exact List.map_congr_left fun a _ => BitVec.eq_of_toNat_eq (by simp [cw, n64])
theorem m_enc (T x) : WordVerifier.enc (adW' T) (flat (x.map v2)) = (ConcreteParams.enc T (wm x)).map n64 := by
  have : flat (x.map v2) = (wm x).map n64 := by
    induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (_ :: _ :: ·) ih
  rw [this]
  rcases T with ⟨l, α, i, p⟩ | _ | ⟨l, _ | j, β⟩ | _ | ⟨I, i, _ | j, β⟩ | I <;>
    simp only [adW', WordVerifier.enc, ConcreteParams.enc, aw, cw, List.map_cons, List.map_append, List.cons_append, List.map_nil]
  congr 4
  exact BitVec.eq_of_toNat_eq (by simp [n64, BitVec.toNat_twoPow])
/-- Every field of the two parameter sets agrees, and so do the encodings. -/
theorem same_set : Function.Bijective v2 ∧ Function.Bijective v4 ∧
    (par.L, par.a, par.k, par.v, par.w, par.d, par.sp, par.hs) = (ConcreteParams.par.L, ConcreteParams.par.a, ConcreteParams.par.k,
      ConcreteParams.par.v, ConcreteParams.par.w, ConcreteParams.par.d, ConcreteParams.par.sp, ConcreteParams.par.hs) ∧
    (∀ o, par.tr (v4 o) = v2 (ConcreteParams.par.tr o) ∧ par.dig (v4 o) = v2 (ConcreteParams.par.dig o) ∧
      par.idx (v4 o) = ConcreteParams.par.idx o ∧ ∀ i < 23, par.lf (v4 o) i = ConcreteParams.par.lf o i) ∧
    (∀ y, par.win (v2 y) = ConcreteParams.par.win y ∧ ∀ i < 64, par.digit (v2 y) i = ConcreteParams.par.digit y i) ∧
    par.search = ConcreteParams.par.search.map cw ∧
    ∀ T x, WordVerifier.enc (adW' T) (flat (x.map v2)) = (ConcreteParams.enc T (wm x)).map n64 :=
  ⟨v2_bij, v4_bij, rfl, fun o => ⟨m_tr o, m_tr o, m_idx o, fun _ => m_lf o⟩,
    fun y => ⟨m_win y, fun _ => m_digit y⟩, m_search, m_enc⟩
end HashSigs.WordVerifier
