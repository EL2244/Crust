import Reproof.ProtocolCube
import Reproof.Parameters
/-! The fields of the protocol.  Irreducibility of X⁶⁴ + X⁴ + X³ + X + 1 is checked on bit vectors. -/
open Finset Polynomial
namespace Reproofs.Protocol.Bits
def cl : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, m, n => (n % 2 * m) ^^^ (2 * cl k m (n / 2))
def fN : ℕ := 2 ^ 64 ^^^ 2 ^ 4 ^^^ 2 ^ 3 ^^^ 2 ^ 1 ^^^ 2 ^ 0
/-- a b = r, with quotient q -/
def ok (a b r q : ℕ) : Bool := decide (b < 2 ^ 64) && decide (q < 2 ^ 64) && cl 64 a b == r ^^^ cl 64 fN q
def chk : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | a, [], b => a == b
  | a, p :: r, b => ok a a p.1 p.2 && chk p.1 r b
def L1 : List (ℕ × ℕ) := [(4, 0), (16, 0), (256, 0), (65536, 0), (4294967296, 0), (27, 1), (325, 0), (69649, 0), (4311744769,
  0), (281474976776218, 1), (111669150020, 4294967296), (69052, 324), (4300293456, 0), (18696262193435,
  1), (72058698282434910, 16842753), (98799108396552527, 281474976776193), (7508852687479269, 300531746672656),
  (313291816297574, 1392715567109), (6076785667380547347, 4317008981), (13470757684146121986, 1229501463002091861),
  (12749500389507444802, 4991207750979831122), (16291502563427555125, 4972066712951521367), (5203926764172326183,
  6053964988803256322), (13174495406275522402, 1170941675557966085), (12024447909651637749, 4977692621692555287),
  (13393486797395263463, 4905635319967466562), (16251283266509727112, 4990359287705440275), (1733189407169659334,
  6053190017856045074), (1771135578840730303, 90072341514830097), (5532544551272160805, 90143529809220688),
  (16371482399015699130, 1175527554946520337), (6656922126492271877, 6054250793186377735)]
def L2 : List (ℕ × ℕ) := [(13359044734667447757, 1247519104261493780), (13081489766298454731, 4990291922419455046), (12969455067531443315,
  4976829725369517058), (12854470937230884840, 4973475166928782403), (12933450780795347654, 4973121947744404754),
  (16314237025689753317, 4973404798205318423), (589001530574911527, 6053985880878613506), (1406365973223339454,
  18019141232447505), (5437469698763298952, 73535406725141524), (16637286567612537920, 1172366442101822464),
  (1791104586889564209, 6058559780245820759), (5532225425759037722, 90161349614633985), (17465559541434070915,
  1175527549913089301), (6285227636684303407, 6126043400610337110), (12575863927935300670, 1230895850982540625),
  (18039947418024139134, 4923630747618722134), (5812368083904874709, 6144054776738890055), (12612049045170180262,
  1225054145754518853), (18321212328940417678, 4923841854930505798), (80132871367001762, 6148557000634613826),
  (3193222135652212, 282919243355216), (6130814885544944599, 296642151701), (18373379959575346377,
  1229765345776321556), (74962121387008428, 6148633146398426435), (6150600619072481676, 281767319782420),
  (18446652706856364859, 1229783161584763985), (6148825560630040792, 6148914690950976531), (18446655764902830315,
  1229782937962024977), (93462766681859, 6148914690951300178), (6148820870539116549, 286326784), (18446744069414584330,
  1229782937960972289), (2, 6148914691236517202)]
theorem c1 : chk 2 L1 6656922126492271877 = true ∧ chk 6656922126492271877 L2 2 = true ∧ ok (6656922126492271877 ^^^ 2) 6037868468195985863 1 1297391186506848428 = true ∧
    L1.length = 32 ∧ L2.length = 32 := by decide +kernel

variable {R : Type} [CommRing R] [CharP R 2] (a : R)
noncomputable def ev (n : ℕ) : R := if h : n = 0 then 0 else (n % 2 : ℕ) + a * ev (n / 2)
decreasing_by omega
omit [CharP R 2]
theorem ev0 : ev a 0 = 0 := by rw [ev]; rfl
theorem ev_eq (n : ℕ) : ev a n = (n % 2 : ℕ) + a * ev a (n / 2) := by
  by_cases h : n = 0
  · simp [h, ev0]
  · rw [ev, dif_neg h]
theorem ev_two (n : ℕ) : ev a (2 * n) = a * ev a n := by rw [ev_eq]; simp
theorem ev_pow (k : ℕ) : ev a (2 ^ k) = a ^ k := by
  induction k with
  | zero => rw [ev_eq]; simp [ev0]
  | succ k ih => rw [pow_succ', ev_two, ih, pow_succ']
variable [CharP R 2]
theorem ev_xor (m n : ℕ) : ev a (m ^^^ n) = ev a m + ev a n := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases h : m = 0
    · simp [h, ev0]
    rw [ev_eq, ev_eq a m, ev_eq a n, Nat.xor_div_two, ih _ (by omega), Nat.xor_mod_two_eq,
      ← CharP.cast_eq_mod R 2, ← CharP.cast_eq_mod R 2, ← CharP.cast_eq_mod R 2]
    push_cast; ring
theorem ev_cl (k m n : ℕ) (h : n < 2 ^ k) : ev a (cl k m n) = ev a m * ev a n := by
  induction k generalizing n with
  | zero => obtain rfl : n = 0 := by omega
            simp [cl, ev0]
  | succ k ih =>
    rw [cl, ev_xor, ev_two, ih _ (by omega), ev_eq a n]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e, ev0] <;> ring

variable {a} (ha : a ^ 64 + a ^ 4 + a ^ 3 + a + 1 = 0)
include ha
theorem ev_ok {m n r q : ℕ} (h : ok m n r q = true) : ev a m * ev a n = ev a r := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have f : ev a fN = 0 := by simp only [fN, ev_xor, ev_pow]; simpa using ha
  rw [← ev_cl a 64 m n h.1.1, h.2, ev_xor, ev_cl a 64 _ _ h.1.2, f, zero_mul, add_zero]
theorem ev_chk (l : List (ℕ × ℕ)) (m n : ℕ) (h : chk m l n = true) : ev a m ^ 2 ^ l.length = ev a n := by
  induction l generalizing m with
  | nil => simp only [chk, beq_iff_eq] at h; simp [h]
  | cons p l ih =>
    simp only [chk, Bool.and_eq_true] at h
    rw [List.length_cons, pow_succ', pow_mul, sq, ev_ok ha h.1, ih _ h.2]
theorem rabin : a ^ 2 ^ 64 = a ∧ ∃ w, (a ^ 2 ^ 32 + a) * w = 1 := by
  obtain ⟨p, q, r, s, t⟩ := c1
  have e : ev a 2 = a := by simpa using ev_pow a 1
  have p := ev_chk ha _ _ _ p
  have q := ev_chk ha _ _ _ q
  have r := ev_ok ha r
  rw [s, e] at p
  rw [t, e, ← p, ← pow_mul, ← pow_add] at q
  rw [ev_xor, e, ← p, show ev a 1 = 1 by simpa using ev_pow a 0] at r
  exact ⟨q, _, r⟩
end Reproofs.Protocol.Bits

open Classical Module
noncomputable section
namespace Reproofs.Protocol
def f64 : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1
theorem f64_irreducible : Irreducible f64 := by
  have d : f64.natDegree = 64 := by unfold f64; compute_degree!
  have f0 : f64 ≠ 0 := fun e => by simp [e] at d
  obtain ⟨g, hg, dv⟩ := exists_irreducible_of_natDegree_pos (show 0 < f64.natDegree by omega)
  have := Fact.mk hg
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have r : ∀ n, g.natDegree ∣ n ↔ AdjoinRoot.root g ^ 2 ^ n = AdjoinRoot.root g := fun n => by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← AdjoinRoot.mk_eq_zero, Nat.card_zmod, map_sub, map_pow,
      AdjoinRoot.mk_X, sub_eq_zero]
  obtain ⟨p, w, q⟩ := Bits.rabin (a := AdjoinRoot.root g) (by simpa [f64] using AdjoinRoot.mk_eq_zero.mpr dv)
  obtain ⟨k, l, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 6)).mp ((r 64).mpr p)
  refine (associated_of_dvd_of_natDegree_le dv f0 ?_).irreducible hg
  by_contra n
  have : k ≤ 5 := by
    by_contra m
    obtain rfl : k = 6 := by omega
    omega
  rw [(r 32).mp (e ▸ pow_dvd_pow 2 this), CharTwo.add_self_eq_zero, zero_mul] at q
  exact zero_ne_one q

instance : Fact (Irreducible f64) := ⟨f64_irreducible⟩
def bK : Basis (Fin 64) (ZMod 2) (AdjoinRoot f64) :=
  (AdjoinRoot.powerBasis f64_irreducible.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim _).trans (by unfold f64; compute_degree!)))
theorem card_f64 : Nat.card (AdjoinRoot f64) = 2 ^ 64 := by simp [Nat.card_congr bK.equivFun.toEquiv]

/-- a root x of the polynomial, whose powers below 64 are a basis -/
theorem word_basis {K : Type} [Field K] [Algebra (ZMod 2) K] (e : AdjoinRoot f64 ≃ₐ[ZMod 2] K) :
    ∃ (x : K) (b : Basis (Fin 64) (ZMod 2) K), x ^ 64 + x ^ 4 + x ^ 3 + x + 1 = 0 ∧ ∀ i, b i = x ^ (i : ℕ) := by
  have hb : ∀ i : Fin 64, bK i = AdjoinRoot.root f64 ^ (i : ℕ) := fun i => by simp [bK]
  refine ⟨e (AdjoinRoot.root f64), bK.map e.toLinearEquiv, ?_, fun i => by
    rw [Basis.map_apply, hb, ← map_pow]; rfl⟩
  have h := AdjoinRoot.mk_self (f := f64)
  rw [show AdjoinRoot.mk f64 f64 = AdjoinRoot.mk f64 (X ^ 64 + X ^ 4 + X ^ 3 + X + 1) from rfl, map_add, map_add,
    map_add, map_add, map_pow, map_pow, map_pow, map_one, AdjoinRoot.mk_X] at h
  rw [← map_pow, ← map_pow, ← map_pow, ← map_one e, ← map_add, ← map_add, ← map_add, ← map_add, h, map_zero]

/-- s₆ has 64 roots in a field of 2^64 elements -/
theorem roots_s6 {K : Type} [Field K] [CharP K 2] (hK : Nat.card K = 2 ^ 64) :
    ∃ D : ℕ → K, (∀ i < 64, ∀ j < 64, D i = D j → i = j) ∧ ∀ i < 64, (sp K 6).eval (D i) = 0 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  have := Fintype.ofFinite K
  have two : (2 : K[X]) = 0 := CharTwo.two_eq_zero
  have s2 : sp K 2 = X ^ 4 + X := by
    simp only [sp, CharTwo.add_sq, ← pow_mul]; linear_combination X ^ 2 * two
  have s4 : sp K 4 = X ^ 16 + X := by
    rw [sp, sp, s2]; simp only [CharTwo.add_sq, ← pow_mul]; linear_combination (X ^ 8 + X ^ 4 + X ^ 2) * two
  have s6 : sp K 6 = X ^ 64 + X ^ 16 + X ^ 4 + X := by
    rw [sp, sp, s4]; simp only [CharTwo.add_sq, ← pow_mul]; linear_combination (X ^ 32 + X ^ 2) * two
  obtain ⟨a, n, s8, e⟩ : ∃ a n, sp K 8 = X * (X ^ a - 1) ∧ Fintype.card K = a * n + 1 := by
    refine ⟨255, 72340172838076673, ?_, by rw [← Nat.card_eq_fintype_card, hK]; norm_num⟩
    rw [sp, sp, s6]; simp only [CharTwo.add_sq, ← pow_mul]
    linear_combination (X ^ 128 + X ^ 64 + X ^ 32 + X ^ 16 + X ^ 8 + X ^ 4 + X ^ 2 + X) * two
  have d : ∀ i, sp K i ∣ sp K (i + 1) := fun i => ⟨sp K i + 1, by rw [sp]; ring⟩
  have dv : sp K 6 ∣ X ^ Fintype.card K - X := by
    refine ((d 6).trans (d 7)).trans ?_
    rw [s8, e, pow_succ', pow_mul, ← mul_sub_one]
    exact mul_dvd_mul_left _ (by simpa using sub_dvd_pow_sub_pow (X ^ a : K[X]) 1 n)
  have n0 := FiniteField.X_pow_card_sub_X_ne_zero K (Fintype.one_lt_card (α := K))
  have sl : (X ^ Fintype.card K - X : K[X]).Splits := splits_iff_card_roots.mpr (by
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]; rfl)
  have nd : (sp K 6).roots.Nodup := Multiset.nodup_of_le (roots.le_of_dvd n0 dv)
    (by rw [FiniteField.roots_X_pow_card_sub_X]; exact univ.nodup)
  have e := Finset.equivFinOfCardEq (s := ⟨_, nd⟩) (n := 64)
    ((sl.of_dvd n0 dv).natDegree_eq_card_roots.symm.trans (sp_monic 6).2)
  refine ⟨nat fun i => (e.symm i).1, fun i hi j hj h => ?_, fun i hi => ?_⟩
  · rw [nat_lt _ hi, nat_lt _ hj] at h
    exact congrArg Fin.val (e.symm.injective (Subtype.ext h))
  · rw [nat_lt _ hi]; exact isRoot_of_mem_roots (e.symm ⟨i, hi⟩).2

/-- the field of challenges -/
abbrev Chal := GaloisField 2 192
instance : Algebra Word Chal := (Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2)
  (K := Word) (L := Chal) (by
    rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num))).toRingHom.toAlgebra

theorem setup_of_shape (σ : Shape) (h : σ.t * σ.m ≤ 2 ^ 64) : ∃ S : Setup Word Chal (Fin σ.t × Fin σ.m),
    S.toShape = σ ∧ S.x ^ 64 + S.x ^ 4 + S.x ^ 3 + S.x + 1 = 0 := by
  have r3 : finrank Word Chal = 3 := by
    have := Module.natCard_eq_pow_finrank (K := Word) (V := Chal)
    rw [card_word, GaloisField.card 2 192 (by norm_num), ← pow_mul] at this
    have := Nat.pow_right_injective le_rfl this
    omega
  obtain ⟨x, b, hx, hb⟩ := word_basis (GaloisField.algEquivGaloisField 2 64 card_f64)
  obtain ⟨D, d1, d2⟩ := roots_s6 card_word
  have := Fintype.ofFinite Word
  obtain ⟨ω⟩ := Function.Embedding.nonempty_of_card_le (α := Fin σ.t × Fin σ.m) (β := Word)
    (by rw [← Nat.card_eq_fintype_card (α := Word), card_word]; simpa using h)
  obtain ⟨tri⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := Word) (M := Chal)
    (M' := Fin 3 → Word) (by simp [r3])
  refine ⟨⟨σ, x, b.equivFun.toAddEquiv, fun w => ?_, tri.toAddEquiv, D, d1, d2, ω, Equiv.refl _⟩, rfl, hx⟩
  conv_lhs => rw [← b.sum_equivFun w]
  refine sum_congr rfl fun i _ => ?_
  show _ = if b.equivFun w i = 1 then _ else _
  generalize b.equivFun w i = a
  rw [hb]
  have : a = 0 ∨ a = 1 := by revert a; decide
  rcases this with rfl | rfl <;> simp
end Reproofs.Protocol
