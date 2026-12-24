import Mathlib
open Finset
noncomputable section
namespace CoinlessHash
/-- The torus R/Z with norm = distance to the nearest integer. -/
abbrev T := UnitAddCircle
/-- the point b/q of the torus, b in Z_q -/
def pt {q : ℕ} (b : ZMod q) : T := (((b.val : ℝ) / q : ℝ) : T)

lemma coe_int (n : ℤ) : (((n : ℝ)) : T) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩

lemma norm_coe_le (x : ℝ) (n : ℤ) : ‖((x : ℝ) : T)‖ ≤ |x - n| := by
  rw [UnitAddCircle.norm_eq]; exact round_le x n

lemma exists_lift (y : T) : ∃ x : ℝ, (x : T) = y ∧ |x| = ‖y‖ ∧ |x| ≤ 1/2 := by
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    refine ⟨z - round z, ?_, ?_, abs_sub_round z⟩
    · rw [AddCircle.coe_sub, coe_int, sub_zero]
    · exact (UnitAddCircle.norm_eq).symm

lemma near_iff (x r : ℝ) : ‖((x : ℝ) : T)‖ ≤ r ↔ ∃ n : ℤ, |x - n| ≤ r :=
  ⟨fun h => ⟨round x, by rwa [UnitAddCircle.norm_eq] at h⟩,
   fun ⟨n, h⟩ => (norm_coe_le x n).trans h⟩

open Classical in
/-- An arc of radius rad holds at most 2 q rad + 1 points of any shifted grid s + Z_q / q. -/
lemma arc_count (q : ℕ) [NeZero q] (s : T) (rad : ℝ) (h0 : 0 ≤ rad) :
    ((univ.filter (fun b : ZMod q => ‖s + pt b‖ ≤ rad)).card : ℝ) ≤ q * (2 * rad) + 1 := by
  obtain ⟨x, rfl, -, -⟩ := exists_lift s
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set a : ℝ := q * (-rad - x) with ha
  have hsub : univ.filter (fun b : ZMod q => ‖(x : T) + pt b‖ ≤ rad) ⊆
      (Finset.Icc ⌈a⌉ ⌊a + q * (2 * rad)⌋).image (fun k : ℤ => (k : ZMod q)) := by
    intro b hb
    replace hb := (mem_filter.1 hb).2
    rw [pt, ← AddCircle.coe_add, near_iff] at hb
    obtain ⟨n, hn⟩ := hb
    rw [abs_le] at hn
    have e : (q : ℝ) * (x + (b.val : ℝ) / q - n) = q * x + b.val - q * n := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hn.1 hq.le
    have h2 := mul_le_mul_of_nonneg_left hn.2 hq.le
    rw [e] at h1 h2
    refine mem_image.2 ⟨(b.val : ℤ) - q * n, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · rw [Int.ceil_le]; push_cast; rw [ha]; nlinarith
    · rw [Int.le_floor]; push_cast; rw [ha]; nlinarith
    · push_cast; simp
  have h1 := (card_le_card hsub).trans card_image_le
  rw [Int.card_Icc] at h1
  have h2 : ((⌊a + q * (2 * rad)⌋ + 1 - ⌈a⌉).toNat : ℝ) ≤ q * (2 * rad) + 1 := by
    have f1 := Int.floor_le (a + q * (2 * rad))
    have f2 := Int.le_ceil a
    have hp : 0 ≤ (q : ℝ) * (2 * rad) := by positivity
    rcases le_total 0 (⌊a + q * (2 * rad)⌋ + 1 - ⌈a⌉) with h | h
    · have : ((⌊a + q * (2 * rad)⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊a + q * (2 * rad)⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [this]; push_cast; linarith
    · rw [Int.toNat_of_nonpos h]; simp; linarith
  exact le_trans (by exact_mod_cast h1) h2

open Classical in
/-- Union over a finite index set I of product events: counting form of
"independent rows, union bound". -/
lemma union_prod {I Ω : Type*} [Fintype I] [Fintype Ω] (m : ℕ) (P : I → Fin m → Ω → Prop)
    (β : ℝ) (h : ∀ i r, ((univ.filter (P i r)).card : ℝ) ≤ β) :
    ((univ.filter (fun ω : Fin m → Ω => ∃ i, ∀ r, P i r (ω r))).card : ℝ) ≤
      Fintype.card I * β ^ m := by
  have hsub : univ.filter (fun ω : Fin m → Ω => ∃ i, ∀ r, P i r (ω r)) ⊆
      univ.biUnion (fun i => Fintype.piFinset (fun r => univ.filter (P i r))) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨i, hi⟩ := hω
    exact mem_biUnion.2 ⟨i, mem_univ _, Fintype.mem_piFinset.2 fun r => by simpa using hi r⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  calc _ ≤ ((∑ i, (Fintype.piFinset (fun r => univ.filter (P i r))).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = ∑ i, ∏ r, ((univ.filter (P i r)).card : ℝ) := by
        push_cast; simp [Fintype.card_piFinset]
    _ ≤ ∑ _i : I, β ^ m := by
        refine sum_le_sum fun i _ => ?_
        calc _ ≤ ∏ _r : Fin m, β := by gcongr with r; exact h i r
          _ = β ^ m := by simp
    _ = _ := by simp

open Classical in
/-- round_2: 0 on [-1/4,1/4), else 1 -/
def round2 (v : T) : ℤ := if ∃ x : ℝ, (x : T) = v ∧ -1/4 ≤ x ∧ x < 1/4 then 0 else 1

lemma round2_cases (v : T) : (round2 v = 0 ∧ ‖v‖ ≤ 1/4) ∨ (round2 v = 1 ∧ ‖v - ((1/2 : ℝ) : T)‖ ≤ 1/4) := by
  unfold round2
  split_ifs with h
  · obtain ⟨x, rfl, h1, h2⟩ := h
    exact Or.inl ⟨rfl, (near_iff _ _).2 ⟨0, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩⟩
  · obtain ⟨x, rfl, -, hx⟩ := exists_lift v
    refine Or.inr ⟨rfl, ?_⟩
    rw [← AddCircle.coe_sub, near_iff]
    rw [abs_le] at hx
    rcases lt_or_ge x (-1/4) with h1 | h1
    · exact ⟨-1, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
    · have h2 : 1/4 ≤ x := by
        by_contra h2; exact h ⟨x, rfl, h1, not_le.1 h2⟩
      exact ⟨0, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩

/-- Hash lemma, one row: hash input z + a + err, event ‖a + c y‖ ≤ η/2. -/
theorem hash_arc (z a err y : T) (η : ℝ) (he : ‖err‖ ≤ η/3)
    (hev : ‖a + round2 (z + a + err) • y‖ ≤ η/2) :
    ‖z‖ ≤ 1/4 + 5*η/6 ∨ ‖z - y - ((1/2 : ℝ) : T)‖ ≤ 1/4 + 5*η/6 := by
  rcases round2_cases (z + a + err) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at hev
  · left
    have e : z = (z + a + err) - (a + (0:ℤ) • y) - err := by rw [zero_smul]; abel
    rw [e]
    have := norm_sub_le ((z + a + err) - (a + (0:ℤ) • y)) err
    have := norm_sub_le (z + a + err) (a + (0:ℤ) • y)
    linarith
  · right
    have e : z - y - ((1/2 : ℝ) : T) =
      (z + a + err - ((1/2 : ℝ) : T)) - (a + (1:ℤ) • y) - err := by rw [one_smul]; abel
    rw [e]
    have := norm_sub_le ((z + a + err - ((1/2 : ℝ) : T)) - (a + (1:ℤ) • y)) err
    have := norm_sub_le (z + a + err - ((1/2 : ℝ) : T)) (a + (1:ℤ) • y)
    linarith

/-- For y in [1/3,2/3] both arcs lie in ONE of TWO fixed arcs of length 2/3 + 2δ
(centre ±1/12): no η-net over y is needed. -/
theorem hash_arc_two (y : ℝ) (hy : 1/3 ≤ y) (hy' : y ≤ 2/3) :
    ∃ s : Bool, ∀ (z : T) (δ : ℝ), (‖z‖ ≤ 1/4 + δ ∨ ‖z - (y : T) - ((1/2 : ℝ) : T)‖ ≤ 1/4 + δ) →
      ‖(((if s then 1/12 else -1/12 : ℝ)) : T) + z‖ ≤ 1/3 + δ := by
  refine ⟨decide (y ≤ 1/2), fun z δ h => ?_⟩
  obtain ⟨x, rfl, -, -⟩ := exists_lift z
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, near_iff, near_iff] at h
  rw [← AddCircle.coe_add, near_iff]
  by_cases hs : y ≤ 1/2 <;> simp only [hs, decide_true, decide_false, ite_true] <;>
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [abs_le] at hn
  · exact ⟨n, by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨n + 1, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
  · exact ⟨n, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
  · exact ⟨n + 1, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩

open Classical in
/-- Hash lemma, abstract counting form. -/
theorem hash_count_abs {H : Type*} [Fintype H] (q m : ℕ) [NeZero q] (ρ : H → Fin m → T) (η : ℝ)
    (hη : 0 ≤ η) :
    ((univ.filter (fun b : Fin m → ZMod q => ∃ (h : H) (y : ℝ) (a err : Fin m → T),
      1/3 ≤ y ∧ y ≤ 2/3 ∧ ∀ r, ‖err r‖ ≤ η/3 ∧
        ‖a r + round2 (ρ h r + pt (b r) + a r + err r) • (y : T)‖ ≤ η/2)).card : ℝ) ≤
      2 * Fintype.card H * (q * (2/3 + 5 * η / 3) + 1) ^ m := by
  have key := union_prod (I := Bool × H) m (fun i r (b : ZMod q) =>
      ‖((((if i.1 then 1/12 else -1/12 : ℝ)) : T) + ρ i.2 r) + pt b‖ ≤ 1/3 + 5*η/6)
    (q * (2/3 + 5 * η / 3) + 1)
    (fun i r => le_trans (by convert arc_count q _ (1/3 + 5*η/6) (by positivity))
      (le_of_eq (by ring)))
  refine le_trans ?_ (key.trans (le_of_eq (by simp)))
  refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  obtain ⟨h, y, a, err, hy, hy', hb⟩ := hb
  obtain ⟨s, hs⟩ := hash_arc_two y hy hy'
  refine ⟨(s, h), fun r => ?_⟩
  rw [add_assoc]
  exact hs _ _ (hash_arc _ _ _ _ _ (hb r).1 (hb r).2)

lemma pt_eq {q : ℕ} [NeZero q] (b : ZMod q) : pt b = ZMod.toAddCircle b :=
  (ZMod.toAddCircle_apply b).symm

/-- the planted key on a 0/1 input: header part + payload + error ≤ |ι|(χ+1/2)/q -/
lemma planted {ι : Type*} [Fintype ι] (q m n : ℕ) [NeZero q]
    (S : Matrix (Fin m) (Fin n) (ZMod q)) (A : Matrix (Fin n) ι (ZMod q))
    (E F : Matrix (Fin m) ι ℤ) (f : Matrix (Fin m) ι ℝ) (χ : ℝ)
    (hE : ∀ r i, |(E r i : ℝ)| ≤ χ) (hF : ∀ r i, |(F r i : ℝ) - q * f r i| ≤ 1/2)
    (X : ι → ℤ) (hX : ∀ i, X i = 0 ∨ X i = 1) (b : Fin m → ZMod q) (r : Fin m) :
    ∃ err : T, ‖err‖ ≤ Fintype.card ι * (χ + 1/2) / q ∧
      pt (((S * A + E.map Int.cast + F.map Int.cast).mulVec (fun i => (X i : ZMod q)) + b) r) =
      pt (S.mulVec (A.mulVec fun i => (X i : ZMod q)) r) + pt (b r) +
        ((∑ i, f r i * X i : ℝ) : T) + err := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨(((∑ i, ((E r i : ℝ) + (F r i - q * f r i)) * X i) / q : ℝ) : T), ?_, ?_⟩
  · refine (norm_coe_le _ 0).trans ?_
    rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hq]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : ι, (χ + 1/2) := by
          refine sum_le_sum fun i _ => ?_
          have h1 := abs_add_le (E r i : ℝ) (F r i - q * f r i)
          have h2 := hE r i
          have h3 := hF r i
          have h4 := abs_nonneg (E r i : ℝ)
          rcases hX i with h | h <;> rw [h] <;> simp <;> linarith
      _ = _ := by simp; ring
  · have e : ((S * A + E.map Int.cast + F.map Int.cast).mulVec (fun i => (X i : ZMod q)) + b) r
        = S.mulVec (A.mulVec fun i => (X i : ZMod q)) r + b r +
          ((∑ i, (E r i + F r i) * X i : ℤ) : ZMod q) := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      push_cast
      simp only [add_mul, sum_add_distrib]; ring
    rw [e]
    simp only [pt_eq, map_add, ZMod.toAddCircle_intCast]
    rw [add_assoc _ (((∑ i, f r i * X i : ℝ) : T)), ← AddCircle.coe_add]
    congr 2
    push_cast
    rw [div_eq_iff hq.ne', add_mul, div_mul_cancel₀ _ hq.ne', sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

open Classical in
/-- **Lemma 1(b)**. Key Hk = S A + E + F over Z_q with |E| ≤ χ, F = rounding of q f;
hypothesis 3 |ι| (χ+1) ≤ q η. For EVERY S, A, E the number of b in Z_q^m for which some
0/1 input X and some y in [1/3,2/3] satisfy ‖⟨f_r,X⟩ + H(X)_r y‖ ≤ η/2 for all r is at most
2 q^n (q (2/3+2η))^m. -/
theorem fewKeys {ι : Type*} [Fintype ι] [Nonempty ι] (q m n : ℕ) [NeZero q]
    (S : Matrix (Fin m) (Fin n) (ZMod q)) (A : Matrix (Fin n) ι (ZMod q))
    (E F : Matrix (Fin m) ι ℤ) (f : Matrix (Fin m) ι ℝ) (χ η : ℝ) (hχ : 0 ≤ χ)
    (hE : ∀ r i, |(E r i : ℝ)| ≤ χ) (hF : ∀ r i, |(F r i : ℝ) - q * f r i| ≤ 1/2)
    (hErrBound : 3 * Fintype.card ι * (χ + 1) ≤ q * η) :
    ((univ.filter (fun b : Fin m → ZMod q => ∃ (X : ι → ℤ) (y : ℝ), (∀ i, X i = 0 ∨ X i = 1) ∧
      1/3 ≤ y ∧ y ≤ 2/3 ∧ ∀ r, ‖((∑ i, f r i * X i : ℝ) : T) +
        round2 (pt (((S * A + E.map Int.cast + F.map Int.cast).mulVec
          (fun i => (X i : ZMod q)) + b) r)) • (y : T)‖ ≤ η/2)).card : ℝ) ≤
      2 * (q : ℝ) ^ n * (2/3 + 2 * η) ^ m * (q : ℝ) ^ m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hι : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h3 : 3 ≤ q * η := by nlinarith
  have hη : 0 ≤ η := by by_contra h; nlinarith [not_le.1 h]
  have key := hash_count_abs (H := Fin n → ZMod q) q m (fun h r => pt (S.mulVec h r)) η hη
  refine le_trans (le_trans ?_ key) ?_
  · refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    obtain ⟨X, y, hX, hy, hy', hb⟩ := hb
    choose err h1 h2 using planted q m n S A E F f χ hE hF X hX b
    refine ⟨A.mulVec fun i => (X i : ZMod q), y, fun r => ((∑ i, f r i * X i : ℝ) : T), err,
      hy, hy', fun r => ⟨(h1 r).trans ?_, ?_⟩⟩
    · rw [div_le_iff₀ hq]; nlinarith
    · rw [← h2 r]; exact hb r
  · rw [mul_assoc (2 * (q:ℝ) ^ n), ← mul_pow]
    simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
    gcongr
    nlinarith

/-- the payload F_γ reads mul·⟨s,U⟩/q off the digits of U -/
theorem payload {J D : Type*} [Fintype J] [Fintype D] (q : ℝ) (mul : ℤ) (s U : J → ℤ)
    (w : D → ℤ) (bit : J × D → ℤ) (hU : ∀ x, U x = ∑ d, w d * bit (x, d)) :
    ((∑ i : J × D, Int.fract ((mul * s i.1 * w i.2 : ℝ) / q) * bit i : ℝ) : T) =
      (((mul * ∑ x, s x * U x : ℤ) / q : ℝ) : T) := by
  have e : (∑ i : J × D, Int.fract ((mul * s i.1 * w i.2 : ℝ) / q) * bit i : ℝ) =
      ((mul * ∑ x, s x * U x : ℤ) / q : ℝ) -
        ((∑ i : J × D, ⌊(mul * s i.1 * w i.2 : ℝ) / q⌋ * bit i : ℤ) : ℝ) := by
    simp only [hU, Int.fract]
    push_cast
    simp only [sub_mul, sum_sub_distrib, mul_sum, sum_div, Fintype.sum_prod_type]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e, AddCircle.coe_sub, coe_int, sub_zero]
end CoinlessHash
#print axioms CoinlessHash.hash_arc
#print axioms CoinlessHash.hash_arc_two
#print axioms CoinlessHash.hash_count_abs
#print axioms CoinlessHash.fewKeys
#print axioms CoinlessHash.payload
