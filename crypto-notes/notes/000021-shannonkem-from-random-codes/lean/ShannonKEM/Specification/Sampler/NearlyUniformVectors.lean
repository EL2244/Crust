import ShannonKEM.Specification.Sampler.GroupOfDraws
/-! This file proves that the `l` secret vectors that the sampler derives from uniform bits are
nearly uniform. The main result, `Groups.both`, says that the average of any nonnegative function of
them lies between `D / (D + 1)` and `(D + 1) / D` times its average over independent uniform vectors
of weight `t`, provided that `8 ≤ t ≤ k + k`, `0 < D` and
`l * (t / 8) * (k + k) ^ 8 * (D + 1) ≤ 2 ^ 512`. Under a further condition on the parameters, the
last three theorems give both bounds for `D = 2 ^ 28` and the upper bound for `D = 2 ^ 100`. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Sum Basic Scheme Groups
variable {a b k t l n j D : ℕ} {ε : ℚ}
set_option exponentiation.threshold 600
/-- The sampled vectors, with the fact that they have weight `t`. -/
def words8 (ht : t ≤ k + k) (x : Fin (64 * (l * t)) → Bit) (i : Fin l) : OfWeight (Fin k ⊕ Fin k) t := ⟨sampleVectors k l t x i, pick_wt _ t ht⟩
/-- A rank names one of the positions that are still zero. -/
theorem rank_lt (h8 : 8 ≤ t) (hj : j < t) (ht : t ≤ n) (x : ℕ → Bit) : rank n t x j < n - j := by
  refine Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_le ?_ (Nat.le_refl _) (by omega))
  rw [left_eq (num_lt _ _)]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
/-- The number `rank n t x j` depends only on the bits of `x` that belong to its group,
`groupOf t j`. -/
theorem rank_congr {x y : ℕ → Bit} (h : ∀ c, c < bitsOf t (groupOf t j) → x (512 * groupOf t j + c) = y (512 * groupOf t j + c)) : rank n t x j = rank n t y j := by
  simp only [rank]; rw [(num_inj _ _ _).2 h]
/-- One vector reads only `64 t` bits. -/
theorem reads (h8 : 8 ≤ t) {c : ℕ} (h : c < bitsOf t (groupOf t j)) : 512 * groupOf t j + c < 64 * t := by
  unfold bitsOf groupOf at *; split at h <;> omega
attribute [local irreducible] avg
namespace Groups
/-- After `g` groups of ranks, the vector is uniform of its weight up to the factors `(1 - ε) ^ g` and
`(1 + ε) ^ g`. -/
theorem groups (h8 : 8 ≤ t) (ht : t ≤ a + b) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (o : ∀ s, 8 ≤ s → ((a + b) ^ s : ℕ) ≤ ε * (2 ^ (64 * s) : ℕ)) :
    ∀ g j, g ≤ t / 8 → j = (if g = t / 8 then t else 8 * g) → ∀ Φ : (Fin a ⊕ Fin b → Bit) → ℚ, (∀ f, 0 ≤ Φ f) →
    (1 - ε) ^ g * (avg fun f : OfWeight (Fin a ⊕ Fin b) j => Φ f.1) ≤ (avg fun Z : Fin (64 * t) → Bit => Φ (Scheme.vectorOfRanks (rank (a + b) t (bitAt Z)) j)) ∧
    (avg fun Z : Fin (64 * t) → Bit => Φ (Scheme.vectorOfRanks (rank (a + b) t (bitAt Z)) j)) ≤ (1 + ε) ^ g * avg fun f : OfWeight (Fin a ⊕ Fin b) j => Φ f.1
  | 0, j, _, e, Φ, _ => by
    obtain rfl : j = 0 := by split at e <;> omega
    have x := Basic.start fun f => -1 * Φ f
    have y := Basic.start Φ
    rw [avg_mul] at x
    rw [pow_zero, pow_zero, Rat.one_mul, show (avg fun Z : Fin (64 * t) → Bit => Φ (Scheme.vectorOfRanks (rank (a + b) t (bitAt Z)) 0)) = Φ fun _ => 0 from avg_const (Φ fun _ => 0)]
    generalize avg _ = u at *; generalize Φ _ = v at *
    exact ⟨y, by keep x; lin⟩
  | g + 1, j, q, e, Φ, p => by
    obtain ⟨s, s8, rfl, sb, st, sg⟩ : ∃ s, 8 ≤ s ∧ j = 8 * g + s ∧ bitsOf t g = 64 * s ∧ 8 * g + s ≤ t ∧ ∀ c, c < s → groupOf t (8 * g + c) = g :=
      ⟨if g + 1 = t / 8 then 8 + t % 8 else 8, by rw [e]; unfold bitsOf groupOf; split <;> refine ⟨?_, ?_, rfl, ?_, fun c _ => ?_⟩ <;> omega⟩
    have ih := groups h8 ht ε0 ε1 o g (8 * g) (by omega) (ite_eq_right (by omega)).symm
      (fun f => avg fun R : Fin (Nat.descFactorial (a + b - 8 * g) s) => Φ (run (a + b - 8 * g) f s R)) fun _ => avg_nonneg fun _ => p _
    rw [← many s (by omega)] at ih
    have nr (f) := near (Nat.two_pow_pos (64 * s)) ((Nat.descFactorial_pos (n := a + b - 8 * g) (k := s)).2 (by omega)) (Rat.le_trans (Rat.natCast_le_natCast.2 ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) s))) (o s s8))
      (fun R => Φ (run (a + b - 8 * g) f s R)) fun _ => p _
    have inj : ∀ c c' : Fin (64 * s), (⟨512 * g + c, by omega⟩ : Fin (64 * t)) = ⟨512 * g + c', by omega⟩ → c = c' := fun c c' u => Fin.ext (Nat.add_left_cancel (congrArg Fin.val u))
    have eq : (avg fun Z : Fin (64 * t) → Bit => Φ (Scheme.vectorOfRanks (rank (a + b) t (bitAt Z)) (8 * g + s))) = avg fun Z : Fin (64 * t) → Bit => avg fun v : Fin (2 ^ (64 * s)) =>
        Φ (run (a + b - 8 * g) (Scheme.vectorOfRanks (rank (a + b) t (bitAt Z)) (8 * g)) s (v * Nat.descFactorial (a + b - 8 * g) s / 2 ^ (64 * s))) := by
      rw [avg_extend inj]
      refine avg_congr fun Z => .trans (avg_congr fun y => congrArg Φ ?_) (bits fun v => Φ (run (a + b - 8 * g) (Scheme.vectorOfRanks (rank (a + b) t (bitAt Z)) (8 * g)) s (v * Nat.descFactorial (a + b - 8 * g) s / 2 ^ (64 * s))))
      rw [pick_run (v := ReedSolomon.val y) (num_lt _ _) s (by omega) fun c u => ?_, pick_congr (d' := rank (a + b) t (bitAt Z)) _ fun i u => rank_congr fun c v => ?_]
      · have lt : 512 * groupOf t i + c < 512 * g := by unfold bitsOf groupOf at *; split at v <;> omega
        rw [bitAt, bitAt, dite_eq_left (by omega), dite_eq_left (by omega)]
        exact extend_off (fun c' z => by have : 512 * g + c'.1 = 512 * groupOf t i + c := congrArg Fin.val z; omega) _ _
      · simp only [rank]
        rw [sg c u, sb, Nat.add_sub_cancel_left, ReedSolomon.val, (num_inj _ _ (bitAt y)).2 fun i z => ?_]
        rw [bitAt, bitAt, dite_eq_left z, dite_eq_left (by omega)]
        exact extend_on inj Z y ⟨i, z⟩
    rw [eq, pow_succ, pow_succ, Rat.mul_comm _ (1 - ε), Rat.mul_comm _ (1 + ε), Rat.mul_assoc, Rat.mul_assoc]
    exact ⟨Rat.le_trans (mul_le_mul_of_nonneg_left ih.1 (by keep ε1; lin)) (Rat.le_trans (le_of_eq (avg_mul ..).symm) (avg_le fun Z => (nr _).1)),
      Rat.le_trans (avg_le fun Z => (nr _).2) (Rat.le_trans (le_of_eq (avg_mul ..)) (mul_le_mul_of_nonneg_left ih.2 (by keep ε0; lin)))⟩
/-- One sampled vector, from its own `64 t` bits. -/
def word (ht : t ≤ k + k) (Z : Fin (64 * t) → Bit) : OfWeight (Fin k ⊕ Fin k) t := ⟨Scheme.vectorOfRanks (rank (k + k) t (bitAt Z)) t, pick_wt _ t ht⟩
/-- The vectors read different bits, so they are independent. -/
theorem apart (h8 : 8 ≤ t) (ht : t ≤ k + k) (f : (Fin l → OfWeight (Fin k ⊕ Fin k) t) → ℚ) :
    (avg fun x => f (words8 ht x)) = avg fun Z : Fin l → Fin (64 * t) → Bit => f fun i => word ht (Z i) := by
  have lt (i : Fin l) (c : Fin (64 * t)) : 64 * (i * t) + c < 64 * (l * t) := by
    have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt i.2); rw [Nat.succ_mul] at this; omega
  rw [← avg_inv (fun (y : Fin l × Fin (64 * t) → Bit) i c => y (i, c)) (fun y p => y p.1 p.2) (fun _ => rfl) (fun _ => rfl),
    ← unif_restrict (e := fun p : Fin l × Fin (64 * t) => (⟨_, lt p.1 p.2⟩ : Fin _)) fun p p' h => ?_]
  · refine avg_congr fun x => congrArg f (funext fun i => Subtype.ext (pick_congr t fun j o => rank_congr fun c h => ?_))
    rw [bitAt, bitAt, dite_eq_left (reads h8 h), dite_eq_left (lt i ⟨_, reads h8 h⟩)]
  · have h := congrArg Fin.val h
    simp only [Nat.mul_left_comm 64] at h
    obtain ⟨h1, h2⟩ := digits h p.2.2 p'.2.2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
/-- If a group of eight ranks has a factor `Q` to spare in its bits, then so has a longer group. -/
theorem room {Q s : ℕ} (Q0 : 0 < Q) (o : Q * n ^ 8 ≤ 2 ^ 512) (h : 8 ≤ s) : Q * n ^ s ≤ 2 ^ (64 * s) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have n0 : n ≤ 2 ^ 64 := (Nat.pow_le_pow_iff_left (show 8 ≠ 0 by decide)).1 (Nat.le_trans (Nat.le_mul_of_pos_left _ Q0) (Nat.le_trans o (by decide +kernel)))
  rw [Nat.pow_add, Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc, Nat.pow_mul 2 64 r]
  exact Nat.mul_le_mul o (Nat.pow_le_pow_left n0 r)
/-- The distribution of the `l` sampled vectors is within a factor `(D + 1) / D` of the uniform one,
on both sides. -/
theorem both (h8 : 8 ≤ t) (ht : t ≤ k + k) (D0 : 0 < D) (o : l * (t / 8) * (k + k) ^ 8 * (D + 1) ≤ 2 ^ 512) (f : (Fin l → OfWeight (Fin k ⊕ Fin k) t) → ℚ) (q : ∀ b, 0 ≤ f b) :
    D / (D + 1) * avg f ≤ (avg fun x => f (words8 ht x)) ∧ (avg fun x => f (words8 ht x)) ≤ (D + 1) / D * avg f := by
  obtain ⟨ε, ε0, ε1, m, lo, hi⟩ : ∃ ε : ℚ, 0 ≤ ε ∧ ε ≤ 1 ∧ (l * (t / 8) : ℕ) * ε * (D + 1) ≤ 1 ∧ (1 - ε) ^ (l * (t / 8)) * avg f ≤ (avg fun x => f (words8 ht x)) ∧
      (avg fun x => f (words8 ht x)) ≤ (1 + ε) ^ (l * (t / 8)) * avg f := by
    rw [apart h8]
    rcases Nat.eq_zero_or_pos l with rfl | l0
    · refine ⟨0, Rat.le_refl, by decide, by rw [Rat.mul_zero, Rat.zero_mul]; decide, ?_⟩
      rw [Nat.zero_mul, pow_zero, pow_zero, Rat.one_mul, avg_nil f fun i => word ht i.elim0, avg_nil _ Fin.elim0]
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    have Q0 : 0 < l * (t / 8) * (D + 1) := Nat.mul_pos (Nat.mul_pos l0 (by omega)) (by omega)
    rw [Nat.mul_right_comm] at o
    have p : (0 : ℚ) < (l * (t / 8) * (D + 1) : ℕ) := Rat.natCast_pos.2 Q0
    have i := Rat.inv_mul_cancel _ (Rat.ne_of_gt p)
    have ε0 := Rat.le_of_lt (Rat.inv_pos.2 p)
    have ε1 := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (show 1 ≤ _ from Q0)) ε0
    rw [i, Nat.cast_one, mul_one] at ε1
    have w (f : OfWeight (Fin k ⊕ Fin k) t → ℚ) (q : ∀ b, 0 ≤ f b) := groups h8 ht ε0 ε1 (fun s h => by
      have := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (room Q0 o h)) ε0
      rwa [Rat.natCast_mul _ ((k + k) ^ s), ← Rat.mul_assoc, i, Rat.one_mul] at this) _ t (Nat.le_refl _) (ite_eq_left rfl).symm
      (fun x => if h : Nat.card {j // x j = 1} = t then f ⟨x, h⟩ else 0) fun x => by split; exact q _; decide
    have e1 (f : OfWeight (Fin k ⊕ Fin k) t → ℚ) (x : OfWeight (Fin k ⊕ Fin k) t) : (if h : Nat.card {j // x.1 j = 1} = t then f ⟨x.1, h⟩ else 0) = f x := dite_eq_left x.2
    generalize ((l * (t / 8) * (D + 1) : ℕ) : ℚ)⁻¹ = ε at *
    refine ⟨ε, ε0, ε1, by rw [Rat.natCast_mul _ (D + 1), Nat.cast_succ] at i; generalize ((l * (t / 8) : ℕ) : ℚ) = u at *; keep i; lin, ?_, ?_⟩ <;> rw [pow_mul']
    · exact Low.pi (φ := word ht) (fun f q => Rat.le_trans (le_of_eq (congrArg _ (avg_congr (e1 f)).symm)) (Rat.le_trans (w f q).1 (le_of_eq (avg_congr fun Z => e1 f (word ht Z)))))
        (pow_nonneg (by keep ε1; lin) _) l f q
    · exact NearlyUniform.pi (φ := word ht) (fun f q => Rat.le_trans (le_of_eq (avg_congr fun Z => e1 f (word ht Z)).symm) (Rat.le_trans (w f q).2 (le_of_eq (congrArg _ (avg_congr (e1 f))))))
        (pow_nonneg (by keep ε0; lin) _) l f q
  have d0 : (0 : ℚ) < D := Rat.natCast_pos.2 D0
  have d1 : (0 : ℚ) < D + 1 := by keep d0; lin
  have x := mul_le_mul_of_nonneg_left (shrink ε1 (l * (t / 8))) (Rat.le_of_lt d1)
  have y := mul_le_mul_of_nonneg_left (grow ε0 (l * (t / 8))) (Rat.le_of_lt d1)
  have z := mul_le_mul_of_nonneg_left m (pow_nonneg (a := 1 + ε) (n := l * (t / 8)) (by keep ε0; lin))
  generalize (1 - ε) ^ (l * (t / 8)) = u at *; generalize (1 + ε) ^ (l * (t / 8)) = v at *; generalize ((l * (t / 8) : ℕ) : ℚ) = c at *
  refine ⟨(mul_le_mul_of_nonneg_right ((div_le_iff₀ d1).2 ?_) (avg_nonneg q)).trans lo,
    hi.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ d0).2 ?_) (avg_nonneg q))⟩
  · linarith only [x, m]
  · linarith only [y, z]
/-- A simpler condition that gives the hypothesis of `both` for `D = 2 ^ 28`. -/
theorem room_of_small (h8 : 8 ≤ t) (o : l * t * n * 268435457 ≤ 2 ^ 64) : l * (t / 8) * n ^ 8 * (268435456 + 1) ≤ 2 ^ 512 := by
  rcases Nat.eq_zero_or_pos l with rfl | l0
  · simp only [Nat.zero_mul, Nat.zero_le]
  have n0 : n ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos l0 (by omega))) (Nat.le_mul_of_pos_right _ (by decide))) o
  rw [Nat.pow_succ' (n := 7), ← Nat.mul_assoc, Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_self ..)))) o) (Nat.pow_le_pow_left n0 7)) (by decide +kernel)
end Groups
/-- The density of the sampler is at most 1 + 2^-28. -/
theorem vecs8_dom28 (h8 : 8 ≤ t) (ht : t ≤ k + k) (o : l * t * (k + k) * 268435457 ≤ 2 ^ 64) : NearlyUniform (268435457 / 268435456) (words8 (l := l) ht) := fun f q =>
  Rat.le_trans (Groups.both h8 ht (by decide) (room_of_small h8 o) f q).2 (le_of_eq (congrArg (· * avg f) (by decide +kernel)))
/-- Under the same condition it is even at most 1 + 2^-100. -/
theorem vecs8_dom100 (h8 : 8 ≤ t) (ht : t ≤ k + k) (o : l * t * (k + k) * 268435457 ≤ 2 ^ 64) : NearlyUniform (1 + 1 / 2 ^ 100) (words8 (l := l) ht) := fun f q => by
  refine Rat.le_trans (Groups.both (D := 2 ^ 100) h8 ht (by decide) ?_ f q).2 (le_of_eq (congrArg (· * avg f) (by decide +kernel)))
  rcases Nat.eq_zero_or_pos l with rfl | l0
  · simp only [Nat.zero_mul, Nat.zero_le]
  have n0 : k + k ≤ 2 ^ 36 := by have := Nat.le_mul_of_pos_left (k + k) (Nat.mul_pos l0 (show 0 < t by omega)); omega
  rw [Nat.pow_succ' (n := 7), ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_self ..))) (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide)) o))
    (Nat.pow_le_pow_left n0 7))) (by decide +kernel)
/-- It is at least 1 / (1 + 2^-28). -/
theorem vecs8_low28 (h8 : 8 ≤ t) (ht : t ≤ k + k) (o : l * t * (k + k) * 268435457 ≤ 2 ^ 64)
    (f : (Fin l → OfWeight (Fin k ⊕ Fin k) t) → ℚ) (q : ∀ b, 0 ≤ f b) : 268435456 / 268435457 * avg f ≤ avg fun x => f (words8 ht x) :=
  Rat.le_trans (le_of_eq (congrArg (· * avg f) (by decide +kernel))) (Groups.both h8 ht (by decide) (room_of_small h8 o) f q).1
end ShannonKEM.Slots
