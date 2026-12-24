import ShannonKEM.DecryptionFailures.PackedTables.DistributionFunctions
/-! Sums of independent contributions, one from each inner block. The recursion `pk` convolves one
more contribution into a bound on the distribution function, and the packed computation `walk`
follows it, rounding upwards (`walk_le`). The file also shows that Pascal's rule gives the
distribution function of a fair binomial (`bn_eq`). -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting ShannonKEM.Tables.Metrics
variable {N M nd n2 L0 c : ℕ} {P : ℕ → ℚ} {d : ℕ → ℕ} {k : Packed}
/-- A bound on a probability, cut off at 1. -/
def m1 (a : ℚ) : ℚ := min a 1
theorem m1_le (a : ℚ) : m1 a ≤ a ∧ m1 a ≤ 1 := le_min_iff.1 le_rfl
theorem le_m1 {a c : ℚ} (h : c ≤ a) (h' : c ≤ 1) : c ≤ m1 a := le_min h h'
theorem Rise.m1 (h : Rise P) : Rise fun i => m1 (P i) := ⟨fun i => le_m1 (h.1 i) (by decide), fun i j q => le_m1 (Rat.le_trans (m1_le _).1 (h.2 i j q)) (m1_le _).2⟩
/-- Pascal's rule, applied `M` times to a row of ones, counts the strings of `M` bits with at most
`i` ones. -/
theorem bn_eq : ∀ M i, i < N → Bh M i * 2 ^ M = bn (un N) M i
  | 0, i, q => by rw [Bh, Bn, ind_pos (Nat.zero_le _), bn, un, ite_eq_left q]; decide +kernel
  | M + 1, i, q => by
    have a := bn_eq M i q
    show (1 / 2 * Bn (1 / 2) (1 / 2) M (fun j => ind (j + 1 ≤ i)) + 1 / 2 * Bh M i) * _ = ((bn _ M i + if i < 1 then 0 else bn _ M (i - 1) : ℕ) : ℚ)
    rw [Rat.natCast_add, ← a, pow_succ]
    cases i with
    | zero =>
      rw [Bn_congr (f := fun j => ind (j + 1 ≤ 0)) (g := fun _ => 0) M fun j _ => ind_neg (by omega), Bn_const, Rat.mul_zero, ite_eq_left (by decide), Rat.natCast_ofNat]
      generalize (2 : ℚ) ^ M = u; generalize Bh M 0 = v; keep; lin
    | succ i =>
      rw [Bn_congr (f := fun j => ind (j + 1 ≤ i + 1)) (g := fun j => ind (j ≤ i)) M fun j _ => ind_congr (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, ← bn_eq M i (by omega), ← Bh]
      generalize (2 : ℚ) ^ M = u; generalize Bh M i = v; generalize Bh M (i + 1) = w; keep; lin
theorem two0 (M : ℕ) : (0 : ℚ) ≤ 2 ^ M := pow_nonneg (by decide) _
theorem cast2 (M : ℕ) : ((2 ^ M : ℕ) : ℚ) = 2 ^ M := Nat.cast_pow 2 M
/-- The value `pk d c M nd n2 L0 j i` stands for the probability that the contributions of `j` inner
blocks add up to at most `j * M + i - L0`. -/
def pk (d : ℕ → ℕ) (c M nd n2 L0 : ℕ) : ℕ → ℕ → ℚ
  | 0 => sh (fun _ => 1) L0
  | j + 1 => fun i => if i < n2 then m1 (pk d c M nd n2 L0 j 0 + cr d nd (pk d c M nd n2 L0 j) (M + i) * (1 / 2) ^ c) else 1
/-- Like a distribution function, `pk` is nondecreasing and lies between 0 and 1. -/
theorem pk_ok : ∀ j, Rise (pk d c M nd n2 L0 j) ∧ ∀ i, pk d c M nd n2 L0 j i ≤ 1
  | 0 => ⟨rise1.sh _, fun i => by rw [pk, sh_ind]; exact ind_le_one _⟩
  | j + 1 => by
    have h := (pk_ok j).1
    have z : (0 : ℚ) ≤ (1 / 2) ^ c := pow_nonneg (by decide +kernel) _
    have r : Rise fun i => m1 (pk d c M nd n2 L0 j 0 + cr d nd (pk d c M nd n2 L0 j) (M + i) * (1 / 2) ^ c) := Rise.m1
      ⟨fun i => Rat.add_nonneg (h.1 0) (Rat.mul_nonneg (h.cr.1 _) z), fun a b q => Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (h.cr.2 _ _ (by omega)) z)⟩
    have o (i) : pk d c M nd n2 L0 (j + 1) i ≤ 1 := by simp only [pk]; split; exact (m1_le _).2; exact Rat.le_refl
    refine ⟨⟨fun i => by simp only [pk]; split; exact r.1 i; decide, fun a b q => ?_⟩, o⟩
    by_cases w : b < n2
    · simp only [pk, ite_eq_left w, ite_eq_left (show a < n2 by omega)]; exact r.2 a b q
    · exact Rat.le_trans (o a) (le_of_eq (ite_eq_right w).symm)
theorem half (c : ℕ) : (1 / 2 : ℚ) ^ c * 2 ^ c = 1 := by simp
/-- The packed walk is sound. If it succeeds, its final test has accepted an upper bound on the sum
of `pk` at `L0` over the numbers of blocks, with the coefficients `cf` and the scale `2 ^ k.c`. -/
theorem walk_le {cf : ℕ → ℕ} {u : V} {fin : ℕ → Bool} (hb : k.c + 1 < k.b) (hN : n2 + M ≤ k.m * (k.l + 1)) (hL : L0 < n2) (hd : Has k.b u d) : ∀ j w (z : ℕ) v x, Has k.b v x → v.c < 2 ^ k.b →
    (∀ i, i < n2 → pk d k.c M nd n2 L0 w i * 2 ^ k.c ≤ x i) → (∑ w ∈ Finset.range w, cf w * pk d k.c M nd n2 L0 w L0) * 2 ^ k.c ≤ z → k.walk M nd n2 L0 cf u fin j w z v = true →
    ∃ z : ℕ, (∑ w ∈ Finset.range (w + j), cf w * pk d k.c M nd n2 L0 w L0) * 2 ^ k.c ≤ z ∧ fin z = true
  | 0, _, z, _, _, _, _, _, a, h => ⟨z, a, h⟩
  | j + 1, w, z, v, x, hv, c, e, a, h => by
    have h : (force (z + cf w * Packed.dig k.b v.x L0) fun z => force (w + 1) fun w => (fun X : V => force (X.x >>> k.c + (k.one.take (k.b * n2)).x) fun x =>
      k.le X ((k.cut (k.c + 1) x).mul (2 ^ k.c)) && k.walk M nd n2 L0 cf u fin j w z (k.cut (k.c + 1) x)) ((((V.conv k.b nd u (v.add (((k.one.take (k.b * M)).mul (2 ^ k.c)).shl (k.b * n2)))).shr
      (k.b * M)).take (k.b * n2)).add ((k.one.take (k.b * n2)).mul (2 ^ k.c * Packed.dig k.b v.x 0)))) = true := h
    simp only [force_eq, Bool.and_eq_true] at h
    have b0 : 0 < k.b := by omega
    have one := Has.one b0
    rw [Nat.add_comm j, ← Nat.add_assoc]
    refine walk_le hb hN hL hd j _ _ _ _ (Has.cut b0 _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hb)) (fun i q => ?_) ?_ h.2
    · have s := Has.le b0 ((((hd.conv (hv.add (((one.take M).mul (2 ^ k.c)).shl n2)) nd).shr M).take n2).add ((one.take n2).mul _)) ((Has.cut b0 _ _).mul _) h.1 i
      have t := cr_le (x := d) (n := nd) (N := n2 + M) (P := pk d k.c M nd n2 L0 w) (σ := 2 ^ k.c)
        (y := fun i => x i + if i < n2 then 0 else 2 ^ k.c * if i - n2 < M then un (k.m * (k.l + 1)) (i - n2) else 0) (fun i q => by
          by_cases o : i < n2
          · simp only [ite_eq_left o, Nat.add_zero]; exact e i o
          · simp only [ite_eq_right o, ite_eq_left (show i - n2 < M by omega), un, ite_eq_left (show i - n2 < k.m * (k.l + 1) by omega), Nat.mul_one]
            exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ((pk_ok w).2 i) (two0 _)) (by rw [Rat.one_mul, ← cast2]; exact Rat.natCast_le_natCast.2 (Nat.le_add_left _ _))) (M + i) (by omega)
      try dsimp only at s
      rw [ite_eq_left q, ite_eq_left q, show un (k.m * (k.l + 1)) i = 1 from ite_eq_left (by omega), Nat.mul_one] at s
      have s := Rat.natCast_le_natCast.2 s
      have e0 := mul_le_mul_of_nonneg_left ((hv c 0).1 ▸ e 0 (by omega)) (two0 k.c)
      rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, cast2] at s
      simp only [pk, ite_eq_left q]
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (m1_le _).1 (two0 _)) (Rat.le_of_mul_le_mul_left (Rat.le_trans ?_ s) (pow_pos (by decide) _))
      rw [Rat.add_mul, Rat.mul_assoc, half, Rat.mul_one, Rat.mul_add, Rat.add_comm, Rat.mul_comm]
      exact Rat.le_trans (Rat.add_le_add_right.2 t) (Rat.add_le_add_left.2 e0)
    · rw [Finset.sum_range_succ, Rat.add_mul, Rat.natCast_add, Rat.natCast_mul, (hv c L0).1, Rat.mul_assoc]
      exact Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 (mul_le_mul_of_nonneg_left (e L0 hL) Rat.natCast_nonneg))
end ShannonKEM.NoiseLaw
