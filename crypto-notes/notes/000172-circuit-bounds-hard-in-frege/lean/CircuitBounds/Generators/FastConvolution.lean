import CircuitBounds.Generators.Convolution
import CircuitBounds.Generators.Symbols
/-!
# Convolution with O(N log N log log N) gates

The method of Schönhage and Strassen, in an arbitrary radix `q` as in the work of Cantor and Kaltofen. A convolution of
length `t m` is cut into `t` rows, and the fast Fourier transform turns it into `2 t` twisted convolutions of length
`m`. The field only has to contain a primitive `q`th root of unity, for some fixed `q ≥ 3`.
-/
noncomputable section
namespace CircuitBounds.Generators
open Finset
variable {Ω K : Type} [Field K] {A : Set (Ω → K)} {d d' m t q cost cost' : ℕ} {ζ : K}

/-! ## One period determines the rest -/

/-- The entries `0, …, m - 1` of a sequence, as wires. -/
abbrev window (m : ℕ) (a : Ω → ℤ → K) : Set (Ω → K) := entries m fun ω i => a ω i

/-- The same for the rows `0, …, t - 1` of an array. -/
abbrev block (t m : ℕ) (a : Ω → ℤ → ℤ → K) : Set (Ω → K) := ⋃ j : Fin t, window m (a · j.val)

omit [Field K] in
theorem window_subset {a : Ω → ℤ → ℤ → K} (known : block t m a ⊆ A) {j : ℕ} (lt : j < t) : window m (a · j) ⊆ A :=
  Set.iUnion_subset_iff.1 known ⟨j, lt⟩

omit [Field K] in
theorem layer₂ {a : Ω → ℤ → ℤ → K} (le : d' ≤ d) (h : ∀ j < t, ∀ i < m, Reads A d' (a · j i)) :
    Builds (Gate d) A (t * m) (block t m a) :=
  (Builds.iUnion fun j : Fin t => layer le (h j j.isLt)).le (by simp)

theorem Reads.twisted {b : Ω → ℤ → K} (pos : 0 < m) (hζ : ζ ≠ 0) (twisted : ∀ ω, Twisted m ζ (b ω))
    (known : window m b ⊆ A) (u : ℤ) : Reads A 1 (b · u) := by
  obtain ⟨i, e⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg u (b := m) (by omega))
  have := Int.emod_lt_of_pos u (b := m) (by omega)
  refine (Reads.entry known (i := i) (by omega)).map (ζ ^ (u / m) * ·) fun ω => ?_
  rw [← (twisted ω).add_mul hζ, ← e, Int.emod_add_ediv_mul]

theorem Reads.twisted₂ {b : Ω → ℤ → ℤ → K} {e : ℤ} (rows : 0 < t) (pos : 0 < m) (hζ : ζ ≠ 0)
    (twisted : ∀ ω, Twisted₂ m ζ t e (b ω)) (known : block t m b ⊆ A) (v u : ℤ) : Reads A 1 (b · v u) := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg v (b := t) (by omega))
  have := Int.emod_lt_of_pos v (b := t) (by omega)
  refine (Reads.twisted pos hζ (fun ω => (twisted ω).row j) (window_subset known (by omega)) (u + v / t * e)).map id
    fun ω => ?_
  rw [id, ← (twisted ω).add_mul, ← hj, Int.emod_add_ediv_mul]

/-! ## The recursion -/

/-- A convolution of length `m` with twist `ζ` takes at most `cost` gates of fan-in `d`. -/
def Convolves (d m : ℕ) (ζ : K) (cost : ℕ) : Prop :=
  ∀ ⦃Ω : Type⦄ ⦃A : Set (Ω → K)⦄ (a b : Ω → ℤ → K), (∀ ω, Twisted m ζ (b ω)) → window m a ⊆ A → window m b ⊆ A →
    Builds (Gate d) A cost (window m fun ω => conv m (a ω) (b ω))

theorem Convolves.le (h : Convolves d m ζ cost) (le : cost ≤ cost') : Convolves d m ζ cost' :=
  fun _ _ a b twisted ha hb => (h a b twisted ha hb).le le

/-- A short convolution takes one gate for each entry. -/
theorem convolves_short (pos : 0 < m) (short : m ≤ q) (hζ : ζ ≠ 0) : Convolves (2 * q) m ζ m :=
  fun _ _ _ _ twisted ha hb => layer (Nat.mul_le_mul_left 2 short) fun _ _ =>
    Reads.sum m fun _ lt => (Reads.entry ha lt).map₂ (.twisted pos hζ twisted hb _) (· * ·)

/-- **The fast Fourier transform.** Arrays with `q ^ l` rows take one convolution for each row, and `3 l` layers. -/
theorem Convolves.arrays (h : Convolves (2 * q) m ζ cost) (pos : 0 < m) (radix : 0 < q) (root : IsPrimitiveRoot ζ q)
    (l : ℕ) {e : ℤ} (divides : (q : ℤ) ^ l ∣ m) (divides' : (q : ℤ) ^ l ∣ e) (a b : Ω → ℤ → ℤ → K)
    (rows : ∀ ω v, Twisted m ζ (a ω v)) (twisted : ∀ ω, Twisted₂ m ζ (q ^ l) e (b ω))
    (ha : block (q ^ l) m a ⊆ A) (hb : block (q ^ l) m b ⊆ A) :
    Builds (Gate (2 * q)) A (q ^ l * (cost + 3 * l * m)) (block (q ^ l) m fun ω => conv₂ (q ^ l) m (a ω) (b ω)) := by
  have hζ := root.ne_zero radix.ne'
  induction l generalizing A e a b with
  | zero =>
    refine (h _ _ (fun ω => (twisted ω).row 0) (window_subset ha Nat.one_pos) (window_subset hb Nat.one_pos)).mono
      subset_rfl (by simp) (Set.iUnion_subset fun j => ?_)
    simp [window, conv₂, show j.val = 0 from Nat.lt_one_iff.1 j.isLt]
  | succ l ih =>
    obtain ⟨e, rfl, smaller⟩ : ∃ e', e = q * e' ∧ (q : ℤ) ^ l ∣ e' :=
      let ⟨k, hk⟩ := divides'; ⟨q ^ l * k, by rw [hk]; ring, dvd_mul_right _ _⟩
    replace divides : (q : ℤ) ^ l ∣ m := (pow_dvd_pow _ l.le_succ).trans divides
    rw [pow_succ'] at twisted ha hb ⊢
    have height : 0 < q ^ l := Nat.pow_pos radix
    generalize q ^ l = t at *
    -- Fold both arrays in each of the q ways, and convolve the folds.
    let product (r : ℕ) (ω : Ω) := conv₂ t m (fold q t (e - r * m) (a ω)) (fold q t (e - r * m) (b ω))
    have folded (r : ℕ) (ω) := (twisted ω).fold hζ root.pow_eq_one r
    have recurse (r : Fin q) :
        Builds (Gate (2 * q)) A (t * m + (t * m + t * (cost + 3 * l * m))) (block t m (product r)) := by
      have foldA : Builds (Gate (2 * q)) A (t * m) (block t m fun ω => fold q t (e - r.val * m) (a ω)) :=
        layer₂ (d' := 1 * q) (by omega) fun j hj i _ => Reads.sum q fun s hs =>
          .twisted pos hζ (rows · _) (window_subset ha (j := j + s * t) (by nlinarith)) _
      have foldB : Builds (Gate (2 * q)) A (t * m) (block t m fun ω => fold q t (e - r.val * m) (b ω)) :=
        layer₂ (d' := 1 * q) (by omega) fun j _ i _ => Reads.sum q fun s _ =>
          .twisted₂ (Nat.mul_pos radix height) pos hζ twisted hb _ _
      exact foldA.bind fun _ old ha => (foldB.weaken old).bind fun _ old hb =>
        ih divides (dvd_sub smaller (divides.mul_left _)) _ _ (fun ω => fold_row (rows ω)) (folded r) (ha.trans old) hb
    -- Average the results.
    refine ((Builds.iUnion recurse).bind fun _ _ known => layer₂ (d' := 1 * q) (by omega) fun j _ i _ => ?_).le
      (le_of_eq (by rw [Fintype.card_fin]; ring))
    have := NeZero.of_pos radix
    refine (Reads.sum q fun r hr => .twisted₂ (b := product r) height pos hζ (fun ω => (folded r ω).conv₂ _)
      (Set.iUnion_subset_iff.1 known ⟨r, hr⟩) j i).map ((q : K)⁻¹ * ·) fun ω => ?_
    exact (eq_inv_mul_iff_mul_eq₀ root.neZero'.out).2 (conv₂_eq_sum_folds (rows ω) (twisted ω) hζ root j i)

theorem root_ne_inv (radix : 3 ≤ q) (root : IsPrimitiveRoot ζ q) : ζ ≠ ζ⁻¹ := by
  rw [Ne, ← mul_eq_one_iff_eq_inv₀ (root.ne_zero (by omega)), ← sq]
  exact root.pow_ne_one_of_pos_of_lt two_ne_zero radix

/-- **One level of the recursion**, from the length `m` to the length `q ^ l * m`. -/
theorem convolves_long (radix : 3 ≤ q) (pos : 0 < m) {l : ℕ} (divides : (q : ℤ) ^ l ∣ m)
    (h : ∀ ξ : K, IsPrimitiveRoot ξ q → Convolves (2 * q) m ξ cost) (root : IsPrimitiveRoot ζ q) :
    Convolves (2 * q) (q ^ l * m) ζ (q ^ l * (2 * cost + (6 * l + 3) * m)) := by
  intro Ω A a b twisted ha hb
  have hζ := root.ne_zero (by omega)
  have long : 0 < q ^ l * m := Nat.mul_pos (Nat.pow_pos (by omega)) pos
  -- Cut both sequences into rows, and keep the part of each row of b that has the twist ξ.
  let product (ξ ξ' : K) (ω : Ω) :=
    conv₂ (q ^ l) m (fun v => extend m ξ fun u => a ω (u + v * m)) fun v => part m ξ ξ' fun u => b ω (u + v * m)
  have build (ξ ξ' : K) (r : ℤ) (rootξ : IsPrimitiveRoot ξ q) (power : ξ ^ r = ζ) :
      Builds (Gate (2 * q)) A (q ^ l * m + q ^ l * (cost + 3 * l * m)) (block (q ^ l) m (product ξ ξ')) := by
    have hξ := rootξ.ne_zero (by omega)
    have parts : Builds (Gate (2 * q)) A (q ^ l * m) (block (q ^ l) m fun ω v => part m ξ ξ' fun u => b ω (u + v * m)) :=
      layer₂ (d' := 2) (by omega) fun j _ i _ => (Reads.twisted long hζ twisted hb _).map₂ (.twisted long hζ twisted hb _)
        fun x y => ξ ^ ((i : ℤ) / m) * (ξ * ((x - ξ' * y) / (ξ - ξ')))
    refine parts.bind fun _ old known => (h ξ rootξ).arrays pos (by omega) rootξ l divides (divides.mul_left r) _ _
      (fun _ _ => extend_twisted pos hξ _) (fun ω => (twisted ω).parts pos hξ power ξ') (subset_trans ?_ old) known
    refine Set.iUnion_subset fun j => Set.range_subset_iff.2 fun i => ha ⟨⟨i + j * m, by nlinarith [i.isLt, j.isLt]⟩, ?_⟩
    exact funext fun ω => (extend_eq (a := fun u => a ω (u + j.val * m)) (u := i.val) (by omega) (by omega)).symm
  -- The twists ζ and ζ⁻¹ together give the whole convolution.
  refine (((build ζ ζ⁻¹ 1 root (zpow_one ζ)).union (build ζ⁻¹ ζ (-1) root.inv (by simp))).bind fun S _ known =>
    layer (d' := 2) (by omega) fun k hk => ?_).le (le_of_eq (by ring))
  have row : k / m < q ^ l := (Nat.div_lt_iff_lt_mul pos).2 hk
  have read {ξ ξ'} (h : block (q ^ l) m (product ξ ξ') ⊆ S) := Reads.entry (window_subset h row) (Nat.mod_lt k pos)
  rw [Set.union_subset_iff] at known
  refine ((read known.1).map₂ (read known.2) (· + ·)).map id fun ω => ?_
  have position : (k : ℤ) = (k % m : ℕ) + (k / m : ℕ) * m := by exact_mod_cast (Nat.mod_add_div' k m).symm
  rw [position]
  simp only [conv_eq_conv₂, id, product, conv₂, conv_extend, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => conv_eq_parts hζ (inv_ne_zero hζ) (root_ne_inv radix root) (Nat.mod_lt k pos)

/-- The exponent of the length is halved at each level, so `h` levels reach the length `q ^ 2 ^ h`. -/
theorem convolves_pow (radix : 3 ≤ q) (root : IsPrimitiveRoot ζ q) {k h : ℕ} (le : k ≤ 2 ^ h) :
    Convolves (2 * q) (q ^ k) ζ (9 * q ^ k * 2 ^ h * (h + 1)) := by
  have pos (k : ℕ) : 0 < q ^ k := Nat.pow_pos (by omega)
  induction h generalizing k ζ with
  | zero =>
    exact (convolves_short (pos k) (by simpa using Nat.pow_le_pow_right (n := q) (by omega) le)
      (root.ne_zero (by omega))).le (by omega)
  | succ h ih =>
    obtain ⟨l, i, rfl, half, small⟩ : ∃ l i, k = l + i ∧ l ≤ i ∧ i ≤ 2 ^ h := ⟨k / 2, k - k / 2, by omega⟩
    rw [pow_add q]
    refine (convolves_long radix (pos i) (by push_cast; exact pow_dvd_pow _ half) (fun ξ root => ih root small) root).le ?_
    have : 6 * l + 3 ≤ 18 * 2 ^ h := by have := Nat.two_pow_pos h; omega
    calc _ ≤ q ^ l * (2 * (9 * q ^ i * 2 ^ h * (h + 1)) + 18 * 2 ^ h * q ^ i) := by gcongr
      _ = _ := by ring

/-! ## Hankel matrices -/

variable (K) in
/-- The product of a Hankel matrix `b (i + k)` of order `m` and a vector `a` takes at most `cost` gates of fan-in `d`. -/
def MultipliesHankel (d m cost : ℕ) : Prop :=
  ∀ ⦃Ω : Type⦄ ⦃A : Set (Ω → K)⦄ (a b : Ω → ℕ → K), entries m a ⊆ A → (∀ k < 2 * m, Reads A 1 (b · k)) →
    Builds (Gate d) A cost (entries m fun ω k => ∑ i ∈ range m, a ω i * b ω (i + k))

/-- **Schönhage and Strassen; Cantor and Kaltofen.** For the order `N = q ^ k` the cost is O(N log N log log N). -/
theorem multipliesHankel (radix : 3 ≤ q) (root : IsPrimitiveRoot ζ q) {k h : ℕ} (le : k ≤ 2 ^ h) :
    MultipliesHankel K (2 * q) (q ^ k) (21 * q ^ k * 2 ^ h * (h + 1)) := by
  have fast (ξ : K) (root : IsPrimitiveRoot ξ q) := convolves_pow radix root le
  have pos : 0 < q ^ k := Nat.pow_pos (by omega)
  have hζ := root.ne_zero (by omega)
  generalize q ^ k = m at *
  intro Ω A a b ha hb
  -- Reversing b makes the product a convolution, which is the sum of two twisted ones.
  let reversed (ω : Ω) (u : ℤ) := b ω (m - 1 - u).toNat
  let product (ξ ξ' : K) (ω : Ω) := conv m (fun u => a ω u.toNat) (part m ξ ξ' (reversed ω))
  have build (ξ ξ' : K) (root : IsPrimitiveRoot ξ q) :
      Builds (Gate (2 * q)) A (m + 9 * m * 2 ^ h * (h + 1)) (window m (product ξ ξ')) := by
    have parts : Builds (Gate (2 * q)) A m (window m fun ω => part m ξ ξ' (reversed ω)) :=
      layer (d' := 2) (by omega) fun i lt =>
        ((hb (m - 1 - i : ℤ).toNat (by omega)).map₂ (hb (m - 1 - (i - m) : ℤ).toNat (by omega))
          fun x y => ξ * ((x - ξ' * y) / (ξ - ξ'))).map id fun ω => extend_eq (by omega) (by omega)
    exact parts.bind fun _ old known =>
      fast ξ root _ _ (fun _ => extend_twisted pos (root.ne_zero (by omega)) _) (ha.trans old) known
  have : m ≤ m * (2 ^ h * (h + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
  refine (((build ζ ζ⁻¹ root).union (build ζ⁻¹ ζ root.inv)).bind fun S _ known =>
    layer (d' := 2) (by omega) fun j hj => ?_).le (by linarith)
  have lt : m - 1 - j < m := by omega
  rw [Set.union_subset_iff] at known
  refine ((Reads.entry known.1 lt).map₂ (.entry known.2 lt) (· + ·)).map id fun ω => ?_
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (conv_eq_parts hζ (inv_ne_zero hζ) (root_ne_inv radix root) lt)
  exact congrArg (a ω i * b ω ·) (by omega)

end CircuitBounds.Generators
