import PlantedClique.Security.Definitions
import Shared.Cryptography.OneWay.XorLemma

/-!
# The XOR lemma (Lemma 13.10)

If a sign is somewhat hidden, then the product of many independent such signs is very well hidden. The proof is Levin's.
Take a circuit that guesses the product. Given the first string, try the circuit on many samples of the other strings,
whose signs we know. Whether it tends to agree or to disagree with their product is a guess at the first sign.

Our circuits may toss coins with any real probabilities, so nothing has to be rounded to a power of two, and we get
`δ ^ j` where the paper has `(2 δ) ^ j`. The shared library has an XOR lemma too, but it spends about `q³` gates on
averaging `q` samples, where the paper allows `O(q)`.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Finset Function

variable {X Y ι : Type} [Bits X] [Bits Y] {S k : ℕ} {δ ε : ℝ} {μ : Law (X × Bool)} {ν : Law (Y × Bool)}

/-- Coins do not help in guessing a sign. -/
theorem signIsHidden_iff :
    SignIsHidden S ε μ ↔ ∀ f : X → Bool, HasCirc f S → |μ.ex fun r => sgn r.2 * sgn (f r.1)| ≤ ε := by
  refine ⟨fun h f small => h _ (.sgn small.localCirc), fun h f test => ?_⟩
  obtain ⟨circuits, small, rfl⟩ := exists_circuits_of_tossable test
  simp only [← Law.ex_const_mul, μ.ex_comm circuits]
  exact (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun g mem => h g (small g mem))

/-! ## Averaging at a constant cost for each sample -/

section

variable {b : ι → X → Bool}

/-- A tree of adders counts `2 ^ k` bits with fewer than ten gates for each. The `5 (k + 2)` gates that are left over
pay for the next adder. -/
private theorem hasCirc_count (small : ∀ i, HasCirc (b i) S) (T : Finset ι) (size : #T = 2 ^ k) :
    ∃ gates, gates + 5 * (k + 2) = 2 ^ k * (S + 10) ∧ HasCirc (fun x => bin (k + 1) #{i ∈ T | b i x}) gates := by
  classical
  induction k generalizing T with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.1 size
    refine ⟨S, by ring, ((IsProj.pi fun _ : Fin 1 => IsProj.id).comp_circ (small i).ofBool).congr fun x => ?_⟩
    cases bit : b i x <;> simp [filter_singleton, bit] <;> decide
  | succ k ih =>
    -- Count the two halves, and add.
    obtain ⟨half, inside, card⟩ := T.exists_subset_card_eq (n := 2 ^ k) (by omega)
    have card' : #(T \ half) = 2 ^ k := by rw [card_sdiff_of_subset inside]; omega
    obtain ⟨gates, few, left⟩ := ih half card
    obtain ⟨gates', few', right⟩ := ih (T \ half) card'
    refine ⟨_, ?_, ((hasCirc_num_add (k + 1)).comp (left.prodMk right)).congr fun x => ?_⟩
    · linear_combination few + few'
    have fits (U : Finset ι) (card : #U = 2 ^ k) : #{i ∈ U | b i x} < 2 ^ (k + 1) :=
      (card_filter_le _ _).trans_lt (card ▸ Nat.pow_lt_pow_succ one_lt_two)
    rw [num_bin (fits _ card), num_bin (fits _ card')]
    simp only [card_filter, ← sum_sdiff inside, add_comm]

/-- At the root, they pay for comparing the count with a threshold. -/
private theorem hasCirc_le_count [Fintype ι] (small : ∀ i, HasCirc (b i) S) (size : Fintype.card ι = 2 ^ k) (n : ℕ) :
    HasCirc (fun x => decide (n ≤ #{i | b i x})) (2 ^ k * (S + 10)) := by
  obtain _ | n := n
  · exact (IsProj.const true).hasCirc.congr (by simp)
  obtain ⟨gates, few, count⟩ := hasCirc_count small univ size
  have threshold : HasCirc (fun _ : X => bin (k + 1) (min n (2 ^ k))) 0 := (IsProj.const _).hasCirc
  refine (((hasCirc_num_lt (k + 1)).comp (threshold.prodMk count)).congr fun x => ?_).mono (by omega)
  have most : #{i | b i x} ≤ 2 ^ k := size ▸ card_le_univ _
  have fits {n : ℕ} (le : n ≤ 2 ^ k) := num_bin (le.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
  simp only [fits most, fits (min_le_right _ _), decide_eq_decide]
  omega

/-- With a random threshold, this circuit tosses a sign whose mean is any increasing function of the count. -/
private theorem tossable_of_count [Fintype ι] (small : ∀ i, HasCirc (b i) S) (size : Fintype.card ι = 2 ^ k)
    {g : ℝ → ℝ} (mono : Monotone g) (bounded : ∀ c, |g c| ≤ 1) :
    Tossable (2 ^ k * (S + 10)) fun x => g #{i | b i x} := by
  obtain ⟨level, below⟩ := exists_random_threshold ((range (2 ^ k + 1)).image Nat.cast) (g := fun c => (1 + g c) / 2)
    (fun c d le => by linarith [mono le]) fun c _ => by constructor <;> linarith [abs_le.1 (bounded c)]
  have compare := RandomCirc.coins level fun θ => (hasCirc_le_count small size ⌈θ⌉₊).localCirc
  refine ⟨fun _ => bounded _, compare.congr fun x => ?_⟩
  have most : #{i | b i x} < 2 ^ k + 1 := Nat.lt_succ_of_le (size ▸ card_le_univ _)
  simp only [Law.map_eq_coin, decide_eq_true_eq, Nat.ceil_le, below _ (mem_image_of_mem _ (mem_range.2 most))]
  rfl

/-- The sum of the signs, scaled and clipped, is such a function. -/
private theorem tossable_clip_sum [Fintype ι] (small : ∀ i, HasCirc (b i) S) (size : Fintype.card ι = 2 ^ k)
    {scale : ℝ} (pos : 0 < scale) : Tossable (2 ^ k * (S + 10)) fun x => clip ((∑ i, sgn (b i x)) / scale) := by
  have each (c : Bool) : sgn c = 2 * (if c then 1 else 0) - 1 := by cases c <;> norm_num
  simp only [each, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_one]
  exact tossable_of_count small size (g := fun count => clip ((2 * count - Fintype.card ι) / scale))
    (fun _ _ le => clip_mono (by gcongr)) fun _ => abs_clip_le _

/-- Truncating `t` to [-ε, ε] moves it no farther from any point of that interval. -/
private theorem abs_truncation_sub_le {c : ℝ} (pos : 0 < ε) (inside : |c| ≤ ε) (t : ℝ) :
    |ε * clip (t / ε) - c| ≤ |t - c| := by
  rw [clip, Set.coe_projIcc, mul_max_of_nonneg _ _ pos.le, mul_min_of_nonneg _ _ pos.le, mul_div_cancel₀ _ pos.ne']
  simpa [abs_sub_comm] using Cryptography.abs_sub_clamp_le inside t

/-- Let `h x` be the mean output of a random circuit, and suppose that it is never larger than `ε`. Then a test can
estimate `h x / ε`, by averaging `4 ^ k` samples and truncating the average. -/
private theorem exists_estimate (ν : Law ι) (small : ∀ i, HasCirc (b i) S) {h : X → ℝ}
    (mean : ∀ x, h x = ν.ex fun i => sgn (b i x)) (pos : 0 < ε) (bounded : ∀ x, |h x| ≤ ε) (k : ℕ) :
    ∃ guess : X → ℝ, Tossable (4 ^ k * (S + 10)) guess ∧ ∀ x, |ε * guess x - h x| ≤ 1 / 2 ^ k := by
  let samples := ν.iid (Fin ((2 ^ k) ^ 2))
  let average (i : Fin ((2 ^ k) ^ 2) → ι) (x : X) := (∑ l, sgn (b (i l) x)) / (2 ^ k) ^ 2
  refine ⟨fun x => samples.ex fun i => clip (average i x / ε), .mix _ fun i => ?_, fun x => ?_⟩
  · simp only [average, div_div, show 4 ^ k = 2 ^ (2 * k) from (pow_mul 2 2 k).symm]
    exact tossable_clip_sum (fun l => small (i l)) (by simp [pow_mul']) (by positivity)
  · rw [← Law.ex_const_mul, ← samples.ex_const (h x)]
    calc _ ≤ samples.ex fun i => |average i x - h x| :=
          samples.abs_ex_sub_le fun i => abs_truncation_sub_le pos (bounded x) _
      _ ≤ 1 / 2 ^ k := by
          simpa only [mean, Nat.cast_pow, Nat.cast_ofNat]
            using Cryptography.ex_abs_sampleMean_sub_le ν (fun i => (abs_sgn (b i x)).le) (Nat.two_pow_pos k)

end

/-! ## Products of independent signs -/

/-- **Levin's isolation lemma.** For the product of two independent signs, the bounds on the correlation multiply, up to
the error of an estimate from `4 ^ k` samples. -/
theorem SignIsHidden.mul (first : SignIsHidden (4 ^ k * (S + 11)) δ μ) (second : SignIsHidden S ε ν) (pos : 0 < ε) :
    SignIsHidden S (ε * δ + 1 / 2 ^ k) (μ.bind fun (x, a) => ν.map fun (y, b) => ((x, y), a == b)) := by
  refine signIsHidden_iff.2 fun f small => ?_
  -- For each first string, the correlation of the circuit with the second sign is at most ε.
  let h (x : X) := ν.ex fun (y, b) => sgn b * sgn (f (x, y))
  have bounded (x : X) : |h x| ≤ ε := signIsHidden_iff.1 second _ (small.comp_proj ((IsProj.const x).prodMk .id))
  -- An estimate of this correlation, divided by ε, is a guess at the first sign.
  have sample (y : Y) (b : Bool) : HasCirc (fun x => b == f (x, y)) (S + 1) :=
    (HasCirc.boolOp (· == ·) ((IsProj.const b).hasCirc (s := 0)) (small.comp_proj (by fun_prop))).mono (by omega)
  obtain ⟨guess, test, accurate⟩ :=
    exists_estimate ν (fun q => sample q.1 q.2) (fun x => by simp only [h, sgn_beq]) pos bounded k
  have near : |(μ.ex fun (x, a) => sgn a * h x) - μ.ex fun (x, a) => sgn a * (ε * guess x)| ≤ 1 / 2 ^ k :=
    μ.abs_ex_sub_le_const fun (x, a) => by simpa [← mul_sub, abs_mul, abs_sub_comm] using accurate x
  calc _ = |μ.ex fun (x, a) => sgn a * h x| := by
        simp only [h, Law.ex_bind, Law.ex_map, sgn_beq, mul_assoc, Law.ex_const_mul]
    _ ≤ |μ.ex fun (x, a) => sgn a * (ε * guess x)| + 1 / 2 ^ k :=
        sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans near)
    _ = ε * |μ.ex fun (x, a) => sgn a * guess x| + 1 / 2 ^ k := by
        simp only [mul_left_comm _ ε, Law.ex_const_mul, abs_mul, abs_of_pos pos]
    _ ≤ ε * δ + 1 / 2 ^ k := by gcongr; exact first guess test

variable [Fintype ι] {V : ι → Type}

/-- Independent strings, with the product of their signs. -/
def multiplySigns (μ : ∀ i, Law (V i × Bool)) : Law ((∀ i, V i) × Bool) :=
  (Law.pi μ).map fun r => (fun i => (r i).1, signProduct fun i => (r i).2)

omit [Bits X] in
/-- Set the first of `j + 1` copies apart. -/
theorem multiplySigns_succ (μ : Law (X × Bool)) (j : ℕ) : (multiplySigns fun _ : Fin (j + 1) => μ) =
    μ.bind fun (x, a) => (multiplySigns fun _ : Fin j => μ).map fun (y, b) => (Fin.cons x y, a == b) := by
  simp only [multiplySigns, Law.pi_finCons, Law.bind_map, Law.map_map]
  have injective : Injective sgn := by rintro (_ | _) (_ | _) <;> norm_num
  refine μ.bind_congr fun first => Law.map_congr _ fun others => Prod.ext (funext fun i => ?_) (injective ?_)
  · cases i using Fin.cases <;> simp
  · simp only [sgn_beq, sgn_signProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **Lemma 13.10,** with `q = 4 ^ k` and slightly better constants. -/
theorem xor_lemma (hidden : SignIsHidden (4 ^ k * (S + 11)) δ μ) (weak : δ ≤ 1 / 2) (j : ℕ) :
    SignIsHidden S (δ ^ j + 2 / 2 ^ k) (multiplySigns fun _ : Fin j => μ) := by
  have nonneg : 0 ≤ δ := (abs_nonneg _).trans (signIsHidden_iff.1 hidden _ (IsProj.const true).hasCirc)
  induction j with
  | zero =>
    refine fun f test => le_add_of_le_of_nonneg (Law.abs_ex_le_const _ fun r => ?_) (by positivity)
    simpa [abs_mul] using test.bounded r.1
  | succ j ih =>
    rw [multiplySigns_succ]
    intro f test
    calc _ ≤ (δ ^ j + 2 / 2 ^ k) * δ + 1 / 2 ^ k :=
          hidden.mul ih (by positivity) _ (test.rewire (IsProj.cons IsProj.id.fst IsProj.id.snd))
      _ = δ ^ (j + 1) + (2 * δ + 1) / 2 ^ k := by ring
      _ ≤ δ ^ (j + 1) + 2 / 2 ^ k := by gcongr; linarith

/-- A product of independent signs is at least as well hidden as any one of them, since the other strings and signs can
be built into a test. -/
theorem SignIsHidden.multiplySigns [∀ i, Bits (V i)] {μ : ∀ i, Law (V i × Bool)} {i : ι}
    (hidden : SignIsHidden S ε (μ i)) : SignIsHidden S ε (multiplySigns μ) := fun f test => by
  classical
  rw [PlantedClique.multiplySigns, Law.ex_map, Law.ex_pi_update μ i]
  refine Law.abs_ex_le_const _ fun r => ?_
  have strings (p) : (fun j => (update r i p j).1) = update (fun j => (r j).1) i p.1 :=
    funext (apply_update (fun _ => Prod.fst) r i p)
  have signs (p) : ∏ j, sgn (update r i p j).2 = (∏ j ∈ univ \ {i}, sgn (r j).2) * sgn p.2 := by
    simp only [apply_update (fun j (q : V j × Bool) => sgn q.2), prod_update_of_mem (mem_univ i), mul_comm]
  simp only [sgn_signProduct, strings, signs, mul_assoc, Law.ex_const_mul]
  simpa [abs_mul, abs_prod] using hidden _ (test.rewire (.update i (.const fun j => (r j).1) .id))

end PlantedClique
