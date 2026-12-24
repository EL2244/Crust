import LossyFunctions.Meter.Layers
import LossyFunctions.Meter.Pairwise
import LossyFunctions.Meter.Tools

/-!
# Applying the test to a distribution

Each entry of the table is a sample, drawn with coins that a pseudorandom function derives from its position. The paper
splits this table into two halves by a random inner product (Lemma 9.2). Here the first bit of the position does so,
since the entries are already pseudorandom. Both ends of the ladder then follow from one fact: two entries agree as
often as two independent samples do.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

/-- The mean of the test over tables of samples of `X`. -/
def onCoins {K W Ω Y : Type} [Finite K] [Nonempty K] (Φ : (W → Y) → ℝ) (f : K → W → Ω) (X : Ω → Y) : ℝ :=
  (unif K).ex fun k => Φ fun x => X (f k x)

theorem sum_mass_mul_mass {W Y : Type} [Finite W] [Nonempty W] [Fintype Y] (L L' : W → Y) :
    ∑ y, (law L).mass y * (law L').mass y = (unif W).ex fun x => (unif W).pr fun x' => L' x' = L x :=
  ((law L).ex_eq_sum_mass _).symm

variable [Regime] [Attackers] {u ℓ n m s t : Scale} {γ : Index → ℝ} {K Ω Y : Index → Type} [∀ i, Bits (K i)]
  [∀ i, Data (K i)] [∀ i, Bits (Ω i)] [∀ i, Coins (Ω i)] [∀ i, Bits (Y i)] {Φ : ∀ i, (Bool × Str (n i) → Y i) → ℝ}
  {f : ∀ i, K i → Bool × Str (n i) → Ω i} {X X' : ∀ i, Ω i → Y i}

theorem onCoins_observer {k : Index → ℕ} {f : ∀ i, Str (k i) → Bool × Str (n i) → Ω i} (hΦ : Observer s Φ)
    (hf : Small₂ s f) : Observer s fun i => onCoins (Φ i) (f i) := fun {K} _ _ X _ =>
  Estimable.average (φ := fun i a key => Φ i fun x => X i a (f i key x))
    (hΦ (fun i (p : K i × Str (k i)) x => X i p.1 (f i p.2 x)) (by small))

theorem onCoins_rename (hΦ : BlindToNames s Φ) (hf : Small₂ s f) (hX : Small s X) (hX' : Small s X')
    (same : ∀ i, SameFibers (X i) (X' i)) :
    (fun i => onCoins (Φ i) (f i) (X i)) ~[s] fun i => onCoins (Φ i) (f i) (X' i) :=
  .ex _ fun k => hΦ (fun i x => X i (f i (k i) x)) (fun i x => X' i (f i (k i) x)) (by small) (by small)
    (.of_forall fun i _ _ => same i _ _)

variable [∀ i, Data (Y i)]

/-- **Lemma 9.4,** by the usual argument for obfuscated samplers: change the distribution at one entry at a time. -/
theorem onCoins_close (hΦ : Observer s Φ) (hf : IsPRF m s f) (nt : n ≤ t) (tm : t ≤ m) (ms : m ≤ s) (hX : Small s X)
    (hX' : Small s X') (close : (fun i => statDist (law (X i)) (law (X' i))) ~[t] fun _ => 0) :
    (fun i => onCoins (Φ i) (f i) (X i)) ~[t] fun i => onCoins (Φ i) (f i) (X' i) := by
  have := hf.isSmall
  refine (Near.one_by_one (X := fun i => Bool × Str (n i)) (by small)
    (fun i S => (unif (K i)).ex fun k => Φ i fun x => if x ∈ S then X' i (f i k x) else X i (f i k x))
    fun S hS a new => ?_).congr (by simp [onCoins]) (by simp [onCoins])
  -- The table with the value `y` at the entry `a`.
  let table (i) (k : K i) (y : Y i) (x) := if x = a i then y else if x ∈ S i then X' i (f i k x) else X i (f i k x)
  have fresh (Z : ∀ i, Ω i → Y i) (hZ : Small s Z) :
      (fun i => (unif (K i)).ex fun k => Φ i (table i k (Z i (f i k (a i))))) ~[t]
        fun i => (unif (K i)).ex fun k => (law (Z i)).ex fun y => Φ i (table i k y) := by
    refine ((hf.resample
      (fun i g => Φ i fun x => if x = a i then Z i (g (a i)) else if x ∈ S i then X' i (g x) else X i (g x))
      (fun g _ => hΦ _ (by small)) a).mono tm).congr (fun _ => rfl) fun i => Law.ex_congr _ fun k => ?_
    rw [ex_law]
    refine Law.ex_congr _ fun ω => congrArg _ (funext fun x => ?_)
    by_cases e : x = a i <;> simp [table, e]
  obtain ⟨B, hB, bound⟩ := (hΦ (fun i (p : K i × Y i) => table i p.1 p.2) (by dsimp only [table]; small)).bounded
  refine .trans (.of_eventuallyEq (new.mono fun i new => Law.ex_congr _ fun k => congrArg _ (funext fun x => ?before)))
    (((fresh X hX).trans (.trans (.ex _ fun k => ?between) (fresh X' hX').symm)).trans
      (.of_eq fun i => Law.ex_congr _ fun k => congrArg _ (funext fun x => ?after)))
  case before => by_cases e : x = a i <;> simp [table, e, new]
  case after => by_cases e : x = a i <;> simp [table, e]
  refine close.of_le_mul (m := fun i => B i + B i) (by small) (bound.mono fun i bound => ?_)
  refine ((close_statDist _ _).abs_ex_sub_le_mul (fun y => (abs_le.1 (bound (k i, y))).1)
    fun y => (abs_le.1 (bound (k i, y))).2).trans ?_
  simp [abs_of_nonneg (statDist_nonneg _ _)]

/-- Two entries agree as often as two independent samples do. -/
theorem entries_agree (hf : IsPRF m s f) (hX : Small s X) {x x' : ∀ i, Bool × Str (n i)} (ne : ∀* i, x i ≠ x' i) :
    (fun i => (unif (K i)).pr fun k => X i (f i k (x' i)) = X i (f i k (x i))) ~[m] fun i => (law (X i)).collision :=
  hf.pr_two (E := fun i ω ω' => X i ω' = X i ω) (by small) ne

omit [∀ i, Data (Y i)] in
/-- To find the mean of the test, one may leave out a rare kind of table. -/
theorem onCoins_unless (hΦ : Observer s Φ) (hf : Small₂ s f) (hX : Small s X) (bad : ∀ i, K i → Prop) {c : Index → ℝ}
    (rare : (fun i => (unif (K i)).pr (bad i)) ~[u] fun _ => 0)
    (h : ∀ k : ∀ i, K i, (∀* i, ¬ bad i (k i)) → (fun i => Φ i fun x => X i (f i (k i) x)) ~[u] c) :
    (fun i => onCoins (Φ i) (f i) (X i)) ~[u] c := by
  obtain ⟨B, hB, bound⟩ := (hΦ (fun i k x => X i (f i k x)) (by small)).bounded
  exact .ex_const_unless _ bad rare hB bound h

/-- If every value is very unlikely, the table is almost surely one-to-one. -/
theorem onCoins_many (hΦ : IsTest u ℓ n s γ Φ) (hf : IsPRF m s f) (un : u ≪ n) (nm : n ≤ m) (hX : Small s X)
    {B : Index → ℕ}
    (hB : Poly ⊤ B) (unlikely : ∀* i, ∀ y, (law (X i)).mass y ≤ B i / 2 ^ (3 * n i)) :
    (fun i => onCoins (Φ i) (f i) (X i)) ~[u] γ := by
  have := hf.isSmall
  let Pair (i) := (Bool × Str (n i)) × Bool × Str (n i)
  let collides (i) (p : Pair i) (k : K i) := p.1 ≠ p.2 ∧ X i (f i k p.2) = X i (f i k p.1)
  refine onCoins_unless hΦ.observer this hX (fun i k => ∃ p, collides i p k) ?_ fun k good =>
    hΦ.one_to_one (by small) (good.mono fun i good x x' e => by_contra fun ne => good ⟨(x, x'), ne, e.symm⟩)
  have pairs : (fun i => ∑ p : Pair i, (unif (K i)).pr (collides i p)) ~[m]
      fun i => ∑ p : Pair i, if p.1 = p.2 then 0 else (law (X i)).collision := by
    refine .sum (Short.card (X := fun i => (Bool × Str (n i)) × Bool × Str (n i)) (by small)) fun p _ => ?_
    rcases large.em fun i => (p i).1 = (p i).2 with eq | ne
    · exact .of_eventuallyEq (eq.mono fun i eq => by simp [collides, eq])
    · exact (entries_agree hf hX ne).of_sub_eq (ne.mono fun i ne => by simp [collides, ne])
  refine .of_le ((pairs.mono (un.le.trans nm)).trans (.of_le_inv_two_pow (m := fun i => 4 * B i) un (by small) ?_))
    (.of_forall fun i => by rw [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _)]; exact Law.pr_exists_le _ _)
  refine unlikely.mono fun i unlikely => ?_
  have each (p : Pair i) : |if p.1 = p.2 then 0 else (law (X i)).collision| ≤ B i / 2 ^ (3 * n i) := by
    split_ifs
    · rw [abs_zero]; positivity
    · exact Law.abs_ex_le_const _ fun y => (abs_of_nonneg (Law.mass_nonneg _ _)).le.trans (unlikely y)
  rw [sub_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => each p).trans (le_of_eq ?_))
  have card : (Fintype.card (Pair i) : ℝ) = 2 * 2 ^ n i * (2 * 2 ^ n i) := by simp [Pair]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card, pow_mul']
  push_cast
  field_simp
  ring

variable [∀ i, Fintype (Y i)]

/-- **Lemma 9.2.** The two halves of the table have nearly the same distribution of values. -/
theorem halves_similar (hf : IsPRF m s f) (tn : t ≪ n) (nm : n ≤ m) (hX : Small s X) :
    (fun i => (unif (K i)).ex fun k =>
      ∑ y, ((law fun x => X i (f i k (true, x))).mass y - (law fun x => X i (f i k (false, x))).mass y) ^ 2) ~[t]
      fun _ => 0 := by
  classical
  have product (b b' : Bool) : (fun i => (unif (K i)).ex fun k =>
      ∑ y, (law fun x => X i (f i k (b, x))).mass y * (law fun x => X i (f i k (b', x))).mass y) ~[t]
        fun i => (law (X i)).collision := by
    refine (Near.ex_const (fun i => unif (Str (n i))) (φ := fun i x => (unif (Str (n i))).ex fun x' =>
      (unif (K i)).pr fun k => X i (f i k (b', x')) = X i (f i k (b, x))) fun x => ?_).congr (fun i => ?_) fun _ => rfl
    · refine .ex_const_unless _ (fun i x' => x' = x i)
        (.of_le_inv_two_pow tn (.const 1) (.of_forall fun i => by simp [pr_unif_eq])) (.const 1)
        (.of_forall fun i _ => by simpa [abs_of_nonneg (Law.pr_nonneg _ _)] using Law.pr_le_one _ _) fun x' ne => ?_
      exact (entries_agree hf hX (x := fun i => (b, x i)) (x' := fun i => (b', x' i))
        (ne.mono fun i ne e => ne (Prod.ext_iff.1 e).2.symm)).mono (tn.le.trans nm)
    · simp only [sum_mass_mul_mass, Law.pr_eq]
      rw [Law.ex_comm]
      exact Law.ex_congr _ fun _ => Law.ex_comm ..
  refine (((product true true).sub (product true false)).add ((product false false).sub (product true false))).congr
    (fun i => ?_) (by simp)
  simp only [← Law.ex_sub, ← Law.ex_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Law.ex_congr _ fun k => Finset.sum_congr rfl fun y _ => by ring

/-- If the sampler has few values then so has the table, and its halves are almost surely similar. -/
theorem onCoins_few (hΦ : IsTest u ℓ n s γ Φ) (hf : IsPRF m s f) (uℓ : u ≤ ℓ) (ℓn : ℓ ≪ n) (nm : n ≤ m) (hX : Small s X)
    (few : FewValues ℓ X) : (fun i => onCoins (Φ i) (f i) (X i)) ~[u] fun _ => 0 := by
  have := hf.isSmall
  obtain ⟨t, ℓt, tn⟩ := ℓn.exists_between
  let gap (i) (k : K i) (y : Y i) :=
    (law fun x => X i (f i k (true, x))).mass y - (law fun x => X i (f i k (false, x))).mass y
  refine onCoins_unless hΦ.observer this hX (fun i k => ∃ y, 1 / 2 ^ t i < |gap i k y|) ?_ fun k good =>
    hΦ.few (by small) (few.imp fun S h => ⟨h.1, h.2.mono fun i h _ => h _⟩) ℓt tn
      (good.mono fun i good y => not_lt.1 fun h => good ⟨y, h⟩)
  refine ((halves_similar hf tn nm hX).markov (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun i => (2 ^ t i) ^ 2) (by small) fun i k ⟨y, hy⟩ => ?_).mono (uℓ.trans ℓt.le)
  calc (1 : ℝ) ≤ (2 ^ t i * |gap i k y|) ^ 2 := one_le_pow₀ ((div_le_iff₀' (by positivity)).1 hy.le)
    _ ≤ _ := by
      rw [mul_pow, sq_abs]
      push_cast
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => gap i k y ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ y)) (by positivity)

end LossyFunctions.Meter
