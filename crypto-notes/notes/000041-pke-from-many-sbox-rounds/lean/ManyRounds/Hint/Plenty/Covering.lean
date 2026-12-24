import ManyRounds.Trials

/-! # A random list covers its share

The items of a set X have coordinates in a set W, and an item is covered if a list reaches all its coordinates. If no
value of a coordinate is popular, then two items are hardly ever correlated. So by Chebyshev's inequality a random list
covers about the expected share of X with probability 1/2, and the union of k such lists almost always does. -/

noncomputable section
namespace ManyRounds.Plenty
open Pke Finset Function Classical

section
variable {Ω : Type} {μ : Law Ω} {E E' : Ω → Prop} {ε ε' : ℝ}

theorem pr_or_le (h : μ.pr E ≤ ε) (h' : μ.pr E' ≤ ε') : μ.pr (fun ω => E ω ∨ E' ω) ≤ ε + ε' :=
  (μ.pr_or_le E E').trans (add_le_add h h')

theorem pr_not_forall_le {ι : Type} [Fintype ι] {E : ι → Ω → Prop} (h : ∀ i, μ.pr (fun ω => ¬E i ω) ≤ ε) :
    μ.pr (fun ω => ¬∀ i, E i ω) ≤ Fintype.card ι * ε :=
  le_trans (μ.pr_mono fun _ => not_forall.1) (μ.pr_exists_le_card_mul_const h)

/-- A condition that is not random may be assumed. -/
theorem pr_and_le (μ : Law Ω) {p : Prop} (nonneg : 0 ≤ ε) (h : p → μ.pr E ≤ ε) : μ.pr (fun ω => p ∧ E ω) ≤ ε := by
  by_cases hp : p
  · exact (μ.pr_mono fun _ h => h.2).trans (h hp)
  · exact μ.ex_le_const fun _ => by rwa [ite_eq_right fun h => hp h.1]

end

variable {α J W Coin : Type} [DecidableEq W]

/-- No value of f is taken by more than a fraction δ of X. -/
def Spread (δ : ℝ) (X : Finset α) (f : α → W) : Prop := ∀ v, #(X.filter fun a => f a = v) ≤ δ * #X

theorem Spread.mono {δ δ' : ℝ} {X : Finset α} {f : α → W} (h : Spread δ X f) (le : δ ≤ δ') : Spread δ' X f :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))

theorem Spread.of_comp {W' : Type} [DecidableEq W'] {δ : ℝ} {X : Finset α} {f : α → W} (g : W → W')
    (h : Spread δ X fun a => g (f a)) : Spread δ X f := fun v =>
  le_trans (Nat.cast_le.2 (card_le_card fun _ ha => mem_filter.2 ((mem_filter.1 ha).imp_right (congrArg g)))) (h (g v))

variable [Fintype W] [Nonempty W] [Finite Coin] [Nonempty Coin] [Fintype J] {n : ℕ}

/-- The probability that n uniform elements of W include a given one. -/
def hitChance (W : Type) [Fintype W] (n : ℕ) : ℝ := 1 - (1 - 1 / Fintype.card W) ^ n

section OneList
variable {g : Coin → W} (uniform : law g = unif W)
include uniform

theorem pr_miss (A : Finset W) :
    (unif (Fin n → Coin)).pr (fun ω => ∀ l, g (ω l) ∉ A) = (1 - #A / Fintype.card W) ^ n := by
  rw [pr_unif_forall fun c => g c ∉ A, Fintype.card_fin, Law.pr_not, ← pr_law g (· ∈ A), uniform, pr_unif,
    show univ.filter (· ∈ A) = A by ext; simp]

theorem pr_hit (v : W) : (unif (Fin n → Coin)).pr (fun ω => ∃ l, g (ω l) = v) = hitChance W n := by
  have := pr_miss (n := n) uniform {v}
  simp only [mem_singleton, ← not_exists, Law.pr_not, card_singleton, Nat.cast_one] at this
  rw [hitChance, ← this]
  ring

theorem pr_hit_both {v v' : W} (ne : v ≠ v') :
    (unif (Fin n → Coin)).pr (fun ω => (∃ l, g (ω l) = v) ∧ ∃ l, g (ω l) = v') ≤ hitChance W n ^ 2 := by
  have inclusion (E E' : (Fin n → Coin) → Prop) : (unif _).pr (fun ω => E ω ∧ E' ω) + (unif _).pr (fun ω => ¬E' ω) =
      (unif _).pr E + (unif _).pr fun ω => ¬E ω ∧ ¬E' ω := by
    simp only [Law.pr_eq, ← Law.ex_add]
    exact congrArg _ (funext fun ω => by by_cases h : E ω <;> by_cases h' : E' ω <;> simp [h, h'])
  have neither := pr_miss (n := n) uniform {v, v'}
  have pair : #({v, v'} : Finset W) = 2 := card_pair ne
  have two : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast pair ▸ card_le_univ ({v, v'} : Finset W)
  have both := inclusion (fun ω => ∃ l, g (ω l) = v) fun ω => ∃ l, g (ω l) = v'
  rw [Law.pr_not, pr_hit uniform, pr_hit uniform] at both
  simp only [mem_insert, mem_singleton, not_or, forall_and, pair] at neither
  simp only [not_exists, neither] at both
  have negative : (1 - (2 : ℕ) / Fintype.card W : ℝ) ^ n ≤ ((1 - 1 / Fintype.card W) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    push_cast
    refine pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one (by linarith)).2 two)) ?_ n
    rw [div_eq_mul_one_div 2]
    nlinarith [sq_nonneg (1 / Fintype.card W : ℝ)]
  unfold hitChance at *
  nlinarith

end OneList

omit [DecidableEq W] in
theorem one_le_mul_hitChance {T : ℕ} (long : Fintype.card W + n ≤ n * T) : 1 ≤ T * hitChance W n := by
  have one : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos (α := W)
  have long : (Fintype.card W + n : ℝ) ≤ n * T := by exact_mod_cast long
  unfold hitChance
  generalize (Fintype.card W : ℝ) = N at *
  have inverse : 1 / N * N = 1 := one_div_mul_cancel (by linarith)
  have pos : 0 ≤ 1 / N := one_div_nonneg.2 (by linarith)
  generalize 1 / N = x at *
  have miss (n : ℕ) : (1 - x) ^ n * (N + n) ≤ N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by nlinarith) n)) ih
      push_cast
      nlinarith [mul_nonneg pos (Nat.cast_nonneg n)]
  have := mul_le_mul_of_nonneg_left (miss n) (Nat.cast_nonneg T)
  exact le_of_mul_le_mul_right (by linarith) (show 0 < N + n by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem pr_all {Ω : Type} [Finite Ω] [Nonempty Ω] (E : J → Ω → Prop) :
    (unif (J → Ω)).pr (fun ω => ∀ β, E β (ω β)) = ∏ β, (unif Ω).pr (E β) := by
  simpa only [mem_univ, forall_const] using pr_unif_forall_mem (Ω := fun _ => Ω) E univ

/-- The second moment method, for events of probability p that are positively correlated only for a fraction ε of the
pairs. -/
theorem pr_few_le {Ω : Type} (μ : Law Ω) (X : Finset α) (E : α → Ω → Prop) [∀ ω, DecidablePred (E · ω)] {p ε : ℝ}
    (pos : 0 < p) (small : 8 * ε ≤ p ^ 2) (first : ∀ a, μ.pr (E a) = p)
    (second : ∀ a, ∑ b ∈ X, μ.pr (fun ω => E a ω ∧ E b ω) ≤ (p ^ 2 + ε) * #X) :
    μ.pr (fun ω => 2 * #(X.filter (E · ω)) < p * #X) ≤ 1 / 2 := by
  obtain rfl | some := X.eq_empty_or_nonempty
  · rw [Law.pr_eq]
    exact Law.ex_le_const _ fun ω => by rw [ite_eq_right (by simp)]; norm_num
  have := card_pos.2 some
  have mean : μ.ex (fun ω => #(X.filter (E · ω))) = p * #X := by
    simp only [natCast_card_filter]
    rw [Law.ex_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a _ => (Law.pr_eq _ _).symm.trans (first a)
  have square : μ.ex (fun ω => (#(X.filter (E · ω)) : ℝ) ^ 2) ≤ #X * ((p ^ 2 + ε) * #X) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => second a)
    simp only [Law.pr, ← Law.ex_sum]
    refine congrArg _ (funext fun ω => ?_)
    rw [natCast_card_filter, sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by by_cases h : E a ω <;> simp [h]
  have variance : μ.ex (fun ω => (#(X.filter (E · ω)) - p * #X : ℝ) ^ 2) ≤ ε * (#X : ℝ) ^ 2 := by
    have expand (z : ℝ) : (z - p * #X) ^ 2 = z ^ 2 - 2 * p * #X * z + (p * #X) ^ 2 := by ring
    simp only [expand]
    rw [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, mean]
    nlinarith
  refine le_trans (Law.pr_mono _ fun ω h => ?_) ((μ.pr_ge_le (φ := fun ω => (#(X.filter (E · ω)) - p * #X : ℝ) ^ 2)
    (fun _ => sq_nonneg _) (c := (p * #X / 2) ^ 2) (by positivity)).trans ?_)
  · rw [← neg_sq (_ - _)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (#X : ℝ))]

/-- One random list for each coordinate covers half of the expected share, with probability at least 1/2. -/
theorem pr_covers_few {g : J → Coin → W} (uniform : ∀ β, law (g β) = unif W) {X : Finset α} {x : J → α → W} {δ : ℝ}
    {T : ℕ} (nonneg : 0 ≤ δ) (long : Fintype.card W + n ≤ n * T)
    (thin : 8 * (Fintype.card J * δ) * ((T : ℝ) ^ Fintype.card J) ^ 2 ≤ 1) (spread : ∀ β, Spread δ X (x β)) :
    (unif (J → Fin n → Coin)).pr
      (fun ω => 2 * T ^ Fintype.card J * #(X.filter fun a => ∀ β, ∃ l, g β (ω β l) = x β a) < #X) ≤ 1 / 2 := by
  have likely : 1 ≤ (T : ℝ) ^ Fintype.card J * hitChance W n ^ Fintype.card J := by
    rw [← mul_pow]
    exact one_le_pow₀ (one_le_mul_hitChance long)
  have first (a : α) : (unif (J → Fin n → Coin)).pr (fun ω => ∀ β, ∃ l, g β (ω β l) = x β a) =
      hitChance W n ^ Fintype.card J := by
    rw [pr_all fun β (ω : Fin n → Coin) => ∃ l, g β (ω l) = x β a]
    simp only [pr_hit (uniform _), prod_const, card_univ]
  have pair (a b : α) : (unif (J → Fin n → Coin)).pr
      (fun ω => (∀ β, ∃ l, g β (ω β l) = x β a) ∧ ∀ β, ∃ l, g β (ω β l) = x β b) ≤
      (hitChance W n ^ Fintype.card J) ^ 2 + ∑ β, if x β b = x β a then 1 else 0 := by
    rw [sum_boole]
    by_cases share : ∃ β, x β b = x β a
    · refine (Law.pr_le_one _ _).trans (le_add_of_nonneg_of_le (sq_nonneg _) ?_)
      exact_mod_cast card_pos.2 (share.imp fun β h => mem_filter.2 ⟨mem_univ β, h⟩)
    · simp only [← forall_and]
      rw [pr_all fun β (ω : Fin n → Coin) => (∃ l, g β (ω l) = x β a) ∧ ∃ l, g β (ω l) = x β b, ← pow_mul, mul_comm,
        pow_mul, ← card_univ, ← prod_const]
      exact le_add_of_le_of_nonneg (prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _)
        fun β _ => pr_hit_both (uniform β) fun h => share ⟨β, h.symm⟩) (Nat.cast_nonneg _)
  generalize hitChance W n ^ Fintype.card J = p at *
  have power : (0 : ℝ) ≤ (T : ℝ) ^ Fintype.card J := by positivity
  have pos : 0 < p := not_le.1 fun h => by nlinarith
  refine le_trans (Law.pr_mono _ fun ω h => ?_) (pr_few_le _ X _ (ε := Fintype.card J * δ) pos ?_ first fun a => ?_)
  · generalize #(X.filter fun a => ∀ β, ∃ l, g β (ω β l) = x β a) = z at h ⊢
    have h : 2 * (T : ℝ) ^ Fintype.card J * z < #X := by exact_mod_cast h
    linarith [mul_lt_mul_of_pos_left h pos, mul_le_mul_of_nonneg_right likely (Nat.cast_nonneg z)]
  · have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) likely) (show 0 ≤ 8 * (Fintype.card J * δ) by positivity)
    linarith [mul_le_mul_of_nonneg_right thin (sq_nonneg p)]
  · refine (sum_le_sum fun b _ => pair a b).trans ?_
    rw [sum_add_distrib, sum_comm]
    have := sum_le_sum (s := univ) fun β _ => spread β (x β a)
    simp only [sum_boole, sum_const, nsmul_eq_mul, card_univ] at this ⊢
    linarith

/-- **The covering lemma.** Let the sets `X ω i` and their coordinates depend on a random ω. One short list, for almost
every ω, covers a fair share of each of these sets whose coordinates are spread. -/
theorem exists_covering_list {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Fintype ι] {g : Ω → J → Coin → W}
    (uniform : ∀ ω β, law (g ω β) = unif W) (X : Ω → ι → Finset α) (x : Ω → J → α → W) (k : ℕ) {δ : ℝ} {T : ℕ}
    (nonneg : 0 ≤ δ) (long : Fintype.card W + n ≤ n * T)
    (thin : 8 * (Fintype.card J * δ) * ((T : ℝ) ^ Fintype.card J) ^ 2 ≤ 1) :
    ∃ F : Finset Coin, #F ≤ k * (Fintype.card J * n) ∧ (unif Ω).pr (fun ω => ∃ i, (∀ β, Spread δ (X ω i) (x ω β)) ∧
      2 * T ^ Fintype.card J * #((X ω i).filter fun a => ∀ β, ∃ c ∈ F, g ω β c = x ω β a) < #(X ω i)) ≤
        Fintype.card ι * (1 / 2) ^ k := by
  let fails (ω : Ω) (lists : Fin k → J → Fin n → Coin) := ∃ i, (∀ β, Spread δ (X ω i) (x ω β)) ∧ ∀ copy,
    2 * T ^ Fintype.card J * #((X ω i).filter fun a => ∀ β, ∃ l, g ω β (lists copy β l) = x ω β a) < #(X ω i)
  have rare (ω : Ω) : (unif _).pr (fails ω) ≤ Fintype.card ι * (1 / 2) ^ k := by
    refine Law.pr_exists_le_card_mul_const _ fun i => pr_and_le _ (by positivity) fun spread => ?_
    have := pow_le_pow_left₀ (Law.pr_nonneg _ _) (pr_covers_few (uniform ω) nonneg long thin spread)
      (Fintype.card (Fin k))
    rwa [← pr_unif_forall, Fintype.card_fin] at this
  obtain ⟨lists, best⟩ := Trials.fix_coins (fail := fun lists ω => fails ω lists) rare
  refine ⟨univ.image fun p : Fin k × J × Fin n => lists p.1 p.2.1 p.2.2, card_image_le.trans (by simp),
    le_trans (Law.pr_mono _ ?_) best⟩
  refine fun ω ⟨i, spread, few⟩ => ⟨i, spread, fun copy => lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) few⟩
  refine fun a ha => mem_filter.2 ((mem_filter.1 ha).imp_right fun h β => ?_)
  obtain ⟨l, hl⟩ := h β
  exact ⟨_, mem_image.2 ⟨(copy, β, l), mem_univ _, rfl⟩, hl⟩

end ManyRounds.Plenty
