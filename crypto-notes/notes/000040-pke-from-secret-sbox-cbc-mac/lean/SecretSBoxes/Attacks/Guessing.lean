import SecretSBoxes.Attacks.Deduction
import SecretSBoxes.Mac.Equations

/-!
# Guessing part of the table

The chain reads the table at independent uniform positions `v₁, …, vᵣ`. Suppose that we have guessed the table on a set
`G`, and that the inner positions `v₂, …, vᵣ₋₁` of a sample all lie in `G`. Once we know `S v₁`, we can follow the chain to
`vᵣ`, and the tag is the entry there. So the sample links a random entry to another. If `G` has `N ^ s` words, there are
about `N ^ (ρ - (1 - s) (r - 2))` such samples.
-/

noncomputable section
namespace SecretSBoxes.Attacks
open Filter Finset Mac
variable {n w M : ℕ}

/-! ## A sample seen from the inside -/

/-- The words that lead from the state `t` through the positions `inner` to the position `last`. -/
def wordsThrough (T : Table w) : {n : ℕ} → (t : Word w) → (inner : Fin n → Word w) → (last : Word w) → Message (n + 1) w
  | 0, t, _, last => fun _ => t + last
  | _ + 1, t, inner, last => Fin.cons (t + inner 0) (wordsThrough T (T (inner 0)) (Fin.tail inner) last)

theorem chain_wordsThrough (T : Table w) (t : Word w) (inner : Fin n → Word w) (last : Word w) :
    chain T t (wordsThrough T t inner last) = T last := by
  induction n generalizing t with
  | zero => simp [chain_first, wordsThrough]
  | succ n ih => rw [chain_first]; simpa [wordsThrough] using ih _ _

/-- These words depend on the table only at the inner positions. -/
theorem wordsThrough_congr {T T' : Table w} {inner : Fin n → Word w} (agree : ∀ k, T (inner k) = T' (inner k))
    (t last : Word w) : wordsThrough T t inner last = wordsThrough T' t inner last := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [wordsThrough, wordsThrough, agree 0, ih (inner := Fin.tail inner) fun k => agree k.succ]

theorem wordsThrough_injective {T : Table w} {t last last' : Word w} {inner inner' : Fin n → Word w}
    (same : wordsThrough T t inner last = wordsThrough T t inner' last') : inner = inner' ∧ last = last' := by
  induction n generalizing t with
  | zero => exact ⟨Subsingleton.elim _ _, add_left_cancel (congrFun same 0)⟩
  | succ n ih =>
    have first : inner 0 = inner' 0 := add_left_cancel (congrFun same 0)
    have rest := congrArg Fin.tail same
    rw [wordsThrough, wordsThrough, Fin.tail_cons, Fin.tail_cons, first] at rest
    exact ⟨funext (Fin.cases first (congrFun (ih rest).1)), (ih rest).2⟩

/-! ## The attack -/

/-- The rule that a sample gives: start from the entry `e`, follow the chain inside `G`, and arrive at the entry `e'`. -/
def Follow (G : Finset (Word w)) (guess : Table w) (p : Message (n + 2) w × Word w) (e e' : Entry w) : Prop :=
  ∃ inner, (∀ k, inner k ∈ G) ∧ p.1 = Fin.cons e.1 (wordsThrough guess e.2 inner e'.1) ∧ p.2 = e'.2

/-- The table that follows from a guess at the entry at 0 and at the entries in `G`. -/
def byGuessing (G : Finset (Word w)) (guess : Word w × (G → Word w)) (data : Data (n + 2) w M) : Table w :=
  deduce (fun e e' => ∃ i, Follow G (fun v => if h : v ∈ G then guess.2 ⟨v, h⟩ else 0) (data i) e e') (0, guess.1)

/-- The chain of one of the messages leads from the position `v` through `G` to the position `v'`. -/
def Leads (G : Finset (Word w)) (S : Table w) (x : Fin M → Message (n + 2) w) (v v' : Word w) : Prop :=
  ∃ i inner, (∀ k, inner k ∈ G) ∧ x i = Fin.cons v (wordsThrough S (S v) inner v')

/-- If these chains link all the entries, the right guess spreads to the whole table. -/
theorem byGuessing_eq {G : Finset (Word w)} {S : Table w} {x : Fin M → Message (n + 2) w}
    (linked : Connected (Leads G S x)) : (byGuessing G (S 0, fun v => S v) fun i => (x i, tag S (x i))) = S := by
  have right {inner : Fin n → Word w} (inside : ∀ k, inner k ∈ G) :=
    wordsThrough_congr (T := fun v => if _ : v ∈ G then S v else 0) (T' := S) fun k => dite_eq_left (inside k)
  have lastEntry v (inner : Fin n → Word w) v' : tag S (Fin.cons v (wordsThrough S (S v) inner v')) = S v' := by
    rw [tag_eq_chain, chain_first]
    simpa using chain_wordsThrough S (S v) inner v'
  refine deduce_eq ?_ (linked.mono ?_)
  · rintro v ⟨v', a⟩ ⟨i, inner, inside, message, rfl⟩
    dsimp only at message ⊢
    rw [message, right inside, lastEntry]
  · rintro v v' ⟨i, inner, inside, message⟩
    exact ⟨i, inner, inside, by dsimp only; rw [message, right inside], by dsimp only; rw [message, lastEntry]⟩

/-! ## How much to guess -/

/-- A sample leads out of `A` if its first position is in `A`, its inner positions are in `G`, and its last is not in
`A`. -/
theorem pr_none_leads_out (G A : Finset (Word w)) (S : Table w) :
    ((unif (Fin M → Message (n + 2) w)).pr fun x => Closed (Leads G S x) A) ≤
      Real.exp (-(M * ((#A * (#G ^ n * #Aᶜ) : ℕ) / (N w ^ (n + 2) : ℕ)))) := by
  let out : Finset (Message (n + 2) w) := (A ×ˢ (Fintype.piFinset fun _ : Fin n => G) ×ˢ Aᶜ).image
    fun p => Fin.cons p.1 (wordsThrough S (S p.1) p.2.1 p.2.2)
  have count : #out = #A * (#G ^ n * #Aᶜ) := by
    rw [card_image_of_injective, card_product, card_product, Fintype.card_piFinset_const]
    rintro ⟨v, inner, last⟩ ⟨v', inner', last'⟩ same
    obtain rfl : v = v' := congrFun same 0
    simpa using wordsThrough_injective (congrArg Fin.tail same)
  have one := pr_unif_mem out
  rw [count, Fintype.card_fun, card_word, Fintype.card_fin] at one
  calc _ ≤ (unif (Fin M → Message (n + 2) w)).pr fun x => ∀ i, x i ∉ out := Law.pr_mono _ fun x closed i mem => by
          simp only [out, mem_image, mem_product, Fintype.mem_piFinset, mem_compl] at mem
          obtain ⟨⟨v, inner, v'⟩, ⟨first, inside, last⟩, message⟩ := mem
          exact last (closed v first v' ⟨i, inner, inside, message.symm⟩)
    _ ≤ _ := by
      rw [pr_unif_forall (· ∉ out), Law.pr_not, Fintype.card_fin, ← one]
      exact Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) M

/-- If `G` has `N ^ s` words and `ρ - (1 - s) (r - 2) > 1`, the chains through `G` almost always link all the entries. -/
theorem chains_link_everything {ρ s : ℝ} (nonneg : 0 ≤ ρ) (many : 1 < ρ + (s - 1) * n) :
    ∀ᶠ w in atTop, ∀ (G : Finset (Word w)) (S : Table w), (N w : ℝ) ^ s ≤ #G →
      1 - 1 / N w ≤ (unif (Fin ⌊(N w : ℝ) ^ ρ⌋₊ → Message (n + 2) w)).pr fun x => Connected (Leads G S x) := by
  obtain ⟨ε, pos, exponent⟩ : ∃ ε > 0, ρ + s * n = (n + 1 : ℕ) + ε + ε :=
    ⟨(ρ + (s - 1) * n - 1) / 2, by linarith, by push_cast; ring⟩
  have large : ∀ᶠ m : ℕ in atTop, 4 ≤ (m : ℝ) ^ ε := by growth
  filter_upwards [eventually_connected pos, for_large_N large] with w connected large G S size
  refine connected _ _ fun A => (pr_none_leads_out G A S).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have N_pos := one_pos.trans_le (one_le_N w)
  have samples : (N w : ℝ) ^ ρ / 2 ≤ ⌊(N w : ℝ) ^ ρ⌋₊ := (Nat.div_two_lt_floor (Real.one_le_rpow (one_le_N w) nonneg)).le
  have pairs : ((min #A #Aᶜ : ℕ) : ℝ) * N w / 2 ≤ #A * #Aᶜ := by
    have : min #A #Aᶜ * N w ≤ #A * #Aᶜ * 2 := by
      rw [← card_word, ← card_add_card_compl A]
      nlinarith [Nat.mul_le_mul_right #Aᶜ (min_le_left #A #Aᶜ), Nat.mul_le_mul_right #A (min_le_right #A #Aᶜ)]
    exact (div_le_iff₀ two_pos).2 (by exact_mod_cast this)
  have powers : (N w : ℝ) ^ ρ * ((N w : ℝ) ^ s) ^ n = (N w : ℝ) ^ (n + 1) * N w ^ ε * N w ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul N_pos.le, ← Real.rpow_add N_pos, exponent, Real.rpow_add N_pos,
      Real.rpow_add N_pos, Real.rpow_natCast]
  rw [Nat.cast_pow (N w), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow #G, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  generalize min #A #Aᶜ = k at *
  calc (k : ℝ) * N w ^ ε * N w ^ (n + 2) = (N w : ℝ) ^ (n + 1) * N w ^ ε * 4 / 2 * (k * N w / 2) := by ring
    _ ≤ (N w : ℝ) ^ (n + 1) * N w ^ ε * N w ^ ε / 2 * (k * N w / 2) := by gcongr
    _ = (N w : ℝ) ^ ρ / 2 * ((N w : ℝ) ^ s) ^ n * (k * N w / 2) := by rw [← powers]; ring
    _ ≤ ⌊(N w : ℝ) ^ ρ⌋₊ * (#G : ℝ) ^ n * (#A * #Aᶜ) := by gcongr ?_ * ?_ ^ n * ?_
    _ = _ := by ring

/-- A polynomial amount of work for each guess at `N ^ s + 1` entries comes to little more than `2 ^ N ^ s`. -/
theorem cost_of_guessing (c : ℕ) {s s' : ℝ} (pos : 0 < s) (less : s < s') :
    ∀ᶠ w in atTop, N w * N w ^ ⌈(N w : ℝ) ^ s⌉₊ * N w ^ c ≤ 2 ^ ⌊(N w : ℝ) ^ s'⌋₊ := by
  have exponents : ∀ᶠ m : ℕ in atTop, Nat.log 2 m * (1 + ⌈(m : ℝ) ^ s⌉₊ + c) ≤ ⌊(m : ℝ) ^ s'⌋₊ := by growth
  filter_upwards [for_large_N exponents] with w h
  rw [Nat.log_pow one_lt_two] at h
  exact le_trans (by rw [pow_mul, pow_add, pow_add, pow_one]) (Nat.pow_le_pow_right two_pos h)

end SecretSBoxes.Attacks
