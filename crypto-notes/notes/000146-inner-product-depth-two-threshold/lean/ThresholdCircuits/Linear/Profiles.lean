import ThresholdCircuits.Networks.Heights

/-!
# The network of a profile

Each of `N` copies of the crossing has a digit and a state: one of the short networks, or the small remainder (`none`).
We add up the terms in which the places of the digits have a given sum, and each state occurs a given number of times.
The four ends agree on the sequence of states, at the price of one bit for each copy and `⌈log D⌉` more for each short
network. All remainders go to one node in the middle.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {V ι Ω : Type} [Fintype ι] {D N j₀ : ℕ}

theorem sum_of_histogram {I O M : Type} [Fintype I] [DecidableEq O] [AddCommMonoid M] {o o' : I → O}
    (h : histogram o = histogram o') (f : O → M) : ∑ i, f (o i) = ∑ i, f (o' i) := by
  obtain ⟨π, e⟩ := exists_perm_of_histogram h
  rw [← π.sum_comp]
  simp only [e]

/-- The length of a state in a prefix code. -/
def stateBits (s : Option (Fin D)) : ℕ := 1 + s.isSome.toNat * Nat.clog 2 D

/-- By Kraft's inequality, these bits tell apart all the sequences with one histogram. -/
theorem card_orders_le (s₀ : Fin N → Option (Fin D)) :
    #{s : Fin N → _ | histogram s = histogram s₀} ≤ 2 ^ ∑ i, stateBits (s₀ i) := by
  have kraft : ∑ s : Option (Fin D), ((2 : ℝ) ^ stateBits s)⁻¹ ≤ 1 := by
    have : D * ((2 : ℝ) ^ Nat.clog 2 D)⁻¹ ≤ 1 := (div_le_one (by positivity)).2 (mod_cast Nat.le_pow_clog one_lt_two D)
    simp [stateBits, Fintype.sum_option, pow_add]
    linarith
  have all : ∑ s : Fin N → _ with histogram s = histogram s₀, ((2 : ℝ) ^ ∑ i, stateBits (s₀ i))⁻¹ ≤ 1 :=
    calc _ = ∑ s : Fin N → _ with histogram s = histogram s₀, ∏ i, ((2 : ℝ) ^ stateBits (s i))⁻¹ :=
          sum_congr rfl fun s hs => by
            rw [prod_inv_distrib, prod_pow_eq_pow_sum, sum_of_histogram (mem_filter.1 hs).2 stateBits]
      _ ≤ ∑ s : Fin N → Option (Fin D), ∏ i, ((2 : ℝ) ^ stateBits (s i))⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => by positivity
      _ = ∏ _i : Fin N, ∑ s : Option (Fin D), ((2 : ℝ) ^ stateBits s)⁻¹ := by rw [Fintype.prod_sum]
      _ ≤ 1 := prod_le_one₀ (fun _ _ => by positivity) fun _ _ => kraft
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at all
  exact_mod_cast all

/-- The terms with the states `s`, in which the places of the digits add up to `e`. -/
def withStates (piece : Fin j₀ → Option (Fin D) → Ω → ℤ) (e : ℕ) (s : Fin N → Option (Fin D)) (x : Fin N → Ω) : ℤ :=
  ∑ j : Fin N → Fin j₀ with ∑ i, (j i).1 = e, ∏ i, piece (j i) (s i) (x i)

/-- The terms of one profile: their states are those of `s₀`, in any order. -/
def withProfile (piece : Fin j₀ → Option (Fin D) → Ω → ℤ) (e : ℕ) (s₀ : Fin N → Option (Fin D)) (x : Fin N → Ω) : ℤ :=
  ∑ s with histogram s = histogram s₀, withStates piece e s x

theorem withStates_perm (piece : Fin j₀ → Option (Fin D) → Ω → ℤ) (e : ℕ) (π : Fin N ≃ Fin N) (s x) :
    withStates piece e (fun i => s (π i)) (fun i => x (π i)) = withStates piece e s x := by
  unfold withStates
  refine (sum_equiv (π.symm.arrowCongr (.refl (Fin j₀))) (fun j => ?_) fun j _ => ?_).symm
  · simp [π.sum_comp fun i => (j i).1]
  · exact (π.prod_comp fun i => piece (j i) (s i) (x i)).symm

/-- These sums have `O(N)` binary digits. -/
theorem abs_withStates_le [Fintype Ω] (piece : Fin j₀ → Option (Fin D) → Ω → ℤ) :
    ∃ h, ∀ N e s (x : Fin N → Ω), |withStates piece e s x| ≤ 2 ^ (h * N) := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : _ × _ × Ω => (piece q.1 q.2.1 q.2.2).natAbs
  have each (j s x) : |piece j s x| ≤ B := by rw [Int.abs_eq_natAbs]; exact_mod_cast hB (j, s, x)
  refine ⟨j₀ * B, fun N e s x => (abs_sum_le_sum_abs _ _).trans ?_⟩
  calc _ ≤ ∑ j : Fin N → Fin j₀, |∏ i, piece (j i) (s i) (x i)| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ _j : Fin N → Fin j₀, ∏ _i : Fin N, (B : ℤ) :=
        sum_le_sum fun j _ => (abs_prod ..).trans_le (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => each _ _ _)
    _ = ((j₀ * B) ^ N : ℕ) := by simp [mul_pow]
    _ ≤ _ := by rw [pow_mul]; exact_mod_cast Nat.pow_le_pow_left (j₀ * B).lt_two_pow_self.le N

variable {S S' : Finset V} {loc : ι → V} {τ : Load V} {p : V} {H : ℕ} {y : Fin D → Load V} {G : Fin D → (ι → Bool) → ℤ}
  {piece : Fin j₀ → Option (Fin D) → (ι → Bool) → ℤ} {a : Fin j₀ → Fin D → ℤ}

/-- For fixed states, each copy uses its short network or is led to the point `p`, where the digits are summed. -/
theorem draw_withStates (short : ∀ s, Drawing S loc (y s) H (G s)) (legs : ∀ i, loc i ∈ S) (hp : p ∈ S)
    (multiple : ∀ j s x, piece j (some s) x = a j s * G s x) :
    ∃ h, ∀ N > 0, ∀ (e : ℕ) (s : Fin N → Option (Fin D)),
      Drawing S (fun q => loc q.2) (∑ i, (s i).elim (loadOf fun k => (loc k, p)) y) (h * N)
        fun x : Fin N × ι → Bool => withStates piece e s fun i k => x (i, k) := by
  let central (j : Fin j₀) (s : Option (Fin D)) (x : ι → Bool) : ℤ := s.elim (piece j none x) (a j)
  classical
  obtain ⟨h, height⟩ := abs_withStates_le central
  refine ⟨h + 7 * Fintype.card ι + 1 + H, fun N N0 e s => ?_⟩
  have middle := Drawing.star_of_reads (S := S) (loc := fun q : Fin N × ι => loc q.2) (P := fun q => s q.1 = none) hp
    (fun _ => legs _) (fun x => height N e s fun i k => x (i, k)) fun x x' same =>
      sum_congr rfl fun j _ => prod_congr rfl fun i _ => by
        rcases state : s i with _ | s
        exacts [congrArg (piece _ _) (funext fun k => same _ state), rfl]
  have other (i : Fin N) : Drawing S (fun q : Fin N × ι => loc q.2) ((s i).elim 0 y) H
      fun x => (s i).elim 1 fun s => G s fun k => x (i, k) := by
    rcases s i with _ | s
    exacts [⟨_, .one, Nat.zero_le _⟩, (short s).rename (i, ·) fun _ => rfl]
  refine ((middle.mul (.prod other)).mono subset_rfl (le_of_eq ?_) ?_).congr fun x => ?_
  · rw [Fintype.sum_prod_type, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rcases state : s i <;> simp [state, loadOf]
  · rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [N0]
  · simp only [withStates, sum_mul, ← prod_mul_distrib]
    exact sum_congr rfl fun j _ => prod_congr rfl fun i _ => by cases s i <;> simp [central, multiple]

/-- **The network of a profile.** In addition, the sequence of the states is sent along the tree `τ`. -/
theorem draw_withProfile (short : ∀ s, Drawing S loc (y s) H (G s)) (tree : Spans τ S') (sub : S' ⊆ S)
    (legs : ∀ i, loc i ∈ S') (hp : p ∈ S) (multiple : ∀ j s x, piece j (some s) x = a j s * G s x) :
    ∃ h, ∀ N > 0, ∀ (e : ℕ) (s : Fin N → Option (Fin D)),
      Drawing S (fun q => loc q.2) (∑ i, (stateBits (s i) • τ + (s i).elim (loadOf fun k => (loc k, p)) y)) (h * N)
        fun x : Fin N × ι → Bool => withProfile piece e s fun i k => x (i, k) := by
  obtain ⟨h, fixed⟩ := draw_withStates short (fun i => sub (legs i)) hp multiple
  refine ⟨#S' * (1 + Nat.clog 2 D) + h + Fintype.card ι, fun N N0 e s => ?_⟩
  have all := Drawing.sum_orders (G := fun s x => withStates piece e s fun i k => x (i, k)) (fixed N N0 e s)
    (fun π s x => withStates_perm piece e π s fun i k => x (i, k)) tree sub legs (card_orders_le s)
  refine all.mono subset_rfl (by rw [sum_smul, sum_add_distrib]) ?_
  have bits : ∑ i, stateBits (s i) ≤ N * (1 + Nat.clog 2 D) :=
    (sum_le_sum (g := fun _ => 1 + Nat.clog 2 D) fun i _ => by cases s i <;> simp [stateBits]).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_fin]
  linarith only [Nat.mul_le_mul_left #S' bits]

end ThresholdCircuits
