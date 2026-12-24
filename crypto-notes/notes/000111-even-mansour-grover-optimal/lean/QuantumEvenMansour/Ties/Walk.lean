import QuantumEvenMansour.Ties.Hops

/-! # The random walk on a database

In each round the walk follows an entry of the database, or jumps to a uniform point. This is the random run of the paper,
without its factors 1/2. We write it as a density on uniform sequences. The sequence is read off a uniform function on a
finite set `V` of places, in the order `place 0, place 1, …`. -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Function
open Fintype (card)
open scoped BigOperators
variable {X V α : Type} [AddCommGroup X] [Fintype X] [Fintype V] [DecidableEq V]

/-- The density of one step: 1 for a jump, and N more for an entry of the table. -/
def weight (I : Table X) (e : X × X) : ℝ := 1 + card X * ind (e ∈ I)

omit [AddCommGroup X] in
theorem one_le_weight (I : Table X) (e : X × X) : 1 ≤ weight I e :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (ind_nonneg _))

omit [AddCommGroup X] in
theorem weight_nonneg (I : Table X) (e : X × X) : 0 ≤ weight I e := zero_le_one.trans (one_le_weight I e)

positivity_lemma weight_nonneg

/-- The weight of the walks through `b` rounds that satisfy `F`. -/
def mass (place : ℕ → V) (J : ℕ → Table X) (k : ℕ → X) (b : ℕ) (F : (ℕ → X) → Prop) : ℝ :=
  𝔼 z : V → X, ind (F (z ∘ place)) * ∏ i ∈ range b, weight (J i) (link k (z ∘ place) i)

variable {place : ℕ → V} {J : ℕ → Table X} {k : ℕ → X} {a b L : ℕ} {F G : (ℕ → X) → Prop} {u : X}

theorem mass_nonneg : 0 ≤ mass place J k b F := by unfold mass; positivity

positivity_lemma mass_nonneg

theorem mass_le_sum (S : Finset α) (E : α → (ℕ → X) → Prop) (h : ∀ s, F s → ∃ a ∈ S, E a s) :
    mass place J k b F ≤ ∑ a ∈ S, mass place J k b (E a) := by
  unfold mass
  rw [← expect_sum_comm]
  refine expect_le_expect fun z _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (ind_le_sum (h _)) (by positivity)

theorem mass_mono (h : ∀ s, F s → G s) : mass place J k b F ≤ mass place J k b G :=
  expect_le_expect fun _ _ => mul_le_mul_of_nonneg_right (ind_mono (h _)) (by positivity)

theorem mass_start (u : X) : mass place J k 0 (· 0 = u) = 1 / card X := by
  simp only [mass, range_zero, prod_empty, mul_one, comp_apply]
  rw [expect_ind, unif_fun, Law.pr_pi_apply (fun _ : V => unif X) (place 0) (· = u), pr_unif_eq]

/-- The Markov property. -/
theorem mass_succ (fresh : ∀ i ≤ b, place i ≠ place (b + 1)) (hF : DependsOn F (Set.Iic b)) (y : X) :
    mass place J k (b + 1) (fun s => F s ∧ s (b + 1) = y) =
      ∑ u, mass place J k b (fun s => F s ∧ s b = u) * (1 / card X + ind ((u + k b, y) ∈ J b)) := by
  have redraw (f : (V → X) → ℝ) : 𝔼 z, f z = 𝔼 z : V → X, 𝔼 y, f (update z (place (b + 1)) y) := by
    simp only [← ex_eq_expect]
    rw [unif_fun, Law.iid, Law.ex_pi_update _ (place (b + 1))]
  simp only [mass, expect_mul]
  rw [← expect_sum_comm, redraw]
  refine expect_congr rfl fun z _ => ?_
  have same (y' : X) (i : ℕ) (hi : i ≤ b) : (update z (place (b + 1)) y' ∘ place) i = (z ∘ place) i :=
    update_of_ne (fresh i hi) _ _
  have new (y' : X) : (update z (place (b + 1)) y' ∘ place) (b + 1) = y' := update_self _ _ _
  generalize z ∘ place = s at same
  have earlier (y' : X) : ∏ i ∈ range b, weight (J i) (link k (update z (place (b + 1)) y' ∘ place) i) =
      ∏ i ∈ range b, weight (J i) (link k s i) :=
    prod_congr rfl fun i hi => by rw [link, link, same y' i (mem_range.1 hi).le, same y' (i + 1) (mem_range.1 hi)]
  generalize ∏ i ∈ range b, weight (J i) (link k s i) = W at earlier
  have hN : (card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc _ = 𝔼 y' : X, ind (y = y') * (ind (F s) * W * weight (J b) (s b + k b, y')) := by
        refine expect_congr rfl fun y' _ => ?_
        rw [prod_range_succ, earlier, link, new, same y' b le_rfl, hF (same y'), ind_and, eq_comm (a := y')]
        ring
    _ = ∑ u, ind (s b = u) * (ind (F s) * W * (1 / card X + ind ((u + k b, y) ∈ J b))) := by
        rw [Fintype.expect_eq_sum_div_card, sum_ind_mul, sum_ind_mul, weight]
        field_simp
    _ = _ := sum_congr rfl fun u _ => by rw [ind_and]; ring

variable (hJ : ∀ i, IsMatching (J i)) (distinct : ∀ j ≤ L, ∀ i < j, place i ≠ place j)
include hJ distinct

/-- A walk gets from `u` to `v` along a chain, or with weight O(1 / N). -/
theorem mass_hop (hF : DependsOn F (Set.Iic a)) (start : ∀ s, F s → s a = u) (le : a ≤ b) (hb : b ≤ L) (v : X) :
    mass place J k b (fun s => F s ∧ s b = v) ≤ 3 ^ L * (mass place J k a F * hop J k a b u v) := by
  refine le_trans (b := 3 ^ b * (mass place J k a F * hop J k a b u v)) ?_ (by gcongr; norm_num)
  induction b, le using Nat.le_induction generalizing v with
  | base =>
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    by_cases same : u = v
    · refine (mass_mono fun _ h => h.1).trans (le_mul_of_one_le_right mass_nonneg ?_)
      rw [hop, ind_pos ⟨fun _ => u, rfl, same, fun i lo hi => by omega⟩]
      exact le_add_of_nonneg_right (by positivity)
    · exact (mass_le_sum (∅ : Finset X) (fun _ => F) fun s h => (same ((start s h.1).symm.trans h.2)).elim).trans
        (mul_nonneg mass_nonneg hop_nonneg)
  | succ b le ih =>
    rw [mass_succ (fun i hi => distinct _ hb i (by omega)) (hF.mono (Set.Iic_subset_Iic.2 le))]
    calc _ ≤ ∑ v', 3 ^ b * (mass place J k a F * hop J k a b u v') * (1 / card X + ind ((v' + k b, v) ∈ J b)) :=
          sum_le_sum fun v' _ => mul_le_mul_of_nonneg_right (ih (by omega) v') (by positivity)
      _ = 3 ^ b * mass place J k a F * ∑ v', hop J k a b u v' * (1 / card X + ind ((v' + k b, v) ∈ J b)) := by
          simp only [mul_sum, mul_assoc]
      _ ≤ 3 ^ b * mass place J k a F * (3 * hop J k a (b + 1) u v) := by grw [sum_hop_step hJ le]
      _ = _ := by ring

/-- The walk is at a given point with weight O(1 / N). -/
theorem mass_point (ha : a ≤ L) (v : X) : mass place J k a (· a = v) ≤ 3 ^ L * (1 / card X * 2) :=
  calc _ ≤ ∑ u, mass place J k a fun s => s 0 = u ∧ s a = v := mass_le_sum _ _ fun s h => ⟨s 0, mem_univ _, rfl, h⟩
    _ ≤ ∑ u, 3 ^ L * (mass place J k 0 (· 0 = u) * hop J k 0 a u v) :=
      sum_le_sum fun u _ => mass_hop hJ distinct (fun s s' h => by simp [h 0]) (fun _ h => h) a.zero_le ha v
    _ ≤ _ := by
      simp only [mass_start, ← mul_sum]
      grw [sum_hop_left hJ a.zero_le]

/-- Walking on to the end costs a constant factor. -/
theorem mass_finish (hF : DependsOn F (Set.Iic a)) (start : ∀ s, F s → s a = u) (ha : a ≤ L) :
    mass place J k L F ≤ 3 ^ L * (mass place J k a F * 2) :=
  calc _ ≤ ∑ v, mass place J k L fun s => F s ∧ s L = v := mass_le_sum _ _ fun s h => ⟨s L, mem_univ _, h, rfl⟩
    _ ≤ ∑ v, 3 ^ L * (mass place J k a F * hop J k a L u v) :=
      sum_le_sum fun v _ => mass_hop hJ distinct hF start ha le_rfl v
    _ ≤ _ := by
      simp only [← mul_sum]
      grw [sum_hop_right hJ ha]

/-- The weight of the walks through three given points. -/
theorem mass_three_points {p₁ p₂ p₃ : ℕ} (h₁ : p₁ ≤ p₂) (h₂ : p₂ ≤ p₃) (h₃ : p₃ ≤ L) (u₁ u₂ u₃ : X) :
    mass place J k L (fun s => (s p₁ = u₁ ∧ s p₂ = u₂) ∧ s p₃ = u₃) ≤
      4 * (3 ^ L) ^ 4 / card X * (hop J k p₁ p₂ u₁ u₂ * hop J k p₂ p₃ u₂ u₃) := by
  have first := mass_point (k := k) hJ distinct (h₁.trans (h₂.trans h₃)) u₁
  have second := mass_hop (k := k) (F := (· p₁ = u₁)) hJ distinct (fun s s' h => by simp [h p₁])
    (fun _ h => h) h₁ (h₂.trans h₃) u₂
  have third := mass_hop (k := k) (F := fun s => s p₁ = u₁ ∧ s p₂ = u₂) hJ distinct
    (fun s s' h => by simp [h p₁ h₁, h p₂]) (fun _ h => h.2) h₂ h₃ u₃
  have last := mass_finish (k := k) (F := fun s => (s p₁ = u₁ ∧ s p₂ = u₂) ∧ s p₃ = u₃) hJ distinct
    (fun s s' h => by simp [h p₁ (h₁.trans h₂), h p₂ h₂, h p₃]) (fun _ h => h.2) h₃
  grw [last, third, second, first]
  exact le_of_eq (by ring)

end QuantumEvenMansour.Ties
