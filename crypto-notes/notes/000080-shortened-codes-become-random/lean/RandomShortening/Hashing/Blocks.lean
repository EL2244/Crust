import Shared.Probability.Concentration.Hoeffding
import RandomShortening.Hashing.Bets
import RandomShortening.Hashing.Collisions
import RandomShortening.Hashing.Estimates

/-!
# One table of rows sifts a list (Section 6)

A table has a few more rows than the dimension: `b` rows in a base, and `t` blocks of `N` rows. Leaving out one block gives
a pool, so the table holds `t` pools, and the bet is placed on each. A vector *passes* if its total gain is large.

A vector of high score passes with noticeable probability. For a uniform vector the `t` bets are independent, so it
almost never passes. And dividing by the base hashes a long list nearly uniformly, so few of its entries pass.
-/

noncomputable section

namespace RandomShortening.Hashing

open Finset Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {b t N : ℕ}

/-- The places in a table. -/
abbrev Slot (b t N : ℕ) : Type := Fin b ⊕ Fin t × Fin N

/-- The places in one block. -/
def block (j : Fin t) : Finset (Slot b t N) := univ.image fun i => .inr (j, i)

variable (F) in
/-- The span of the base. -/
abbrev base (u : Slot b t N → V) : Submodule F V := rowSpan F fun i => u (.inl i)

variable (F) in
/-- The span of the pool that leaves out block `j`. -/
def poolWithout (u : Slot b t N → V) (j : Fin t) : Submodule F V := span F (u '' ((block j)ᶜ : Finset (Slot b t N)))

theorem base_le_poolWithout (u : Slot b t N → V) (j : Fin t) : base F u ≤ poolWithout F u j :=
  span_mono <| by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, by simp [block], rfl⟩

variable [Finite V] (bet : Bet F V)

/-- The mean gain on `x`, over the pools of the table `u`, is at least `1 / N`. -/
def Passes (u : Slot b t N → V) (x : V) : Prop := (t : ℝ) / N ≤ ∑ j, bet.gain (poolWithout F u j) x

/-- A vector of high score passes with noticeable probability. -/
theorem le_pr_passes {ν : Law V} {n : ℕ} (size : b + t * N = n + N) (ht : 0 < t) {x : V}
    (high : 2 / N ≤ bet.score ν n x) : 1 / N ≤ (ν.iid (Slot b t N)).pr (Passes bet · x) := by
  have each (j : Fin t) : (ν.iid (Slot b t N)).ex (fun u => bet.gain (poolWithout F u j) x) = bet.score ν n x := by
    have : #((block j)ᶜ : Finset (Slot b t N)) = n := by
      rw [card_compl, block, card_image_of_injective _ fun _ _ h => by simpa using h]
      simp [size]
    rw [Bet.score, ← this, randomSpan_card]
    rfl
  have markov := (ν.iid (Slot b t N)).ex_le_add_pr (φ := fun u => (∑ j, bet.gain (poolWithout F u j) x) / t)
    (bad := (Passes bet · x)) (c := 1 / N) (by positivity)
    (fun u => (div_le_one (Nat.cast_pos.2 ht)).2 <|
      (sum_le_sum fun j _ => (abs_le.1 (bet.bounded _ x)).2).trans (by simp))
    fun u h => (div_le_iff₀ (Nat.cast_pos.2 ht)).2 ((not_le.1 h).le.trans_eq (by ring))
  simp only [Law.ex_div_const, Law.ex_sum, each, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at markov
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 ht.ne')] at markov
  linarith [show (2 : ℝ) / N = 1 / N + 1 / N by ring]

/-- A uniform vector almost never passes. Write it as a random combination of the rows of the table; each bet then sees
only the coefficients of its own block. -/
theorem pr_uniform_passes_le [Finite F] {u : Slot b t N → V} (spans : rowSpan F u = ⊤) (ht : 0 < t) :
    (unif V).pr (Passes bet u) ≤ Real.exp (-(t / (2 * N ^ 2))) := by
  let part (j : Fin t) (c : Fin N → F) : V := ∑ i, c i • u (.inr (j, i))
  let combine : base F u × (Fin t → Fin N → F) →+ V :=
    .mk' (fun c => c.1 + ∑ j, part j (c.2 j)) fun c c' => by
      simp only [part, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib, Submodule.coe_add]
      exact add_add_add_comm ..
  have uniform : law combine = unif V := law_of_surjective combine fun x => by
    obtain ⟨s, rfl⟩ := (mem_span_range_iff_exists_fun F).1 (spans.ge mem_top : x ∈ rowSpan F u)
    refine ⟨(⟨_, (mem_span_range_iff_exists_fun F).2 ⟨fun i => s (.inl i), rfl⟩⟩, fun j i => s (.inr (j, i))), ?_⟩
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have sees (j : Fin t) (c) : bet.gain (poolWithout F u j) (combine c) = bet.gain (poolWithout F u j) (part j (c.2 j)) := by
    refine bet.residue _ _ _ (show c.1 + ∑ j, part j (c.2 j) - _ ∈ _ from ?_)
    rw [← sum_erase_add _ _ (mem_univ j), ← add_assoc, add_sub_cancel_right]
    refine add_mem (base_le_poolWithout u j c.1.2) (sum_mem fun j' hj' => sum_mem fun i _ => smul_mem _ _ ?_)
    exact subset_span ⟨.inr (j', i), by simp [block, (ne_of_mem_erase hj').symm], rfl⟩
  have fair (j : Fin t) : (unif (Fin N → F)).ex (fun c => bet.gain (poolWithout F u j) (part j c)) = 0 := by
    rw [← bet.fair (poolWithout F u j), ← uniform, ex_law, ex_unif_pair]
    simp only [sees, Law.ex_const]
    rw [unif_fun (Fin t)]
    exact (Law.ex_pi_apply (fun _ => unif (Fin N → F)) j _).symm
  rw [← uniform, pr_law, pr_unif_prod]
  simp only [Passes, sees, Law.ex_const]
  rw [unif_fun (Fin t)]
  refine (Law.hoeffding_centered (μ := fun _ : Fin t => unif (Fin N → F)) (S := univ)
    (X := fun j c => bet.gain (poolWithout F u j) (part j c)) (c := fun _ => 1) (v := t) (fun j _ => fair j)
    (fun _ _ _ => bet.bounded ..) (by simp) (by positivity)).trans_eq ?_
  have : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  congr 2
  field_simp

open Classical in
/-- Passing depends only on the residue modulo the base. So if the base hashes a list well, few entries pass. -/
theorem card_passes_sq_le [Finite F] {u : Slot b t N → V} (spans : rowSpan F u = ⊤) (ht : 0 < t) (L : Finset V) :
    (#{x ∈ L | Passes bet u x} : ℝ) ^ 2 ≤
      Real.exp (-(t / (2 * N ^ 2))) * ((Nat.card F : ℝ) ^ codim (base F u) * collisions L (base F u)) := by
  refine (card_sq_le_collisions L (base F u) (Passes bet u) fun x y hxy hx => ?_).trans
    (mul_le_mul_of_nonneg_right (pr_uniform_passes_le bet spans ht) ?_)
  · exact hx.trans_eq (sum_congr rfl fun j _ => bet.residue _ x y (base_le_poolWithout u j hxy))
  · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (collisions_nonneg ..)

/-- With `8 N² s` blocks we gain `s` bits, after paying for the imperfect hash and for Markov's inequality. -/
private theorem bits_gained {g s len : ℕ} (N_pos : 0 < N) (hs : 3 + N + g ≤ 2 * s) (ht : t = 8 * N ^ 2 * s) :
    Real.exp (-(t / (2 * N ^ 2))) * (8 * N * 2 ^ (2 * (len + s) + g)) ≤ (2 ^ len) ^ 2 := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 N_pos
  have losses : (8 * N * 2 ^ g : ℝ) ≤ 2 ^ (2 * s) := by
    have : 8 * N * 2 ^ g ≤ 2 ^ (3 + N + g) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 Nat.lt_two_pow_self.le)
    exact_mod_cast this.trans (Nat.pow_le_pow_right two_pos hs)
  calc _ = 1 / Real.exp 1 ^ (4 * s) * (8 * N * 2 ^ (2 * (len + s) + g)) := by
        rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg, ht]; congr 3; push_cast; field_simp; ring
    _ ≤ 1 / 2 ^ (4 * s) * (8 * N * 2 ^ (2 * (len + s) + g) : ℝ) := by gcongr; exact Real.exp_one_gt_two.le
    _ = (2 ^ len) ^ 2 * (8 * N * 2 ^ g / 2 ^ (2 * s)) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 losses)

open Classical in
/-- **One table sifts a long list.** With high probability, a list of length `2 ^ (len + s)` is cut down to `2 ^ len`. The
number `s` of bits gained can be as large as a fraction `N⁻⁴` of all. -/
theorem pr_many_pass_le [Finite F] {p : Params F} {ν : Law V} (h : SmallBias F p.β ν) {K r s len : ℕ}
    (dim : finrank F V = K) (small : K ≤ 2 ^ p.κ) (hr : 2 * r ≤ p.N) (ht : t = 8 * p.N ^ 2 * s)
    (size : b + t * p.N + r = K + p.N) (hs : p.N ≤ s) (room : 4 * (t * p.N) ≤ K)
    (long : 2 * (p.a * (t * p.N)) + p.g ≤ len + s) {L : Finset V} (hL : #L ≤ 2 ^ (len + s)) :
    (ν.iid (Slot b t p.N)).pr (fun u => ¬#{x ∈ L | Passes bet u x} ≤ 2 ^ len) ≤ 1 / (4 * p.N) := by
  have sizes := p.sizes
  have N_pos := p.N_pos_real
  have s_le : s ≤ t := ht ▸ Nat.le_mul_of_pos_left s (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have blocks := Nat.mul_le_mul_right p.N (by omega : 2 ≤ t)
  obtain ⟨d, hd⟩ : ∃ d, b + d = K := ⟨K - b, by omega⟩
  have bits := Nat.mul_le_mul_left p.a (by omega : d ≤ t * p.N)
  -- Three things can go wrong: the table does not span, its base is dependent, or the base hashes badly.
  have notSpan := h.pr_not_span_le (ι := Slot b t p.N) ⊥ (by simp [codim]; omega) (by simp; omega)
  have dependent := (h.flat p.β_pos.le).pr_dependent_le (ι := Fin b) p.β_pos.le ⊥ (room := d) (by simp [codim]; omega)
  have badHash : (ν.iid (Fin b)).pr (fun u => 8 * p.N * 2 ^ (2 * (len + s) + p.g) <
      (Nat.card F : ℝ) ^ d * collisions L (rowSpan F u)) ≤ 1 / (8 * p.N) := by
    refine (Law.pr_gt_le _ (fun u => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (collisions_nonneg ..))
      (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
    exact (h.ex_collisions_le dim (by omega) small hd (by omega) (by omega) hL).trans_eq (by field_simp)
  rw [Law.iid, ← Law.pi_map_comp (fun _ : Slot b t p.N => ν) Sum.inl_injective, Law.pr_map] at dependent badHash
  refine ((Law.pr_le_add _ fun u many => ?_).trans
    (add_le_add notSpan ((Law.pr_or_le ..).trans (add_le_add dependent badHash)))).trans ?_
  · by_contra fine
    simp only [not_or, not_not, not_lt] at fine
    obtain ⟨spans, independent, hashes⟩ := fine
    rw [bot_sup_eq] at spans independent
    rw [finrank_bot, Fintype.card_fin] at independent
    have few := card_passes_sq_le bet spans (by omega) L
    rw [show codim (base F u) = d by unfold codim base; omega] at few
    have := (few.trans (mul_le_mul_of_nonneg_left hashes (Real.exp_pos _).le)).trans (bits_gained (by omega) (by omega) ht)
    exact many (by exact_mod_cast le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this)
  · have := (p.degenerate_le (K := b) (room := d) (by omega) (by omega)).trans
      (div_le_self (by positivity) (one_le_pow₀ one_le_two))
    rw [Fintype.card_fin, show (1 : ℝ) / (4 * p.N) = 1 / (8 * p.N) + 1 / (8 * p.N) by field_simp; norm_num]
    linarith only [this, p.chance_pos]

end RandomShortening.Hashing
