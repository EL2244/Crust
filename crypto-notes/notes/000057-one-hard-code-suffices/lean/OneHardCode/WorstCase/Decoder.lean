import OneHardCode.WorstCase.Trial

/-!
# The decoder

One trial for each block gives a set of positions that is smaller than the distance. If it contains all errors, Gaussian
elimination finds them. One fixed list of coins contains a success for every code and almost every error, and a solution of small
weight can be recognized. So, unlike the paper's, this decoder is deterministic.

The paper's Theorem 20.2 is for all matrices, and chooses its blocks by their rank. We use the distance of the code from the start,
and any blocks of equal size will do.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Cryptography Matrix Fintype

variable {n J k d D M size : ℕ} {H : Mat n n} {b : Str n}

/-! ## The blocks -/

/-- The block of a position is its residue modulo `J`. -/
def blockOf (J : ℕ) [NeZero J] (i : Fin n) : Fin J := Fin.ofNat J i

/-- The positions in the block `j`. -/
def positions (n : ℕ) [NeZero J] (j : Fin J) : Finset (Fin n) := Finset.univ.filter (blockOf J · = j)

theorem card_positions_le [NeZero J] (j : Fin J) : (positions n j).card ≤ n / J + 1 := by
  refine (Finset.card_le_card_of_injOn (t := Finset.range (n / J + 1)) (·.1 / J)
    (fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right x.2.le))) fun x hx y hy e => ?_).trans (by simp)
  have same : x.1 % J = y.1 % J := congrArg Fin.val ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
  exact Fin.ext (Nat.ext_div_mod e same)

/-! ## One attempt -/

/-- The solution of the syndrome equation on the positions that the trials `F j` suspect. -/
def candidate [NeZero J] (F : Fin J → Mat n n × Str n → Str n) (x : Mat n n × Str n) : Str n :=
  solve (fun i => F (blockOf J i) x i) x.1 *ᵥ x.2

theorem candidate_eq [NeZero J] {F : Fin J → Mat n n × Str n → Str n} (independent : IndependentColumns H (J * k))
    (covers : ∀ j, Covers (positions n j) k b (F j (H, H *ᵥ b))) : candidate F (H, H *ᵥ b) = b := by
  refine solve_mulVec independent ?_ fun i => (covers (blockOf J i)).1 i (by simp [positions])
  refine (Finset.card_eq_sum_card_fiberwise (f := blockOf J) (t := .univ) fun _ _ => by simp).trans_le
    ((Finset.sum_le_sum fun j _ => le_trans (Finset.card_le_card fun i hi => ?_) (covers j).2).trans (by simp))
  rw [Finset.mem_filter] at hi
  obtain ⟨ne, rfl⟩ := hi
  simpa [positions] using ne

theorem ands_candidate [NeZero J] {F : Fin J → Mat n n × Str n → Str n} (large : 16 ≤ n) (small : ∀ j, Ands (F j) size) :
    Ands (candidate F) (n * n * n + (n ^ 8 + J * size)) := by
  have marks : Ands (fun x j => F j x) _ := .pi small
  have inverse := marks.share ((ands_solve large).pre fun y : (Mat n n × Str n) × (Fin J → Str n) =>
    (fun i => y.2 (blockOf J i) i, y.1.1))
  have solution := inverse.map₂ (.affine fun x : Mat n n × Str n => x.2) fun (L : Mat n n) (y : Str n) => L *ᵥ y
  exact (solution.congr fun _ => rfl).mono (by simp)

/-- The proposed error `x.2` if it is light and has the right syndrome, and otherwise zero. -/
def checked (d : ℕ) (x : (Mat n n × Str n) × Str n) : Str n :=
  ((if hammingNorm x.2 ≤ d then 1 else 0) * (if hammingNorm (x.1.1 *ᵥ x.2 - x.1.2) = 0 then 1 else 0) : F2) • x.2

theorem checked_eq (independent : IndependentColumns H (d + d)) (light : hammingNorm b ≤ d) (e : Str n) :
    checked d ((H, H *ᵥ b), e) = if e = b then b else 0 := by
  by_cases right : e = b
  · simp [checked, right, light]
  have rejected : ¬(hammingNorm e ≤ d ∧ H *ᵥ e - H *ᵥ b = 0) := fun accepted => right <| sub_eq_zero.1 <|
    independent _ ((hammingNorm_sub_le e b).trans (Nat.add_le_add accepted.1 light)) (by rw [mulVec_sub, accepted.2])
  rcases not_and_or.1 rejected with h | h <;> simp [checked, right, h]

theorem ands_checked (large : 16 ≤ n) (d : ℕ) : Ands (checked (n := n) d) (n ^ 4) := by
  have scale := Scale.of_large large
  have light := (ands_of_weight (if · ≤ d then 1 else 0) n).pre fun x : (Mat n n × Str n) × Str n => x.2
  have difference := Ands.biaffine fun (x : Mat n n × Str n) (e : Str n) => x.1 *ᵥ e - x.2
  have accepted := light.mul ((ands_of_weight (if · = 0 then 1 else 0) n).comp difference)
  have result := accepted.map₂ (.affine fun x : (Mat n n × Str n) × Str n => x.2) fun (c : F2) (e : Str n) => c • e
  refine (result.congr fun _ => rfl).mono ?_
  simp only [dim_prod, dim_matrix, dim_fun, dim_F2]
  powers scale

/-! ## Many attempts -/

/-- If each of the `J` trials succeeds with probability `1 / M`, then about `M ^ J` fixed attempts find the error. -/
theorem exists_decoder [NeZero J] (large : 16 ≤ n) (τ : Fin J → Law (Mat n n × Str n → Str n))
    (small : ∀ j, ∀ F ∈ (τ j).support, Ands F size) (pos : 0 < M) (unique : d + d ≤ J * k) :
    ∃ decoder : Mat n n × Str n → Str n, Ands decoder (M ^ J * n ^ 3 * (J * size + n ^ 9 + n)) ∧
      ∀ H b, IndependentColumns H (J * k) → hammingNorm b ≤ d →
        (∀ j, 1 / M ≤ (τ j).pr fun F => Covers (positions n j) k b (F (H, H *ᵥ b))) → decoder (H, H *ᵥ b) = b := by
  have scale := Scale.of_large large
  obtain ⟨list, valid, hits⟩ := exists_hitting_list (Law.pi τ)
    (fun (x : Mat n n × Str n) F => ∀ j, Covers (positions n j) k x.2 (F j (x.1, x.1 *ᵥ x.2))) (Nat.pow_pos (n := J) pos)
  have short : M ^ J * (dim (Mat n n × Str n) + 1) ≤ M ^ J * n ^ 3 :=
    Nat.mul_le_mul_left _ (by simp only [dim_prod, dim_matrix, dim_fun, dim_F2]; powers scale)
  generalize M ^ J * (dim (Mat n n × Str n) + 1) = K at *
  have attempt (c) : Ands (fun x => checked d (x, candidate (list c) x)) (J * size + n ^ 9) := by
    have : n ^ 4 + n * n * n + n ^ 8 ≤ n ^ 9 := by powers scale
    exact ((ands_candidate large fun j => small j _ (Law.mem_support_pi.1 (valid c) j)).share (ands_checked large d)).mono
      (by omega)
  -- Each attempt gives the error or zero, so take their bitwise OR.
  have any : Ands (fun (e : Fin K → Str n) i => 1 - ∏ c, (1 - e c i)) _ :=
    .pi fun i => (Ands.prod Finset.univ fun c => .affine fun e : Fin K → Str n => 1 - e c i).post (1 - ·)
  refine ⟨_, (any.comp (Ands.pi (f := fun x c => checked d (x, candidate (list c) x)) attempt)).mono ?_,
    fun H b independent light likely => ?_⟩
  · exact le_of_eq_of_le (by simp only [Finset.card_univ, card_fin]; ring) (Nat.mul_le_mul_right _ short)
  obtain ⟨c, covers⟩ := hits (H, b) <| by
    rw [Law.pr_pi_forall τ fun j F => Covers (positions n j) k b (F (H, H *ᵥ b))]
    exact le_of_eq_of_le (by simp) (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => likely j)
  funext i
  simp only [checked_eq (independent.mono unique) light]
  rcases F2.eq_zero_or_one (b i) with e | e
  · rw [Finset.prod_eq_one fun c _ => by split_ifs <;> simp [e], sub_self, e]
  · rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [candidate_eq independent covers, e]), sub_zero, e]

/-- **A predictor gives a decoder** for every code whose distance exceeds one block and all suspected positions. The sizes are
powers of `Z`, and the probabilities are powers of `1 / Z`. -/
theorem Predictor.decoder [NeZero J] {Z a q : ℕ} {α σ p : ℝ} (π : Predictor (bernoulliBits (Fin n) (2 * α * (1 - α))) d size p)
    (large : 16 ≤ n) (hn : n ≤ Z) (hJ : J ≤ Z) (fits : size ≤ Z) (predicts : 2 * (1 / Z) ≤ p)
    (α0 : 0 ≤ α) (α1 : α ≤ 1 / 2) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (avoid : CannotAvoid q (position α σ) Prod.fst symbol) (q0 : 0 < q)
    (erasures : 2 * (n * σ) < a) (clean : 1 / Z ≤ (1 - 2 * α) ^ (d + d))
    (tail : ∀ η, 0 ≤ η → η ≤ 2 * α → ((bernoulliBits (Fin n) η).pr fun v => ¬hammingNorm v ≤ d) ≤ ((1 / Z : ℝ) ^ 4) ^ q) :
    ∃ decoder : Mat n n × Str n → Str n, HasCirc decoder (Z ^ (2 * (4 * q * J + 16))) ∧
      ∀ H, IndependentColumns H (n / J + 1 + J * (a + 5 * d)) →
        ((bernoulliBits (Fin n) α).pr fun b => decoder (H, H *ᵥ b) ≠ b) ≤ (2 * J + 1) * (1 / Z) := by
  have scale := Scale.of_large (large.trans hn)
  have Z2 : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
  have z0 : (0 : ℝ) < 1 / Z := one_div_pos.2 (two_pos.trans_le Z2)
  have z1 : (1 / Z : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos Z2
  have times : a + 5 * d ≤ J * (a + 5 * d) := Nat.le_mul_of_pos_left _ (NeZero.pos J)
  choose τ circuits finds using fun j : Fin J =>
    π.trial (positions n j) large α0 α1 σ0 σ1 avoid q0 z0 z1 erasures predicts clean tail
  obtain ⟨decoder, circuit, decodes⟩ := exists_decoder (M := (Z ^ 4) ^ q) (k := a + 5 * d) (d := d) large τ circuits
    (pow_pos (pow_pos scale.pos _) _) (by omega)
  refine ⟨decoder, ?_, fun H independent => ?_⟩
  · simp only [← pow_mul] at circuit
    generalize 4 * q * J = e at circuit ⊢
    have := Nat.pow_le_pow_left hn 3
    have := Nat.pow_le_pow_left hn 9
    have small : Ands decoder (Z ^ (e + 14)) := circuit.mono (by powers scale)
    have gates : HasCirc decoder (n * ((2 * Z ^ (e + 14) + 1) * (n * n + n + Z ^ (e + 14) + 1))) := by
      simpa using HasCirc.pi_const fun i => (small.post fun e => e i).hasCirc
    exact gates.mono (by powers scale)
  -- It fails only if the error is heavy, or is one of the few on which some trial is unlikely to succeed.
  have unlucky := Law.pr_exists_le_card_mul_const _ fun j => finds j H
    (independent.mono (Nat.add_le_add (card_positions_le j) (by omega)))
  refine (Law.pr_le_add _ fun b wrong => ?_).trans ((add_le_add (tail α α0 (by linarith only [α0])) unlucky).trans ?_)
  · by_contra! good
    exact wrong (decodes H b (independent.mono (Nat.le_add_left _ _)) good.1 fun j => by simpa using good.2 j good.1)
  · have tiny : ((1 / Z : ℝ) ^ 4) ^ q ≤ 1 / Z :=
      (pow_mul _ _ _).ge.trans (pow_le_of_le_one z0.le (by linarith only [z1]) (by omega))
    rw [card_fin]
    linarith only [tiny]

end OneHardCode.WorstCase
