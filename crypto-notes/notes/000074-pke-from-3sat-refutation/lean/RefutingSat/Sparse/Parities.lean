import RefutingSat.Sparse.Iteration
import RefutingSat.Spectral.Feige
import RefutingSat.Forger.Minimax
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Triangular

/-!
# Pseudorandom noisy parities (Lemma 11.9)

By Feige's test, a satisfiable formula may be taken to be *near* a solution of its equations. So no circuit can certify
even a small share of short formulas to be far from all solutions, or we could try it on many blocks of one long
formula. The forger for this game produces near formulas almost always, and they look random.

The paper's forger is always near and has a noticeable advantage, which the XOR lemma later removes. Ours has a
negligible advantage, and his rare failures count as errors.
-/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Cryptography Finset Filter

variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n] {ρ p : ℝ}

/-- Some assignment violates at most a share `ρ` of the equations. -/
def Near (ρ : ℝ) (Φ : ι → Clause 3 n) : Prop := ∃ x, (#{i | Violates x (Φ i)} : ℝ) ≤ ρ * Fintype.card ι

/-- A circuit that rejects all near blocks accepts few blocks. Otherwise it would accept one of the `B` blocks of most
formulas, and together with Feige's test it would refute. -/
theorem far_is_hard_to_certify {m B N : ℕ} (hard : Hard 3 n m (budget N 11)) (blocks : B * Fintype.card ι = m)
    (few : B ≤ N) (enough : 2 ≤ B * p) {Test : Formula 3 n m → Prop} (test : Easy N 8 Test)
    (passes : (unif _).pr (¬Test ·) ≤ 1 / 100)
    (certifies : ∀ Φ x, Test Φ → Solves x Φ → (#{i | Violates x (Φ i)} : ℝ) ≤ ρ * Fintype.card ι)
    (A : (ι → Clause 3 n) → Prop) (easy : Easy N 7 A) (sound : ∀ Ψ, Near ρ Ψ → ¬A Ψ) : (unif _).pr A < p := by
  obtain ⟨e⟩ : Nonempty (Fin B × ι ≃ Fin m) := Fintype.card_eq.1 (by simpa using blocks)
  let split (Φ : Formula 3 n m) (b : Fin B) (i : ι) := Φ (e (b, i))
  have uniform : law split = unif _ := law_bijective ((e.symm.arrowCongr (.refl _)).trans (.curry ..)).bijective
  have some_block := Easy.exists (P := fun b Φ => A (split Φ b)) (by simpa using few)
    fun b => easy.comp_proj (.pi fun _ => .apply _)
  have rare := hard _ (test.mono.map₂ some_block fun P Q => truth (P ∧ Q)).hasCirc fun Φ x solves accept => by
    obtain ⟨passed, b, far⟩ := truth_eq_one.1 accept
    refine sound _ ⟨x, le_trans (Nat.cast_le.2 ?_) (certifies Φ x passed solves)⟩ far
    exact card_le_card_of_injOn (fun i => e (b, i)) (fun i h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩)
      fun _ _ _ _ h => (Prod.mk.inj (e.injective h)).2
  refine not_le.1 fun often => ?_
  have none : ((unif _).pr fun Φ => ∀ b, ¬A (split Φ b)) ≤ 1 / 3 :=
    calc _ = (1 - (unif _).pr A) ^ B := by
          rw [pr_unif_comp uniform fun Ψ => ∀ b, ¬A (Ψ b), pr_unif_forall (¬A ·), Law.pr_not, Fintype.card_fin]
      _ ≤ Real.exp (-2) := (Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) B).trans
          (Real.exp_le_exp.2 (by nlinarith [B.cast_nonneg (α := ℝ)]))
      _ ≤ _ := by rw [Real.exp_neg, ← one_div]; gcongr; linarith [Real.add_one_le_exp 2]
  have rejected := (unif _).pr_le_add (E := fun Φ => ¬truth (Test Φ ∧ ∃ b, A (split Φ b)) = 1) (F := (¬Test ·))
    (G := fun Φ => ∀ b, ¬A (split Φ b)) fun Φ h => by rwa [truth_eq_one, not_and_or, not_exists] at h
  rw [Law.pr_not] at rejected
  linarith

/-- Rotate the forged clauses at random, so that each is equally likely to be wrong, and add the message to the
signs. -/
theorem hasParities_of_forger [AddCommGroup ι] {L : ℕ} {forged : Law (ι → Clause 3 n)} (nonneg : 0 ≤ ρ)
    (near : 1 - p ≤ forged.pr (Near ρ)) (looks : forged ≈[2 ^ L, 1 / 2 ^ L] unif _) :
    HasParities n (Fintype.card ι) (ρ + p) L := by
  intro κ _ few
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le few
  choose! x close using fun (Φ : ι → Clause 3 n) (h : Near ρ Φ) => h
  refine ⟨unif _, fun message => ?_⟩
  let flip (b : F2) (C : Clause 3 n) : Clause 3 n := fun l => ((C l).1, (C l).2 + b)
  let text (r : ι) (Φ : ι → Clause 3 n) (i : κ) := flip (message i) (Φ (place i + r))
  refine ⟨(unif ι).bind fun r => forged.map fun Φ => (text r Φ, Sum.elim (x Φ) id), fun i => ?_, ?_⟩
  · have wrong (z b C) : parity (flip b C) (Sum.elim z id) ≠ b ↔ Violates z C := by
      have table : ∀ s a₀ a₁ a₂ b : F2, s + (a₀ + b + (a₁ + b) + (a₂ + b) + 1) ≠ b ↔ s ≠ a₀ + a₁ + a₂ + 1 := by decide
      simp only [parity, flip, Violates, Fin.sum_univ_three, Sum.elim_inl, Sum.elim_inr, id]
      exact table ..
    rw [show ((unif ι).bind fun r => forged.map fun Φ => (text r Φ, Sum.elim (x Φ) id)) =
      forged.bind fun Φ => (unif ι).map fun r => (text r Φ, Sum.elim (x Φ) id) from Law.bind_comm ..]
    simp only [Law.pr_bind, Law.pr_map, text, wrong]
    refine (forged.ex_le_add_pr (bad := (¬Near ρ ·)) nonneg (fun _ => Law.pr_le_one _ _) fun Φ good => ?_).trans
      (by rw [Law.pr_not]; linarith)
    rw [pr_unif_comp (law_add_left (place i)) fun j => Violates (x Φ) (Φ j), pr_unif,
      div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    exact close Φ (not_not.1 good)
  · have uniform (r) : (unif _).map (text r) = unif _ := by
      have flips (b) : law (flip b) = unif _ := law_bijective <| Function.Involutive.bijective fun C => by
        simp only [flip, LinearBits.add_add_cancel_right]
      have selected : (law fun (Φ : ι → Clause 3 n) i => Φ (place i + r)) = unif _ :=
        law_restrict ((add_left_injective r).comp place.injective)
      exact (law_comp selected fun Ψ i => flip (message i) (Ψ i)).trans (law_pi_unif fun _ => flips _)
    rw [Law.bind_map, ← Law.bind_const (unif ι) (unif (κ → Clause 3 n))]
    refine Indist.bind _ fun r => ?_
    rw [Law.map_map, ← uniform r]
    have literal (j l) : IsShift fun Φ : ι → Clause 3 n => Φ j l := (IsShift.apply l).comp (IsShift.apply j)
    exact looks.map_shift (.pi fun i => .pi fun l => (literal _ l).fst.prodMk ((literal _ l).snd.add_const _))

/-- Feige's test on `2 ^ (g + 2)` blocks of `2 ^ (v + 7g)` clauses leaves errors for a small share of one block. -/
theorem exists_block_test {v g N : ℕ} (few : 8 * g + 2 ≤ v) (accurate : 24000 * (v + 11) ≤ 2 ^ (2 * g))
    (room : 2 ^ ((3 + v * 3) * (2 * (v + 11) + 1)) ≤ N) :
    ∃ Test : Formula 3 (2 ^ v) (2 ^ (v + 8 * g + 2)) → Prop, Easy N 8 Test ∧ (unif _).pr (¬Test ·) ≤ 1 / 100 ∧
      ∀ Φ x, Test Φ → Solves x Φ → (#{i | Violates x (Φ i)} : ℝ) ≤ 1 / 2 ^ (g + 1) * (2 ^ (v + 7 * g) : ℕ) := by
  obtain ⟨Test, test, passes, certifies⟩ := exists_parity_test (n := 2 ^ v) (m := 2 ^ (v + 8 * g + 2)) (t := v + 11)
    (N := N) (θ := 2) (Nat.pow_le_pow_right two_pos (by omega))
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)) (by omega) one_le_two
    (by push_cast; rw [pow_add]; linarith [pow_pos (two_pos (α := ℝ)) v])
    (by rwa [← pow_mul, show 8 = 2 ^ 3 from rfl, ← pow_add, ← pow_mul])
  refine ⟨Test, test, passes, fun Φ x passed solves => (certifies Φ x passed solves).trans ?_⟩
  have root : √(2 * ((2 ^ (v + 8 * g + 2) : ℕ) : ℝ) * (2 ^ v : ℕ)) ≤ 3 * 2 ^ (v + 4 * g) :=
    Real.sqrt_le_iff.2 ⟨by positivity, calc
      _ = 8 * ((2 : ℝ) ^ (v + 4 * g)) ^ 2 := by push_cast; ring
      _ ≤ _ := by linarith [sq_nonneg ((2 : ℝ) ^ (v + 4 * g))]⟩
  have factor : 24000 * ((v + 11 : ℕ) : ℝ) ≤ 2 ^ (2 * g) := by exact_mod_cast accurate
  calc _ ≤ (2 : ℝ) ^ (2 * g) / 6 * (3 * 2 ^ (v + 4 * g)) :=
        mul_le_mul (by linarith) root (by positivity) (by positivity)
    _ = _ := by push_cast; field_simp; ring

/-- **Lemma 11.9.** -/
theorem hasParities_of_hard {v g L : ℕ} (hard : Hard 3 (2 ^ v) (2 ^ (v + 8 * g + 2)) (budget (2 ^ L) 11))
    (few : 8 * g + 2 ≤ v) (accurate : 24000 * (v + 11) ≤ 2 ^ (2 * g)) (room : (3 + v * 3) * (2 * (v + 11) + 1) ≤ L) :
    HasParities (2 ^ v) (2 ^ (v + 7 * g)) (1 / 2 ^ g) L := by
  have power {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  have level : (3 + v * 3) * 2 ≤ L := (Nat.mul_le_mul_left _ (by omega)).trans room
  have card : Fintype.card (Str (v + 7 * g)) = 2 ^ (v + 7 * g) := by simp
  have short : len (Str (v + 7 * g) → Clause 3 (2 ^ v)) ≤ 2 ^ L := by
    rw [len_fun, len_fun, len_prod, len_fin, Nat.clog_pow _ _ one_lt_two, len_F2, card, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact power (by omega))
  obtain ⟨Test, test, passes, certifies⟩ := exists_block_test few accurate (power room)
  rw [← card] at certifies
  obtain ⟨forged, near, looks⟩ := exists_forger (unif (Str (v + 7 * g) → Clause 3 (2 ^ v))) (Near (1 / 2 ^ (g + 1)))
    (p := 1 / 2 ^ (g + 1)) short (Nat.two_pow_pos L) (by positivity) ((inv_two_pow_le (Nat.zero_le _)).trans (by simp))
    (far_is_hard_to_certify (B := 2 ^ (g + 2)) hard (by rw [card]; ring) (power (by omega))
      (le_of_eq (by push_cast; field_simp; ring)) test passes certifies)
  push_cast at looks
  exact (hasParities_of_forger (by positivity) near looks).mono card.ge
    ((two_mul _).ge.trans (mul_inv_two_pow_le 1 (by norm_num) le_rfl)) le_rfl

/-- The paper's assumption (Refutation), with only as many clauses as we need. -/
def QuasiHard : Prop := ∀ c, ∀ᶠ v in atTop, Hard 3 (2 ^ v) (2 ^ (v + 9 * gain v)) (2 ^ v ^ c)

/-- It gives parities at every level that is a power of `log n`. -/
theorem QuasiHard.parities (hard : QuasiHard) (c : ℕ) : ∀ᶠ v in atTop, Parities v (v ^ c) := by
  have numbers : ∀ᶠ v : ℕ in atTop, 2 ≤ gain v ∧ 9 * gain v ≤ v ∧ 24000 * (v + 11) ≤ 2 ^ gain v ∧
      (3 + v * 3) * (2 * (v + 11) + 1) ≤ v ^ 3 := by growth
  obtain ⟨C, budget_le⟩ := exists_budget_le_two_pow 11
  filter_upwards [hard (c + 4), numbers, eventually_gt_atTop C] with v hard ⟨two, small, accurate, room⟩ large
  unfold Parities
  generalize gain v = g at *
  have pos : 0 < v := by omega
  have power {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  have size := (budget_le (v ^ (c + 3)) (Nat.pow_pos pos) _ le_rfl).trans
    (power ((Nat.mul_le_mul_right _ large.le).trans_eq (pow_succ' v (c + 3)).symm))
  refine (hasParities_of_hard (g := g) (hard.mono (power (by omega)) size) (by omega)
    (accurate.trans (power (by omega)))
    (room.trans (Nat.pow_le_pow_right pos (by omega)))).mono (le_trans ?_ (power (a := v + g + 2) (by omega))) le_rfl
    (Nat.pow_le_pow_right pos (by omega))
  rw [pow_add _ _ 2]
  have := Nat.two_pow_pos (v + g)
  omega

end RefutingSat.Sparse
