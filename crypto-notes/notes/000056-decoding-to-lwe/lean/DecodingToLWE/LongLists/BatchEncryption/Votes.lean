import DecodingToLWE.LongLists.BatchEncryption.RelatedSecrets
import DecodingToLWE.LongLists.Formulas
import DecodingToLWE.Tools.Enlarging

/-! # Majority votes

Each bit is encrypted in many LPN samples, and decryption takes a vote among them. The vote is a tree of majorities of
three, which has small depth. If the error rate is p, then each level of the tree at least squares 4 p (1 - p). -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {I : Type} [Fintype I] {vote : (I → 𝔽) → 𝔽} {p δ : ℝ} {d j : ℕ}

/-- A vote with `d` levels has depth `3 d`, treats 0 and 1 alike, and turns the error rate `p` into `δ`. -/
structure Votes (vote : (I → 𝔽) → 𝔽) (d : ℕ) (p δ : ℝ) : Prop where
  shallow : ∀ {Ct J Seg : Type} [Layout Ct] {e : ℕ} {ballot : I → Ct → (J → Seg) → 𝔽}, (∀ i, Shallow e (ballot i)) →
    Shallow (e + 3 * d) fun ct x => vote fun i => ballot i ct x
  symmetric : ∀ b (y : I → 𝔽), vote (fun i => b + y i) = b + vote y
  law : ∀ F : 𝔽 → ℝ, ((pi fun _ : I => sparseEntry 𝔽 p).ex fun y => F (vote y)) = (1 - δ) * F 0 + δ * F 1

namespace Votes

/-- The majority of three bits. -/
def majority (a b c : 𝔽) : 𝔽 := (a + b) * (a + c) + a

/-- One more level. -/
theorem step (h : Votes vote d p δ) :
    Votes (fun y : I ⊕ I ⊕ I → 𝔽 => majority (vote (y <| .inl ·)) (vote (y <| .inr <| .inl ·)) (vote (y <| .inr <| .inr ·)))
      (d + 1) p (δ ^ 2 * (3 - 2 * δ)) where
  shallow ballots :=
    have first := h.shallow fun i => ballots (.inl i)
    have second := h.shallow fun i => ballots (.inr (.inl i))
    have third := h.shallow fun i => ballots (.inr (.inr i))
    (((first.add second).mul (first.add third)).add (first.le (by omega))).le (by omega)
  symmetric b y := by
    simp only [h.symmetric]
    exact (by decide : ∀ b u v w : 𝔽, majority (b + u) (b + v) (b + w) = b + majority u v w) _ _ _ _
  law F := by
    simp only [pi_sum, ex_bind, ex_pure, Sum.elim_inl, Sum.elim_inr]
    simp only [fun a b => h.law fun c => F (majority a b c), ex_add, ex_const_mul]
    simp only [fun a c => h.law fun b => F (majority a b c), ex_add, ex_const_mul]
    simp only [fun b c => h.law fun a => F (majority a b c)]
    simp only [(by decide : ∀ a b : 𝔽, majority a b b = b ∧ majority b a b = b ∧ majority b b a = b)]
    ring

/-- The tree with `d` levels. -/
theorem exists_tree (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2) (d : ℕ) : ∃ (I : Type) (_ : Fintype I) (vote : (I → 𝔽) → 𝔽) (δ : ℝ),
    Votes vote d p δ ∧ #I = 3 ^ d ∧ 0 ≤ δ ∧ δ ≤ 1 / 2 ∧ 4 * δ * (1 - δ) ≤ (4 * p * (1 - p)) ^ 2 ^ d := by
  induction d with
  | zero =>
    have single : Votes (fun y : Unit → 𝔽 => y ()) 0 p p :=
      ⟨fun ballots => ballots (), fun _ _ => rfl, fun F => (ex_pi_eval _ () F).trans (ex_bit p0 (by linarith) F)⟩
    exact ⟨_, _, _, _, single, by simp, p0, p1, by simp⟩
  | succ d ih =>
    obtain ⟨I, _, vote, δ, votes, card, δ0, δ1, error⟩ := ih
    have nonneg : 0 ≤ 4 * δ * (1 - δ) := mul_nonneg (by linarith) (by linarith)
    refine ⟨_, _, _, _, votes.step, by simp only [Fintype.card_sum, pow_succ]; omega, mul_nonneg (sq_nonneg δ) (by linarith),
      by linarith [mul_nonneg nonneg (sub_nonneg.2 δ1)], ?_⟩
    rw [pow_succ 2, pow_mul]
    exact le_trans (by linarith [sq_nonneg (δ * (1 - δ) * (1 - 2 * δ))]) (pow_le_pow_left₀ nonneg error 2)

variable {M N : Type} [Fintype M] [Fintype N]

/-- **To decrypt a bit, take the secret off the samples that carry it, and vote.** This has small depth. -/
theorem shallow_decrypt (h : Votes vote d p δ) {Ct J Seg : Type} [Layout Ct] {e k : ℕ} {rhs : I → Ct → (J → Seg) → 𝔽}
    {row : I → Ct → (J → Seg) → N → 𝔽} {s : Ct → (J → Seg) → N → 𝔽} (hrhs : ∀ i, Shallow e (rhs i))
    (hrow : ∀ i m, Shallow e (row i · · m)) (hs : ∀ m, Shallow e (s · · m)) (hN : #N ≤ 2 ^ k) :
    Shallow (e + 1 + k + 1 + 3 * d) fun ct x => vote fun i => rhs i ct x - row i ct x ⬝ᵥ s ct x :=
  h.shallow fun i => ((hrhs i).le (by omega)).sub (Shallow.sum (T := Finset.univ) (fun m _ => (hrow i m).mul (hs m)) hN)

/-- And it fails with probability `δ`. -/
theorem pr_wrong (h : Votes vote d p δ) (P : M → Prop) (secret : M → N → 𝔽) (message : M → 𝔽) (carrier : I → M)
    (distinct : Function.Injective carrier) (s : N → 𝔽) (b : 𝔽)
    (carries : ∀ i, ¬ P (carrier i) ∧ secret (carrier i) = s ∧ message (carrier i) = b) :
    ((lpnSamples (sparseEntry 𝔽 p) P secret message).pr fun y =>
      vote (fun i => y.2 (carrier i) - y.1 (carrier i) ⬝ᵥ s) ≠ b) = δ := by
  have result (F : 𝔽 → ℝ) : ((lpnSamples (sparseEntry 𝔽 p) P secret message).ex fun y =>
      F (vote fun i => y.2 (carrier i) - y.1 (carrier i) ⬝ᵥ s)) = (1 - δ) * F (b + 0) + δ * F (b + 1) := by
    simp only [lpnSamples, joint, withNoise, ex_bind, ex_map, ex_pure, Pi.add_apply, (carries _).2, add_assoc,
      add_sub_cancel_left, h.symmetric, ex_const]
    rw [ex_pi_comp distinct _ fun y => F (b + vote y)]
    simp only [ite_eq_right (carries _).1]
    exact h.law fun a => F (b + a)
  refine (result fun a => @ite _ (a ≠ b) (propDecidable _) 1 0).trans ?_
  rw [ite_eq_right (by simp), ite_eq_left ((by decide : ∀ b : 𝔽, b + 1 ≠ b) b)]
  ring

end Votes

/-- The noise rate `p` is so far below 1/2 that `j` levels of votes bring it down to a constant. -/
structure Correctable (p : ℝ) (j : ℕ) : Prop where
  nonneg : 0 ≤ p
  le_half : p ≤ 1 / 2
  halves : (4 * p * (1 - p)) ^ 2 ^ j ≤ 2⁻¹

namespace Correctable

theorem base_nonneg (h : Correctable p j) : 0 ≤ 4 * p * (1 - p) := mul_nonneg (by linarith [h.nonneg]) (by linarith [h.le_half])

theorem mono (h : Correctable p j) (le : j ≤ d) : Correctable p d :=
  ⟨h.nonneg, h.le_half,
    (pow_le_pow_of_le_one h.base_nonneg (by linarith [sq_nonneg (1 - 2 * p)]) (Nat.pow_le_pow_right two_pos le)).trans h.halves⟩

/-- Every further level squares the probability of an error, so with `j` more it is 2 ^ (-2 ^ j). -/
theorem votes (h : Correctable p j) :
    ∃ (I : Type) (_ : Fintype I) (vote : (I → 𝔽) → 𝔽) (δ : ℝ), Votes vote (j + j) p δ ∧ #I ≤ (2 ^ j) ^ 4 ∧ δ ≤ 2⁻¹ ^ 2 ^ j := by
  obtain ⟨I, _, vote, δ, votes, card, δ0, δ1, error⟩ := Votes.exists_tree h.nonneg h.le_half (j + j)
  refine ⟨I, inferInstance, vote, δ, votes, ?_, ?_⟩
  · rw [card, ← pow_mul, show j * 4 = 2 * (j + j) by omega, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  · rw [pow_add 2, pow_mul] at error
    exact le_trans (by linarith [mul_nonneg δ0 (sub_nonneg.2 δ1)])
      (error.trans (pow_le_pow_left₀ (pow_nonneg h.base_nonneg _) h.halves _))

/-- A constant noise rate is corrected by a constant number of levels. -/
theorem of_lt_half (p0 : 0 ≤ p) (p1 : p < 1 / 2) : ∃ d, Correctable p d := by
  have lt : 4 * p * (1 - p) < 1 := by linarith [mul_pos (show 0 < 1 - 2 * p by linarith) (show 0 < 1 - 2 * p by linarith)]
  obtain ⟨d, small⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 2⁻¹ by norm_num) lt
  exact ⟨d, p0, p1.le,
    (pow_le_pow_of_le_one (mul_nonneg (by linarith) (by linarith)) lt.le Nat.lt_two_pow_self.le).trans small.le⟩

/-- Noise with the bias 2 ^ (-j) is corrected by `2 j` levels. -/
theorem of_bias (j : ℕ) : Correctable ((1 - 2⁻¹ ^ j) / 2) (2 * j) := by
  have nonneg : (0 : ℝ) ≤ 2⁻¹ ^ j := by positivity
  have le_one : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  calc _ = (1 - 1 / (2 ^ (2 * j) : ℕ) : ℝ) ^ 2 ^ (2 * j) := by congr 1; push_cast; rw [inv_pow]; ring
    _ ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (Nat.one_le_cast.2 Nat.one_le_two_pow)
    _ ≤ 2⁻¹ := by linarith [Real.exp_neg_one_lt_half]

end Correctable

/-- If each bit of an array is wrong with probability at most 2 ^ (-z), then most likely all are right. -/
theorem pr_all_right {X A B : Type} [Fintype A] [Fintype B] {μ : Law X} {guess : X → A → B → 𝔽} {truth : A → B → 𝔽} {z : ℕ}
    (each : ∀ a b, μ.pr (guess · a b ≠ truth a b) ≤ 2⁻¹ ^ z) (few : #A * #B * 5 ≤ 2 ^ z) : 4 / 5 ≤ μ.pr (guess · = truth) := by
  have wrong : μ.pr (¬ guess · = truth) ≤ #(A × B) * 2⁻¹ ^ z :=
    (pr_mono fun x ne => by simpa [funext_iff] using ne).trans (μ.pr_exists_le_card_mul_const fun i : A × B => each i.1 i.2)
  have small := mul_half_pow_le (by omega) few
  rw [pr_not, Fintype.card_prod] at wrong
  rw [Nat.cast_ofNat] at small
  linarith only [wrong, small]

end DecodingToLWE
