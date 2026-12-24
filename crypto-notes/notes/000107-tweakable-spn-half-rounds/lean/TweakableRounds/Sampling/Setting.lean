import TweakableRounds.Model.LazySampling

/-!
# One transcript

Sections 6 to 10 concern one fixed transcript. As in the paper, the rounds are now numbered from 1 to `r`, and the layers from 0
to `r`. Families are indexed by all natural numbers, and the other indices are ignored.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv

/-- A transcript with at least one cipher query, and parameters as in Theorem 5.4. -/
structure Setting where
  /-- The blocks, the tweaks, and the names of the cipher queries. -/
  (X Tw ι : Type)
  [fintypeX : Fintype X] [fintypeTw : Fintype Tw] [fintypeι : Fintype ι]
  [decEqX : DecidableEq X] [decEqTw : DecidableEq Tw] [decEqι : DecidableEq ι]
  [nonemptyX : Nonempty X] [nonemptyι : Nonempty ι]
  (w r p : ℕ)
  δ : ℝ
  /-- The outputs of the entries of S-box `i` that the attacker has asked for. -/
  asked : ℕ → Finset X
  /-- A permutation that contains those entries. -/
  Q : ℕ → Perm X
  t : ι → Tw
  (x y : ι → Fin w → X)
  card_asked_le : ∀ i, #(asked i) ≤ p
  plaintexts_distinct : Injective fun ℓ => (t ℓ, x ℓ)
  ciphertexts_distinct : Injective fun ℓ => (t ℓ, y ℓ)
  one_le_w : 1 ≤ w
  one_le_r : 1 ≤ r
  one_div_card_le : 1 / Fintype.card X ≤ δ
  few_queries : (r + 1) ^ 2 * w * (w * (p + w * Fintype.card ι) * δ) ≤ 1 / 4

namespace Setting

attribute [instance] fintypeX fintypeTw fintypeι decEqX decEqTw decEqι nonemptyX nonemptyι

variable (τ : Setting)

abbrev State : Type := Fin τ.w → τ.X
abbrev Layers : Type := ℕ → Layer τ.Tw τ.X τ.w
abbrev SBoxes : Type := ℕ → Perm τ.X

/-! ## The parameters -/

def N : ℕ := Fintype.card τ.X
def q : ℕ := Fintype.card τ.ι

/-- A bound on the probability that a query collides in a round. -/
def ε : ℝ := τ.w * (τ.p + τ.w * τ.q) * τ.δ

/-- After a round without a collision, no state has probability above `θ`. -/
def θ : ℝ := 1 / ((1 - τ.ε) * τ.N ^ τ.w)

theorem N_pos : (0 : ℝ) < τ.N := Nat.cast_pos.2 Fintype.card_pos
theorem one_le_q : 1 ≤ τ.q := Fintype.card_pos
theorem one_div_N_le : 1 / τ.N ≤ τ.δ := τ.one_div_card_le
theorem δ_pos : 0 < τ.δ := (one_div_pos.2 τ.N_pos).trans_le τ.one_div_N_le
theorem ε_nonneg : 0 ≤ τ.ε := mul_nonneg (by positivity) τ.δ_pos.le
theorem ε_small : (τ.r + 1) ^ 2 * τ.w * τ.ε ≤ 1 / 4 := τ.few_queries

theorem sq_mul_ε_le : (τ.r + 1) ^ 2 * τ.ε ≤ 1 / 4 :=
  le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) (Nat.one_le_cast.2 τ.one_le_w)) τ.ε_nonneg)
    τ.ε_small

theorem ε_le : τ.ε ≤ 1 / 16 := by
  have r : (1 : ℝ) ≤ τ.r := Nat.one_le_cast.2 τ.one_le_r
  have : 2 ^ 2 * τ.ε ≤ (τ.r + 1) ^ 2 * τ.ε := mul_le_mul_of_nonneg_right (by gcongr; linarith) τ.ε_nonneg
  linarith [τ.sq_mul_ε_le]

theorem one_sub_ε_pos : 0 < 1 - τ.ε := by linarith [τ.ε_le]
theorem θ_pos : 0 < τ.θ := one_div_pos.2 (mul_pos τ.one_sub_ε_pos (pow_pos τ.N_pos _))

/-- Equation (6.1). -/
theorem load_le : τ.w * (τ.p + τ.w * τ.q) / τ.N ≤ τ.ε := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left τ.one_div_N_le (by positivity)

theorem card_state : (Fintype.card τ.State : ℝ) = τ.N ^ τ.w := by simp [N]

/-- If an S-box has `k` times as many entries as the transcript can use, all but a fraction `k ε` of the states are fresh. -/
theorem le_freshCount {K : Finset τ.X} (k : ℕ) (h : #K + τ.w ≤ k * (τ.p + τ.w * τ.q)) :
    (1 - k * τ.ε) * τ.N ^ τ.w ≤ freshCount K τ.w := by
  have rare := pr_unif_not_fresh_le (w := τ.w) K
  rw [Law.pr_not, pr_unif, card_state] at rare
  have h : (#K + τ.w : ℝ) ≤ k * (τ.p + τ.w * τ.q) := by exact_mod_cast h
  have load : τ.w * (#K + τ.w : ℝ) / τ.N ≤ k * τ.ε := calc
    _ ≤ τ.w * (k * (τ.p + τ.w * τ.q) : ℝ) / τ.N := by gcongr
    _ = k * (τ.w * (τ.p + τ.w * τ.q) / τ.N : ℝ) := by ring
    _ ≤ k * τ.ε := mul_le_mul_of_nonneg_left τ.load_le (Nat.cast_nonneg _)
  rw [← le_div_iff₀ (pow_pos τ.N_pos _)]
  exact sub_le_comm.1 (rare.trans load)

/-- The preimage of a fresh output takes each value with probability at most `θ`. -/
theorem ex_le_of_fresh {K : Finset τ.X} (room : #K + τ.w ≤ τ.p + τ.w * τ.q) {v : τ.State} (hv : Fresh K v) (σ : Perm τ.X)
    {φ : τ.State → ℝ} (nonneg : ∀ u, 0 ≤ φ u) : ((extension K σ).ex fun π => φ (π.symm ∘ v)) ≤ τ.θ * ∑ u, φ u := by
  rw [θ, one_div_mul_eq_div, le_div_iff₀' (mul_pos τ.one_sub_ε_pos (pow_pos τ.N_pos _))]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Law.ex_nonneg _ _ fun _ => nonneg _)) (hv.freshCount_mul_ex_le σ nonneg)
  simpa using τ.le_freshCount 1 (by simpa using room)

/-! ## Running the network -/

/-- The first `i` rounds: the map from the plaintext to the output of the S-boxes of round `i`. -/
def upTo (T : τ.Layers) (S : τ.SBoxes) (t : τ.Tw) : ℕ → Perm τ.State
  | 0 => 1
  | i + 1 => blockwise (S (i + 1)) * T i t * upTo T S t i

/-- The state v_ℓ^i that leaves the S-boxes of round `i` when the plaintext of query `ℓ` is encrypted. -/
def output (T : τ.Layers) (S : τ.SBoxes) (ℓ : τ.ι) (i : ℕ) : τ.State := τ.upTo T S (τ.t ℓ) i (τ.x ℓ)

/-- The network maps the plaintext of query `ℓ` to its ciphertext. -/
def Joins (T : τ.Layers) (S : τ.SBoxes) (ℓ : τ.ι) : Prop := T τ.r (τ.t ℓ) (τ.output T S ℓ τ.r) = τ.y ℓ

/-- The outputs of S-box `i` that are used by the attacker or by the queries in `A`. -/
def used (T : τ.Layers) (S : τ.SBoxes) (A : Finset τ.ι) (i : ℕ) : Finset τ.X :=
  τ.asked i ∪ A.biUnion fun ℓ => blocks (τ.output T S ℓ i)

/-- The probability that an ideal cipher agrees with the queries in `A`. -/
def ideal (A : Finset τ.ι) : ℝ := (unif (Tweakable τ.Tw τ.State)).pr fun E => ∀ ℓ ∈ A, E (τ.t ℓ) (τ.x ℓ) = τ.y ℓ

/-! ## Random S-boxes and layers -/

/-- `S'` has the same entries as `S` at the outputs `K i`, in every round. -/
def Agree (K : ℕ → Finset τ.X) (S S' : τ.SBoxes) : Prop := ∀ i ∈ Icc 1 τ.r, AgreeOn (K i) (S i) (S' i)

/-- Keep the entries of `S` at the outputs `K i`, and fill in the rest at random. -/
def fill (K : ℕ → Finset τ.X) (S : τ.SBoxes) : Law τ.SBoxes := independent (Icc 1 τ.r) fun i => extension (K i) (S i)

/-- Uniform S-boxes that contain the attacker's entries. -/
def sboxes : Law τ.SBoxes := τ.fill τ.asked τ.Q

/-- A uniform state for each query and round, from which a backward run may start again. -/
def restarts : Law (τ.ι × ℕ → τ.State) := independent (univ ×ˢ Icc 1 τ.r) fun _ => unif τ.State

/-- The conditions (Forward) and (Backward). -/
structure Admits (layers : Law τ.Layers) : Prop where
  forward : ∀ i < τ.r, UniversalGiven τ.δ layers (fun T => T i) fun T (k : {k // k < i}) => T k
  backward : ∀ i ∈ Icc 1 τ.r, UniversalGiven τ.δ layers (fun T t => (T i t).symm) fun T (k : {k // k + 1 < i ∨ i < k}) => T k

/-! ## Basic facts -/

variable {τ} {T T' : τ.Layers} {S S' S'' : τ.SBoxes} {K K' : ℕ → Finset τ.X} {A A' : Finset τ.ι} {ℓ : τ.ι} {i : ℕ}

theorem output_succ : τ.output T S ℓ (i + 1) = S (i + 1) ∘ T i (τ.t ℓ) (τ.output T S ℓ i) := rfl

theorem upTo_congr (hT : ∀ k < i, T' k = T k) (hS : ∀ k < i, S' (k + 1) = S (k + 1)) (t : τ.Tw) :
    τ.upTo T' S' t i = τ.upTo T S t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [upTo, upTo, ih (fun k hk => hT k (by omega)) fun k hk => hS k (by omega), hT i (by omega), hS i (by omega)]

theorem output_congr (hT : ∀ k < i, T' k = T k) (hS : ∀ k < i, S' (k + 1) = S (k + 1)) (ℓ : τ.ι) :
    τ.output T' S' ℓ i = τ.output T S ℓ i := by rw [output, output, upTo_congr hT hS]

/-- Different queries never have the same tweak and the same state. -/
theorem output_distinct (T : τ.Layers) (S : τ.SBoxes) (i : ℕ) : Injective fun ℓ => (τ.t ℓ, τ.output T S ℓ i) := by
  intro ℓ ℓ' e
  obtain ⟨tweak, state⟩ := Prod.mk.inj e
  rw [output, output, tweak] at state
  exact τ.plaintexts_distinct (Prod.ext tweak (Equiv.injective _ state))

theorem mem_used {b : τ.X} : b ∈ τ.used T S A i ↔ b ∈ τ.asked i ∨ ∃ ℓ ∈ A, ∃ a, τ.output T S ℓ i a = b := by simp [used]

theorem asked_subset_used : τ.asked i ⊆ τ.used T S A i := subset_union_left

theorem output_mem_used (h : ℓ ∈ A) (a : Fin τ.w) : τ.output T S ℓ i a ∈ τ.used T S A i := mem_used.2 (.inr ⟨ℓ, h, a, rfl⟩)

theorem used_mono (h : A ⊆ A') : τ.used T S A i ⊆ τ.used T S A' i :=
  union_subset_union_right (biUnion_subset_biUnion_of_subset_left _ h)

theorem card_biUnion_blocks_le (A : Finset τ.ι) (v : τ.ι → τ.State) : #(A.biUnion fun ℓ => blocks (v ℓ)) ≤ τ.w * #A :=
  (card_biUnion_le_card_mul _ _ _ fun ℓ _ => card_blocks_le (v ℓ)).trans_eq (mul_comm ..)

theorem card_used_le : #(τ.used T S A i) ≤ τ.p + τ.w * #A :=
  (card_union_le _ _).trans (add_le_add (τ.card_asked_le i) (card_biUnion_blocks_le A _))

namespace Agree

theorem refl (K : ℕ → Finset τ.X) (S : τ.SBoxes) : τ.Agree K S S := fun _ _ => Set.eqOn_refl _ _
theorem symm (h : τ.Agree K S S') : τ.Agree K S' S := fun i hi => (h i hi).symm
theorem trans (h : τ.Agree K S S') (h' : τ.Agree K S' S'') : τ.Agree K S S'' := fun i hi => (h' i hi).trans (h i hi)
theorem anti (h : τ.Agree K' S S') (sub : ∀ i ∈ Icc 1 τ.r, K i ⊆ K' i) : τ.Agree K S S' := fun i hi => (h i hi).mono (sub i hi)

/-- A query follows the same path as long as the entries that it uses are kept. -/
theorem output_eq {B : ℕ → Finset τ.ι} (h : τ.Agree (fun i => τ.used T S (B i) i) S S') (nested : ∀ i, B (i + 1) ⊆ B i)
    (hi : i ≤ τ.r) (hℓ : ℓ ∈ B i) : τ.output T S' ℓ i = τ.output T S ℓ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [output_succ, ih (by omega) (nested i hℓ)]
    exact funext fun a => (h (i + 1) (mem_Icc.2 ⟨by omega, hi⟩)).apply_eq (output_mem_used (i := i + 1) hℓ a)

end Agree

theorem agree_of_mem_fill (h : S' ∈ (τ.fill K S).support) : τ.Agree K S S' := fun _ hi =>
  mem_support_extension.1 (mem_support_of_mem_independent h hi)

/-- Sample S-boxes with the entries `K`, conditioned on `E`. If the entries `K' S'` can be found one after another, and they decide
`E`, then all other entries may be sampled again. -/
theorem ex_fill_fill {E : τ.SBoxes → Prop} (pos : 0 < (τ.fill K S).pr E) {K' : τ.SBoxes → ℕ → Finset τ.X}
    (found : ∀ S' S'', τ.Agree (K' S') S' S'' → ∀ i ∈ Icc 1 τ.r, K' S'' i = K' S' i)
    (decided : ∀ S' S'', τ.Agree (K' S') S' S'' → τ.Agree K S S' ∧ E S' → τ.Agree K S S'' ∧ E S'') (φ : τ.SBoxes → ℝ) :
    (((τ.fill K S).cond E).ex fun S' => (τ.fill (K' S') S').ex φ) = ((τ.fill K S).cond E).ex φ := by
  let uniform : Law τ.SBoxes := independent (Icc 1 τ.r) fun _ => unif _
  have fill_eq (K S) : τ.fill K S = uniform.cond (τ.Agree K S) :=
    (independent_cond (E := fun i => AgreeOn (K i) (S i)) fun i _ => pr_agreeOn_pos _ _).symm
  have agree_pos : 0 < uniform.pr (τ.Agree K S) :=
    (prod_pos fun i _ => pr_agreeOn_pos (K i) (S i)).trans_eq (pr_independent_forall fun i => AgreeOn (K i) (S i)).symm
  have both : 0 < uniform.pr fun S' => τ.Agree K S S' ∧ E S' := by
    rw [← Law.pr_mul_pr_cond, ← fill_eq]
    exact mul_pos agree_pos pos
  simp only [fill_eq, Law.cond_cond both]
  exact ex_resample (Alike := fun S' => τ.Agree (K' S') S')
    ⟨fun _ => .refl _ _, fun h => h.symm.anti fun i hi => (found _ _ h i hi).le,
      fun h h' => h.trans (h'.anti fun i hi => (found _ _ h i hi).ge)⟩ both decided φ

end Setting
end TweakableRounds
