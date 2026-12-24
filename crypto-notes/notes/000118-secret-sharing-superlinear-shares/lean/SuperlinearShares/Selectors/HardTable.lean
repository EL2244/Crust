import SuperlinearShares.Dependence.RandomTable
import SuperlinearShares.Selectors.Staircase

/-!
# Steep steps all the way down

The two halves meet here (Lemmas 10.11 and 10.12). In most configurations a random table forces dependence, while
short shares would be weakly dependent in most configurations. So the shares are long.

A table is made by tossing one coin for each *key*, where every subset of `Y` has a key. The paper's two cases are
that the key is the set itself, and that it is the sum of the set.
-/

noncomputable section

namespace SuperlinearShares

open Finset Party Real
open scoped BigOperators

variable {m d : ℕ} {γ κ : ℝ} {β P K ι : Type}

/-- Given `W`, the advantage of each coalition of the selected size is `γ / 2` above a threshold if the table `f`
accepts it, and `γ / 2` below if not. The proof uses nothing else about a scheme. -/
def Scheme.FollowsTable (σ : Scheme (Party m (2 * m)) Bool) (W : σ.Ω → β) (d : ℕ) (f : Finset (Fin (2 * m)) → Bool)
    (γ : ℝ) : Prop :=
  ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∀ (a b : Fin m) Z, #Z = (a + b).val + d →
    γ / 2 ≤ sign (f Z) * (advantage σ.law σ.secret (fun ω => (σ.view (coalition a b Z) ω, W ω)) - τ)

/-- Every scheme that follows the table `f` has shares of total entropy at least `Λ`. -/
def HardTable (d : ℕ) (f : Finset (Fin (2 * m)) → Bool) (γ Λ : ℝ) : Prop :=
  ∀ (σ : Scheme (Party m (2 * m)) Bool) {β : Type} (W : σ.Ω → β), σ.FollowsTable W d f γ → Λ ≤ ∑ v, σ.shareEntropy v

/-! ## The entries that a configuration selects -/

namespace Configuration

variable (Ξ : Configuration m) (s : Finset (Fin m))

/-- The revealed set `Z₀`, together with the parties in the seats `s`. -/
def entry : Finset (Fin (2 * m)) := (s.image seat ∪ firstPlaces (Ξ.1 + Ξ.2.1).val).image Ξ.2.2

theorem disjoint_seats (r : Fin m) : Disjoint (s.image seat) (firstPlaces r.val) := by
  simp [disjoint_left, le_seat]

theorem card_entry : #(Ξ.entry s) = (Ξ.1 + Ξ.2.1).val + #s := by
  rw [entry, card_image_of_injective _ Ξ.2.2.injective, card_union_of_disjoint (disjoint_seats s _),
    card_image_of_injective _ seat_injective, card_firstPlaces (by have := (Ξ.1 + Ξ.2.1).isLt; omega), add_comm]

theorem entry_injective : Ξ.entry.Injective := fun s s' h => image_injective seat_injective <| by
  rw [← union_sdiff_cancel_right (disjoint_seats s (Ξ.1 + Ξ.2.1)), image_injective Ξ.2.2.injective h,
    union_sdiff_cancel_right (disjoint_seats s' _)]

theorem coalition_entry : coalition Ξ.1 Ξ.2.1 (Ξ.entry s) = s.image Ξ.party ∪ Ξ.revealed := by
  simp only [coalition, entry, revealed, image_union, union_assoc, image_image]
  rfl

end Configuration

variable {T M U : Type}

/-- The seats of the coalition `i`, when the blocks are seated by `φ`. -/
def seats (φ : T × U ↪ Fin m) {J : Finset T} (i : J → U) : Finset (Fin m) := univ.image fun t : J => φ (t, i t)

theorem card_seats (φ : T × U ↪ Fin m) {J : Finset T} (i : J → U) : #(seats φ i) = #J := by
  rw [seats, card_image_of_injective _ fun _ _ h => Subtype.ext (congrArg Prod.fst (φ.injective h)), card_univ,
    Fintype.card_coe]

theorem seats_injective (φ : T × U ↪ Fin m) (J : Finset T) : (seats φ (J := J)).Injective := fun i i' h => by
  funext t
  obtain ⟨t', -, same⟩ := mem_image.1 (h ▸ mem_image_of_mem _ (mem_univ t) : φ (t, i t) ∈ seats φ i')
  obtain ⟨block, name⟩ := Prod.mk.inj (φ.injective same)
  rw [← name, Subtype.ext block]

variable [Fintype T]

/-- Equation (9.1): total correlation is an average under conditioning. -/
theorem Scheme.ex_totalCorrelation_cond [DecidableEq P] (σ : Scheme P K) (W : σ.Ω → β) (c : T → P) (A : Finset P) :
    ((σ.law.map fun ω => (σ.view A ω, W ω)).ex fun w =>
      totalCorrelation (σ.law.cond fun ω => (σ.view A ω, W ω) = w) fun t => σ.share (c t)) =
      (σ.entropyGiven W).dependence c A := by
  simp only [totalCorrelation, Law.ex_sub, Law.ex_sum, Polymatroid.dependence, cond_entropyGiven,
    ← σ.law.condEntropy_eq_ex _ fun ω => (σ.view A ω, W ω)]
  have := σ.law.entropy_map_congr (fun ω => (fun t => σ.share (c t) ω, σ.view A ω, W ω))
    (fun ω => (σ.view (univ.image c ∪ A) ω, W ω)) fun ω _ ω' _ => by
      simp only [Prod.mk.injEq, view_eq_iff]
      simp [funext_iff, or_imp, forall_and, and_assoc]
  simp only [entropyGiven, Law.condEntropy, this]
  ring

variable [DecidableEq T] [Fintype U] [Nonempty U] [NeZero m]

/-- The part of the table `f` that the blocks of the configuration `Ξ` look at. -/
def Configuration.table (Ξ : Configuration m) (D : Design T M d) (φ : T × U ↪ Fin m)
    (f : Finset (Fin (2 * m)) → Bool) : Table D U := fun _ i => f (Ξ.entry (seats φ i))

/-- **Lemma 10.12.** A table that forces dependence `κ` in half of the configurations is hard. -/
theorem hardTable_of_forcesDependence (D : Design T M d) (φ : T × U ↪ Fin m) (f : Finset (Fin (2 * m)) → Bool)
    (hκ : 0 ≤ κ) (often : ((unif (Configuration m)).pr fun Ξ => ¬ForcesDependence (Ξ.table D φ f) γ κ) ≤ 1 / 2) :
    HardTable d f γ (κ / 2 * m ^ 2 / Fintype.card T ^ 2) := by
  classical
  rintro σ β W ⟨τ, hτ, follows⟩
  let dep (Ξ : Configuration m) : ℝ := (σ.law.map fun ω => (σ.view Ξ.revealed ω, W ω)).ex fun w =>
    dependence (σ.law.cond fun ω => (σ.view Ξ.revealed ω, W ω) = w) fun t x => σ.share (Ξ.party (φ (t, x)))
  -- The table makes the shares dependent.
  have forced (Ξ : Configuration m) : (if ¬ForcesDependence (Ξ.table D φ f) γ κ then 0 else κ) ≤ dep Ξ := by
    by_cases forces : ForcesDependence (Ξ.table D φ f) γ κ
    · rw [ite_eq_right (not_not.2 @forces)]
      refine forces σ.law σ.secret _ (fun ω => (σ.view Ξ.revealed ω, W ω)) τ hτ fun k i => ?_
      refine (follows Ξ.1 Ξ.2.1 (Ξ.entry (seats φ i)) (by rw [Ξ.card_entry, card_seats, D.card_blocks])).trans_eq ?_
      refine congrArg (fun adv => _ * (adv - τ)) (advantage_congr _ _ _ _ fun ω ω' => ?_)
      simp only [Prod.mk.injEq, σ.view_eq_iff, Ξ.coalition_entry, forall_mem_union, seats, forall_mem_image, and_assoc]
      simp [funext_iff, chosenShares]
    · rw [ite_eq_left forces]
      exact Law.ex_nonneg _ _ fun _ => dependence_nonneg _ _
  have lower : κ / 2 ≤ 𝔼 Ξ : Configuration m, dep Ξ := by
    refine le_trans ?_ (expect_le_expect fun Ξ _ => forced Ξ)
    rw [expect_eq_ex_unif, Law.ex_ite]
    linarith [mul_le_mul_of_nonneg_right often hκ]
  -- Short shares would not be.
  have upper : 𝔼 Ξ : Configuration m, dep Ξ ≤ Fintype.card T ^ 2 * (∑ v, σ.shareEntropy v) / m ^ 2 := by
    simp only [dep, dependence, ex_expect, σ.ex_totalCorrelation_cond]
    rw [expect_comm]
    refine expect_le univ_nonempty fun i _ => ((σ.entropyGiven W).ex_dependence_le (x := fun t => φ (t, i t))
      fun _ _ h => congrArg Prod.fst (φ.injective h)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum fun v _ => σ.cond_le_shareEntropy W v ∅) (sq_nonneg _)) (sq_nonneg _)
  refine div_le_of_le_mul₀ (sq_nonneg _) (sum_nonneg fun _ _ => Law.entropy_nonneg _) ?_
  linarith [(le_div_iff₀ (pow_pos (Nat.cast_pos.2 (NeZero.pos m)) 2)).1 (lower.trans upper)]

/-- Two different entries of a random configuration have the same key with probability at most `ρ`. -/
def CollidesAtMost (key : Finset (Fin (2 * m)) → K) (ρ : ℝ) : Prop :=
  ∀ s s', s ≠ s' → ((unif (Configuration m)).pr fun Ξ => key (Ξ.entry s) = key (Ξ.entry s')) ≤ ρ

/-- **Lemma 10.11.** If keys rarely collide, then some way to toss the coins forces dependence in half of the
configurations. The same coins serve several accuracies `η j` at once. -/
theorem exists_coins [Fintype M] [DecidableEq M] [Nonempty M] [Finite K] (D : Design T M d) (φ : T × U ↪ Fin m)
    (s : Finset ι) {η : ι → ℝ} {ρ : ℝ} (h : ∀ j ∈ s, Proportions (η j) (Fintype.card M) (Fintype.card U ^ d))
    (small : ∑ j ∈ s, η j ≤ 1 / 4) {key : Finset (Fin (2 * m)) → K}
    (collides : CollidesAtMost key ρ) (hρ : 0 ≤ ρ) (rare : Fintype.card M * (Fintype.card U ^ d) ^ 2 * ρ ≤ 1 / 4) :
    ∃ coins : K → Bool, ∀ j ∈ s, ((unif (Configuration m)).pr fun Ξ => ¬ForcesDependence (Ξ.table D φ (coins ∘ key))
      (16 * η j) (η j * (η j * log (Fintype.card U ^ d) / 64))) ≤ 1 / 2 := by
  let Fails (coins : K → Bool) (Ξ : Configuration m) : Prop := ∃ j ∈ s,
    ¬ForcesDependence (Ξ.table D φ (coins ∘ key)) (16 * η j) (η j * (η j * log (Fintype.card U ^ d) / 64))
  let Collision (Ξ : Configuration m) : Prop :=
    ∃ (k : M) (i i' : D.blocks k → U), i ≠ i' ∧ key (Ξ.entry (seats φ i)) = key (Ξ.entry (seats φ i'))
  have unlikely : (unif (Configuration m)).pr Collision ≤ Fintype.card M * ((Fintype.card U ^ d) ^ 2 * ρ) := by
    refine Law.pr_exists_le_card_mul_const _ fun k => le_trans (Law.pr_exists_le_card_mul_const _ fun i =>
      Law.pr_exists_le_card_mul_const (p := ρ) _ fun i' => ?_) ?_
    · by_cases same : i = i'
      · simpa [same] using hρ
      · exact (Law.pr_mono _ fun _ => And.right).trans (collides _ _ ((seats_injective φ _).ne same))
    · rw [Fintype.card_fun, Fintype.card_coe, D.card_blocks, Nat.cast_pow, sq, mul_assoc]
  -- Without a collision, the entries in each set of the design are independent coin tosses.
  have tosses (Ξ : Configuration m) (none : ¬Collision Ξ) : ((unif (K → Bool)).pr (Fails · Ξ)) ≤ 1 / 4 := by
    refine ((Law.pr_exists_mem_le _ s _).trans (sum_le_sum fun j hj => ?_)).trans small
    refine random_table_forces_dependence (h j hj) (law fun coins : K → Bool => Ξ.table D φ (coins ∘ key)) fun k => ?_
    rw [law, unif_fun, unif_fun]
    exact Law.pi_map_comp (fun _ : K => unif Bool) (e := fun i : D.blocks k → U => key (Ξ.entry (seats φ i)))
      fun i i' same => by_contra fun ne => none ⟨k, i, i', ne, same⟩
  have average := (unif (Configuration m)).ex_le_add_pr (by norm_num) (fun _ => Law.pr_le_one _ _) tosses
  obtain ⟨coins, typical⟩ := (unif (K → Bool)).exists_le_ex fun coins => (unif (Configuration m)).pr (Fails coins)
  exact ⟨coins, fun j hj => (Law.pr_mono (E' := Fails coins) _ fun _ bad => ⟨j, hj, bad⟩).trans <|
    (typical.trans_eq (Law.ex_comm _ _ _)).trans (average.trans (by linarith))⟩

/-- **There is a hard table.** It uses `48ℓ` blocks of `u` parties, and `4 ^ ℓ` sets of `12ℓ` blocks. One table is
hard for several gaps at once. -/
theorem exists_hardTable [Finite K] {ℓ u : ℕ} {ρ : ℝ} (hℓ : 0 < ℓ) (hu : 0 < u) (fits : 48 * ℓ * u ≤ m)
    (s : Finset ι) {gap : ι → ℝ} (h : ∀ j ∈ s, Proportions (gap j / 16) (4 ^ ℓ) (u ^ (12 * ℓ)))
    (small : ∑ j ∈ s, gap j ≤ 4) {key : Finset (Fin (2 * m)) → K}
    (collides : CollidesAtMost key ρ) (hρ : 0 ≤ ρ) (rare : 4 ^ ℓ * (u ^ (12 * ℓ)) ^ 2 * ρ ≤ 1 / 4) :
    ∃ coins : K → Bool, ∀ j ∈ s,
      HardTable (12 * ℓ) (coins ∘ key) (gap j) (gap j ^ 2 * (m ^ 2 * log u / ℓ) / 6291456) := by
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero (4 ^ ℓ) := ⟨by positivity⟩
  obtain ⟨D⟩ := exists_design ℓ
  obtain ⟨φ⟩ : Nonempty ((Fin (12 * ℓ) × Fin 4) × Fin u ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_prod, Fintype.card_fin]; linarith)
  obtain ⟨coins, often⟩ := exists_coins D φ s (η := fun j => gap j / 16) (by simpa using h)
    (by rw [← sum_div]; linarith) collides hρ (by simpa using rare)
  refine ⟨coins, fun j hj σ _ W follows => ?_⟩
  replace often := often j hj
  rw [mul_div_cancel₀ (gap j) (by norm_num), Fintype.card_fin] at often
  refine le_trans (le_of_eq ?_) (hardTable_of_forcesDependence D φ _
    (mul_nonneg (h j hj).pos.le (by linarith [(h j hj).large])) often σ W follows)
  have : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  simp only [log_pow, Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp
  ring

end SuperlinearShares
