import Shared.ProofSystems.Communication.Newman
import SemiHonest.Deterministic.Step
import SemiHonest.Deterministic.Repetition
import SemiHonest.Deterministic.Kernel

/-!
# Removing the oracle

Repeating the step cuts up the whole table with public coins (Proposition 8.17). As in Newman's theorem, a short list of outcomes
of the coins does as well, and Alice can announce an index into that list. This gives Theorem 8.2, here for any two sets of at
most `2 ^ n` inputs.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset

/-- The hypotheses of Theorem 8.2: `k` queries, and errors `1 / K` against `k²K` queries. -/
structure Computes {X Y OA OB : Type} (P : Protocol X Y OA OB) (dom : Set (X × Y)) (fA : X → Y → OA) (fB : X → Y → OB)
    (k : ℕ) (K : ℝ) : Prop where
  one_le : 1 ≤ k
  few : P.QueriesAtMost k
  correct : P.Correct dom fA fB (1 / K)
  privacy : P.Private dom fA fB ⌊k ^ 2 * K⌋₊ (1 / K)

/-- Each input can be written with `n` bits. -/
structure Fits (X Y : Type) (n : ℕ) : Prop where
  finite : Finite X ∧ Finite Y
  nonempty : Nonempty X ∧ Nonempty Y
  one_le : 1 ≤ n
  left : Nat.card X ≤ 2 ^ n
  right : Nat.card Y ≤ 2 ^ n

variable {X Y O : Type} {dom : Set (X × Y)} {f : X → Y → O} {n R : ℕ} {δ : ℝ}

theorem Fits.card_pairs (h : Fits X Y n) (s : Finset ((X × Y) × X × Y)) : (#s : ℝ) ≤ 2 ^ (4 * n) := by
  obtain ⟨⟨_, _⟩, -, -, hX, hY⟩ := h
  norm_cast
  calc #s ≤ Nat.card ((X × Y) × X × Y) := (Nat.card_eq_finsetCard s).ge.trans (Finite.card_subtype_le _)
    _ ≤ 2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n) := by simp only [Nat.card_prod]; gcongr
    _ = 2 ^ (4 * n) := by ring

theorem le_base (hn : 1 ≤ n) (hR : 0 < R) (pos : 0 < δ) (lt : δ < 1) : (1 : ℝ) ≤ n * R ∧ 2 * (n * R) ≤ 2 * n * R / δ := by
  have : (1 : ℝ) ≤ n * R := by exact_mod_cast Nat.mul_le_mul hn hR
  exact ⟨this, (le_div_iff₀ pos).2 (by nlinarith)⟩

/-- **Proposition 8.17.** A protocol with an oracle leads to a way of cutting up the table at random, with `O(nR²)` bits. -/
theorem exists_public_coin : ∃ C : ℕ, ∀ {X Y O : Type} {P : Protocol X Y O O} {dom f} {n k : ℕ} {δ K : ℝ},
    Fits X Y n → 0 < δ → δ < 1 → (2 * n * P.messages / δ) ^ C ≤ K → Computes P dom f f k K →
    ∃ μ, CutsUp dom f (30000 * (n * P.messages ^ 2)) δ μ := by
  obtain ⟨C, step⟩ := exists_step
  refine ⟨15 * C, fun {X Y O P dom f n k δ K} fits pos lt large h => ?_⟩
  obtain ⟨_, _⟩ := fits.finite
  obtain ⟨_, _⟩ := fits.nonempty
  have := Fintype.ofFinite (X × Y)
  have : Nonempty O := ⟨f (Classical.arbitrary X) (Classical.arbitrary Y)⟩
  have n_pos := fits.one_le
  have R_pos := P.messages_pos
  obtain ⟨one, base⟩ := le_base n_pos R_pos pos lt
  -- Every `m` steps halve the count of pairs, so `ℓ` steps are enough.
  obtain ⟨m, hm⟩ : ∃ m, m = 1000 * (P.messages + 1) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = m * (4 * n + 1) := ⟨_, rfl⟩
  have ℓ_le : ℓ ≤ 10000 * (n * P.messages) := by rw [hℓ, hm]; nlinarith only [n_pos, R_pos]
  have ℓ_pos : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (hℓ ▸ Nat.mul_pos (by omega) (by omega))
  have m_pos : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (by omega)
  have τ_le : (1 / m : ℝ) ≤ 1 := div_le_self zero_le_one m_pos
  have halves : (1 - 1 / m : ℝ) ^ m ≤ 1 / 2 := (Real.one_sub_div_pow_le_exp_neg m_pos).trans Real.exp_neg_one_lt_half.le
  have enough : (2 * n * P.messages / (δ / ℓ)) ^ C ≤ K := by
    rw [pow_mul] at large
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ C) large
    have : (ℓ : ℝ) ≤ 10000 * (n * P.messages) := by exact_mod_cast ℓ_le
    rw [div_div_eq_mul_div, mul_div_right_comm]
    generalize 2 * n * P.messages / δ = B at base
    have two : 2 ≤ B := by linarith
    calc B * ℓ ≤ B * (2 ^ 13 * B) := by gcongr; linarith
      _ ≤ B * (B ^ 13 * B) := by gcongr
      _ = B ^ 15 := by ring
  have none_left : #(conflicts f dom.toFinset) * (1 - 1 / m : ℝ) ^ ℓ < 1 := by
    have := sub_nonneg.2 τ_le
    grw [hℓ, pow_mul (1 - _), fits.card_pairs, halves, pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have step := step P n_pos h.one_le fits.left fits.right (by positivity) ((div_lt_one (by linarith)).2 (by linarith)) enough
    h.few h.correct h.privacy
  obtain ⟨μ, cuts⟩ := exists_cutsUp (dom := dom) (bits := P.messages + 2) (δ := δ / ℓ) τ_le (by positivity)
    (by rw [hm]; push_cast; exact step) ℓ dom.toFinset (by simp) none_left
  rw [Set.coe_toFinset, mul_div_cancel₀ _ (by linarith)] at cuts
  exact ⟨μ, fun T mem => (cuts.cost T mem).trans
    ((Nat.mul_le_mul ℓ_le (by omega : P.messages + 2 ≤ 3 * P.messages)).trans_eq (by ring)), cuts.computes, cuts.separates⟩

/-- The two cells are adjacent, and the tree separates them. -/
def Leaks (dom : Set (X × Y)) (f : X → Y → O) (p : (X × Y) × X × Y) (T : Tree X Y O) : Prop :=
  (∃ i, Adjacent dom f i p.1 p.2) ∧ Separates T p.1 p.2

theorem CutsUp.pr_leaks_le {μ : Law (Tree X Y O)} {c : ℕ} (cuts : CutsUp dom f c δ μ) (nonneg : 0 ≤ δ) (p : (X × Y) × X × Y) :
    μ.pr (Leaks dom f p) ≤ δ := by
  by_cases h : ∃ i, Adjacent dom f i p.1 p.2
  · exact (μ.pr_mono fun _ => And.right).trans (cuts.separates _ _ _ h.choose_spec)
  · exact (μ.pr_eq_zero fun _ leaks => h leaks.1).trans_le nonneg

/-- Newman's argument. If `δ ≥ 2⁻ʲ`, then `O(n + j)` bits from Alice can replace the public coins. -/
theorem CutsUp.exists_protocol {μ : Law (Tree X Y O)} {c j : ℕ} (cuts : CutsUp dom f c δ μ) (fits : Fits X Y n)
    (fine : 1 ≤ δ * 2 ^ j) : ∃ Q : Protocol X Y O O, Q.NoOracle ∧ Q.Correct dom f f 0 ∧ Q.Private dom f f 0 (2 * δ) ∧
      Q.SendsAtMost (2 * (n + 2 * j + 1 + c) + 1 : ℕ) := by
  obtain ⟨_, _⟩ := fits.finite
  obtain ⟨_, _⟩ := fits.nonempty
  have := Fintype.ofFinite (X × Y)
  have pos : 0 < δ := pos_of_mul_pos_left (one_pos.trans_le fine) (by positivity)
  obtain ⟨T, mem, typical⟩ := Communication.exists_short_list μ _ (2 ^ (n + 2 * j + 1)) (cuts.pr_leaks_le pos.le) pos.le <|
    calc Real.log (Fintype.card ((X × Y) × X × Y)) ≤ Real.log (2 ^ (4 * n)) :=
          Real.log_le_log (by positivity) (fits.card_pairs univ)
      _ = 4 * n * Real.log 2 := by simp
      _ ≤ 4 * n := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
      _ < 4 * 2 ^ n := by gcongr; exact mod_cast Nat.lt_two_pow_self
      _ ≤ 4 * 2 ^ n * (δ * 2 ^ j) ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ fine)
      _ = _ := by push_cast; ring
  refine exists_of_trees T (fun j => cuts.cost _ (mem j)) (fun j => cuts.computes _ (mem j)) fun i e e' adjacent => ?_
  grw [two_mul δ, ← typical (e, e')]
  exact Law.pr_mono _ fun _ separates => ⟨⟨i, adjacent⟩, separates⟩

/-- The conclusion of Theorem 8.2, with `j` in place of `log (1 / δ)`. -/
def Removable {OA OB : Type} (C n : ℕ) (dom : Set (X × Y)) (fA : X → Y → OA) (fB : X → Y → OB) : Prop :=
  ∀ (P : Protocol X Y OA OB) (k j : ℕ) (δ K : ℝ), 0 < δ → δ < 1 → 1 ≤ δ * 2 ^ j → (2 * n * P.messages / δ) ^ C ≤ K →
    Computes P dom fA fB k K → ∃ Q : Protocol X Y OA OB, Q.NoOracle ∧ Q.Correct dom fA fB 0 ∧ Q.Private dom fA fB 0 δ ∧
      Q.SendsAtMost (70000 * (n * P.messages ^ 2) + 4 * j : ℕ)

theorem _root_.SemiHonest.Protocol.SendsAtMost.mono {OA OB : Type} {P : Protocol X Y OA OB} {c c' : ℝ} (h : P.SendsAtMost c)
    (le : c ≤ c') : P.SendsAtMost c' := ⟨h.1, h.2.trans le⟩

theorem removable_common : ∃ C, ∀ {X Y O : Type} {n : ℕ} (dom) (f : X → Y → O), Fits X Y n → Removable C n dom f f := by
  obtain ⟨C, cut⟩ := exists_public_coin
  refine ⟨2 * C, fun {X Y O n} dom f fits P k j δ K pos lt fine large h => ?_⟩
  obtain ⟨one, base⟩ := le_base fits.one_le P.messages_pos pos lt
  rw [pow_mul] at large
  obtain ⟨μ, cuts⟩ := cut (δ := δ / 2) fits (by linarith) (by linarith)
    (le_trans (pow_le_pow_left₀ (by positivity) (by rw [div_div_eq_mul_div, mul_div_right_comm]; nlinarith) C) large) h
  obtain ⟨Q, no, correct, privacy, sends⟩ := cuts.exists_protocol fits (j := j + 1) (fine.trans_eq (by ring))
  refine ⟨Q, no, correct, by rwa [show 2 * (δ / 2) = δ by ring] at privacy, sends.mono (Nat.cast_le.2 ?_)⟩
  have := Nat.le_mul_of_pos_right n (Nat.pow_pos (n := 2) P.messages_pos)
  have := fits.one_le
  omega

/-- Two functions that have a secure protocol are equivalent to a single one, their kernel. -/
theorem removable_different :
    ∃ C, ∀ {X Y OA OB : Type} {n : ℕ} (fA : X → Y → OA) (fB : X → Y → OB), Fits X Y n → Removable C n .univ fA fB := by
  obtain ⟨C, common⟩ := removable_common
  refine ⟨C + 39, fun {X Y OA OB n} fA fB fits P k j δ K pos lt fine large h => ?_⟩
  obtain ⟨_, _⟩ := fits.finite
  obtain ⟨_, _⟩ := fits.nonempty
  obtain ⟨one, base⟩ := le_base fits.one_le P.messages_pos pos lt
  have below {c : ℕ} {x : ℝ} (hc : c ≤ C + 39) (nonneg : 0 ≤ x) (hx : x ≤ 2 * n * P.messages / δ) : x ^ c ≤ K :=
    (pow_le_pow_left₀ nonneg hx c).trans ((pow_le_pow_right₀ (by linarith) hc).trans large)
  have rounds : (P.messages : ℝ) ≤ n * P.messages := by exact_mod_cast Nat.le_mul_of_pos_left _ fits.one_le
  have queries : (2 * P.messages) ^ 39 ≤ K := below (by omega) (by positivity) (by linarith)
  have error : 2 ^ 7 ≤ K := below (by omega) zero_le_two (by linarith)
  have same := (noCore_of_protocol P h.one_le (Nat.le_floor (by push_cast; gcongr)) (by gcongr; linarith)
    h.few h.correct h.privacy).interchangeable
  obtain ⟨P', there⟩ := same.exists_protocol P
  obtain ⟨Q', no, correct, privacy, sends⟩ := common .univ (kernel fA fB) fits P' k j δ K pos lt fine
    (there.messages ▸ below (by omega) (by positivity) le_rfl)
    ⟨h.one_le, there.queries h.few, there.correct h.correct, there.privacy h.privacy⟩
  obtain ⟨Q, back⟩ := same.symm.exists_protocol Q'
  exact ⟨Q, back.noOracle no, back.correct correct, back.privacy privacy, back.sends (there.messages ▸ sends)⟩

end SemiHonest.Deterministic
