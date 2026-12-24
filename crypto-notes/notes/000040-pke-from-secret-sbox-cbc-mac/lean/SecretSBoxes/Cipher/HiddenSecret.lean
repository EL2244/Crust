import SecretSBoxes.Cipher.Secret
import Shared.Probability.Duality.Weights

/-!
# One distribution of keys hides the secret (equation (9.1))

The assumption lets the key depend on the attacker. If no distribution of keys hid the secret from all attackers, then by the
minimax theorem a random attacker from a short list would find it for every key. Unlike a table for the MAC, the secret
cannot be checked, so the plaintext of one more sample chooses the attacker. With the secret we imitate the cipher.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Filter Fintype
variable {n w M : ℕ}

/-! ## There are few keys -/

/-- A table is an entry of one of the matrices, or an S-box. -/
abbrev TableName (K : ℕ) : Type := Fin 2 × Fin K × Fin K × Fin K ⊕ Fin 3 × Fin K × Fin K

/-- A full key is a constant number of tables. -/
def FullKey.allTables (κ : FullKey n w) : TableName (n + 2) → Table w
  | .inl (round, k, i, j) => entry (κ.mixing round k) i j
  | .inr (layer, k, i) => κ.key layer k i

theorem FullKey.allTables_injective : Function.Injective (allTables (n := n) (w := w)) := by
  rintro ⟨Λ, S, _⟩ ⟨Λ', S', _⟩ same
  rw [mk.injEq]
  refine ⟨funext₂ fun round k => AddEquiv.ext fun a => funext fun i => ?_,
    funext₂ fun layer k => funext fun i => Equiv.ext (congrFun (congrFun same (.inr (layer, k, i))))⟩
  rw [apply_eq_sum_entries, apply_eq_sum_entries (Λ' round k)]
  exact Finset.sum_congr rfl fun j _ => congrFun (congrFun same (.inl (round, k, i, j))) (a j)

instance : Fintype (FullKey n w) := .ofInjective _ FullKey.allTables_injective

theorem log_card_keys_le [Nonempty (FullKey n w)] (large : 128 * card (TableName (n + 2)) ≤ N w) :
    128 * Real.log (card (FullKey n w)) ≤ card (Block (n + 2) w) := by
  have few := card_le_of_injective _ (FullKey.allTables_injective (n := n) (w := w))
  rw [card_fun, card_fun, card_word, ← pow_mul 2, ← pow_mul] at few
  generalize card (TableName (n + 2)) = c at few large
  have many : 128 * (w * N w * c) ≤ card (Block (n + 2) w) := calc
    _ = 128 * c * (w * N w) := by rw [mul_comm _ c, mul_assoc]
    _ ≤ N w * (N w * N w) := Nat.mul_le_mul large (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    _ = N w ^ 3 := (pow_three _).symm
    _ ≤ N w ^ ((n + 2) * (n + 2)) := Nat.pow_le_pow_right (N_pos w) (by rw [mul_add]; omega)
    _ = _ := by rw [card_fun, card_column, card_fin, pow_mul]
  have log := Real.log_le_log (Nat.cast_pos.2 card_pos) ((Nat.cast_le (α := ℝ)).2 few)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at log
  refine le_trans ?_ (Nat.cast_le.2 many)
  rw [Nat.cast_mul 128, Nat.cast_ofNat]
  gcongr
  exact log.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_le_sub_one_of_pos two_pos]))

/-! ## The minimax argument -/

/-- The probability that `A` finds the secret from `M` samples. -/
def finds (A : Data (n + 2) w M → Question n w → Word w) (κ : FullKey n w) : ℝ :=
  (samples κ.cipher M).pr fun data => A data = κ.secret

/-- Circuits of size `Z` find the secret of a key drawn from `μ` with probability at most `5/8`. -/
def Hides (M Z : ℕ) (μ : Law (FullKey n w)) : Prop :=
  ∀ A : Data (n + 2) w M → Question n w → Word w, HasCirc A Z → μ.ex (finds A) ≤ 5 / 8

/-- Some distribution hides the secret. -/
def SecretIsHidden (n w M Z : ℕ) : Prop := ∃ μ : Law (FullKey n w), Hides M Z μ

/-- If no distribution hides the secret, then a uniform block chooses an attacker that finds it for every key. -/
theorem random_attacker [Nonempty (FullKey n w)] {Z : ℕ} (large : 128 * card (TableName (n + 2)) ≤ N w)
    (exposed : ¬SecretIsHidden n w M Z) : ∃ A : Block (n + 2) w → Data (n + 2) w M → Question n w → Word w,
      (∀ x, HasCirc (A x) Z) ∧ ∀ κ, 9 / 16 ≤ (unif _).ex fun x => finds (A x) κ := by
  simp only [SecretIsHidden, Hides, not_exists, not_forall, not_le] at exposed
  obtain ⟨A, small, good⟩ := minimax_sparse (fun A : Data (n + 2) w M → Question n w → Word w => HasCirc A Z)
    (fun κ A => finds A κ) (v := 5 / 8) (ε := 1 / 16) (N := card (Block (n + 2) w)) one_pos
    (fun _ _ _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩) (fun μ => let ⟨A, small, wins⟩ := exposed μ; ⟨A, small, wins.le⟩)
    (by norm_num) (by linarith only [log_card_keys_le large])
  refine ⟨fun x => A (equivFin _ x), fun _ => small _, fun κ => ?_⟩
  rw [ex_unif, (equivFin _).sum_comp fun t => finds (A t) κ, le_div_iff₀ (Nat.cast_pos.2 card_pos)]
  linarith only [good κ]

/-- If each circuit fails to compute some cipher, then one distribution hides the secret from somewhat smaller circuits
with one sample fewer. -/
theorem secret_is_hidden (n : ℕ) {ρ : ℝ} (three_le : 3 ≤ ρ) :
    Implies ρ (fun w M => CodebookIsHard (n + 2) w (M + 1)) (SecretIsHidden n) := by
  obtain ⟨s, imitates, _⟩ := imitate_circuit n
  obtain ⟨loss, bound⟩ : PolyInN fun w =>
    s w + card (Block (n + 2) w) * (1 + len (Block (n + 2) w) + 2 * len (Question n w → Word w)) := by poly_in_N
  refine ⟨loss, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * n + 2), samples_are_sufficient n,
    for_large_N (eventually_ge_atTop (128 * card (TableName (n + 2))))] with w long sufficient large Z pos Z' room hard
  replace room := (Nat.mul_le_mul_left Z (bound w (by omega))).trans room
  have enough := (floor_N_rpow_natCast w 3).ge.trans (floor_N_rpow_mono w (ρ := ρ) (by exact_mod_cast three_le))
  generalize ⌊(N w : ℝ) ^ ρ⌋₊ = M at enough hard ⊢
  have : Nonempty (FullKey n w) :=
    let ⟨Λ, S, admissible, _⟩ := hard _ IsProj.id.snd.hasCirc
    ⟨⟨Λ, S, admissible⟩⟩
  by_contra exposed
  obtain ⟨A, small, good⟩ := random_attacker large exposed
  -- The first plaintext chooses an attacker, the other samples are given to it, and its answer imitates the cipher.
  have data := (IsProj.id (α := Data (n + 2) w (M + 1) × Block (n + 2) w)).fst
  have answer := HasCirc.cases (wires _ ((IsProj.apply 0).comp data).fst) fun x => (small x).comp_proj data.tail
  have few := IsProj.pi fun i => (IsProj.apply (Fin.castLE enough i)).comp data.tail
  have size (a b c d : ℕ) : a + (0 + b * (Z + c + d) + 0 + 0) ≤ Z * (a + b * (1 + c + d)) := by
    linarith only [Nat.le_mul_of_pos_left (a + b * (c + d)) pos]
  obtain ⟨Λ, S, admissible, fails⟩ := hard _ <|
    ((imitates w long).comp ((answer.prodMk (wires _ few)).prodMk (wires _ IsProj.id.snd))).mono ((size _ _ _ _).trans room)
  let κ : FullKey n w := ⟨Λ, S, admissible⟩
  rw [samples, law_finCons, Law.pr_bind] at fails
  refine fails.not_ge (le_trans ?_ (Law.ex_mono _ (φ := fun x => finds (A x) κ - 1 / 16) fun x => ?_))
  · rw [Law.ex_sub, Law.ex_const]
    linarith only [good κ]
  · specialize sufficient κ
    rw [← samples_sublist _ (Fin.castLE_injective enough), Law.pr_map, pr_samples] at sufficient
    rw [sub_le_iff_le_add, finds, pr_samples, pr_law]
    refine le_trans (Law.pr_le_add _ fun plaintexts found => or_iff_not_imp_right.2 fun suffice y => ?_)
      (add_le_add le_rfl sufficient)
    exact (congrArg (fun T => imitate (T, _) y) found).trans ((not_not.1 suffice).imitate_eq y)

end SecretSBoxes.Cipher
