import FeistelBeyondBirthday.Contracting.States

/-! # Subnetworks in a row (Remark 8.7)

A key is good if the key of each subnetwork is good. The probabilities of bad keys add, and the biases multiply. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function

/-- Conditioning each of two parts of a key on its own event leaves them independent. -/
theorem exists_good_of_parts {T V : Type} {r s : ℕ} {δ δ' : ℝ} (round : T → Perm V) (tables : Fin (r + s) → Law T)
    {good₁ : (Fin r → T) → Prop} {good₂ : (Fin s → T) → Prop} :
    let keys₁ := Law.pi fun i => tables (Fin.castAdd s i)
    let keys₂ := Law.pi fun i => tables (Fin.natAdd r i)
    0 < keys₁.pr good₁ → 0 < keys₂.pr good₂ → 1 - δ ≤ keys₁.pr good₁ → 1 - δ' ≤ keys₂.pr good₂ →
      ∃ good, 0 < (Law.pi tables).pr good ∧ 1 - (δ + δ') ≤ (Law.pi tables).pr good ∧
        ((Law.pi tables).cond good).map (network round) =
          andThen ((keys₁.cond good₁).map (network round)) ((keys₂.cond good₂).map (network round)) := by
  intro keys₁ keys₂ pos₁ pos₂ likely₁ likely₂
  have pr := keys₁.pr_prod_and keys₂ good₁ good₂
  have cond := congrArg (Law.map · fun keys => network round keys.2 * network round keys.1) (Law.prod_cond pos₁ pos₂)
  simp only [keys₁, keys₂, ← pi_map_split, Law.pr_map, Law.cond_map, Law.map_map, ← network_add] at pr cond
  refine ⟨_, pr ▸ mul_pos pos₁ pos₂, ?_, cond⟩
  rw [pr]
  linarith [mul_nonneg (sub_nonneg.2 (keys₁.pr_le_one good₁)) (sub_nonneg.2 (keys₂.pr_le_one good₂))]

/-- In a network of `r` rounds with `D`-wise independent tables, discarding keys of probability `δ` leaves `bias_t ≤ β t` for all `t ≤ D`. -/
def GoodKeysHaveBias (G : Type) [AddCommGroup G] [Fintype G] (n D r : ℕ) (δ : ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ tables : Fin r → Law (Table G n), (∀ j, (tables j).KWiseUniform D) →
    ∃ good, 0 < (Law.pi tables).pr good ∧ 1 - δ ≤ (Law.pi tables).pr good ∧
      ∀ t ∈ Icc 1 D, BiasAtMost (((Law.pi tables).cond good).map (network contractingRound)) t (β t)

variable {G : Type} [AddCommGroup G] [Fintype G] {n D r s : ℕ} {δ δ' : ℝ} {β β' : ℕ → ℝ}

theorem GoodKeysHaveBias.append (h : GoodKeysHaveBias G n D r δ β) (h' : GoodKeysHaveBias G n D s δ' β') (nonneg : ∀ t, 0 ≤ β t) :
    GoodKeysHaveBias G n D (r + s) (δ + δ') fun t => β t * β' t := fun tables indep => by
  obtain ⟨good₁, pos₁, likely₁, bias₁⟩ := h _ fun i => indep (Fin.castAdd s i)
  obtain ⟨good₂, pos₂, likely₂, bias₂⟩ := h' _ fun i => indep (Fin.natAdd r i)
  obtain ⟨good, pos, likely, eq⟩ := exists_good_of_parts contractingRound tables pos₁ pos₂ likely₁ likely₂
  exact ⟨good, pos, likely, fun t ht => eq ▸ (bias₁ t ht).andThen (bias₂ t ht) (nonneg t)⟩

/-- `m` subnetworks, and any number of further rounds. -/
theorem GoodKeysHaveBias.pow (h : GoodKeysHaveBias G n D r δ β) (nonneg : ∀ t, 0 ≤ β t) {m : ℕ} (hs : m * r ≤ s) :
    GoodKeysHaveBias G n D s (m * δ) fun t => β t ^ m := by
  induction m generalizing s with
  | zero => exact fun _ _ => ⟨fun _ => True, by simp, by simp, fun t _ => by simpa using biasAtMost_one _ t⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ s)
    simpa only [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm δ] using h.append (ih (s := s) (by omega)) nonneg

end FeistelBeyondBirthday.Contracting
