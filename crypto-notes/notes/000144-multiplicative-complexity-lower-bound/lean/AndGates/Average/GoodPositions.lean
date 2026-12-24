import AndGates.Average.ListRecovery
import AndGates.Average.Tables

/-!
# Most positions are good (Lemma 5.11)

A position `z` of the code is good for a cell if the symbol at `z` is nearly injective on the cell and separates its row
from most other rows of the block. Both properties follow from list recovery. On a cell that the hash maps onto the whole
field, every position is chosen equally often, so the position that an input chooses for itself is usually good.
-/

noncomputable section

namespace AndGates.Average

open Classical Finset LinearMap Module

variable {q m χ e s γ τ A i : ℕ} (P : Construction q m χ e) {T : Table q (e * χ) s} {B : Finset (Vec q)}

/-- **Definition 5.10(i).** The symbol at `z` has a small kernel on `U`. -/
def NearlyInjective (γ : ℕ) (U : Submodule 𝔽₂ (Vec q)) (z : P.K) : Prop :=
  finrank 𝔽₂ ↥(U ⊓ ker (P.symbolMap z)) ≤ γ * e + χ

/-- **Definition 5.10(ii).** At most `2 ^ (ξ - η)` rows of `B` have the same symbol at `z` as the row `y`. -/
def Separates (ξ η : ℕ) (B : Finset (Vec q)) (y : Vec q) (z : P.K) : Prop :=
  #{y' ∈ B | P.symbol z y' = P.symbol z y} * 2 ^ η ≤ 2 ^ ξ

/-- The position `z` is good for a cell with the directions `U`, in the row `y` of the block `B`. -/
def Good (s γ τ : ℕ) (B : Finset (Vec q)) (y : Vec q) (U : Submodule 𝔽₂ (Vec q)) (z : P.K) : Prop :=
  NearlyInjective P γ U z ∧ Separates P (xi χ s γ τ) (eta χ τ) B y z

/-- If the kernel were often large, then all strings of `U` would have many of their symbols in short lists. -/
theorem pr_not_nearlyInjective (adm : Admissible q m χ e s γ τ A) {U : Submodule 𝔽₂ (Vec q)}
    (dim : finrank 𝔽₂ U = e * χ) : ((unif P.K).pr fun z => ¬NearlyInjective P γ U z) ≤ 1 / 2 ^ τ := by
  by_contra! often
  have := P.list_recovery adm.list (by have := adm.slack; omega) le_rfl
    (fun z => if NearlyInjective P γ U z then ∅ else cell 0 (U.map (P.symbolMap z))) (fun z => ?_) (cell 0 U) fun x hx => ?_
  · simp [card_cell, dim] at this
  · split_ifs with h
    · simp
    have := Submodule.finrank_map_add_finrank_inf_ker (P.symbolMap z) U
    rw [card_cell, ← pow_add, Nat.pow_lt_pow_iff_right one_lt_two, Nat.sub_mul, mul_comm χ]
    rw [NearlyInjective] at h
    omega
  · refine often.le.trans (Law.pr_mono _ fun z h => ?_)
    rw [mem_cell, zero_add] at hx
    rw [ite_eq_right h, mem_cell, zero_add]
    exact ⟨x, hx, rfl⟩

/-- The number `e'` of coordinates with which list recovery is applied to a block of level `i`. -/
private theorem exists_length (adm : Admissible q m χ e s γ τ A) (hi : i ≤ s) :
    ∃ e' ≤ e, χ + i + eta χ τ + 2 ≤ (χ - γ) * e' ∧ e' * χ + τ ≤ i + xi χ s γ τ := by
  have slack := adm.slack
  have pos : 0 < χ - γ := by omega
  set e' := (χ + i + eta χ τ + 2) ⌈/⌉ (χ - γ)
  refine ⟨e', (ceilDiv_le_iff_le_mul pos).2 ?_, le_smul_ceilDiv pos, ?_⟩
  · have := adm.rank.trans (Nat.mul_le_mul_left e (show χ - 2 * γ ≤ χ - γ by omega))
    rw [mul_comm]
    omega
  · have round : e' * (χ - γ) ≤ _ := Nat.div_mul_le_self ..
    have mono : γ * e' ≤ γ * ((χ + s + eta χ τ + 2) ⌈/⌉ (χ - γ)) :=
      Nat.mul_le_mul_left γ (Nat.div_le_div_right (by omega))
    have split : e' * χ = e' * (χ - γ) + γ * e' := by rw [mul_comm γ, ← mul_add, Nat.sub_add_cancel (by omega)]
    rw [xi]
    omega

/-- Few symbols are popular in a block, so by list recovery few rows have many popular symbols. -/
theorem card_often_popular (adm : Admissible q m χ e s γ τ A) (block : T.IsBlock (xi χ s γ τ) i B) {S : Finset (Vec q)}
    (often : ∀ y ∈ S, 1 / 2 ^ τ ≤ (unif P.K).pr fun z => ¬Separates P (xi χ s γ τ) (eta χ τ) B y z) :
    #S * 2 ^ τ ≤ 2 ^ (i + xi χ s γ τ) := by
  obtain ⟨e', le, long, short⟩ := exists_length adm block.level_le
  generalize xi χ s γ τ = ξ, eta χ τ = η at *
  let popular (z : P.K) : Finset (Fin e → P.K) := {v | 2 ^ ξ < #{y ∈ B | P.symbol z y = v} * 2 ^ η}
  have few (z) : #(popular z) < 2 ^ (i + η + 2) := by
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ ξ) ?_
    calc #(popular z) * 2 ^ ξ ≤ ∑ v ∈ popular z, #{y ∈ B | P.symbol z y = v} * 2 ^ η :=
          card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2.le
      _ ≤ #B * 2 ^ η := by grw [← sum_mul, sum_card_fiberwise_eq_card_filter, card_filter_le]
      _ < 2 ^ (ξ + i + 2) * 2 ^ η := Nat.mul_lt_mul_of_pos_right block.card_lt (Nat.two_pow_pos _)
      _ = _ := by ring
  have recovered := P.list_recovery adm.list (by have := adm.slack; omega) le popular
    (fun z => (Nat.mul_lt_mul_of_pos_right (few z) (Nat.two_pow_pos χ)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)))
    S fun y hy => (often y hy).trans (Law.pr_mono _ fun z h => mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
  grw [recovered, ← pow_add]
  exact Nat.pow_le_pow_right two_pos short

theorem sum_pr_not_separates (adm : Admissible q m χ e s γ τ A) (block : T.IsBlock (xi χ s γ τ) i B) :
    ∑ y ∈ B, #(T.row y) * ((unif P.K).pr fun z => ¬Separates P (xi χ s γ τ) (eta χ τ) B y z) ≤ 2 * (T.size B / 2 ^ τ) := by
  let p (y : Vec q) := (unif P.K).pr fun z => ¬Separates P (xi χ s γ τ) (eta χ τ) B y z
  let S := {y ∈ B | 1 / 2 ^ τ ≤ p y}
  -- The rows of a block are about equally full, so these few rows hold few of its entries.
  have light : T.size S * 2 ^ τ ≤ T.size B := by
    refine le_trans (Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos i)) block.large
    calc T.size S * 2 ^ τ * 2 ^ i = (∑ y ∈ S, #(T.row y) * 2 ^ i) * 2 ^ τ := by rw [mul_right_comm, Table.size, sum_mul]
      _ ≤ #S * 2 ^ (e * χ + s) * 2 ^ τ :=
        Nat.mul_le_mul_right _ (sum_le_card_nsmul _ _ _ fun y hy => (block.level y (mem_filter.1 hy).1).2)
      _ ≤ 2 ^ (i + xi χ s γ τ) * 2 ^ (e * χ + s) := by
        grw [mul_right_comm, card_often_popular P adm block (S := S) fun y hy => (mem_filter.1 hy).2]
      _ = _ := by ring
  have light : (T.size S : ℝ) ≤ T.size B / 2 ^ τ := (le_div_iff₀ (by positivity)).2 (by exact_mod_cast light)
  have split (y) : p y ≤ (if 1 / 2 ^ τ ≤ p y then 1 else 0) + 1 / 2 ^ τ := by
    split_ifs
    · exact le_add_of_le_of_nonneg (Law.pr_le_one ..) (by positivity)
    · linarith
  calc ∑ y ∈ B, #(T.row y) * p y ≤ ∑ y ∈ B, #(T.row y) * ((if 1 / 2 ^ τ ≤ p y then 1 else 0) + 1 / 2 ^ τ : ℝ) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (split y) (Nat.cast_nonneg _)
    _ = T.size S + T.size B / 2 ^ τ := by
      simp only [Table.size, S, Nat.cast_sum, sum_div, mul_add, sum_add_distrib, mul_boole, mul_one_div, ← sum_filter]
    _ ≤ _ := by linarith

/-- This is 1 if the hash with the key `ω` misses some position on the directions `U`, and 0 otherwise. -/
def hashFails (ω : P.E × P.E) (U : Submodule 𝔽₂ (Vec q)) : ℝ := if U.map (P.hashMap ω) ≠ ⊤ then 1 else 0

theorem hashFails_nonneg (ω : P.E × P.E) (U : Submodule 𝔽₂ (Vec q)) : 0 ≤ hashFails P ω U := by
  rw [hashFails]
  split_ifs <;> norm_num

/-- Unless the hash fails, the hash of a uniform point of a cell is uniform. -/
theorem pr_hash_le (ω : P.E × P.E) (x : Vec q) (U : Submodule 𝔽₂ (Vec q)) (event : P.K → Prop) :
    ((unif U).pr fun a => event (P.hash ω (x + a))) ≤ hashFails P ω U + (unif P.K).pr event := by
  by_cases onto : U.map (P.hashMap ω) = ⊤
  · have uniform : (law fun a : U => P.hashMap ω a) = unif P.K :=
      law_of_surjective (P.hashMap ω ∘ₗ U.subtype).toAddMonoidHom fun z =>
        have ⟨a, ha, eq⟩ := onto.ge (Submodule.mem_top (x := z))
        ⟨⟨a, ha⟩, eq⟩
    simp only [← P.hashMap_apply, map_add]
    rw [pr_unif_comp uniform fun z => event (P.hashMap ω x + z), pr_unif_comp (law_add_left _)]
    exact le_add_of_nonneg_left (hashFails_nonneg ..)
  · rw [hashFails, ite_eq_left onto]
    exact le_add_of_le_of_nonneg (Law.pr_le_one ..) (Law.pr_nonneg ..)

/-- **Lemma 5.11**, for one block. Apart from the cells on which the hash fails, at most a fraction `3 ε` of the entries
choose a position that is not good for their cell. -/
theorem sum_not_good (adm : Admissible q m χ e s γ τ A) (block : T.IsBlock (xi χ s γ τ) i B) (ω : P.E × P.E) :
    ∑ y ∈ B, ∑ t ∈ T.row y, (if ¬Good P s γ τ B y (T.dir y t) (P.hash ω (y + t)) then 1 else 0) ≤
      ∑ y ∈ B, ∑ t ∈ T.row y, hashFails P ω (T.dir y t) + 3 * (T.size B / 2 ^ τ) := by
  have inRow (y) : ∑ t ∈ T.row y, (if ¬Good P s γ τ B y (T.dir y t) (P.hash ω (y + t)) then 1 else 0) ≤
      ∑ t ∈ T.row y, (hashFails P ω (T.dir y t) +
        (1 / 2 ^ τ + (unif P.K).pr fun z => ¬Separates P (xi χ s γ τ) (eta χ τ) B y z)) := by
    refine ((T.tiled y).sum_eq _).trans_le (sum_le_sum fun t ht => ?_)
    have dim := (T.tiled y).finrank_eq t ht
    have same (a : T.dir y t) := ((T.tiled y).slide t ht a a.2).2
    rw [sum_cell, dim, mul_div_cancel_left₀ _ (by positivity), ← Law.pr_eq]
    simp only [same, ← add_assoc y]
    grw [pr_hash_le P ω _ _ fun z => ¬Good P s γ τ B y (T.dir y t) z]
    simp only [Good, not_and_or]
    grw [Law.pr_or_le, pr_not_nearlyInjective P adm dim]
  refine (sum_le_sum fun y _ => inRow y).trans ?_
  have := sum_pr_not_separates P adm block
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div, ← sum_div, Table.size, Nat.cast_sum] at this ⊢
  linarith

end AndGates.Average
