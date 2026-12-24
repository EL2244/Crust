import ThreeQueryLCC.Linear.Process
import ThreeQueryLCC.Linear.Trades
import ThreeQueryLCC.Statements
import Shared.Algebra.Codes.Basic
import Shared.LinearAlgebra.Logb

/-!
# Linear codes over a finite field (Theorems 6.6, 6.8 and 1.3)

Each triple of a column gives a trade, once its coefficients are absorbed into the list of multiples. The trades provide
the summand that the process needs, and the process bounds the dimension. Over the field with two elements every trade
can also be made in the other direction, which gives a better constant.
-/

namespace ThreeQueryLCC

open Finset Function Submodule Linear
open Module (finrank)

variable {F V ι : Type} [Field F] [AddCommGroup V] [Fintype ι] {v : ι → V} {m : ℕ} {δ : ℝ}

/-- The triples of a column give `m` trades. Those between equal columns, which may lose a whole bit, are few unless
many columns lie on one line. -/
theorem HasTriples.exists_trades [Module F V] {Λ : Subgroup Fˣ} (h : HasTriples Λ v m) (neg : -1 ∈ Λ) {i : Λ × ι}
    (hi : multiples Λ v i ≠ 0) : ∃ T : Trades (multiples Λ v) (Fin m) i, (∀ s t, T.new s ≠ T.old t) ∧
      ∀ θ ≤ 1, ∑ t, T.loss θ t ≤ m * θ + columnsOnLine F v (multiples Λ v i) * (1 - θ) := by
  classical
  obtain ⟨triple, c, mem, sum⟩ := h i.2 (right_ne_zero_of_smul hi)
  -- Order each triple so that its first column is not zero.
  have nonzero (t) : ∃ k, v (triple (t, k)) ≠ 0 := by
    by_contra! zero
    exact right_ne_zero_of_smul hi (by simp [sum t, zero])
  choose first nonzero using nonzero
  let term (t : Fin m) (k : Fin 3) : Λ × ι :=
    (i.1 * ⟨_, mem (t, Equiv.swap 0 (first t) k)⟩, triple (t, Equiv.swap 0 (first t) k))
  have distinct {s t k l} (eq : (term s k).2 = (term t l).2) : s = t ∧ k = l := by
    obtain ⟨rfl, eq⟩ := Prod.mk.inj (triple.injective eq)
    exact ⟨rfl, Equiv.injective _ eq⟩
  replace nonzero (t) : v (term t 0).2 ≠ 0 := by simpa [term] using nonzero t
  replace sum (t) : multiples Λ v i = ∑ k, multiples Λ v (term t k) := by
    rw [multiples, sum t, smul_sum, ← Equiv.sum_comp (Equiv.swap 0 (first t))]
    exact sum_congr rfl fun k _ => (mul_smul _ _ _).symm
  -- Move the third term to the other side.
  have total (t) : multiples Λ v i + multiples Λ v (⟨-1, neg⟩ * (term t 2).1, (term t 2).2) =
      multiples Λ v (term t 0) + multiples Λ v (term t 1) := by
    rw [sum t, Fin.sum_univ_three]
    simp [multiples]
  let T : Trades (multiples Λ v) (Fin m) i :=
    { old := ⟨fun t => (⟨-1, neg⟩ * (term t 2).1, (term t 2).2), fun _ _ eq => (distinct (Prod.mk.inj eq).2).1⟩
      new := ⟨fun t => term t 1, fun _ _ eq => (distinct (Prod.mk.inj eq).2).1⟩
      summand t := term t 0
      ne t eq := absurd (distinct (k := 1) (l := 2) (Prod.mk.inj eq).2).2 (by decide)
      nonzero t := smul_ne_zero (Units.ne_zero _) (nonzero t)
      total := total }
  refine ⟨T, fun s t eq => absurd (distinct (k := 1) (l := 2) (Prod.mk.inj eq).2).2 (by decide), fun θ hθ => ?_⟩
  have few : #{t | multiples Λ v (term t 0) = multiples Λ v i} ≤ columnsOnLine F v (multiples Λ v i) := by
    refine card_le_card_of_injOn (fun t => (term t 0).2) (fun t ht => ?_) fun _ _ _ _ eq => (distinct eq).1
    refine mem_filter.2 ⟨mem_univ _, nonzero t, ?_⟩
    rw [← (mem_filter.1 ht).2]
    exact mem_span_singleton.2 ⟨_, inv_smul_smul₀ (Units.ne_zero _) _⟩
  calc ∑ t, T.loss θ t = ∑ t, (θ + (if multiples Λ v (term t 0) = multiples Λ v i then 1 else 0) * (1 - θ)) :=
        sum_congr rfl fun t _ => by simp only [Trades.loss, T]; split_ifs <;> ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_boole]
      exact add_le_add (by simp) (mul_le_mul_of_nonneg_right (mod_cast few) (sub_nonneg.2 hθ))

/-- **Theorem 6.8.** A list in `(δ, Λ)`-normal form has rank `O(|Λ| log² (|Λ| n) / δ)`. -/
theorem HasTriples.finrank_le_of_finite [Module F V] [Module.Finite F V] [Nonempty ι] {Λ : Subgroup Fˣ} [Fintype Λ]
    (h : HasTriples Λ v m) (neg : -1 ∈ Λ) (spans : span F (Set.range v) = ⊤) (hδ : 0 < δ)
    (hm : δ * Fintype.card ι ≤ m) :
    finrank F V ≤ (12 * Fintype.card Λ * log₂ (Fintype.card Λ * Fintype.card ι) ^ 2 + 4) / δ := by
  have n : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have s : (0 : ℝ) < Fintype.card Λ := mod_cast Fintype.card_pos
  have available : SummandAvailable Λ m (δ * Fintype.card ι / 4) (1 / 3)
      (δ * Fintype.card ι / 4 / Fintype.card (Λ × ι)) ι := by
    refine fun V _ _ v S triples nonzero sparse sharp => exists_summand (τ := Fin m) nonzero sharp fun i hi => ?_
    obtain ⟨T, apart, loss⟩ := triples.exists_trades neg hi
    have load (t) : T.load t = 3 / 2 := ite_eq_right fun ⟨s, eq⟩ => apart t s eq.symm
    have gain : T.gain (1 / 3) = m - 3 / 2 * ∑ t, T.loss (1 / 3) t := by simp [Trades.gain, load, mul_sum]
    exact ⟨T, by linarith [loss (1 / 3) (by norm_num), sparse _ hi]⟩
  rw [Fintype.card_prod, Nat.cast_mul] at available
  refine (available.finrank_le (by positivity) (by positivity) (by positivity) v h spans).trans_eq ?_
  rw [Fintype.card_prod, Nat.cast_mul]
  field_simp
  ring

/-- In characteristic two, every trade can also be made in the other direction. -/
def Linear.Trades.bothWays {κ τ : Type} {w : κ → V} {i : κ} (T : Trades w τ i) (two : ∀ x : V, x + x = 0)
    (apart : ∀ s t, T.new s ≠ T.old t) : Trades w (τ ⊕ τ) i where
  old := ⟨Sum.elim T.old T.new, T.old.injective.sumElim T.new.injective fun s t => (apart t s).symm⟩
  new := ⟨Sum.elim T.new T.old, T.new.injective.sumElim T.old.injective apart⟩
  summand := Sum.elim T.summand T.summand
  ne := Sum.rec T.ne fun t => (T.ne t).symm
  nonzero := Sum.rec T.nonzero T.nonzero
  total := Sum.rec T.total fun t => show w i + w (T.new t) = w (T.summand t) + w (T.old t) by
    have := T.total t
    have := two (w (T.new t))
    have := two (w (T.old t))
    grind

/-- **Theorem 6.6.** A list of binary vectors with `δ n` disjoint triples for each has rank at most
`(4 log² n + 2) / δ`. -/
theorem HasTriples.finrank_le_of_binary [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] [Nonempty ι]
    (h : HasTriples (⊥ : Subgroup (ZMod 2)ˣ) v m) (spans : span (ZMod 2) (Set.range v) = ⊤) (hδ : 0 < δ)
    (hm : δ * Fintype.card ι ≤ m) : finrank (ZMod 2) V ≤ (4 * log₂ (Fintype.card ι) ^ 2 + 2) / δ := by
  have n : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have := Fintype.ofFinite (⊥ : Subgroup (ZMod 2)ˣ)
  have size : Fintype.card ((⊥ : Subgroup (ZMod 2)ˣ) × ι) = Fintype.card ι := by simp
  have available : SummandAvailable (⊥ : Subgroup (ZMod 2)ˣ) m (δ * Fintype.card ι / 2) (1 / 2)
      (δ * Fintype.card ι / 2 / Fintype.card ((⊥ : Subgroup (ZMod 2)ˣ) × ι)) ι := by
    refine fun V _ _ v S triples nonzero sparse sharp =>
      exists_summand (τ := Fin m ⊕ Fin m) nonzero sharp fun i hi => ?_
    obtain ⟨T, apart, loss⟩ := triples.exists_trades (Subgroup.mem_bot.2 (Units.ext rfl)) hi
    let T' := T.bothWays ZModModule.add_self apart
    have load (t) : T'.load t = 1 := ite_eq_left ⟨t.swap, by cases t <;> rfl⟩
    have gain : T'.gain (1 / 2) = ∑ t, (1 - T.loss (1 / 2) t) + ∑ t, (1 - T.loss (1 / 2) t) := by
      simp only [Trades.gain, load, one_mul]
      exact Fintype.sum_sum_type _
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at gain
    exact ⟨T', by linarith [loss (1 / 2) (by norm_num), sparse _ hi]⟩
  rw [size] at available
  refine (available.finrank_le (by positivity) (by positivity) (by positivity) v h spans).trans_eq ?_
  rw [size]
  field_simp
  ring

/-- **Theorem 1.3.** Apply Theorem 6.8, with all nonzero coefficients allowed, to the list of Corollary 6.3. -/
theorem finiteFieldBound : FiniteFieldBound := by
  classical
  refine ⟨1000, fun F _ _ _ n ρ ε C hn hρ hρ1 hε h => ?_⟩
  have n2 : (2 : ℝ) ≤ n := mod_cast hn
  have log : 1 ≤ log₂ n := Real.one_le_logb one_lt_two n2
  have field : (1 : ℝ) ≤ Fintype.card F := mod_cast Fintype.card_pos
  have large : Fintype.card F ≤ Fintype.card F * log₂ n ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ log)
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  -- The dimension is at most `n`, so we may assume that the field has at most `n` elements.
  obtain big | small := le_total n (Fintype.card F)
  · have : (C.dim : ℝ) ≤ Fintype.card F := mod_cast C.dim_le_card.trans (by simpa using big)
    nlinarith
  obtain ⟨N, m, v, lower, upper, hm, spans, triples⟩ := h.exists_normal_form hε hρ hρ1
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have bound := triples.finrank_le_of_finite trivial spans (δ := ρ / 5) (by positivity) (by simpa using hm)
  have units : Fintype.card (⊤ : Subgroup Fˣ) ≤ Fintype.card F := by simp [Fintype.card_units]
  have one : 1 ≤ Fintype.card (⊤ : Subgroup Fˣ) * N := Nat.mul_pos Fintype.card_pos (by omega)
  have size : Fintype.card (⊤ : Subgroup Fˣ) * N ≤ n ^ 4 :=
    (Nat.mul_le_mul (units.trans small) (upper.trans (Nat.mul_le_mul_right n (show 3 ≤ n * n by nlinarith)))).trans_eq
      (by ring)
  have logs : log₂ (Fintype.card (⊤ : Subgroup Fˣ) * N) ^ 2 ≤ log₂ (n ^ 4) ^ 2 :=
    pow_le_pow_left₀ (Real.logb_nonneg one_lt_two (mod_cast one))
      (Real.logb_le_logb_of_le one_lt_two (mod_cast one) (mod_cast size)) 2
  have := mul_le_mul (Nat.cast_le (α := ℝ).2 units) logs (sq_nonneg _) (by positivity)
  rw [Real.logb_pow] at this
  rw [Module.finrank_fin_fun, Fintype.card_fin, le_div_iff₀ (by positivity)] at bound
  push_cast at this
  linarith

end ThreeQueryLCC
