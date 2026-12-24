import QuantumEvenMansour.Ties.Line
import QuantumEvenMansour.Basic.Paths

/-! # Several paths, laid end to end

A tie involves up to four paths. We lay them end to end on one line, with a *closing round* between each path and the
next. In the Q1 model the closing round is the paper's round 0, and its table is the transcript. For two segments it is
empty and only keeps the paths apart. In this way one estimate replaces the paper's three tests in two directions. -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Function
open Fintype (card)
open scoped BigOperators
variable {X : Type} {m ℓ : ℕ}

/-- The blocks on `m + 2` paths through `ℓ` rounds. -/
abbrev Bundle (m ℓ : ℕ) (X : Type) : Type := Fin (m + 2) × Fin (ℓ + 1) → X

/-- The paths with the labels `u 0, u 1, …`. -/
def bundle (u : Fin (m + 2) → X) (H : Layers ℓ X) : Bundle m ℓ X := fun p => H p.2 (u p.1)

/-- Where round `c` of path number `a` is on the line. -/
def index (ℓ a c : ℕ) : ℕ := (ℓ + 1) * a + c

/-- The number of rounds on the line. -/
abbrev length (m ℓ : ℕ) : ℕ := index ℓ (m + 1) ℓ

/-- The path and the layer of a position on the line. -/
def place (m ℓ i : ℕ) : Fin (m + 2) × Fin (ℓ + 1) := (Fin.ofNat _ (i / (ℓ + 1)), Fin.ofNat _ i)

/-- The tables along the line. -/
def unroll (I : Database (Fin ℓ) X) (τ : Table X) (i : ℕ) : Table X :=
  Fin.snoc (α := fun _ => Table X) I τ (Fin.ofNat (ℓ + 1) i)

/-- The keys along the line. -/
def unrollKeys (ℓ : ℕ) (k : ℕ → X) (i : ℕ) : X := k (i % (ℓ + 1))

theorem index_mod {a c : ℕ} (h : c ≤ ℓ) : index ℓ a c % (ℓ + 1) = c := by
  rw [index, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem index_lt (a : Fin (m + 2)) (c : Fin ℓ) : index ℓ a c < length m ℓ :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) c.2

theorem closing_lt : ℓ < length m ℓ := Nat.lt_add_of_pos_left (by positivity)

theorem place_index (a : Fin (m + 2)) (c : Fin (ℓ + 1)) : place m ℓ (index ℓ a c) = (a, c) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext (index_mod (by omega)))
  show ((ℓ + 1) * a + c) / (ℓ + 1) % (m + 2) = a
  rw [Nat.mul_add_div ℓ.succ_pos, Nat.div_eq_of_lt c.2, add_zero, Nat.mod_eq_of_lt a.2]

theorem place_distinct : ∀ j ≤ length m ℓ, ∀ i < j, place m ℓ i ≠ place m ℓ j := by
  have inverse (i : ℕ) (hi : i ≤ length m ℓ) : index ℓ (place m ℓ i).1 (place m ℓ i).2 = i := by
    have : i / (ℓ + 1) < m + 2 := Nat.div_lt_of_lt_mul (by unfold length index at hi; linarith)
    show (ℓ + 1) * (i / (ℓ + 1) % (m + 2)) + i % (ℓ + 1) = i
    rw [Nat.mod_eq_of_lt this, Nat.div_add_mod]
  intro j hj i lt same
  exact lt.ne (by rw [← inverse i (by omega), same, inverse j hj])

theorem unroll_index (I : Database (Fin ℓ) X) (τ : Table X) (a : ℕ) (c : Fin ℓ) : unroll I τ (index ℓ a c) = I c := by
  have : Fin.ofNat (ℓ + 1) (index ℓ a c) = c.castSucc := Fin.ext (index_mod c.2.le)
  rw [unroll, this, Fin.snoc_castSucc]

theorem unroll_closing (I : Database (Fin ℓ) X) (τ : Table X) {i : ℕ} (h : i % (ℓ + 1) = ℓ) : unroll I τ i = τ := by
  have : Fin.ofNat (ℓ + 1) i = Fin.last ℓ := Fin.ext h
  rw [unroll, this, Fin.snoc_last]

variable [AddCommGroup X]

theorem link_index (k : ℕ → X) (z : Bundle m ℓ X) (a : Fin (m + 2)) (c : Fin ℓ) :
    link (unrollKeys ℓ k) (z ∘ place m ℓ) (index ℓ a c) = entryAt k (fun i => z (a, i)) c := by
  have here : place m ℓ (index ℓ a c) = (a, c.castSucc) := place_index a c.castSucc
  have next : place m ℓ (index ℓ a c + 1) = (a, c.succ) := place_index a c.succ
  simp only [link, comp_apply, here, next, unrollKeys, index_mod c.2.le, entryAt]

/-- The entry of the closing round that joins the end of the first path to the start of the second. -/
def closing (k : ℕ → X) (z : Bundle m ℓ X) : X × X := (z (0, Fin.last ℓ) + k ℓ, z (1, 0))

theorem link_closing (k : ℕ → X) (z : Bundle m ℓ X) : link (unrollKeys ℓ k) (z ∘ place m ℓ) ℓ = closing k z := by
  have here : place m ℓ ℓ = (0, Fin.last ℓ) := by simpa [index] using place_index (m := m) 0 (Fin.last ℓ)
  have next : place m ℓ (ℓ + 1) = (1, 0) := by simpa [index] using place_index (m := m) (ℓ := ℓ) 1 0
  simp only [link, comp_apply, here, next, unrollKeys, Nat.mod_succ, closing]

variable [Fintype X]

/-- The density of independent walks, one for each path. -/
def bundleWeight (k : ℕ → X) (I : Database (Fin ℓ) X) (z : Bundle m ℓ X) : ℝ :=
  ∏ c, ∏ a, weight (I c) (entryAt k (fun i => z (a, i)) c)

theorem bundleWeight_nonneg (k : ℕ → X) (I : Database (Fin ℓ) X) (z : Bundle m ℓ X) : 0 ≤ bundleWeight k I z := by
  unfold bundleWeight; positivity

positivity_lemma bundleWeight_nonneg

theorem bundleWeight_le (k : ℕ → X) (I : Database (Fin ℓ) X) (τ : Table X) (z : Bundle m ℓ X) :
    weight τ (closing k z) * bundleWeight k I z ≤
      ∏ i ∈ range (length m ℓ), weight (unroll I τ i) (link (unrollKeys ℓ k) (z ∘ place m ℓ) i) := by
  let inner := univ.image fun p : Fin ℓ × Fin (m + 2) => index ℓ p.2 p.1
  have sub : insert ℓ inner ⊆ range (length m ℓ) :=
    insert_subset (mem_range.2 closing_lt) (image_subset_iff.2 fun p _ => mem_range.2 (index_lt p.2 p.1))
  have new : ℓ ∉ inner := fun h => by
    obtain ⟨p, -, same⟩ := mem_image.1 h
    have := index_mod (a := p.2) p.1.2.le
    rw [same, Nat.mod_succ] at this
    omega
  refine le_trans (le_of_eq ?_)
    (prod_le_prod_of_subset_of_one_le₀ sub (fun _ _ => weight_nonneg _ _) fun _ _ _ => one_le_weight _ _)
  rw [prod_insert new, link_closing, unroll_closing I τ (Nat.mod_succ ℓ), prod_image, Fintype.prod_prod_type]
  · simp only [link_index, unroll_index, bundleWeight]
  · intro p _ p' _ same
    have := (place_index p.2 p.1.castSucc).symm.trans ((congrArg (place m ℓ) same).trans (place_index p'.2 p'.1.castSucc))
    exact Prod.ext (Fin.castSucc_inj.1 (congrArg Prod.snd this)) (congrArg Prod.fst this)

/-- Somewhere on a line of `L` rounds, the walk passes through `x` and hits the database twice, in rounds that are far
apart. -/
def Tie (L w : ℕ) (used : ℕ → Prop) (J : ℕ → Table X) (k : ℕ → X) (x : Bool × X) (s : ℕ → X) : Prop :=
  ∃ j c c', (j < L ∧ c < L ∧ c' < L) ∧ used j ∧ Apart w used j c c' ∧ Hits J k x j c c' s

/-- The weight of the walks with a tie at `x`. -/
def risk (m w : ℕ) (used : ℕ → Prop) (k : ℕ → X) (x : Bool × X) (τ : Table X) (I : Database (Fin ℓ) X) : ℝ :=
  mass (place m ℓ) (unroll I τ) (unrollKeys ℓ k) (length m ℓ) (Tie (length m ℓ) w used (unroll I τ) (unrollKeys ℓ k) x)

theorem risk_nonneg {w : ℕ} {used : ℕ → Prop} {k : ℕ → X} {x : Bool × X} {τ : Table X} {I : Database (Fin ℓ) X} :
    0 ≤ risk m w used k x τ I := mass_nonneg

positivity_lemma risk_nonneg

/-- The constant in `expect_risk_le`. Its first factor counts the places of the three hits. -/
def riskFactor (m ℓ : ℕ) : ℕ := length m ℓ ^ 3 * (16 * (3 ^ length m ℓ) ^ 4)

/-- Over the good keys, the mean risk is O(η / N). -/
theorem expect_risk_le {Key : Type} [Fintype Key] [Nonempty Key] {w t : ℕ} {η : ℝ} {used : ℕ → Prop} {k : Key → ℕ → X}
    {good : Key → Prop} {τ : Table X} {I : Database (Fin ℓ) X} (m : ℕ) (x : Bool × X) (hw : 0 < w)
    (safe : Safe w t η used (unroll I τ) (fun K => unrollKeys ℓ (k K)) good) :
    𝔼 K : Key, ind (good K) * risk m w used (k K) x τ I ≤ riskFactor m ℓ * η / card X := by
  classical
  have hη := safe.nonneg
  let all := range (length m ℓ)
  let triples := {p ∈ all ×ˢ all ×ˢ all | used p.1 ∧ Apart w used p.1 p.2.1 p.2.2}
  have mem (p : ℕ × ℕ × ℕ) : p ∈ triples ↔
      (p.1 < length m ℓ ∧ p.2.1 < length m ℓ ∧ p.2.2 < length m ℓ) ∧ used p.1 ∧ Apart w used p.1 p.2.1 p.2.2 := by
    simp only [triples, all, mem_filter, mem_product, mem_range]
  have count : #triples ≤ length m ℓ ^ 3 :=
    (card_filter_le _ _).trans (le_of_eq (by simp only [card_product, all, card_range]; ring))
  calc _ ≤ ∑ p ∈ triples, 𝔼 K : Key, ind (good K) * mass (place m ℓ) (unroll I τ) (unrollKeys ℓ (k K)) (length m ℓ)
        (Hits (unroll I τ) (unrollKeys ℓ (k K)) x p.1 p.2.1 p.2.2) := by
        rw [← expect_sum_comm]
        refine expect_le_expect fun K _ => ?_
        rw [← mul_sum]
        exact ind_mul_le_ind_mul fun _ => mass_le_sum _ _ fun s ⟨j, c, c', inside, hj, apart, hits⟩ =>
          ⟨(j, c, c'), (mem _).2 ⟨inside, hj, apart⟩, hits⟩
    _ ≤ #triples • (4 * (3 ^ length m ℓ) ^ 4 / card X * (4 * η)) := sum_le_card_nsmul _ _ _ fun p hp =>
        have ⟨inside, hj, apart⟩ := (mem p).1 hp
        safe.hits place_distinct hw hj apart inside
    _ ≤ (length m ℓ ^ 3 : ℕ) * (4 * (3 ^ length m ℓ) ^ 4 / card X * (4 * η)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 count) (by positivity)
    _ = _ := by rw [riskFactor]; push_cast; ring

end QuantumEvenMansour.Ties
