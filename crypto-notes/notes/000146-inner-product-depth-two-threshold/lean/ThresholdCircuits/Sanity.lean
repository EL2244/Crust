import ThresholdCircuits.LowerBounds.Classes
import ThresholdCircuits.LowerBounds.Hadamard
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.OperatorNorm

/-!
# The models can do what they should

The theorems are lower bounds, so they would be empty if the models were too weak. Here we check that every function has
a depth-two threshold circuit and a circuit after preprocessing, that parity has a small threshold circuit, that the
Walsh–Hadamard matrix has full rank except in characteristic 2, that one quantifier is a cover by rectangles, that set
disjointness is in `PHcc`, that not everything is in `PSPACEcc`, and that a crossing is a network of the right value and
length, and a sum of many with no wire.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-- Every Boolean function has a depth-two threshold circuit, with one bottom gate for each input string. -/
theorem exists_depthTwoCircuit {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool) :
    ∃ C : DepthTwoCircuit ι, C.size = 2 ^ Fintype.card ι + 1 ∧ C.eval = f := by
  classical
  let test (x : ι → Bool) : ThresholdGate ι := ⟨fun i => if x i then 1 else -1, ∑ i, if x i then 1 else 0⟩
  have fires (x z : ι → Bool) : (test x).eval z = decide (x = z) := by
    refine decide_eq_decide.2 ⟨fun h => by_contra fun ne => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      refine not_lt.2 h (sum_lt_sum (fun i _ => ?_) ⟨i, mem_univ _, ?_⟩) <;> dsimp only [test]
      · cases x i <;> cases z i <;> simp
      · revert hi; cases x i <;> cases z i <;> simp
    · rintro rfl
      exact sum_le_sum fun i _ => by dsimp only [test]; cases x i <;> simp
  let e := Fintype.equivFin (ι → Bool)
  let output : ThresholdGate (ι ⊕ Fin _) := ⟨Sum.elim (fun _ => 0) fun j => if f (e.symm j) then 1 else 0, 1⟩
  have selects (z v) (hv : ∀ j, v (Sum.inr j) = decide (j = e z)) : output.eval v = f z := by
    cases h : f z <;> simp [output, ThresholdGate.eval, Fintype.sum_sum_type, hv, h]
  exact ⟨⟨_, fun j => test (e.symm j), output⟩, by simp [DepthTwoCircuit.size],
    funext fun z => selects z _ fun j => by simp [fires, Equiv.symm_apply_eq]⟩

/-- With one gate for each input bit and one more, such a circuit computes parity, which has no small circuit of AND and
OR gates in constant depth. -/
theorem exists_depthTwoCircuit_parity (n : ℕ) :
    ∃ C : DepthTwoCircuit (Fin n), C.size = n + 1 ∧ ∀ z, C.eval z = decide (Odd #{i | z i}) := by
  refine ⟨⟨n, fun j => ⟨fun _ => 1, (j + 1 : ℕ)⟩, ⟨Sum.elim (fun _ => 0) fun j => (-1) ^ (j : ℕ), 1⟩⟩, rfl, fun z => ?_⟩
  have le : #{i | z i} ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have bottom (j : Fin n) : (⟨fun _ => 1, (j + 1 : ℕ)⟩ : ThresholdGate (Fin n)).eval z = decide (j < #{i | z i}) :=
    decide_eq_decide.2 (by rw [sum_boole, Nat.cast_le, Nat.succ_le_iff])
  have alternating : ∑ j : Fin n, (if (j : ℕ) < #{i | z i} then (-1 : ℝ) ^ (j : ℕ) else 0) =
      if Even #{i | z i} then 0 else 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < #{i | z i} then (-1 : ℝ) ^ j else 0), ← sum_filter,
      show {j ∈ range n | j < #{i | z i}} = range #{i | z i} by ext; simp; omega, neg_one_geom_sum]
  refine decide_eq_decide.2 ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, bottom, decide_eq_true_eq, alternating,
    ← Nat.not_even_iff_odd]
  change 1 ≤ (∑ i, if z i then (0 : ℝ) else 0) + _ ↔ _
  split_ifs with even <;> simp [even]

open Complexity in
/-- A gate that reads inputs, constants and other gates, each any number of times, is a `ThresholdGate`. -/
private theorem exists_thresholdGate {ι : Type} [Fintype ι] {s k : ℕ} (arg : Fin k → Source ι s) (w : Fin k → ℝ)
    (θ : ℝ) : ∃ T : ThresholdGate (ι ⊕ Fin s), ∀ x v,
      T.eval (Sum.elim x v) = decide (θ ≤ ∑ a, if (arg a).value x v then w a else 0) := by
  classical
  have term (a : Fin k) : ∃ (u : ι ⊕ Fin s → ℝ) (c : ℝ), ∀ x v,
      (if (arg a).value x v then w a else 0) = c + ∑ σ, if Sum.elim x v σ then u σ else 0 := by
    have single (τ : ι ⊕ Fin s) (z : ι ⊕ Fin s → Bool) :
        (if z τ then w a else 0) = 0 + ∑ σ, if z σ then Pi.single (M := fun _ => ℝ) τ (w a) σ else 0 := by
      rw [zero_add, sum_eq_single τ (fun σ _ ne => by simp [ne]) (by simp), Pi.single_eq_same]
    rcases arg a with i | b | j
    exacts [⟨_, _, fun x v => single (.inl i) (Sum.elim x v)⟩,
      ⟨0, if b then w a else 0, fun _ _ => by cases b <;> simp⟩, ⟨_, _, fun x v => single (.inr j) (Sum.elim x v)⟩]
  choose u c eq using term
  refine ⟨⟨∑ a, u a, θ - ∑ a, c a⟩, fun x v => decide_eq_decide.2 ?_⟩
  simp only [eq, sum_add_distrib, sub_le_iff_le_add', Finset.sum_apply]
  rw [sum_comm]
  refine iff_of_eq (congrArg (fun t => θ ≤ _ + t) (sum_congr rfl fun σ _ => ?_))
  split_ifs <;> simp

open Complexity in
/-- Every threshold circuit of depth two in the sense of the shared library is a `DepthTwoCircuit`, with at most one
more gate. So the lower bound holds for those circuits too. -/
theorem exists_depthTwoCircuit_of_inSizeDepth {ι : Type} [Fintype ι] {f : (ι → Bool) → Bool} {s : ℕ}
    (h : InSizeDepth .threshold f s 2) : ∃ C : DepthTwoCircuit ι, C.size ≤ s + 1 ∧ C.eval = f := by
  obtain ⟨C, kind, size, ⟨level, lower⟩, computes⟩ := h
  choose w θ gate using fun j => GateSet.threshold_iff_real.1 (kind j)
  choose T hT using fun j => exists_thresholdGate (C.arg j) (w j) (θ j)
  have value (x v j) (h : ∀ i, level i < level j → v i = C.value x i) : (T j).eval (Sum.elim x v) = C.value x j := by
    rw [hT, C.value_eq, gate]
    refine congrArg (fun t => decide (θ j ≤ t)) (sum_congr rfl fun a _ => ?_)
    have : (C.arg j a).value x v = C.wire x (C.arg j a) := by
      cases e : C.arg j a
      exacts [rfl, rfl, h _ (lower j a _ e)]
    rw [this]
  let bottom (j : Fin C.size) : ThresholdGate ι := ⟨fun i => (T j).weight (.inl i), (T j).threshold⟩
  have first (x j) (zero : level j = 0) : (bottom j).eval x = C.value x j :=
    Eq.trans (by simp [bottom, ThresholdGate.eval]; rfl) (value x (fun _ => false) j (by simp [zero]))
  obtain ⟨output, out⟩ : ∃ output : ThresholdGate (ι ⊕ Fin C.size),
      ∀ x, output.eval (Sum.elim x fun j => (bottom j).eval x) = C.wire x (C.out ()) := by
    obtain ⟨copy, copies⟩ := exists_thresholdGate (fun _ : Fin 1 => C.out ()) (fun _ => 1) 1
    cases e : C.out () with
    | gate j => exact ⟨T j, fun x => value x _ j fun i lt => first x i (by omega)⟩
    | input i => exact ⟨copy, fun x => by rw [copies, e]; cases h : x i <;> simp [h]⟩
    | const b => exact ⟨copy, fun x => by rw [copies, e]; cases b <;> simp⟩
  exact ⟨⟨_, bottom, output⟩, Nat.succ_le_succ size, funext fun x =>
    (out x).trans ((C.eval_eq x ()).symm.trans (congrFun (congrFun computes x) ()))⟩

/-- Two shared ones give the inner product 0, and three give 1. -/
theorem innerProduct_examples : innerProduct ![true, true, false] ![true, true, true] = false ∧
    innerProduct ![true, true, true] ![true, true, true] = true := by decide

/-- Outside characteristic 2, the Walsh–Hadamard matrix has full rank. -/
theorem rank_walshHadamard (F : Type) [Field F] (two : (2 : F) ≠ 0) (n : ℕ) : (walshHadamard F n).rank = 2 ^ n := by
  have inverse : walshHadamard F n * ((2 ^ n : F)⁻¹ • walshHadamard F n) = 1 := by
    rw [Matrix.mul_smul]
    ext x x'
    simp only [Matrix.smul_apply, Matrix.mul_apply, LowerBounds.hadamard_comm _ x',
      LowerBounds.sum_hadamard_mul, Matrix.one_apply]
    split_ifs <;> simp [two]
  simpa using Matrix.rank_of_isUnit _ (.of_mul_eq_one _ inverse)

/-- In characteristic 2 it has rank at most 1, so the theorems on rigidity must exclude that case. -/
theorem rank_walshHadamard_char_two (F : Type) [Field F] (two : (2 : F) = 0) (n : ℕ) :
    (walshHadamard F n).rank ≤ 1 := by
  have ones : walshHadamard F n = Matrix.vecMulVec 1 1 := by
    ext x y
    rcases LowerBounds.hadamard_eq (F := F) x y with h | h <;>
      rw [h, Matrix.vecMulVec_apply, Pi.one_apply, Pi.one_apply, mul_one]
    exact neg_eq_of_add_eq_zero_left (one_add_one_eq_two.trans two)
  exact ones ▸ Matrix.rank_vecMulVec_le _ _

/-- The Walsh–Hadamard matrix itself meets the hypotheses on probabilistic sign rank, with `R = 2 ^ n`, `B = 2`, `γ = 1`
and `p = 0`. -/
theorem exists_law_with_right_signs (n : ℕ) : ∃ μ : Law (Matrix (Bits n) (Bits n) ℝ),
    (∀ P ∈ μ.support, P.rank ≤ 2 ^ n ∧ ∀ x y, 1 ≤ |P x y| ∧ |P x y| ≤ 2 ^ (2 : ℝ)) ∧
    (∀ x y, walshHadamard ℝ n x y = 1 → 0 + 1 ≤ μ.pr fun P => 0 < P x y) ∧
    ∀ x y, walshHadamard ℝ n x y = -1 → (μ.pr fun P => 0 < P x y) ≤ 0 := by
  refine ⟨.pure (walshHadamard ℝ n), fun P mem => ?_, fun x y h => ?_, fun x y h => ?_⟩
  · obtain rfl : P = walshHadamard ℝ n := by simpa using mem
    refine ⟨(rank_walshHadamard ℝ two_ne_zero n).le, fun x y => ?_⟩
    rcases LowerBounds.hadamard_eq (F := ℝ) x y with h | h <;> rw [h] <;> norm_num
  all_goals norm_num [Law.pr_pure, h]

/-- One quantifier over `ℓ` bits is a cover by `2 ^ ℓ` rectangles, as in nondeterministic communication. -/
theorem hasQuantifiers_one {n ℓ : ℕ} {P : Bits n → Bits n → Prop} :
    HasQuantifiers ℓ 1 P ↔ ∃ A B : Bits ℓ → Set (Bits n), ∀ x y, P x y ↔ ∃ u, x ∈ A u ∧ y ∈ B u := by
  refine ⟨fun ⟨Q, base, h⟩ => ?_, fun ⟨A, B, h⟩ => ⟨fun u x y => x ∉ A u ∨ y ∉ B u, fun _ => ⟨_, _, fun _ _ => .rfl⟩, ?_⟩⟩
  · choose alice bob eq using base
    exact ⟨fun u => {x | ¬alice u x}, fun u => {y | ¬bob u y}, by simp [h, eq]⟩
  · simpa using h

/-- Set disjointness is in the polynomial hierarchy of communication complexity. -/
theorem disjointness_mem_PHcc : (fun _ x y => ∀ i, ¬(x i ∧ y i) : Problem) ∈ PHcc := by
  refine ⟨fun n => Nat.clog 2 n + 1, 4, by fun_prop, fun n => ?_⟩
  have few : #(univ : Finset (Fin n)) ≤ 2 ^ (Nat.clog 2 n + 1) := by
    have := Nat.le_pow_clog one_lt_two n
    rw [card_univ, Fintype.card_fin]
    omega
  exact (InDelta.all few fun i _ => ((InDelta.alice (k := 0) (· i)).and (.bob (· i))).not).yes.congr (by simp)

/-- At most `2 ^ 2 ^ (n + 1 + ℓ k)` relations can be written with `k` quantifiers over `ℓ` bits. -/
theorem count_hasQuantifiers (n ℓ k : ℕ) : ∃ S : Finset (Bits n → Bits n → Prop),
    #S ≤ 2 ^ 2 ^ (n + 1 + ℓ * k) ∧ ∀ P, HasQuantifiers ℓ k P → P ∈ S := by
  classical
  induction k with
  | zero =>
    refine ⟨univ.image fun (c : (Bits n → Bool) × (Bits n → Bool)) x y => c.1 x ∨ c.2 y,
      card_image_le.trans (by simp [pow_succ, pow_mul]), fun P ⟨alice, bob, h⟩ => ?_⟩
    exact mem_image.2 ⟨((alice ·), (bob ·)), mem_univ _, by funext x y; simp [h]⟩
  | succ k ih =>
    obtain ⟨S, few, all⟩ := ih
    refine ⟨univ.image fun (Q : Bits ℓ → S) x y => ∃ u, ¬(Q u).1 x y, card_image_le.trans ?_, fun P ⟨Q, hQ, h⟩ => ?_⟩
    · rw [mul_add_one, ← add_assoc, pow_add _ _ ℓ, pow_mul]
      simpa using Nat.pow_le_pow_left few (2 ^ ℓ)
    · exact mem_image.2 ⟨fun u => ⟨Q u, all _ (hQ u)⟩, mem_univ _, by funext x y; exact propext (h x y).symm⟩

/-- By counting, some function needs nearly `n` quantified bits. -/
theorem exists_not_hasQuantifiers (n : ℕ) : ∃ f : Bits n → Bits n → Bool,
    ∀ ℓ < n, ∀ k < n, ℓ * k + 2 ≤ n → ¬HasQuantifiers ℓ k fun x y => f x y := by
  classical
  obtain small | ⟨t, rfl⟩ : n < 2 ∨ ∃ t, n = t + 2 := (lt_or_ge n 2).imp id Nat.exists_eq_add_of_le'
  · exact ⟨default, fun _ _ _ _ _ => by omega⟩
  choose S few all using count_hasQuantifiers (t + 2)
  by_contra! easy
  let pairs := {p ∈ range (t + 2) ×ˢ range (t + 2) | p.1 * p.2 ≤ t}
  have pairs_lt : #pairs < 2 ^ 2 ^ (2 * t + 3) :=
    calc #pairs ≤ (t + 2) * (t + 2) := (card_filter_le _ _).trans (by simp)
      _ < 2 ^ (t + 2) * 2 ^ (t + 2) := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
      _ ≤ _ := by
        have := Nat.lt_two_pow_self (n := 2 * t + 3)
        rw [← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)
  refine lt_irrefl #(univ : Finset (Bits (t + 2) → Bits (t + 2) → Bool)) ?_
  calc _ ≤ #(pairs.biUnion fun p => S p.1 p.2) := by
        refine card_le_card_of_injOn (fun f x y => f x y = true) (fun f _ => ?_) fun f _ g _ same => ?_
        · obtain ⟨ℓ, hℓ, k, hk, le, h⟩ := easy f
          exact mem_biUnion.2 ⟨(ℓ, k), by simpa [pairs, hℓ, hk] using le, all _ _ _ h⟩
        · funext x y; simpa using congrFun (congrFun same x) y
    _ ≤ #pairs * 2 ^ 2 ^ (2 * t + 3) := card_biUnion_le_card_mul _ _ _ fun p hp => (few _ _).trans <|
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by have := (mem_filter.1 hp).2; omega))
    _ < 2 ^ 2 ^ (2 * t + 3) * 2 ^ 2 ^ (2 * t + 3) := Nat.mul_lt_mul_of_pos_right pairs_lt (Nat.two_pow_pos _)
    _ = _ := by
      simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_add, ← pow_mul]
      congr 1; ring

/-- Not every problem is in `PSPACEcc`. -/
theorem exists_not_mem_PSPACEcc : ∃ f, f ∉ PSPACEcc := by
  choose f hard using exists_not_hasQuantifiers
  refine ⟨f, fun ⟨ℓ, k, hℓ, hk, easy⟩ => ?_⟩
  have small : ∀ᶠ n in Filter.atTop, ℓ n < n ∧ k n < n ∧ ℓ n * k n + 2 ≤ n := by growth
  obtain ⟨n, h₁, h₂, h₃⟩ := small.exists
  exact hard n _ h₁ _ h₂ h₃ (easy n)

/-- Every function has a circuit of depth two after preprocessing. -/
theorem exists_circuitAfterPreprocessing {n : ℕ} (f : Bits n → Bits n → Bool) :
    HasCircuitAfterPreprocessing f (2 ^ n + 1) 2 := by
  have guess : HasQuantifiers n 1 fun x y => f x y :=
    ⟨fun u x y => u ≠ x ∨ ¬f u y, fun _ => ⟨_, _, fun _ _ => .rfl⟩, by simp⟩
  simpa using guess.circuit

private theorem prod_indicators {V : Type} [Fintype V] {p : V → Prop} {q : Prop} {_ : DecidablePred p} [Decidable q]
    (h : (∀ v, p v) ↔ q) : ∏ v, (if p v then 1 else 0 : ℝ) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (if_congr h rfl rfl)

/-- Straight wires, with a node at each end, are a network that computes the identity. -/
theorem exists_straight_network {ι : Type} [Fintype ι] [DecidableEq ι] (input output : ι → Plane) :
    ∃ G : Network input output, G.IsIntegral ∧ G.value = 1 ∧ G.length = ∑ i, dist (input i) (output i) := by
  let node := Fintype.equivFin (ι ⊕ ι)
  let wire := Fintype.equivFin ι
  -- A node tests that the bit on its wire equals the bit that enters or leaves there.
  let G : Network input output :=
    { nodes := _, wires := _
      place := fun v => (node.symm v).elim input output
      ends := fun w => (node (.inl (wire.symm w)), node (.inr (wire.symm w)))
      inputNode := fun i => node (.inl i)
      outputNode := fun i => node (.inr i)
      place_inputNode := by simp
      place_outputNode := by simp
      entry := fun _ z x y => if ∀ w, (∀ i, z w = x i) ∧ ∀ i, z w = y i then 1 else 0 }
  have integral : G.IsIntegral := fun v z x y => by
    dsimp only [G]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  refine ⟨G, integral, ?_, by rw [Network.length, ← Equiv.sum_comp wire]; simp [G]⟩
  ext y x
  have tests (z : Bits G.wires) : ∏ v, G.entry v (z ·) (x ·) (y ·) =
      if z = x ∘ wire.symm then if y = x then 1 else 0 else 0 := by
    simp only [G]
    rw [← ite_and]
    refine prod_indicators ⟨fun h => ?_, ?_⟩
    · have hx (w) : z w = x (wire.symm w) := (h _ ⟨w, .inl rfl⟩).1 ⟨_, rfl⟩
      have hy (w) : z w = y (wire.symm w) := (h _ ⟨w, .inr rfl⟩).2 ⟨_, rfl⟩
      exact ⟨funext hx, funext fun i => by simpa using (hy (wire i)).symm.trans (hx _)⟩
    · rintro ⟨rfl, rfl⟩ v ⟨w, hw⟩
      constructor <;> rintro ⟨i, rfl⟩ <;> exact congrArg y (by simpa using hw)
  simp only [Network.value, Matrix.of_apply, tests]
  simp [Matrix.one_apply]

/-- The crossing itself is a network, of length exactly `X.length`. So the hypotheses of the theorem on crossings can
be met, with a saving of zero. -/
theorem Crossing.exists_network (X : Crossing) : ∃ G : X.Network, G.IsIntegral ∧ G.value = 1 ∧ G.length = X.length :=
  (exists_straight_network _ _).imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.trans (by simp [Crossing.length, Fintype.sum_sum_type])⟩

/-- Straight wires are also a sum of networks without any wire, one for each string. -/
theorem exists_wireless_networks {ι : Type} [Fintype ι] [DecidableEq ι] (input output : ι → Plane) :
    ∃ G : (ι → Bool) → Network input output, (∀ u, (G u).IsIntegral ∧ (G u).length = 0) ∧ ∑ u, (G u).value = 1 := by
  let node := Fintype.equivFin (ι ⊕ ι)
  -- A node tests that the bit that enters or leaves there is the bit of `u`.
  let G (u : ι → Bool) : Network input output :=
    { nodes := _, wires := 0
      place := fun v => (node.symm v).elim input output
      ends := Fin.elim0
      inputNode := fun i => node (.inl i)
      outputNode := fun i => node (.inr i)
      place_inputNode := by simp
      place_outputNode := by simp
      entry := fun _ _ x y => if (∀ i, x i = u i) ∧ ∀ i, y i = u i then 1 else 0 }
  refine ⟨G, fun u => ⟨fun v z x y => ?_, by simp [Network.length, G]⟩, ?_⟩
  · dsimp only [G]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  have tests (u y x) : (G u).value y x = if u = x then if y = x then 1 else 0 else 0 := by
    simp only [Network.value, Matrix.of_apply, G, Fintype.sum_unique]
    rw [← ite_and]
    refine prod_indicators ⟨fun h => ?_, ?_⟩
    · have hx : u = x := funext fun i => ((h _).1 ⟨i, rfl⟩).symm
      exact ⟨hx, funext fun i => hx ▸ (h _).2 ⟨i, rfl⟩⟩
    · rintro ⟨rfl, rfl⟩ v
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  ext y x
  simp [Matrix.sum_apply, tests, Matrix.one_apply]

/-- All hypotheses of the theorem on crossings hold together for `D = 2 ^ (n₁ + n₂)` networks that save the whole
length. So the term in `log D` cannot be dropped. -/
theorem Crossing.exists_sum_saving_all (X : Crossing) :
    ∃ (G : Fin (2 ^ (X.n₁ + X.n₂)) → X.Network) (Z : Fin 1 → X.Operator ℤ) (Y : Fin 1 → X.Operator ℝ),
      (∀ i, (G i).IsIntegral ∧ (G i).length ≤ X.length - X.length) ∧ ∑ i, (1 : ℝ) • (G i).value = 1 ∧
      ∑ j : Fin 1, (2 : ℤ) ^ (j : ℕ) • Z j = 1 ∧ (∀ j, Y j ∈ Submodule.span ℝ (Set.range fun i => (G i).value)) ∧
      ∑ j, (Y j).opNorm ≤ 1 ∧ ∑ j, ((Z j).map (Int.cast : ℤ → ℝ) - Y j).opNorm ≤ 1 / 16 ∧
      4 * (1 : ℝ) ^ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ 1 := by
  obtain ⟨G, short, sum⟩ : ∃ G : _ → X.Network, _ := exists_wireless_networks _ _
  let e : Fin (2 ^ (X.n₁ + X.n₂)) ≃ (Fin X.n₁ ⊕ Fin X.n₂ → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  have sum' : ∑ i, (G (e i)).value = 1 := (e.sum_comp fun u => (G u).value).trans sum
  refine ⟨G ∘ e, fun _ => 1, fun _ => 1, fun i => ⟨(short _).1, ((short _).2.trans (sub_self _).symm).le⟩,
    by simpa using sum', by simp, fun _ => sum' ▸ Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩,
    by simp, by simp, ?_⟩
  rw [Real.one_rpow, sub_half, ← Real.sqrt_eq_rpow]
  linarith [Real.sqrt_le_iff.2 (show 0 ≤ (1 / 4 : ℝ) ∧ 1 / 16 ≤ (1 / 4 : ℝ) ^ 2 by norm_num)]

/-- Three sides connect the four ends of a crossing. -/
theorem Crossing.endsConnectedBy_sides (X : Crossing) :
    X.EndsConnectedBy (dist X.a X.b + dist X.b X.c + dist X.c X.d) := by
  refine ⟨[(X.a, X.b), (X.b, X.c), (X.c, X.d)], by simp [add_assoc], ?_⟩
  have step := Relation.EqvGen.rel (r := fun u v => (u, v) ∈ [(X.a, X.b), (X.b, X.c), (X.c, X.d)])
  have b := step X.a X.b (by simp)
  have c := b.trans _ _ _ (step X.b X.c (by simp))
  have d := c.trans _ _ _ (step X.c X.d (by simp))
  simp only [List.forall_mem_cons]
  exact ⟨b, c, d, nofun⟩

/-- The diagonals of a square are a crossing, for any numbers of bits. -/
theorem exists_crossing (n₁ n₂ : ℕ) : ∃ X : Crossing, X.n₁ = n₁ ∧ X.n₂ = n₂ :=
  have centre (z : Plane) : 0 ∈ openSegment ℝ (-z) z := by simpa using mem_openSegment_sub_add (𝕜 := ℝ) 0 z
  ⟨⟨-1, -Complex.I, 1, Complex.I, n₁, n₂, by simp +contextual [LinearIndependent.pair_iff, Complex.ext_iff],
    0, centre _, centre _⟩, rfl, rfl⟩

end ThresholdCircuits
