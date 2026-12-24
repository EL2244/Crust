import ShannonKEM.Quantum.Simulation.Comparisons
/-!
# Reading a table in superposition

The solver has no memory that it can read at an address in superposition, so a circuit has to touch
every entry of the table. This one uses a gate for every 14 or 15 bits, by the method of four
Russians.

Between Hadamard gates, adding an entry `T` to the answer register `y` is the same as multiplying by
`(-1)^⟨y, T⟩`. So we cut `y` into pieces of ten bits and compute all 1024 sums of the bits of each
piece. Ten bits of an entry then name one of these sums, and a single gate takes the indicator of the
entry and two such sums. The table is divided among workers, each with 128 × 128 entries and its own
sums.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.Gadget
open Classical Sum Function
variable {W U V Side Lane : Type} {s : ℕ}

/-- All sums of some of `s` bits. -/
theorem sums (s : ℕ) :
    Writes (2 ^ s * 2) (2 ^ s * 2) fun _ (_ : Bits W) (y u : Bits (Fin s)) => ∑ j, y j * u j := by
  induction s with
  | zero => exact Gadget.congr zeros (by norm_num) (by norm_num) (by simp) fun _ _ _ => rfl
  | succ s ih =>
    have more := inTurn fun u : Bits (Fin s) =>
      gate₂ (W := W) (ι := Fin (s + 1) ⊕ Bits (Fin s)) (· + ·) (inl 0) (inr u) inl_ne_inr
    have count : (Fintype.card (Bits (Fin s)) : ℝ) = 2 ^ s := by
      rw [Fintype.card_pi_const, ZMod.card]; push_cast; rfl
    have cost : (2 : ℝ) ^ s * 2 + 2 ^ s * 2 ≤ 2 ^ (s + 1) * 2 := by rw [pow_succ]; linarith
    have two : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rw [count] at more
    refine ((within ih Fin.succ (fun _ _ => Fin.succ_inj.1) id).andThen more).keep
      (fun u : Bits (Fin (s + 1)) => if u 0 = 0 then inl (Fin.tail u) else inr (Fin.tail u, ()))
      (fun u v h => ?_) cost cost (fun _ _ y u => ?_) (by simp)
    · have same : u 0 = v 0 ∧ Fin.tail u = Fin.tail v := by
        rcases two (u 0) with hu | hu <;> rcases two (v 0) with hv | hv <;> simpa [hu, hv] using h
      rw [← Fin.cons_self_tail u, same.1, same.2, Fin.cons_self_tail]
    · rcases two (u 0) with hu | hu <;> simp [hu, Fin.sum_univ_succ, Fin.tail]

/-- One gate reads an indicator and the two sums that `2 s` bits of the table name. -/
theorem cell (hs : s ≤ 10) : Signs 1 1
    fun _ (c : Bits (Bool × Fin s)) (x : Bits (Unit ⊕ Bool × Bits (Fin s))) =>
      x (inl ()) * ∑ b, x (inr (b, fun j => c (b, j))) := by
  have fixed := signOf (W := Bool × Fin s) (J := Unit ⊕ Bool) (by simp)
    ⟨Sum.map id (·, (0 : Bits (Fin s))), injective_id.sumMap fun _ _ h => congrArg Prod.fst h⟩
    fun x => x (inl ()) * ∑ b, x (inr b)
  obtain ⟨π, chosen, others, first⟩ := select s (fun u => inr (true, u)) (fun _ _ h => by simpa using h)
    (Prod.mk true) (0 + 2 ^ s * 8) (fixed.waste (by linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hs]))
  obtain ⟨π', chosen', others', both⟩ :=
    select s (fun u => inr (false, u)) (fun _ _ h => by simpa using h) (Prod.mk false) 0 first
  exact both.signs le_rfl le_rfl fun _ c x => by
    simp [chosen, chosen', others c (inl ()), others' c (inl ()), others c (inr (false, 0)),
      others' c (inr (true, fun j => c (true, j)))]

variable [Fintype U] [Fintype V] [Fintype Side] [AddCommGroup Side] [Fintype Lane]

/-- The indicators of a worker's entries. An address has two parts, each with 128 stored values. -/
theorem indicators (hU : Fintype.card U ≤ 58) (hV : Fintype.card V ≤ 7)
    (side : Fintype.card Side = 128) : Writes 102200 340
    fun _ (c : Bits (Side × U ⊕ Side × V)) (x : Bits (U ⊕ V)) (p : (Side × Side) × Unit) =>
      truth ((∀ i, x (inl i) = c (inl (p.1.1, i))) ∧ ∀ i, x (inr i) = c (inr (p.1.2, i))) := by
  have part {U : Type} [Fintype U] {n u : ℕ} (hU : Fintype.card U ≤ u) (few : u ≤ 2 ^ n) :
      Writes (128 * (8 * u + 2 * n + 2)) (4 * n + 22) fun _ (c : Bits (Side × U)) (x : Bits U)
        (p : Side × Unit) => truth (∀ i, x i = c (p.1, i)) := by
    have : (Fintype.card U : ℝ) ≤ u := by exact_mod_cast hU
    exact (shared (equalsKey n (hU.trans few)) 7 side.le Prod.mk).congr
      (by rw [side]; push_cast; linarith) (by push_cast; linarith) (fun _ _ _ _ => rfl)
      fun _ _ _ => Finset.sum_const_zero
  have products := grid (I := Side) (J := Side)
    (gate₂ (W := Side × U ⊕ Side × V) (· * ·) (inl ()) (inr ()) inl_ne_inr) le_rfl fun _ _ => id
  exact (into (pair (within (part (n := 6) hU (by norm_num)) inl inl_injective inl)
    (within (part (n := 3) hV (by norm_num)) inr inr_injective inr)) products).keep
    (fun p => (p.1.1, p.1.2, ())) (by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp) (by norm_num [side])
    (by norm_num [side]) (fun _ _ _ _ => truth_and.symm) (by simp)

/-- One worker. Its wires hold the addresses of its entries, and then the entries. -/
theorem worker (hU : Fintype.card U ≤ 58) (hV : Fintype.card V ≤ 7) (side : Fintype.card Side = 128)
    (lanes : Fintype.card Lane = 55) (hs : s = 10) : Signs 1229000 18772
    fun _ (c : Bits ((Side × U ⊕ Side × V) ⊕ (Side × Side) × (Lane × Bool) × Fin s))
      (x : Bits ((U ⊕ V) ⊕ (Lane × Bool) × Fin s)) =>
      ∑ e : Side × Side, truth ((∀ i, x (inl (inl i)) = c (inl (inl (e.1, i)))) ∧
        ∀ i, x (inl (inr i)) = c (inl (inr (e.2, i)))) * ∑ p, x (inr p) * c (inr (e, p)) := by
  have pools : Writes 225280 2048 fun _ (_ : Bits Empty) (y : Bits ((Lane × Bool) × Fin s))
      (p : Lane × Bool × Bits (Fin s)) => ∑ j, y ((p.1, p.2.1), j) * p.2.2 j :=
    (parallel (sums s) Prod.mk (fun _ _ h => h) fun _ : Lane × Bool => id).keep
      (fun p => ((p.1, p.2.1), p.2.2)) (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl)
      (by norm_num [lanes, hs]) (by norm_num [hs]) (fun _ _ _ _ => rfl)
      fun _ _ _ => Finset.sum_const_zero
  have cells := grid (I := Side × Side) (J := Lane) (cell hs.le) (by simp [side, lanes])
    fun e l p => (inr (e, (l, p.1), p.2) : (Side × U ⊕ Side × V) ⊕ _)
  refine (into (pair (within (indicators hU hV side) inl inl_injective inl)
    (within pools inr inr_injective Empty.elim)) cells).signs (by norm_num [side, lanes])
    (by norm_num [side]) fun _ c x => Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  rfl

/-- **The look-up**, for a table of `128 n` groups of 128 entries. -/
theorem lookUp (hU : Fintype.card U ≤ 58) (hV : Fintype.card V ≤ 7) {n : ℕ} (few : n ≤ 2 ^ 12)
    (side : Fintype.card Side = 128) {Y : Type} [Fintype Y] [Nonempty Y] (hY : Fintype.card Y ≤ 1100)
    (group : Fin n × Side → U → W) (place : Side → V → W) (entry : Fin n × Side → Side → Y → W) :
    Signs (n * 1231400 + 2400) 18810 fun _ (c : Bits W) (x : Bits ((U ⊕ V) ⊕ Y)) =>
      ∑ G, ∑ l, truth ((∀ i, x (inl (inl i)) = c (group G i)) ∧ ∀ i, x (inl (inr i)) = c (place l i)) *
        ∑ p, x (inr p) * c (entry G l p) := by
  obtain ⟨Lane, _, s, lanes, hs⟩ : ∃ (Lane : Type) (_ : Fintype Lane) (s : ℕ),
    Fintype.card Lane = 55 ∧ s = 10 := ⟨Fin 55, inferInstance, 10, Fintype.card_fin _, rfl⟩
  have word : Fintype.card ((Lane × Bool) × Fin s) = 1100 := by simp [lanes, hs]
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (hY.trans word.ge)
  have padded := pair (copy (W := W) (inl : U ⊕ V → (U ⊕ V) ⊕ Y) inl_injective)
    (within (pad (W := W) e) inr inr_injective id)
  have workers := shared (worker hU hV side lanes hs) 12 (by simpa using few) fun j : Fin n =>
    ((fun p => group (j, p.1) p.2) ⧺ fun p => place p.1 p.2) ⧺
      fun p => entry (j, p.1.1) p.1.2 (invFun e p.2)
  refine (into padded workers).signs ?_ (by norm_num) fun _ c x => ?_
  · have address : (Fintype.card (U ⊕ V) : ℝ) ≤ 65 := by
      exact_mod_cast (by rw [Fintype.card_sum]; omega : Fintype.card (U ⊕ V) ≤ 65)
    have answer : (Fintype.card Y : ℝ) ≤ 1100 := by exact_mod_cast hY
    rw [Fintype.card_sum (α := U ⊕ V), word, Fintype.card_fin]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·) rfl
    (Fintype.sum_of_injective e e.injective _ _ (fun p hp => ?_) fun p => ?_).symm
  · simp only [Sum.elim_inr, extend_apply' _ _ p hp, Pi.zero_apply, zero_mul]
  · simp only [Sum.elim_inr, e.injective.extend_apply, leftInverse_invFun e.injective p]

end ShannonKEM.KEM.Simulation.Gadget
