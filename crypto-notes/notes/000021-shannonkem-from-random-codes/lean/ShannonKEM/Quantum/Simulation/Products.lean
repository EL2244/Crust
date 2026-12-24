import ShannonKEM.Quantum.Simulation.LookUp
/-!
# Multiplying by a stored matrix

These gadgets write their results on qubits, so that other gadgets can read them. They take about one
gate for every two bits of the matrix, which is good enough for small tables.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.Gadget
open Classical Sum Function
variable {W ι κ U : Type}

/-- The sum of many bits, by a binary tree. -/
theorem total (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2 ^ n →
    Writes (Fintype.card ι * 2 + 2 * n + 2) (4 * n + 2)
      fun _ (_ : Bits W) (x : Bits ι) (_ : Unit) => ∑ i, x i := by
  induction n with
  | zero =>
    intro ι _ few
    exact Gadget.congr (gate (ι := ι) (by omega) fun x => ∑ i, x i)
      (by simp) (by simp) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  | succ n ih =>
    intro ι _ few
    obtain ⟨b, r, count, odd, half⟩ : ∃ b r, Fintype.card ι = b + b + r ∧ r ≤ 1 ∧ b + r ≤ 2 ^ n :=
      ⟨Fintype.card ι / 2, Fintype.card ι % 2, by omega⟩
    obtain ⟨e⟩ : Nonempty ((Fin b ⊕ Fin b) ⊕ Fin r ≃ ι) := ⟨Fintype.equivOfCardEq (by simp [count])⟩
    have level := pair (within (bitwise₂ (W := W) (ι := Fin b) (· + ·))
      (e ∘ inl) (e.injective.comp inl_injective) id) (copy (e ∘ inr) (e.injective.comp inr_injective))
    refine (into level (ih (Fin b ⊕ Fin r) (by simpa using half))).congr ?_
      (by push_cast; linarith) (fun _ _ x _ => ?_) fun _ _ _ => rfl
    · have : (r : ℝ) ≤ 1 := by exact_mod_cast odd
      simp only [count, Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    · rw [← Fintype.sum_equiv e (fun i => x (e i)) x fun _ => rfl]
      simp only [Fintype.sum_sum_type, elim_inl, elim_inr, Finset.sum_add_distrib, comp_apply]

variable [Fintype ι] [Fintype κ] [Fintype U]

/-- A matrix with eight columns. Each row picks one of the 256 sums of the input bits. -/
theorem timesByte {s : ℕ} (hs : s = 8) : Writes (512 + Fintype.card κ * 2) (512 + Fintype.card κ * 2)
    fun _ (c : Bits (κ × Fin s)) (x : Bits (Fin s)) k => ∑ j, x j * c (k, j) := by
  obtain ⟨place, first⟩ : ∃ e : Unit ↪ Bits (Fin s), e () = 0 := ⟨⟨fun _ => 0, fun _ _ _ => rfl⟩, rfl⟩
  have pick (k : κ) : Writes 2 2 fun _ (c : Bits (κ × Fin s)) (x : Bits (Bits (Fin s))) (_ : Unit) =>
      x fun j => c (k, j) := by
    obtain ⟨π, chosen, -, pick⟩ := select s (fun u => u) injective_id (Prod.mk k) 0
      ((controlled (by simp) place none fun x => x ()).waste (by norm_num [hs]))
    exact pick.congr le_rfl le_rfl (by simp [first, chosen]) fun _ _ _ => rfl
  exact (into (sums s) (inTurn pick)).keep (·, ()) (fun _ _ h => congrArg Prod.fst h)
    (by norm_num [hs]) (by norm_num [hs]) (fun _ _ _ _ => rfl) fun _ _ _ => Finset.sum_const_zero

/-- **A stored matrix times a vector** of at most `n` bytes. -/
theorem timesMatrix {n m : ℕ} (bytes : Fintype.card ι ≤ n * 8) (few : n ≤ 2 ^ 20)
    (rows : Fintype.card κ ≤ m) (matrix : κ → ι → W) :
    Writes (n * (528 + 4 * m) + 42 * m) (2 * m + 596)
      fun _ (c : Bits W) (x : Bits ι) k => ∑ i, x i * c (matrix k i) := by
  have m1 : (Fintype.card κ : ℝ) ≤ m := Nat.cast_le.2 rows
  rcases isEmpty_or_nonempty ι with empty | _
  · exact Gadget.congr zeros (by positivity) (by positivity)
      (fun _ _ _ _ => (Finset.sum_eq_zero fun i _ => isEmptyElim i).symm) fun _ _ _ => rfl
  obtain ⟨s, hs⟩ : ∃ s, s = 8 := ⟨_, rfl⟩
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin n × Fin s) := Embedding.nonempty_of_card_le (by simpa [hs] using bytes)
  have parts : Writes (n * (512 + Fintype.card κ * 2)) (512 + Fintype.card κ * 2)
      fun _ (c : Bits W) (x : Bits (Fin n × Fin s)) (p : Fin n × κ) =>
        ∑ j, x (p.1, j) * c (matrix p.2 (invFun e (p.1, j))) :=
    (parallel (timesByte (κ := κ) hs) Prod.mk (fun _ _ h => h)
      fun (b : Fin n) p => matrix p.1 (invFun e (b, p.2))).congr (by simp) le_rfl (fun _ _ _ _ => rfl)
      fun _ _ _ => Finset.sum_const_zero
  have totals := parallel (total (W := W) 20 (Fin n) (by simpa using few)) (fun (k : κ) b => (b, k))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl) fun _ => id
  refine (into (pad e) (into parts totals)).keep (·, ()) (fun _ _ h => congrArg Prod.fst h) ?_
    (by push_cast; linarith) (fun _ c x k => ?_) fun _ _ _ => Finset.sum_const_zero
  · have : (Fintype.card ι : ℝ) ≤ n * 8 := by exact_mod_cast bytes
    rw [Fintype.card_fin]
    push_cast
    linarith [mul_le_mul_of_nonneg_left m1 (Nat.cast_nonneg n)]
  refine (Fintype.sum_prod_type fun p => extend e x 0 p * c (matrix k (invFun e p))).symm.trans
    (Fintype.sum_of_injective e e.injective _ _ (fun p hp => ?_) fun p => ?_).symm
  · simp only [extend_apply' _ _ p hp, Pi.zero_apply, zero_mul]
  · simp only [e.injective.extend_apply, leftInverse_invFun e.injective p]

/-- All products of a bit of one register and a bit of another. -/
theorem outer {a b : ℕ} (ha : Fintype.card ι = a) (hb : Fintype.card κ = b) (few : a ≤ 512 ∧ b ≤ 512) :
    Writes (6 * a * b) 42 fun _ (_ : Bits W) (x : Bits (ι ⊕ κ)) (p : ι × κ) => x (inl p.1) * x (inr p.2) := by
  have copies := pair (within (fanOut (W := W) (ι := ι) 9 κ (by omega)) inl inl_injective id)
    (within (fanOut (W := W) (ι := κ) 9 ι (by omega)) inr inr_injective id)
  have products := within (bitwise₂ (W := W) (ι := ι × κ) (· * ·)) (Sum.map (fun p => (p.2, p.1)) id)
    (Injective.sumMap (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl) injective_id) id
  exact (into copies products).congr (by simp only [Fintype.card_prod, ha, hb]; push_cast; linarith)
    (by norm_num) (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- **Reading a small table**, with at most `8 n` entries: compare the address with all stored ones,
and multiply the results by the table. -/
theorem readEntry {n : ℕ} (room : Fintype.card ι ≤ n * 8) (few : n ≤ 2 ^ 20) (hU : Fintype.card U ≤ 48)
    (hκ : Fintype.card κ ≤ 1200) (key : ι → U → W) (entry : ι → κ → W) :
    Writes (n * 8520 + 50400) 3080
      fun _ (c : Bits W) (x : Bits U) k => ∑ e, truth (∀ i, x i = c (key e i)) * c (entry e k) := by
  have entries : (Fintype.card ι : ℝ) ≤ n * 8 := by exact_mod_cast room
  have short : (Fintype.card U : ℝ) ≤ 48 := by exact_mod_cast hU
  have found : Writes (n * 8 * 398) 78 fun _ (c : Bits W) (x : Bits U) e => truth (∀ i, x i = c (key e i)) :=
    (shared (equalsKey (ι := U) 6 (by omega)) 23 (by omega) key).keep (·, ())
      (fun _ _ h => congrArg Prod.fst h)
      ((mul_le_mul_of_nonneg_left (by push_cast; linarith) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right entries (by norm_num)))
      (by norm_num) (fun _ _ _ _ => rfl) fun _ _ _ => Finset.sum_const_zero
  exact (into found (timesMatrix room few hκ fun k e => entry e k)).congr
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) (fun _ _ _ _ => rfl) fun _ _ _ => rfl

end ShannonKEM.KEM.Simulation.Gadget
