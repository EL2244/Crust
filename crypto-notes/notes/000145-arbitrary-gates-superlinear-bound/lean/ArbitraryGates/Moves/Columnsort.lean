import ArbitraryGates.Moves.Tools
import ArbitraryGates.Background.Columnsort

/-! # Large sets (Lemma 10.4)

Sets that are larger than a group are sorted by columnsort. One use of it makes the addresses almost half as long again,
and multiplies the cost for each item by 5. So addresses that are `2 * L` times as long cost a factor of O(L⁵), and the
longer keys cost another factor of O(L). The paper counts the gates between the rounds separately, so that it has 4 in
place of 5 and saves a factor of `L`. We can afford not to: the sparse send-receive, which uses this lemma, then takes
O(L) passes instead of O(1), and that is still efficient. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear Columnsort
set_option synthInstance.maxSize 4096
variable {O : Oracle} {ω : Type} {G L N b c h k l m q r u v w : ℕ}

/-! ## From small and large items to keys -/

/-- `y` results from sorting each column of `x`. -/
def SortsColumns (C : Columns q m) (x y : Fin (q * m) → Word k × ω) : Prop :=
  ∀ c, IsSortOf (fun j => x (C.place (c, j))) fun j => y (C.place (c, j))

section
variable {C : Columns q m} {x y : Fin (q * m) → Word k × ω}

theorem SortsColumns.permutes (sorts : SortsColumns C x y) : ∃ σ : Equiv.Perm (Fin (q * m)), y = x ∘ σ := by
  choose σ moved using fun c => (sorts c).1
  refine ⟨C.place.symm.trans (((Equiv.refl _).prodShear σ).trans C.place), funext ?_⟩
  exact C.place.surjective.forall.2 fun (c, j) => by simpa using congrFun (moved c) j

/-- For any threshold, call an item small if its key is at most the threshold. -/
theorem SortsColumns.round (sorts : SortsColumns C x y) (θ : ℕ) :
    Round C (fun p => num (x p).1 ≤ θ) fun p => num (y p).1 ≤ θ := by
  intro c j
  obtain ⟨⟨σ, moved⟩, sorted⟩ := sorts c
  have same : count (fun i => num (y (C.place (c, i))).1 ≤ θ) = count fun i => num (x (C.place (c, i))).1 ≤ θ :=
    card_equiv σ fun i => by simp [show y (C.place (c, i)) = _ from congrFun moved i]
  rw [← same, count]
  convert (Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := θ) sorted).symm

end

/-- **The zero-one principle.** The four rounds put the small items first for every threshold, so they sort. -/
theorem isSortOf_of_rounds {x₀ x₁ x₂ x₃ x₄ : Fin (q * (2 * h)) → Word k × ω} (rows : q ∣ 2 * h) (long : q * q ≤ h)
    (first : SortsColumns (intervals q _) x₀ x₁) (second : SortsColumns (residues q _) x₁ x₂)
    (third : SortsColumns (intervals q _) x₂ x₃) (fourth : SortsColumns (shiftedIntervals q h) x₃ x₄) :
    IsSortOf x₀ x₄ := by
  constructor
  · obtain ⟨σ₁, rfl⟩ := first.permutes
    obtain ⟨σ₂, rfl⟩ := second.permutes
    obtain ⟨σ₃, rfl⟩ := third.permutes
    obtain ⟨σ₄, rfl⟩ := fourth.permutes
    exact ⟨σ₁ * σ₂ * σ₃ * σ₄, rfl⟩
  · intro p p' le
    obtain ⟨t, sorted⟩ :=
      four_rounds rows long (first.round _) (second.round _) (third.round _) (fourth.round (num (x₄ p').1))
    exact (sorted p).1 (Nat.lt_of_le_of_lt le (Nat.lt_of_not_le fun back => (sorted p').2 back le_rfl))

/-! ## The program -/

variable [Strings ω]

/-- One round: the columns are sorted side by side. Gathering them is a matter of wiring. -/
theorem CanSort.columns (sort : CanSort O G m k ω c) (pos : 0 < q) (batch : G ∣ N * q) (C : Columns q m) :
    Solves O N (fun _ => True) (SortsColumns (k := k) (ω := ω) C) (q * c + 3 * (q * m * (k + len ω)) + 4) := by
  have : Nonempty (Fin q) := ⟨⟨0, pos⟩⟩
  refine ((Solves.each sort (Fin q) (by simpa using batch)).start (s := 0)
    fun (x : Fin (q * m) → Word k × ω) c j => x (C.place (c, j))).output (s := 0)
    (fun z p => z.2 (C.place.symm p).1 (C.place.symm p).2) (fun x y sorted c => ?_) (by simp) (by gates)
    (by lengths; omega)
  simpa only [Equiv.symm_apply_apply] using sorted c

/-- Four rounds cost four times `v` for each item. The gates between them cost at most `v`. -/
theorem CanSort.columnsort (sort : CanSort O G (2 * h) k ω (2 * h * v)) (pos : 0 < q) (rows : q ∣ 2 * h)
    (long : q * q ≤ h) (batch : G ∣ N * q) (items : 12 * (k + len ω) + 16 ≤ v) :
    CanSort O N (q * (2 * h)) k ω (q * (2 * h) * (5 * v)) := by
  have round := sort.columns pos batch
  have program := (((round (intervals q _)).next (s := 0) (round (residues q _)) (·.2)).next (s := 0)
    (round (intervals q _)) (·.2)).next (s := 0) (round (shiftedIntervals q h)) (·.2)
  have places : 0 < q * (2 * h) := Nat.mul_pos pos (by have := Nat.mul_pos pos pos; omega)
  refine (program.weaken ?_ (by simp)).le (by linarith [Nat.mul_le_mul_left (q * (2 * h)) items])
  rintro x₀ x₄ ⟨x₃, ⟨x₂, ⟨x₁, first, second⟩, third⟩, fourth⟩
  exact isSortOf_of_rounds rows long first second third fourth

/-- Doubling the address length takes two uses of columnsort, and so it costs a factor of 25. -/
theorem CanSort.doubling (sort : CanSort O G (2 ^ b) k ω (2 ^ b * v)) (large : 30 ≤ b)
    (items : 12 * (k + len ω) + 16 ≤ v) (i : ℕ) (longer : b ≤ r) (bounded : r ≤ 2 ^ i * b) :
    ∀ N, G ∣ N * 2 ^ (r - b) → CanSort O N (2 ^ r) k ω (2 ^ r * (25 ^ i * v)) := by
  -- `Sorts r v` says that sets of `2 ^ r` places are sorted at the cost `v` for each item.
  let Sorts (r v : ℕ) := ∀ N, G ∣ N * 2 ^ (r - b) → CanSort O N (2 ^ r) k ω (2 ^ r * v)
  have step {r v' : ℕ} (sorts : Sorts r v') (r' : ℕ) (range : b ≤ r ∧ r ≤ r' ∧ 2 * r' < 3 * r ∧ v ≤ v') :
      Sorts r' (5 * v') := fun N batch => by
    obtain ⟨a, s, rfl, rfl⟩ : ∃ a s, r = a + 1 ∧ r' = s + r := ⟨r - 1, r' - r, by omega⟩
    have columns := sorts (N * 2 ^ s) (by rwa [Nat.add_sub_assoc range.1, Nat.pow_add, ← Nat.mul_assoc] at batch)
    rw [Nat.pow_succ'] at columns
    rw [Nat.pow_add, Nat.pow_succ']
    exact columns.columnsort (Nat.two_pow_pos s) ((Nat.pow_dvd_pow 2 (by omega)).mul_left 2)
      (by rw [← Nat.pow_add]; exact two_pow_le) dvd_rfl (by omega)
  show Sorts r _
  induction i generalizing r with
  | zero =>
    obtain rfl : r = b := by omega
    exact fun N batch => (Solves.batch sort (by simpa using batch)).le (by simp)
  | succ i ih =>
    have : b ≤ 2 ^ i * b := Nat.le_mul_of_pos_left b (Nat.two_pow_pos i)
    have : v ≤ 25 ^ i * v := Nat.le_mul_of_pos_left v (by positivity)
    rw [Nat.pow_succ', Nat.mul_assoc] at bounded
    rw [show 25 ^ (i + 1) * v = 5 * (5 * (25 ^ i * v)) by ring]
    have half := ih (r := min r (2 ^ i * b)) (by omega) (by omega)
    exact step (step half (min r (7 * (2 ^ i * b) / 5)) (by omega)) r (by omega)

/-- **Lemma 10.4.** Sorting sets of `2 ^ r` places is more expensive than sorting groups only by a factor of O(L⁶). -/
theorem Sorter.longer (S : Sorter O G b w u) (power : L = 2 ^ l) (large : 30 ≤ b) (longer : b ≤ r)
    (bounded : r ≤ 2 * (L * b)) (short : r ≤ w) (batch : G ∣ N * 2 ^ (r - b)) :
    Sorter O N r w (10 ^ 5 * (L ^ 6 * u)) := by
  obtain ⟨sort, -, -, words, guesses⟩ := S
  have base : 0 < L := power ▸ Nat.two_pow_pos l
  refine ⟨fun k n ω _ _ keys fits => ?_, by omega, short, by cost, by cost⟩
  have groups : CanSort O G (2 ^ b) n ω (2 ^ b * (40 * (k * (L * u)))) :=
    Solves.le (sort (2 * k * L) n ω (by positivity) (by cost) (by cost))
  refine Solves.le (groups.doubling large (by cost) (l + 1) longer (by rwa [pow_succ', mul_assoc, ← power]) N batch) ?_
  have rounds : 25 ^ l ≤ L ^ 5 := by rw [power, ← pow_mul, pow_mul']; exact Nat.pow_le_pow_left (by omega) l
  calc _ = 2 ^ r * (k * (1000 * (25 ^ l * L * u))) := by ring
    _ ≤ 2 ^ r * (k * (10 ^ 5 * (L ^ 5 * L * u))) := by gcongr; omega

end ArbitraryGates
