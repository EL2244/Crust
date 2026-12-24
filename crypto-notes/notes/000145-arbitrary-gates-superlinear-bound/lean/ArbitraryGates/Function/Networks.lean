import ArbitraryGates.Statements
import ArbitraryGates.Function.Parts
import ArbitraryGates.Function.StableSort
import ArbitraryGates.Background.Cost
import ArbitraryGates.Bets.Restriction
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Circuit.Sorting

/-! # Sorting networks compute the explicit functions

Batcher's network sorts the blocks of one level with O(log² n) gates for each bit. At most log n levels are allowed, so
a circuit can sort at all of them and output the result that the control string asks for. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Superlinear Parts
variable {n L j W k w r : ℕ}

/-- An ordinary gate has two wires. -/
theorem hasWires_of_hasCirc {α β : Type} [Strings α] [Bits β] {f : α → β} {s : ℕ} (h : HasCirc f s) :
    HasWires f (2 * s) := by
  obtain ⟨C, binary, small, computes⟩ :=
    hasCirc_iff_mapInSize.1 (isProj_truthValues.comp_circ (h.comp_proj isProj_ofTruthValues))
  refine ⟨C, ?_, fun x => by simp [computes]⟩
  rw [C.wires_eq_sum]
  exact (sum_le_sum (g := fun _ => 2) fun g _ => binary g).trans (by simp; omega)

/-- A sorting network becomes stable if each key is followed by the index of its word. -/
theorem hasCirc_sortBlock (size : W = 2 ^ r) (pos : 0 < r) (short : k + r ≤ w) :
    HasCirc (fun x : (Fin W → Word k) × (Fin W → Word w) => sortBlock x.1 x.2) (20 * (r * r * (W * w))) := by
  subst size
  let items (x : (Fin (2 ^ r) → Word k) × (Fin (2 ^ r) → Word w)) (i) := (bin (k + r) (stableKey x.1 i), x.2 i)
  have prepare : HasCirc items (2 ^ r * (5 * (k + r))) := by unfold items stableKey; gates
  have network := Batcher.hasCirc_sort (key := fun item : Word (k + r) × Word w => num item.1) (c := 6 * (k + r))
    (by gates) (2 ^ r)
  have words : HasCirc (fun (y : Fin (2 ^ r) → Word (k + r) × Word w) p => (y p).2) 0 := by gates
  rw [Nat.clog_pow 2 r one_lt_two, sq] at network
  refine ((words.comp (network.comp prepare)).mono (by cost)).congr fun x => ?_
  obtain ⟨σ, permuted⟩ := Batcher.sort_perm (fun item => num item.1) (items x)
  have sorted := Batcher.sort_monotone (fun item => num item.1) (items x)
  have fits (i) : stableKey x.1 i < 2 ^ (k + r) := by
    rw [stableKey, pow_add]
    linarith [i.2, Nat.mul_le_mul_right (2 ^ r) (show num (x.1 i) + 1 ≤ 2 ^ k from num_lt _)]
  rw [permuted] at sorted ⊢
  simp only [Function.comp_apply, items, num_bin (fits _)] at sorted
  exact sortBlock_eq_of_stableKey sorted x.2

theorem hasCirc_sortBlocks (base : 2 ≤ L) (j T : ℕ) :
    HasCirc (sortBlocks L j T) (20 * ((addressLength L j + 1) * (addressLength L j + 1) * len (Words L j T))) := by
  have long := lt_addressLength (j := j) base
  have block := hasCirc_sortBlock (W := blockLength L j) (k := keyLength L j) (w := wordLength L j)
    (Nat.pow_succ').symm (Nat.succ_pos _) <| by
      have := Nat.mul_le_mul_right (addressLength L j) (show 5 ≤ 128 * L by omega)
      rw [keyLength, wordLength]
      omega
  have blocks : HasCirc (sortBlocks L j T) _ := HasCirc.pi_const fun t =>
    block.comp_proj (f := fun x : Keys L j T × Words L j T => (x.1 t, x.2 t)) (by fun_prop)
  exact blocks.mono (le_of_eq (by lengths; rw [Nat.succ_eq_add_one]; ring))

/-- **At a fixed block length, O(n log² n) wires suffice.** -/
theorem block_sorting_network_bound : BlockSortingNetworkBound := by
  refine ⟨40, fun L base j T => ?_⟩
  intro n
  refine (hasWires_of_hasCirc (hasCirc_sortBlocks base j T)).mono ?_
  rcases T.eq_zero_or_pos with rfl | pos
  · simp
  have words : len (Words L j T) ≤ n := (Nat.le_add_left _ _).trans len_prod.ge
  have block : 2 ^ (addressLength L j + 1) ≤ len (Words L j T) := by
    have : 0 < wordLength L j := by unfold wordLength addressLength; positivity
    rw [Nat.pow_succ']
    lengths
    exact (Nat.le_mul_of_pos_right _ this).trans (Nat.le_mul_of_pos_left _ pos)
  have address := Nat.le_log_of_pow_le one_lt_two (block.trans words)
  calc _ ≤ 2 * (20 * (Nat.log 2 n * Nat.log 2 n * n)) := by gcongr
    _ = _ := by ring

theorem hasCirc_sortAtLevel (power : L.isPowerOfTwo) :
    HasCirc (sortAtLevel n L j) (20 * (fieldLength n * fieldLength n * partLength n)) := by
  unfold sortAtLevel
  split_ifs with allowed
  swap
  · exact (Circ.const _).mono (Nat.zero_le _)
  have blocks := hasCirc_sortBlocks allowed.1 j (blockCount n L j)
  have fill : len (Words L j (blockCount n L j)) = partLength n := by
    rw [← allowed.words_fill power, mul_assoc]
    lengths
  refine ((IsProj.pi fun p : Fin (partLength n) => isProj_writeBlocks p).comp_circ
    (blocks.comp_proj ((isProj_readBlocks _).prodMk (isProj_readBlocks _)))).mono ?_
  have := lt_addressLength (j := j) allowed.1
  rw [fill]
  gcongr <;> omega

/-- The beginnings of a control string that name an allowed level. -/
def allowedHeaders (n : ℕ) : Finset (Word (fieldLength n) × Word (fieldLength n)) :=
  {c | Allowed n (2 ^ num c.1) (num c.2)}

/-- Both log L and the level are less than the square root of log ν. -/
theorem card_allowedHeaders (n : ℕ) : #(allowedHeaders n) ≤ fieldLength n := by
  have square (a : ℕ) : (a + 1) * (a + 1) ≤ 4 * 2 ^ a := by
    induction a with
    | zero => omega
    | succ a ih => linarith [Nat.lt_two_pow_self (n := a), pow_succ 2 a]
  let small := range (Nat.sqrt (fieldLength n))
  refine (card_le_card_of_injOn (t := small ×ˢ small) (Prod.map num num) (fun c allowed => ?_)
    (num_injective.prodMap num_injective).injOn).trans (by simpa [small] using Nat.sqrt_le _)
  obtain ⟨base, -, fits⟩ := (mem_filter.1 allowed).2
  have isSmall {a : ℕ} (le : 2 ^ a ≤ addressLength (2 ^ num c.1) (num c.2)) : a ∈ small :=
    mem_range.2 (Nat.le_sqrt.2 ((square a).trans (by omega)))
  exact mem_product.2 ⟨isSmall (lt_addressLength base).1,
    isSmall ((two_pow_le (Nat.le_add_left _ 15)).trans (Nat.pow_le_pow_left base _))⟩

theorem hasCirc_sortingMap (pos : 0 < fieldLength n) :
    HasCirc (sortingMap n) (30 * (fieldLength n * fieldLength n * fieldLength n * partLength n)) := by
  classical
  have parts : 0 < partLength n := Nat.two_pow_pos _
  have reads : HasCirc (header (n := n)) 0 :=
    (IsProj.prodMk (.pi fun _ => isProj_bitAt _) (.pi fun _ => isProj_bitAt _)).hasCirc
  have each (c : Word (fieldLength n) × Word (fieldLength n)) :
      HasCirc (fun x => if header x = c then sortAtLevel n (2 ^ num c.1) (num c.2) x else 0) _ :=
    Circ.ite (Circ.eq reads (Circ.const c)) (hasCirc_sortAtLevel ⟨_, rfl⟩) (Circ.const 0)
  refine ((HasCirc.sum (allowedHeaders n) fun c _ => each c).mono (by cost [card_allowedHeaders n])).congr
    fun x => ?_
  rw [sum_ite_eq, sortingMap_eq]
  split_ifs with allowed
  exacts [rfl, funext fun _ => ite_eq_right fun h => allowed (mem_filter.2 ⟨mem_univ _, h⟩)]

/-- **Sorting networks compute both functions with O(n log³ n) gates.** -/
theorem sorting_network_bound : SortingNetworkBound := by
  suffices ∀ n, HasCirc (sortingMap n) (32 * n * Nat.log 2 n ^ 3) ∧
      HasCirc (sortingParity n) (32 * n * Nat.log 2 n ^ 3) from
    ⟨64, fun n => ⟨(this n).1.mono (by gcongr; omega), (this n).2.mono (by gcongr; omega),
      (hasWires_of_hasCirc (this n).1).mono (by linarith)⟩⟩
  intro n
  rcases (fieldLength n).eq_zero_or_pos with tiny | pos
  · have none (L j : ℕ) : ¬Allowed n L j := fun allowed => by have := lt_addressLength (j := j) allowed.1; omega
    have zero : sortingMap n = fun _ _ => 0 := funext₂ fun _ _ => ite_eq_right (none _ _)
    unfold sortingParity
    simp only [zero, zero_mul]
    exact ⟨(Circ.const _).mono (Nat.zero_le _), (Circ.const _).mono (Nat.zero_le _)⟩
  have map := hasCirc_sortingMap pos
  have parity := Circ.dotProduct (t := 0) map
    (IsProj.pi fun p : Fin (partLength n) => isProj_bitAt (n := n) (2 * partLength n + p)).hasCirc
  have logarithm : fieldLength n ≤ Nat.log 2 n := Nat.log_mono_right (Nat.div_le_self n 3)
  have parts : partLength n ≤ n := by have := three_parts_le (three_le pos); omega
  have : 0 < partLength n := Nat.two_pow_pos _
  rw [pow_three]
  exact ⟨map.mono (by cost), parity.mono (by cost)⟩

end ArbitraryGates
