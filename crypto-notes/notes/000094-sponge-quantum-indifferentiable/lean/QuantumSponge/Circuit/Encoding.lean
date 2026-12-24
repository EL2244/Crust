import QuantumSponge.Circuit.Cells
import QuantumSponge.Circuit.Entries
import QuantumSponge.Circuit.Parameters
import QuantumSponge.Hashing.Steps

/-! # The memory as a string of O(t (r + c + log t)) bits -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset

/-- The columns of the three lists: the tree, and the database sorted by its side `d`. -/
inductive Field : Type
  | vertex | parent | block | hidden | label | entry (d : Bool) | value (d d' : Bool)
  deriving DecidableEq, Fintype

variable [Family]

abbrev Parameters.Records (p : Parameters) : Type := QuantumSponge.Records (Word p.r) (Word (p.r + p.c)) (Word p.c) (p.r + p.c)

variable {p : Parameters} {t : ℕ} {μ ν : p.Records}

/-- The number in a given column and row. -/
def field (μ : p.Records) : Field → ℕ → ℕ
  | .vertex => column pathKey (tree μ.1) fun k => flag (k ≠ [])
  | .parent => column pathKey (tree μ.1) fun k => rank pathKey (tree μ.1) k.dropLast
  | .block => column pathKey (tree μ.1) digit
  | .hidden => column pathKey (tree μ.1) fun k => num (μ.1 k).1
  | .label => column pathKey (tree μ.1) fun k => optionCode (μ.1 k).2
  | .entry d => column (side d) μ.2 fun _ => 1
  | .value d d' => column (side d) μ.2 (side d')

/-- The qubits of the memory after `t` calls. There are `t + 1` rows, but none before the first call. -/
abbrev Parameters.Qubits (p : Parameters) (t : ℕ) : Type := Field × Fin (min (2 * t) (t + 1)) × Fin (p.r + p.c + Nat.log 2 t + 1)

def memoryCode (t : ℕ) (μ : p.Records) : p.Qubits t → Bool := fun i => (field μ i.1 i.2.1).testBit i.2.2

theorem tree_of_fits (h : p.scheme.Fits t μ) :
    (∀ {k}, k ∈ tree μ.1 ↔ Live μ.1 k) ∧ #(tree μ.1) ≤ t + 1 ∧ #μ.2 ≤ t ∧ μ.1 [] = (0, none) := by
  obtain ⟨-, T, shape, blank, small⟩ := h
  have inside (k) (live : Live μ.1 k) : k ∈ insert [] T := mem_insert.2 (or_iff_not_imp_left.2 fun ne =>
    (live.resolve_left ne).elim fun q h => shape.prefix_mem (by_contra fun out => h.2 (blank q out)) h.1 ne)
  have := (card_le_card (s := tree μ.1) fun k hk => inside k ((mem_tree inside).1 hk)).trans (card_insert_le _ _)
  exact ⟨mem_tree inside, by omega, by omega, blank _ shape.nil_notMem⟩

/-- Nothing lies outside these qubits. -/
theorem field_fits (h : p.scheme.Fits t μ) (f : Field) (i : ℕ) :
    field μ f i < 2 ^ (p.r + p.c + Nat.log 2 t + 1) ∧ (min (2 * t) (t + 1) ≤ i → field μ f i = 0) := by
  obtain ⟨mem, vertices, entries, blank⟩ := tree_of_fits h
  have word {n w} (le : n ≤ 2 ^ w) (narrow : w ≤ p.r + p.c) : n < 2 ^ (p.r + p.c + Nat.log 2 t + 1) :=
    le.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have onTree {g : Path p.r → ℕ} (lt : ∀ k ∈ tree μ.1, g k < 2 ^ (p.r + p.c + Nat.log 2 t + 1)) (root : g [] = 0) :
      column pathKey (tree μ.1) g i < 2 ^ (p.r + p.c + Nat.log 2 t + 1) ∧
      (min (2 * t) (t + 1) ≤ i → column pathKey (tree μ.1) g i = 0) := by
    rcases column_cases (T := tree μ.1) pathKey_injective.injOn i with ⟨-, value⟩ | ⟨k, hk, row, value⟩ <;> rw [value]
    · exact ⟨Nat.two_pow_pos _, fun _ => rfl⟩
    · have := rank_lt_card (key := pathKey) hk
      exact ⟨lt k hk, fun _ => by rwa [(rank_inj pathKey_injective.injOn hk (mem.2 (.inl rfl))).1 (by rw [rank_nil]; omega)]⟩
  have onEntries (d) {g : Entry (p.r + p.c) → ℕ} (lt : ∀ k, g k < 2 ^ (p.r + p.c + Nat.log 2 t + 1)) :
      column (side d) μ.2 g i < 2 ^ (p.r + p.c + Nat.log 2 t + 1) ∧ (min (2 * t) (t + 1) ≤ i → column (side d) μ.2 g i = 0) := by
    refine ⟨?_, fun _ => column_of_le (by omega) g⟩
    rcases column_cases (side_injOn h.1 d) i with ⟨-, value⟩ | ⟨k, -, -, value⟩ <;> rw [value]
    exacts [Nat.two_pow_pos _, lt k]
  cases f with
  | vertex => exact onTree (fun k _ => word (w := 0) (by rw [flag_eq]; split_ifs <;> simp) (Nat.zero_le _)) (by simp [flag])
  | parent =>
    refine onTree (fun k hk => ?_) (rank_nil _)
    have := rank_lt_card (key := pathKey) (mem.2 ((mem.1 hk).prefix (List.dropLast_prefix k)))
    exact lt_of_le_of_lt (by omega) ((Nat.lt_pow_succ_log_self (b := 2) (by omega) t).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  | block => exact onTree (fun _ _ => word (optionCode_le _) (by omega)) rfl
  | hidden => exact onTree (fun _ _ => word (num_lt _).le le_rfl) (by rw [blank]; exact num_zero_word)
  | label => exact onTree (fun _ _ => word (optionCode_le _) (by omega)) (by rw [blank]; rfl)
  | entry d => exact onEntries d fun _ => word (w := 0) le_rfl (Nat.zero_le _)
  | value d d' => exact onEntries d fun _ => word (num_lt _).le le_rfl

theorem testBit_field (h : p.scheme.Fits t μ) (f : Field) (i j : ℕ) : (field μ f i).testBit j =
    if h : i < min (2 * t) (t + 1) ∧ j < p.r + p.c + Nat.log 2 t + 1 then memoryCode t μ (f, ⟨i, h.1⟩, ⟨j, h.2⟩) else false := by
  obtain ⟨lt, zero⟩ := field_fits h f i
  split_ifs with inside
  · rfl
  rcases not_and_or.1 inside with out | out
  · rw [zero (not_lt.1 out), Nat.zero_testBit]
  · exact Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 out)))

/-- The lists determine the memory: each path is recovered from its parent. -/
theorem memoryCode_injective (p : Parameters) (t : ℕ) : (fun μ : p.scheme.Memory t => memoryCode t μ.val).Injective := by
  have half {μ ν : p.Records} (hμ : p.scheme.Fits t μ) (hν : p.scheme.Fits t ν) (eq : memoryCode t μ = memoryCode t ν) :
      (∀ k, Live μ.1 k → μ.1 k = ν.1 k) ∧ μ.2 ⊆ ν.2 := by
    have same (f i) : field μ f i = field ν f i := Nat.eq_of_testBit_eq fun j => by rw [testBit_field hμ, testBit_field hν, eq]
    have inj (T : Finset (Path p.r)) : Set.InjOn pathKey (T : Set (Path p.r)) := pathKey_injective.injOn
    have rows (k) : Live μ.1 k → k ∈ tree ν.1 ∧ rank pathKey (tree ν.1) k = rank pathKey (tree μ.1) k := by
      induction k using List.reverseRecOn with
      | nil => exact fun _ => ⟨(tree_of_fits hν).1.2 (.inl rfl), by rw [rank_nil, rank_nil]⟩
      | append_singleton k m ih =>
        intro live
        obtain ⟨mem, above⟩ := ih (live.prefix (List.prefix_append _ _))
        have block := same .block (rank pathKey (tree μ.1) (k ++ [m]))
        have parent := same .parent (rank pathKey (tree μ.1) (k ++ [m]))
        simp only [field, column_rank (inj _) ((tree_of_fits hμ).1.2 live), List.dropLast_concat] at block parent
        rcases column_cases (inj (tree ν.1)) (rank pathKey (tree μ.1) (k ++ [m])) with ⟨-, value⟩ | ⟨j, hj, row, value⟩ <;>
          rw [value] at block parent
        · simp at block
        have up := (tree_of_fits hν).1.2 (((tree_of_fits hν).1.1 hj).prefix (List.dropLast_prefix j))
        obtain rfl := path_ext.1 ⟨List.dropLast_concat.trans ((rank_inj (inj _) mem up).1 (above.trans parent)), block⟩
        exact ⟨hj, row⟩
    refine ⟨fun k live => ?_, fun k hk => ?_⟩
    · obtain ⟨mem, row⟩ := rows k live
      have read {f g} (h : column pathKey (tree μ.1) f (rank pathKey (tree μ.1) k) =
          column pathKey (tree ν.1) g (rank pathKey (tree μ.1) k)) : f k = g k := by
        rwa [column_rank (inj _) ((tree_of_fits hμ).1.2 live), ← row, column_rank (inj _) mem] at h
      exact Prod.ext (num_injective (read (same .hidden _))) (optionCode_inj.1 (read (same .label _)))
    · have present := same (.entry false) (rank (side false) μ.2 k)
      have values (d) := same (.value false d) (rank (side false) μ.2 k)
      simp only [field, column_rank (side_injOn hμ.1 false) hk] at present values
      rcases column_cases (side_injOn hν.1 false) (rank (side false) μ.2 k) with ⟨-, value⟩ | ⟨j, hj, -, value⟩
      · rw [value] at present; cases present
      · simp only [value] at values
        rwa [show k = j from Prod.ext (num_injective (values false)) (num_injective (values true))]
  intro μ ν eq
  obtain ⟨cells, entries⟩ := half μ.2 ν.2 eq
  obtain ⟨cells', entries'⟩ := half ν.2 μ.2 eq.symm
  refine Subtype.ext (Prod.ext (funext fun k => by_contra fun ne => ?_) (Subset.antisymm entries entries'))
  exact ne (cells k (live_of_ne fun blank => ne (cells' k (live_of_ne (blank ▸ Ne.symm ne))).symm))

end QuantumSponge.Circuit
