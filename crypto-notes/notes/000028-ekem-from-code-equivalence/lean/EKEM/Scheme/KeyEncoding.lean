import EKEM.Scheme.Lists
import EKEM.Scheme.Coordinates
import EKEM.Background.Echelon

/-! # A public key can be read back from its 26 764 026 bytes -/

noncomputable section
namespace EKEM
open Matrix Module Finset

/-- The parts `x` of the codewords that vanish on the second block. These codewords form the paper's code `H`. -/
def shortX (C : Padded) : Code R := .span F {xPart c.1 | (c ∈ C) (_ : block₂ c.1 = 0)}

theorem mem_shortX {C : Padded} {x : Fin R → F} : x ∈ shortX C ↔ ∃ c ∈ C, block₂ c.1 = 0 ∧ xPart c.1 = x := by
  refine (mem_span_of_closed ?_ ?_ ?_).trans (by simp only [Set.mem_ofPred_eq, exists_prop])
  · exact ⟨0, C.zero_mem, rfl, xPart_zero⟩
  · rintro _ ⟨c, hc, zero, rfl⟩ _ ⟨c', hc', zero', rfl⟩
    exact ⟨c + c', C.add_mem hc hc', (congrArg₂ (· + ·) zero zero').trans (add_zero _), xPart_add ..⟩
  · rintro a _ ⟨c, hc, zero, rfl⟩
    exact ⟨a • c, C.smul_mem a hc, (congrArg (a • ·) zero).trans (smul_zero _), xPart_smul ..⟩

theorem lt_of_mem_pivots_shortX {C : Padded} {i : Fin R} (h : i ∈ pivots (shortX C)) : i.val < half + w := by
  obtain ⟨x, hx, leads⟩ := mem_pivots.1 h
  obtain ⟨c, -, zero, rfl⟩ := mem_shortX.1 hx
  induction i using Fin.addCases with
  | left i => exact i.2
  | right i => exact absurd (by rw [xPart_natAdd, zero]; rfl) leads.ne_zero

theorem skew_apply {T : Matrix (Fin R) (Fin R) F} (h : Tᵀ = -T) (i j : Fin R) : T i j = -T j i := congrFun₂ h j i

theorem skew_diagonal {T : Matrix (Fin R) (Fin R) F} (h : Tᵀ = -T) (i : Fin R) : T i i = 0 := by
  linear_combination 19 * skew_apply h i i - T i i * (by decide : (37 : F) = 0)

namespace PublicKey
variable {pk pk' : PublicKey}

theorem Valid.lt (h : pk.Valid) : ∀ i ∈ pk.P, i.val < half + w := fun _ hi =>
  lt_of_mem_pivots_shortX (C := graph pk.T pk.t) (by rwa [← h.pivots_eq] at hi)

/-- The symbols of a public key. -/
def symbols (pk : PublicKey) : List F :=
  pk.P.sort.flatMap (fun i => entries (pk.T i) {j ∈ pk.P | i < j}) ++
    pk.P.sort.flatMap (fun i => entries (pk.T i) pk.Pᶜ) ++ entries pk.t pk.P ++ entries pk.t pk.Pᶜ

theorem encode_eq (pk : PublicKey) :
    pk.encode = binary 8 1 ++ setByte ++ pk.seed ++ encodeSet (half + w) pk.P ++ encodeSymbols pk.symbols := rfl

theorem length_symbols (h : #pk.P = half) : pk.symbols.length = 40144455 := by
  have above := sum_card_above pk.P
  have inside : #pk.P = 6314 := h.trans half_eq
  have outside : #pk.Pᶜ = 3200 := by rw [card_compl, inside, Fintype.card_fin, R_eq]
  rw [inside] at above
  simp only [symbols, List.length_append, length_flatMap_sort, length_entries, sum_const, smul_eq_mul, inside, outside]
  omega

theorem length_encode (h : pk.Valid) : pk.encode.length = 8 * 26764026 := by
  simp only [encode_eq, List.length_append, setByte, length_binary, h.length_seed, length_encodeSet,
    length_encodeSymbols, length_symbols h.card_pivots]
  rw [half_eq, w_eq]

theorem encode_inj (h : pk.Valid) (h' : pk'.Valid) (eq : pk.encode = pk'.encode) : pk = pk' := by
  simp only [encode_eq, List.append_assoc, List.append_cancel_left_eq] at eq
  obtain ⟨seed, eq⟩ := List.append_inj eq (h.length_seed.trans h'.length_seed.symm)
  obtain ⟨set, eq⟩ := List.append_inj eq (by simp only [length_encodeSet])
  have hP := encodeSet_inj set h.lt h'.lt
  have eq := encodeSymbols_inj eq (by rw [length_symbols h.card_pivots, length_symbols h'.card_pivots])
  rw [symbols, symbols, ← hP] at eq
  obtain ⟨eq, padOutside⟩ := List.append_inj' eq (by simp only [length_entries])
  obtain ⟨eq, padInside⟩ := List.append_inj' eq (by simp only [length_entries])
  obtain ⟨above, beside⟩ := List.append_inj' eq (by simp only [length_flatMap_sort, length_entries])
  have row {i j} (hi : i ∈ pk.P) (hj : j ∈ pk.P → i < j) : pk.T i j = pk'.T i j := by
    by_cases mem : j ∈ pk.P
    · exact entries_inj.1 (eq_of_flatMap_eq above (by simp) i (by simpa)) j (by simp [mem, hj])
    · exact entries_inj.1 (eq_of_flatMap_eq beside (by simp) i (by simpa)) j (by simpa)
  have flip {i j} (same : pk.T j i = pk'.T j i) : pk.T i j = pk'.T i j := by
    rw [skew_apply h.skew, same, ← skew_apply h'.skew]
  have below {i j} (lt : j < i) : pk.T i j = pk'.T i j := by
    by_cases hj : j ∈ pk.P
    · exact flip (row hj fun _ => lt)
    by_cases hi : i ∈ pk.P
    · exact row hi (absurd · hj)
    · rw [h.outside i hi j hj lt, h'.outside i (hP ▸ hi) j (hP ▸ hj) lt, hP]
  refine PublicKey.ext seed hP (Matrix.ext fun i j => ?_) (funext fun i => ?_)
  · rcases lt_trichotomy i j with lt | rfl | lt
    exacts [flip (below lt), by rw [skew_diagonal h.skew, skew_diagonal h'.skew], below lt]
  · by_cases hi : i ∈ pk.P
    exacts [entries_inj.1 padInside i hi, entries_inj.1 padOutside i (mem_compl.2 hi)]

end PublicKey

theorem decodeKey_encode {pk : PublicKey} (h : pk.Valid) : decodeKey pk.encode = some pk :=
  solution_eq_some ⟨h, rfl⟩ fun _ h' => PublicKey.encode_inj h'.1 h h'.2

theorem decodeKey_eq_some {x : List Bool} {pk : PublicKey} : decodeKey x = some pk ↔ pk.Valid ∧ pk.encode = x :=
  ⟨fun h => (solution_spec h :), fun h => h.2 ▸ decodeKey_encode h.1⟩

end EKEM
