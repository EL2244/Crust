import SatTimeSpace.Background.PolynomialTime.Decoding
/-!
# Memory as a short list

A configuration lists the nonzero cells of a memory as pairs of an address and a content.
-/
namespace SatTimeSpace

theorem lt_two_pow_of_sz_le {n w : ℕ} (h : sz n ≤ w) : n < 2 ^ w :=
  (lt_two_pow_sz n).trans_le (Nat.pow_le_pow_right (by decide) h)

abbrev Memory := List (ℕ × ℕ)

namespace Memory

def load (l : Memory) (r : ℕ) : ℕ := ((l.filter fun cell => cell.1 = r).headD (0, 0)).2

def store (l : Memory) (r v : ℕ) : Memory :=
  (if v = 0 then [] else [(r, v)]) ++ l.filter fun cell => cell.1 ≠ r

section
variable {α : Type} [Enc α] {l : α → Memory} {r v : α → ℕ}

@[pt] theorem load_pt (hl : PolyTime l) (hr : PolyTime r) : PolyTime fun x => load (l x) (r x) := by
  unfold load; pt

@[pt] theorem store_pt (hl : PolyTime l) (hr : PolyTime r) (hv : PolyTime v) :
    PolyTime fun x => store (l x) (r x) (v x) := by
  unfold store; pt

end

/-- The list consists of the nonzero values of `f`. -/
structure Lists (l : Memory) (f : ℕ → ℕ) : Prop where
  nodup : l.Nodup
  mem : ∀ r v, (r, v) ∈ l ↔ v ≠ 0 ∧ f r = v

variable {l : Memory} {f g : ℕ → ℕ}

theorem Lists.nil (zero : ∀ r, f r = 0) : Lists [] f := ⟨List.nodup_nil, by grind⟩

theorem Lists.load (h : l.Lists f) (r : ℕ) : l.load r = f r := by
  unfold Memory.load
  cases found : l.filter fun cell => cell.1 = r with
  | nil =>
    have := List.filter_eq_nil_iff.1 found (r, f r)
    have := h.mem r (f r)
    grind
  | cons cell _ =>
    have := List.mem_filter.1 (found ▸ List.mem_cons_self)
    have := h.mem cell.1 cell.2
    grind

theorem Lists.store (h : l.Lists f) {r v : ℕ} (hg : ∀ i, g i = if i = r then v else f i) :
    (l.store r v).Lists g := by
  have := h.mem
  have nodup := h.nodup.sublist (List.filter_sublist (p := fun cell => cell.1 ≠ r))
  unfold Memory.store
  constructor <;> split <;> grind

/-- A memory with `s` nonzero cells, whose addresses and contents have `w` bits, is short. -/
theorem Lists.size_le (h : l.Lists f) {s w : ℕ} (used : Finset ℕ) (few : used.card ≤ s)
    (short : ∀ r, f r ≠ 0 → r ∈ used ∧ r < 2 ^ w ∧ f r < 2 ^ w) : sz l ≤ s * (4 * w + 2) := by
  have length : l.length ≤ used.card := by
    rw [← List.toFinset_card_of_nodup h.nodup]
    refine Finset.card_le_card_of_surjOn (fun r => (r, f r)) fun ⟨r, v⟩ mem => ?_
    obtain ⟨nonzero, rfl⟩ := (h.mem r v).1 (List.mem_toFinset.1 mem)
    exact ⟨r, (short r nonzero).1, rfl⟩
  refine (sz_list_le (B := 4 * w + 1) fun ⟨r, v⟩ mem => ?_).trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨nonzero, rfl⟩ := (h.mem r v).1 mem
  have := sz_nat_le (short r nonzero).2.1
  have := sz_nat_le (short r nonzero).2.2
  show sz r + sz (f r) + 1 ≤ _
  omega

end Memory
end SatTimeSpace
