import Superlinear.Gates.Rules

/-! # Functions that read few bits

A factor of the Tseitin transformation reads three variables, and a node of a network reads a few bits of the data.
Such a function is a table with short addresses, whatever it computes. -/

noncomputable section
namespace Superlinear
open Complexity Finset
variable {Δ Δ' α β ι : Type} [Bits Δ] [Bits Δ'] {r r' : ℕ}

/-- The function depends on at most `r` bits of the data. -/
def Reads (r : ℕ) (f : Δ → α) : Prop :=
  ∃ S : Finset (Idx Δ), S.card ≤ r ∧ ∀ δ δ', (∀ i ∈ S, bit i δ = bit i δ') → f δ = f δ'

namespace Reads
variable {f : Δ → α} {g : Δ → β}

theorem mono (h : Reads r f) (le : r ≤ r') : Reads r' f := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem const (x : α) : Reads r fun _ : Δ => x := ⟨∅, by simp, fun _ _ _ => rfl⟩

/-- Whatever is determined by `f` reads no more than `f` does. -/
theorem determines (h : Reads r f) (determined : ∀ δ δ', f δ = f δ' → g δ = g δ') : Reads r g :=
  h.imp fun _ h => ⟨h.1, fun δ δ' same => determined δ δ' (h.2 δ δ' same)⟩

theorem map (h : Reads r f) (φ : α → β) : Reads r fun δ => φ (f δ) := h.determines fun _ _ => congrArg φ

theorem pair (hf : Reads r f) (hg : Reads r' g) : Reads (r + r') fun δ => (f δ, g δ) := by
  classical
  obtain ⟨S, hS, hf⟩ := hf
  obtain ⟨T, hT, hg⟩ := hg
  exact ⟨S ∪ T, (card_union_le _ _).trans (by omega), fun δ δ' same =>
    Prod.ext (hf δ δ' fun i hi => same i (by simp [hi])) (hg δ δ' fun i hi => same i (by simp [hi]))⟩

/-- Whatever is determined by a few functions that each read few bits. -/
theorem of_family (T : Finset ι) {f : ι → Δ → α} (h : ∀ i, Reads r (f i))
    (determined : ∀ δ δ', (∀ i ∈ T, f i δ = f i δ') → g δ = g δ') : Reads (T.card * r) g := by
  classical
  choose S few depends using h
  exact ⟨T.biUnion S, card_biUnion_le_card_mul _ _ _ fun i _ => few i, fun δ δ' same =>
    determined δ δ' fun i hi => depends i δ δ' fun j hj => same j (mem_biUnion.2 ⟨i, hi, hj⟩)⟩

theorem all [Faithful Δ] (f : Δ → α) : Reads (len Δ) f :=
  ⟨univ, card_idx.le, fun _ _ same => congrArg f (ext_bits fun i => same i (mem_univ i))⟩

/-- Rearranging the data does not change how many bits are read. -/
theorem comp {φ : Δ' → Δ} (h : Reads r f) (wiring : HasCirc φ 0) : Reads r fun δ => f (φ δ) := by
  obtain ⟨S, few, depends⟩ := h
  obtain ⟨n, zero, W, circuit, outputs⟩ := wiring
  obtain rfl := Nat.le_zero.1 zero
  cases circuit
  have one (j : Idx Δ) : Reads 1 fun δ => bit j (φ δ) := by
    rcases outputs j with ⟨i, hi⟩ | ⟨c, hc⟩
    · exact hi ▸ ⟨{i}, by simp, fun _ _ same => same i (by simp)⟩
    · exact hc ▸ const c
  exact (of_family S one fun δ δ' => depends _ _).mono (by omega)

/-- The function is a table, whose address consists of bits of the data. -/
theorem exists_table [Nonempty α] (h : Reads r f) :
    ∃ (address : Δ → Word r) (table : Word r → α), HasCirc address 0 ∧ ∀ δ, f δ = table (address δ) := by
  obtain ⟨S, few, depends⟩ := h
  let address (δ : Δ) := recode (Word r) fun i : S => bit i.1 δ
  have determined : f.FactorsThrough address := fun δ δ' same =>
    depends δ δ' fun i hi => congrFun (recode_injective (α := S → F2) (by simpa using few) same) ⟨i, hi⟩
  obtain ⟨table, value⟩ := (Function.factorsThrough_iff f).1 determined
  exact ⟨address, table, by unfold address; gates, congrFun value⟩

/-- So its circuit is exponential only in the number of bits that it reads. -/
theorem hasCirc [Bits α] [Nonempty α] (h : Reads r f) : HasCirc f (2 ^ r * (r + 2 * len α)) := by
  obtain ⟨address, table, wiring, value⟩ := h.exists_table
  exact (((HasCirc.table table).comp wiring).congr value).mono (by simp)

end Reads
end Superlinear
