import Choiceless.Model.Structures
import Choiceless.Tests.Ordered.Simulation
/-! A linearly ordered structure as a string. Terms can describe the string, because counting turns the order into a
numbering of the elements. A Turing machine can recover the structure from it, up to isomorphism. -/
namespace Choiceless.Tests
open Finset HF
open FirstOrder.Language (leSymb)
open Complexity (PTime PolyTime PolyDecidable)
noncomputable section

variable {τ : Vocabulary} [Finite τ.Symbols] {V : Type} {n r : ℕ}

/-- The string begins with `n` ones and a zero. This is the place of the bit that says whether `R` holds of `x`, which
is read as a number in base `n`. -/
def address (n : ℕ) (R : Σ j, τ.Relations j) (x : Fin r → ℕ) : ℕ := n + 1 + slot R (∑ i, x i * n ^ i.val)

def maxArity (τ : Vocabulary) : ℕ := ⨆ R : Σ j, τ.Relations j, R.1

def stringLength (τ : Vocabulary) (n : ℕ) : ℕ := n + 1 + Nat.card (Σ j, τ.Relations j) * (n + 1) ^ maxArity τ

theorem address_lt (R : Σ j, τ.Relations j) (x : Fin R.1 → Fin n) : address n R (fun i => x i) < stringLength τ n :=
  Nat.add_lt_add_left (slot_lt <| (finFunctionFinEquiv x).2.trans_le <|
    (Nat.pow_le_pow_left n.le_succ _).trans (Nat.pow_le_pow_right n.succ_pos (Finite.le_ciSup Sigma.fst R))) _

/-! ## Reading the string -/

variable (τ) in
def readTables (w : List Bool) (n : ℕ) : Tables τ :=
  ⟨n, fun R x => w.getD (address n R fun i => x i) false⟩

variable (τ) in
def ofString (w : List Bool) : Tables τ := readTables τ w (w.findIdx fun b => !b)

theorem polyTime_readTables : PolyTime fun a : List Bool × ℕ => readTables τ a.1 a.2 := by
  let table (a : List Bool × ℕ) (R : Σ j, τ.Relations j) (x : Fin R.1 → Fin a.2) : Bool :=
    a.1.getD (address a.2 R fun i => x i) false
  have tables : PTime Complexity.enc table := by
    refine .lam (by polytime) (.finiteCases (f := fun (a : Σ _ : List Bool × ℕ, Σ j, τ.Relations j) R => table a.1 R)
      (i := fun a => a.2) (by polytime) fun R => ?_)
    simp only [table, address, slot]
    polytime
    · apply Complexity.Listed.piConst; polytime
    · exact .of_le (n := fun a => (a.1.1.2 + 1) ^ R.1) (by polytime) fun a => pow_le_pow (by omega) (by omega) a.2.2.le
  exact (PTime.sigmaMk (δ := fun _ n => (R : Σ j, τ.Relations j) → (Fin R.1 → Fin n) → Bool)
    (f := fun a : List Bool × ℕ => a.2) (by polytime) tables).polyTime

theorem polyDecidable_ofString {L : Set (Tables τ)} (hL : PolyDecidable L) : PolyDecidable {w | ofString τ w ∈ L} := by
  have reading := polyTime_readTables (τ := τ)
  unfold ofString
  generalize readTables τ = read at reading
  polytime

/-! ## Writing the string -/

variable [τ.IsOrdered]

/-- The number of elements that come before `x`. -/
def position (𝔄 : FinStructure τ) (x : HF 𝔄.Elem) : ℕ :=
  open Classical in ((atoms 𝔄).filter fun y => ¬Related 𝔄 leSymb ![x, y]).card

def Bit (𝔄 : FinStructure τ) (j : ℕ) : Prop :=
  j < 𝔄.size ∨ ∃ (R : Σ j, τ.Relations j) (x : Fin R.1 → HF 𝔄.Elem),
    (∀ i, x i ∈ atoms 𝔄) ∧ Related 𝔄 R.2 x ∧ j = address 𝔄.size R fun i => position 𝔄 (x i)

def stringOf (𝔄 : FinStructure τ) : List Bool :=
  open Classical in (List.range (stringLength τ 𝔄.size)).map fun j => decide (Bit 𝔄 j)

variable {𝔄 : FinStructure τ}

theorem length_stringOf : (stringOf 𝔄).length = stringLength τ 𝔄.size := by simp [stringOf]

theorem getD_stringOf {j : ℕ} : (stringOf 𝔄).getD j false = true ↔ j < stringLength τ 𝔄.size ∧ Bit 𝔄 j := by
  by_cases h : j < stringLength τ 𝔄.size <;> simp [stringOf, h]

theorem stringOf_short : ∃ q : Polynomial ℕ, ∀ 𝔄 : FinStructure τ, (stringOf 𝔄).length = q.eval 𝔄.size :=
  ⟨.X + 1 + Nat.card (Σ j, τ.Relations j) * (.X + 1) ^ maxArity τ, by simp [length_stringOf, stringLength]⟩

omit [Finite τ.Symbols] in
theorem ExpressibleNat.position (v : V) : ExpressibleNat fun (𝔄 : FinStructure τ) α => position 𝔄 (α v) :=
  .card <| .filter .atoms <| .not <| .related₂ (.var (some v)) (.var none)

theorem expressible_stringOf : ExpressibleString (stringOf (τ := τ)) where
  length := by
    simp only [length_stringOf, stringLength]
    express []
  bit v := by
    simp only [getD_stringOf, stringLength, Bit, address]
    express [ExpressibleNat.slot, ExpressibleNat.position]

omit [Finite τ.Symbols] in
/-- In a linear order, the positions number the elements. -/
theorem exists_numbering (ordered : 𝔄.IsColored 1) : ∃ g : 𝔄.Elem ≃ Fin 𝔄.size, ∀ a, position 𝔄 (atom a) = g a := by
  classical
  have refl (a) : 𝔄.Le a a := (ordered.total a a).elim id id
  let : LinearOrder 𝔄.Elem :=
    { le := 𝔄.Le, le_refl := refl, le_trans := ordered.trans, le_total := ordered.total, toDecidableLE := inferInstance
      le_antisymm a b ab ba := Set.ncard_le_one_iff_subsingleton.1 (ordered.small a) ⟨refl a, refl a⟩ ⟨ab, ba⟩ }
  have before (a b) : ¬Related 𝔄 leSymb ![atom a, atom b] ↔ b < a := related_pair.not.trans (not_le (a := a) (b := b))
  have g : 𝔄.Elem ≃o Fin 𝔄.size := (monoEquivOfFin _ rfl).symm
  refine ⟨g, fun a => ?_⟩
  rw [position, atoms, filter_image, card_image_of_injective _ atom_injective, ← Fin.card_Iio]
  exact card_equiv g (by simp [before])

/-- **The string determines a linearly ordered structure up to isomorphism.** -/
theorem isomorphic_ofString [τ.IsRelational] (ordered : 𝔄.IsColored 1) :
    Nonempty (Iso 𝔄 (ofString τ (stringOf 𝔄)).toStructure) := by
  obtain ⟨g, hg⟩ := exists_numbering ordered
  have size : (stringOf 𝔄).findIdx (fun b => !b) = 𝔄.size := by
    have zero : ¬Bit 𝔄 𝔄.size := by rintro (h | ⟨_, _, _, _, h⟩) <;> (try unfold address at h) <;> omega
    have one (j) (lt : j < 𝔄.size) : Bit 𝔄 j := .inl lt
    rw [List.findIdx_eq (by rw [length_stringOf, stringLength]; omega)]
    simpa [stringOf] using ⟨zero, one⟩
  rw [ofString, size]
  refine ⟨Iso.ofEquiv g fun R a =>
    getD_stringOf.trans ((and_iff_right (address_lt ⟨_, R⟩ (g ∘ a))).trans ⟨?_, fun h => ?_⟩)⟩
  · rintro (h | ⟨R', _, -, ⟨a', rfl, h⟩, e⟩)
    · unfold address at h; omega
    simp only [Function.comp_apply, hg] at e
    obtain ⟨rfl, digits⟩ := slot_inj (Nat.add_left_cancel e)
    rwa [g.injective.comp_left (finFunctionFinEquiv.injective (a₁ := g ∘ a) (a₂ := g ∘ a') (Fin.ext digits))]
  · exact .inr ⟨⟨_, R⟩, atom ∘ a, fun i => by simp [atoms], ⟨a, rfl, h⟩, by simp only [Function.comp_apply, hg]; rfl⟩

end
end Choiceless.Tests
