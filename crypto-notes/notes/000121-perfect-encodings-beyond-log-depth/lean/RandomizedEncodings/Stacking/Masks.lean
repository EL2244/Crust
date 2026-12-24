import RandomizedEncodings.Stacking.Runs
import Shared.Algebra.MvPolynomial.Functions

/-!
# Hiding the state (Section 9.2)

The decoder of the stack uses the state three times: to find the opened copies, to choose one of the two shares of an
opened copy, and to subtract entries. For these it gets three hints, each under a one-time pad: the symbols, the bit
`ψ`, and the paper's matrices `Ξ`. We mask each symbol by a coin of its own, so the symbols need not be linear.

The third hint is the delicate one. The entry `c` of a masked table is one of `2 ^ (b + 1)` bits that the decoder can
compute from the input string, but which one depends on the masks. So the encoder adds to that choice a random linear
function of the difference `s` between `c` and the address. The wanted entry, with `s = 0`, is unchanged. Any other
entry becomes a uniformly random combination, which the decoder can safely be told.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

/-- A bit of the tables of a run is chosen by an address, and by whether the two values of the key change places. -/
abbrev Choice (b : ℕ) : Type := (Fin b → F2) × F2

/-- The entries of the matrices `Ξ`. There is one matrix for each list of symbols and each entry of a table. -/
abbrev Pad (b : ℕ) (Ω : Type) : Type := (Fin b → Ω) × (Fin b → F2) × Choice b × Fin b

/-- The masks of the symbols, the coins of one more run that masks `ψ`, and the matrices. -/
abbrev Mask (b : ℕ) (Ω ι ρ : Type) : Type := Ω ⊕ (ι ⊕ ρ) ⊕ Pad b Ω

/-- The masked symbols, the results of that run, and the masked matrices. -/
abbrev Hint (b : ℕ) (Ω K : Type) : Type := Ω ⊕ K × (Fin b → Ω) ⊕ Pad b Ω

variable {b k ν p T D e : ℕ} {X Y Ω K ι ρ : Type} {S : Set (X → F2)}

theorem exists_dual (s : Fin b → F2) : ∃ d : Fin b → F2, s ≠ 0 → d ⬝ᵥ s = 1 := by
  by_cases h : s = 0
  · exact ⟨0, fun h' => (h' h).elim⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    exact ⟨Pi.single l 1, fun _ => by simpa using F2.eq_one_of_ne_zero hl⟩

/-- A vector whose inner product with `s` is 1, if `s ≠ 0`. -/
def dual (s : Fin b → F2) : Fin b → F2 := (exists_dual s).choose

variable (q : Ω → Y → F2) (ψ : Y → F2) (E : Encoder Y ι ρ (K × (Fin b → Ω))) (i₀ : ι)

/-- The mask of `ψ`. -/
def flipOf (m : Mask b Ω ι ρ → F2) : F2 := m (.inr (.inl (.inl i₀)))

/-- The paper's `ϑ`: the unit vector that picks the entry `c` of a masked table. -/
def selector (μ : Fin b → F2) (flip : F2) (c : Fin b → F2) (γ : Choice b) : F2 := if γ = (c + μ, flip) then 1 else 0

/-- The hints, for the masks `m`. -/
def hint (m : Mask b Ω ι ρ → F2) (y : Y) : Hint b Ω K → F2
  | .inl ω => q ω y + m (.inl ω)
  | .inr (.inl j) => E (fun y i => ψ y + m (.inr (.inl (.inl i)))) (fun c => m (.inr (.inl (.inr c)))) y j
  | .inr (.inr (j, c, γ, l)) => m (.inr (.inr (j, c, γ, l))) +
      selector (fun l => m (.inl (j l))) (flipOf i₀ m) c γ * dual (c - fun l => q (j l) y + m (.inl (j l))) l

/-- Entries that combine the bits of a run's tables with the coefficients `ϑ + Ξ s`. -/
def mix (ϑ : (Fin b → Ω) → (Fin b → F2) → Choice b → F2) (Ξ : Pad b Ω → F2) : Entries b Ω K (Input ι ρ) :=
  fun str j c s => ∑ γ : Choice b, table (fun y l => q (j.2 l) y) (run E ψ γ.2 str · j) γ.1 *
    (∑ l, Ξ (j.2, c, γ, l) * s l + ϑ j.2 c γ)

/-- The entries that the encoder stacks. -/
def maskedEntry (m : Mask b Ω ι ρ → F2) : Entries b Ω K (Input ι ρ) :=
  mix q ψ E (fun j => selector (fun l => m (.inl (j l))) (flipOf i₀ m)) fun ξ => m (.inr (.inr ξ))

/-- The entries that the decoder computes from the hints. -/
def knownEntry (h : Hint b Ω K → F2) : Entries b Ω K (Input ι ρ) :=
  mix q ψ E (fun _ _ _ => 0) fun ξ => h (.inr (.inr ξ))

/-- Each hint is a lookup of arity at most `b`. -/
def hintCall : Hint b Ω K → Call Y
  | .inl ω => lookup fun y (_ : Unit) => q ω y
  | .inr (.inl j) => lookup fun y l => q (j.2 l) y
  | .inr (.inr ξ) => lookup fun y l => q (ξ.1 l) y

section Correct

variable {q ψ E} {dec : (K × (Fin b → Ω) → F2) → ι → F2}
  (hE : IsEncoding (key ι ψ) (calls fun j => lookup fun y l => q (j.2 l) y) E fun _ => dec)

/-- Equation (9.1) for `s ≠ 0`. -/
theorem knownEntry_eq (m : Mask b Ω ι ρ → F2) (y : Y) (str : Input ι ρ → F2) (j : K × (Fin b → Ω)) (s : Fin b → F2)
    (hs : s ≠ 0) : entryAt (knownEntry q ψ E (hint q ψ E i₀ m y)) (fun ω => q ω y + m (.inl ω)) str j s =
      entryAt (maskedEntry q ψ E i₀ m) (fun ω => q ω y + m (.inl ω)) str j s := by
  have one : ∑ l, dual s l * s l = 1 := (exists_dual s).choose_spec hs
  refine sum_congr rfl fun γ _ => congrArg _ ?_
  simp only [hint, add_sub_cancel_right, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, one, mul_one, add_zero]

include hE

/-- Equation (9.1) for `s = 0`. -/
theorem maskedEntry_eq (m : Mask b Ω ι ρ → F2) (y : Y) (str : Input ι ρ → F2) (j : K × (Fin b → Ω)) :
    entryAt (maskedEntry q ψ E i₀ m) (fun ω => q ω y + m (.inl ω)) str j 0 = run E ψ (flipOf i₀ m) str y j := by
  have address : ((fun l => q (j.2 l) y + m (.inl (j.2 l))) + fun l => m (.inl (j.2 l))) = fun l => q (j.2 l) y :=
    funext fun l => Complexity.add_add_cancel_right _ _
  simp only [entryAt, maskedEntry, mix, selector, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, address, mul_ite,
    mul_one, sum_ite_eq', mem_univ, ite_true]
  exact table_apply (hE.mem _ (mem_key ψ fun t i => str (.inl (t + flipOf i₀ m, i))) _ j) y

theorem hint_mem (m : Mask b Ω ι ρ → F2) : hint q ψ E i₀ m ∈ calls (hintCall q) := by
  rintro (ω | j | ⟨j, c, γ, l⟩)
  · exact fun y y' h => congrArg (· + m (.inl ω)) (congrFun h ())
  · exact hE.mem _ (mem_key ψ fun t i => t + m (.inr (.inl (.inl i)))) _ j
  · intro y y' h
    have h : ∀ l, q (j l) y = q (j l) y' := congrFun h
    simp only [hint, h]

theorem decode_hint (m : Mask b Ω ι ρ → F2) (y : Y) (i : ι) :
    dec (fun j => hint q ψ E i₀ m y (.inr (.inl j))) i = ψ y + flipOf i m :=
  congrFun (hE.correct _ (mem_key ψ fun t i => t + flipOf i m) _ y) i

/-- The hints determine the masks: first those of the symbols and of `ψ`, and then the rest. -/
theorem masks_determined {m m' : Mask b Ω ι ρ → F2} {y : Y} (h : hint q ψ E i₀ m y = hint q ψ E i₀ m' y) : m = m' := by
  have symbols (ω) : m (.inl ω) = m' (.inl ω) := add_left_cancel (a := q ω y) (congrFun h (.inl ω))
  have flips (i) : m (.inr (.inl (.inl i))) = m' (.inr (.inl (.inl i))) := add_left_cancel (a := ψ y) <|
    (decode_hint i₀ hE m y i).symm.trans (h ▸ decode_hint i₀ hE m' y i)
  funext c
  obtain ω | (i | c) | ⟨j, c, γ, l⟩ := c
  · exact symbols ω
  · exact flips i
  · have same (j) := congrFun h (.inr (.inl j))
    simp only [hint, flips] at same
    exact congrFun (hE.injective _ (mem_key ψ fun t i => t + m' (.inr (.inl (.inl i)))) y _ _ (funext same)) c
  · have same := congrFun h (.inr (.inr (j, c, γ, l)))
    simp only [hint, flipOf, flips, symbols] at same
    exact add_right_cancel same

end Correct

/-- The coefficients `(1, s)` of an affine function of `s`. -/
def affineWeights (s : Position b → F2) : Option (Position b) → F2 := fun l => l.elim 1 s

/-- A cell is an affine function of its difference from the address, so a shift call can deliver it. -/
theorem cell_mix (L : Layout b k) (ϑ : (Fin b → Ω) → (Fin b → F2) → Choice b → F2) (Ξ : Pad b Ω → F2)
    (strings : L.Bucket Ω → L.Copy → Input ι ρ → F2) (cube : K × (Position b → Ω)) (c : Position b → F2) :
    ∃ z : Option (Position b) → F2, ∀ σ,
      L.cell (mix q ψ E ϑ Ξ) strings cube c (L.spot σ) = ∑ l, affineWeights (L.spot σ) l * z l := by
  have affine : HasDegreeLE (L.cell (mix q ψ E ϑ Ξ) strings cube c) 1 :=
    HasDegreeLEIn.sum fun i _ => .sum fun γ _ => .const_mul _ <|
      .add (.sum fun l _ => .const_mul _ (hasDegreeLE_apply (L.split i (.inl l)))) (.const _)
  obtain ⟨a, a₀, h⟩ := hasDegreeLEIn_one_iff.1 affine
  refine ⟨fun l => l.elim a₀ a, fun σ => ?_⟩
  rw [h, Fintype.sum_option, add_comm]
  exact congrArg₂ (· + ·) (one_mul _).symm (sum_congr rfl fun _ _ => mul_comm _ _)

/-! ## Depth -/

variable {E}

theorem mix_depth (hb : b ≤ p) (hE : EncoderDepth E T) {ϑ : X → (Fin b → Ω) → (Fin b → F2) → Choice b → F2}
    {Ξ : X → Pad b Ω → F2} {str : X → Input ι ρ → F2} (hϑ : ∀ j c γ, HasDepth S e fun z => ϑ z j c γ)
    (hΞ : ∀ ξ, HasDepth S e fun z => Ξ z ξ) (hstr : ∀ pos, HasDepth S e fun z => str z pos) (j : K × (Fin b → Ω))
    (c s : Fin b → F2) : HasDepth S (e + T + 2 * p + 3) fun z => mix q ψ E (ϑ z) (Ξ z) (str z) j c s := by
  have choices : Fintype.card (Choice b) ≤ 2 ^ (p + 1) := by
    simpa [pow_succ] using Nat.pow_le_pow_right two_pos hb
  refine (HasDepth.sum_univ (d := e + T + p + 1 + 1) choices fun γ => .mul ?_ (.add ?_ ?_)).mono (by omega)
  · exact (HasDepth.table _ (fun y => run_depth hE hstr ψ γ.2 y j) γ.1).mono (by omega)
  · exact .sum_univ (by simpa using hb.trans p.lt_two_pow_self.le) fun l =>
      (((hΞ (j.2, c, γ, l)).const_mul (s l)).congr fun _ => mul_comm _ _).mono (by omega)
  · exact (hϑ _ _ _).mono (by omega)

/-- Any function of the masks of `b` symbols and the mask of `ψ` is shallow. -/
theorem masks_depth (hb : b ≤ p) {m : X → Mask b Ω ι ρ → F2} (hm : ∀ c, HasDepth S 0 fun z => m z c) (j : Fin b → Ω)
    (f : (Fin b → F2) → F2 → F2) : HasDepth S (2 + 2 * p) fun z => f (fun l => m z (.inl (j l))) (flipOf i₀ (m z)) :=
  HasDepth.select (address := fun z l => m z (.inl (j l))) (f := fun μ z => f μ (flipOf i₀ (m z))) (by simpa using hb)
    (fun _ => (hm _).mono (by omega)) fun μ => HasDepth.select_bit (f := fun t _ => f μ t) (hm _) fun _ => .const _

theorem hint_depth (hb : b ≤ p) (hE : EncoderDepth E T) {m : X → Mask b Ω ι ρ → F2}
    (hm : ∀ c, HasDepth S 0 fun z => m z c) (y : Y) (h : Hint b Ω K) :
    HasDepth S (T + 2 * p + 3) fun z => hint q ψ E i₀ (m z) y h := by
  obtain ω | j | ⟨j, c, γ, l⟩ := h
  · exact ((HasDepth.const (q ω y)).add (hm (.inl ω))).mono (by omega)
  · exact (hE.apply (fun y i => (HasDepth.const (ψ y)).add (hm (.inr (.inl (.inl i)))))
      (fun c => (hm (.inr (.inl (.inr c)))).mono (Nat.le_succ 0)) y j).mono (by omega)
  · exact (((hm (.inr (.inr (j, c, γ, l)))).mono (Nat.zero_le _)).add (masks_depth i₀ hb hm j fun μ t =>
      selector μ t c γ * dual (c - fun l => q (j l) y + μ l) l)).mono (by omega)

end RandomizedEncodings.Stacking
