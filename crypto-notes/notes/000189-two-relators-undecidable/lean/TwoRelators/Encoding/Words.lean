import TwoRelators.Encoding.Relations
import TwoRelators.Groups.WreathProducts
import TwoRelators.LongWord

/-!
# The words in two letters (Section 4.2)

Here are the paper's explicit words. The letters `Aᵢ` and `Bᵢ` become conjugates of `aᵘ` and `bᵛ`, so that each commutation
relation becomes a layer of the long word. The words are defined as functions of elements of any group, and they commute with
homomorphisms. To obtain actual words, evaluate them in a free group.
-/

namespace TwoRelators

open Function Subgroup

variable {G H : Type} [Group G] [Group H] {k : ℕ} {R : List (Word k)} {w : Word k} {a b t ℓ W₀ : G}

/-- The exponent `u = 18 d + 1` of (4.3). -/
@[irreducible] def expU (k : ℕ) : ℕ := 18 * (k + 3) + 1

/-- The exponent `v = 12 d + 1`. -/
@[irreducible] def expV (k : ℕ) : ℕ := 12 * (k + 3) + 1

/-- The exponent `n = 2 u`. -/
def expN (k : ℕ) : ℕ := 2 * expU k

theorem expN_succ (k : ℕ) : expN k + 1 = 3 * expV k := by unfold expN expU expV; omega

/-- `Aᵢ` is the conjugate of `aᵘ` by `bⁱ⁺¹`, and `Bᵢ` is the conjugate of `bᵛ` by `aⁱ⁺¹`. -/
def twoLetters (k : ℕ) (a b : G) : Letters k G where
  A i := (a ^ expU k) ^ᶜ (b ^ (i.val + 1))
  B i := (b ^ expV k) ^ᶜ (a ^ (i.val + 1))

/-- The conjugators `(gₖ, hₖ)` that put the commutation relations in the form of layers. -/
def conjugators (R : List (Word k)) (a b : G) : List (G × G) :=
  ((twoLetters k a b).relations R).map fun r => (b ^ (r.1.1.val + 1) * r.1.2, a ^ (r.2.1.val + 1) * r.2.2)

/-- The long word `W(t, ℓ)` with one layer for each commutation relation, and with the middle `W₀`. -/
def encodedWord (R : List (Word k)) (W₀ t ℓ : G) : G :=
  longWord ℓ ((t ^ᶜ ℓ) ^ expU k) (t ^ expV k) W₀ (conjugators R (t ^ᶜ ℓ) t)

/-- The product of the conjugates of `V_w` by `(B₀ A₀)ʲ`, for `0 ≤ j < 6`. -/
def Letters.sixConjugates (x : Letters k G) (w : Word k) : G :=
  conjProduct (testWord w x.f) ((List.range 6).map ((x.B 0 * x.A 0) ^ ·))

/-- The word `C_w` of (4.4): the product of the conjugates of the last word by `1, a, …, aᵘ⁻¹, b, …, bᵛ⁻¹`. -/
def middleWord (w : Word k) (a b : G) : G :=
  conjProduct ((twoLetters k a b).sixConjugates w)
    ((List.range (expU k)).map (a ^ ·) ++ (List.range (expV k - 1)).map fun j => b ^ (j + 1))

/-- **Remark 4.4.** The long word has `12 d² + |ℛ| + 1` layers. -/
theorem length_conjugators (R : List (Word k)) (a b : G) :
    (conjugators R a b).length = 12 * (k + 3) ^ 2 + (R.length + k) + 1 := by
  simp [conjugators, Letters.relations, productRelators, List.length_flatMap, List.map_const']
  ring

/-! ## The words commute with homomorphisms -/

theorem twoLetters_map (φ : G →* H) : twoLetters k (φ a) (φ b) = (twoLetters k a b).map φ := by
  ext <;> simp [twoLetters]

theorem conjugators_map (φ : G →* H) : conjugators R (φ a) (φ b) = (conjugators R a b).map (Prod.map φ φ) := by
  simp [conjugators, twoLetters_map, Letters.map_relations]

theorem map_encodedWord (φ : G →* H) : φ (encodedWord R W₀ t ℓ) = encodedWord R (φ W₀) (φ t) (φ ℓ) := by
  simp [encodedWord, map_longWord, ← conjugators_map]

theorem Letters.map_sixConjugates (x : Letters k G) (φ : G →* H) : (x.map φ).sixConjugates w = φ (x.sixConjugates w) := by
  rw [sixConjugates, map_f, testWord_comp]
  simp [sixConjugates, map_conjProduct, comp_def]

theorem map_middleWord (φ : G →* H) : φ (middleWord w a b) = middleWord w (φ a) (φ b) := by
  simp [middleWord, map_conjProduct, twoLetters_map, Letters.map_sixConjugates, comp_def]

/-! ## The long word imposes the commutation relations -/

theorem satisfy_iff_layers :
    (twoLetters k a b).Satisfy R ↔ ∀ p ∈ conjugators R a b, layer (a ^ expU k) (b ^ expV k) p.1 p.2 = 1 := by
  simp only [conjugators, List.forall_mem_map, layer, comm_eq_one, ← conj_conj]
  rfl

theorem conjugators_mem (a b : G) : ∀ p ∈ conjugators R a b, p.1 ∈ closure {a, b} ∧ p.2 ∈ closure {a, b} := by
  have : conjugators R a b = _ := conjugators_map (closure {a, b}).subtype
    (a := ⟨a, subset_closure (by simp)⟩) (b := ⟨b, subset_closure (by simp)⟩)
  rw [this, List.forall_mem_map]
  exact fun p _ => ⟨p.1.2, p.2.2⟩

/-- By Lemma 3.1, the commutation relations hold as soon as the long word commutes with `ℓ`. -/
theorem BaumslagSolitar.satisfy {n : ℕ} (bs : BaumslagSolitar n t ℓ) (hW₀ : W₀ ∈ closure {t ^ᶜ ℓ, t})
    (h : Commute (encodedWord R W₀ t ℓ) ℓ) : (twoLetters k (t ^ᶜ ℓ) t).Satisfy R :=
  satisfy_iff_layers.2 (bs.layers_vanish (npow_mem_zpowers _ _) (npow_mem_zpowers _ _) hW₀ (conjugators_mem _ _) h)

/-- Where the commutation relations hold, the long word equals its middle. -/
theorem Letters.Satisfy.encodedWord_eq (h : (twoLetters k (t ^ᶜ ℓ) t).Satisfy R) (W₀ : G) : encodedWord R W₀ t ℓ = W₀ :=
  longWord_eq_middle (satisfy_iff_layers.1 h)

/-! ## The middle word -/

theorem middleWord_mem (w : Word k) (a b : G) : middleWord w a b ∈ closure {a, b} := by
  have inside (x y : closure {a, b}) : middleWord w x.val y.val ∈ closure {a, b} := by
    rw [← coe_subtype, ← map_middleWord]
    exact Subtype.property _
  exact inside ⟨a, subset_closure (by simp)⟩ ⟨b, subset_closure (by simp)⟩

theorem middleWord_eq_one (h : testWord w (twoLetters k a b).f = 1) : middleWord w a b = 1 := by
  simp [middleWord, Letters.sixConjugates, h]

/-! ## Degenerate values of the letters -/

/-- Every conjugate of an `Aᵢ` commutes with every conjugate of a `Bⱼ`. This is so in an abelian group, or if all the `Aᵢ` or
all the `Bᵢ` are trivial. -/
def Letters.IsDegenerate (x : Letters k G) : Prop := ∀ i j g h, Commute (x.A i ^ᶜ g) (x.B j ^ᶜ h)

namespace Letters.IsDegenerate

variable {x : Letters k G} (h : x.IsDegenerate)
include h

theorem satisfy : x.Satisfy R := fun _ _ => h _ _ _ _

theorem f_eq_one (i : Fin (k + 3)) : x.f i = 1 := comm_eq_one.2 (by simpa using h i.succ i.succ 1 1)

theorem testWord_eq_one : testWord w x.f = 1 := by simp [testWord, h.f_eq_one]

end Letters.IsDegenerate

end TwoRelators
