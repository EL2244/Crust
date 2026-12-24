import PolynomialFactoring.Group.GenericProduct

/-!
# Group chunks and their translations (Section 12.4)

A single-valued generic product obeys the laws of a group, but only for independent elements. A word in its elements
still acts on the elements that are generic over the word, and commutes with multiplication from the right
(equation (12.2)). Such a map is known from its value at one generic element.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω T B C : Type} [Fintype Ω] [Coding Ω T] [Coding Ω B] [Coding Ω C] {M : Coloring Ω}

variable (M T) in
/-- The laws of a group, for independent elements of a sort of rank one (Lemma 12.7). -/
structure GroupChunk where
  mul : T → T → T
  inv : T → T
  invariantMap_mul : M.InvariantMap () fun p : T × T => mul p.1 p.2
  invariantMap_inv : M.InvariantMap () inv
  nonempty : Nonempty T
  rank_eq : ∀ a : T, M.rank a = 1
  inv_inv : ∀ a, inv (inv a) = a
  inv_mul_cancel : ∀ {a b}, 2 ≤ M.rank (a, b) → mul (inv a) (mul a b) = b
  mul_inv_cancel : ∀ {a b}, 2 ≤ M.rank (a, b) → mul (mul a b) (inv b) = a
  mul_assoc : ∀ {a b c}, 3 ≤ M.rank (a, b, c) → mul (mul a b) c = mul a (mul b c)

attribute [invariant] GroupChunk.invariantMap_mul GroupChunk.invariantMap_inv

variable [M.Short 800 T] [M.Short 700 B] [M.Short 700 C]

/-- A single-valued product, written as a function, is a group chunk. -/
theorem GenericProduct.SingleValued.nonempty_groupChunk {P : M.GenericProduct T} (single : P.SingleValued) :
    Nonempty (M.GroupChunk T) := by
  -- The product of dependent elements does not matter, and is taken to be the first of them.
  have total (a b : T) : ∃ c, ∀ u, c = u ↔ P.Mul a b u ∨ (∀ v, ¬ P.Mul a b v) ∧ a = u := by
    by_cases h : ∃ c, P.Mul a b c
    · exact h.imp fun c h u => ⟨fun e => .inl (e ▸ h), fun k => k.elim (single h) fun k => (k.1 c h).elim⟩
    · exact ⟨a, by simp [not_exists.1 h]⟩
  choose mul graph using total
  have value {a b c : T} (h : P.Mul a b c) : mul a b = c := (graph a b c).2 (.inl h)
  have spec {a b : T} (free : 2 ≤ M.rank (a, b)) : P.Mul a b (mul a b) :=
    let ⟨_, h⟩ := P.exists_mul a b free
    (value h).symm ▸ h
  refine ⟨{
    mul, inv := P.inv, invariantMap_inv := P.invariantMap_inv, nonempty := P.nonempty, rank_eq := P.rank_eq
    inv_inv := P.inv_inv
    invariantMap_mul := ⟨by simp only [graph]; invariant⟩
    inv_mul_cancel free := value (P.left (spec free))
    mul_inv_cancel free := value (P.right (spec free))
    mul_assoc := fun {a b c} free => ?_ }⟩
  obtain ⟨v, left, right⟩ := P.assoc (spec (a := a) (b := b) (by ranks [P.rank_eq c]))
    (spec (a := b) (b := c) (by ranks [P.rank_eq a])) free
  rw [value left, value right]

namespace GroupChunk

variable (P : M.GroupChunk T) {a ξ ξ' : T} {b : B} {c : C} {f g : T → T}

local infixl:70 " ⬝ " => P.mul

theorem exists_generic (P : M.GroupChunk T) {D : Type} [Coding Ω D] [M.Short 600 D] (d : D) : ∃ ξ : T, M.rk ξ d = 1 :=
  let ⟨a⟩ := P.nonempty
  let ⟨ξ, _, generic⟩ := M.exists_generic a () d
  ⟨ξ, by ranks [P.rank_eq a]⟩

/-- Either factor can be recovered from the product and the other. -/
theorem cancel (free : 2 ≤ M.rank (a, ξ)) : M.Determines (a, a ⬝ ξ) ξ ∧ M.Determines (ξ, a ⬝ ξ) a := by
  have left : M.Determines (a, a ⬝ ξ) (P.inv a ⬝ (a ⬝ ξ)) := by determined
  have right : M.Determines (ξ, a ⬝ ξ) (a ⬝ ξ ⬝ P.inv ξ) := by determined
  rw [P.inv_mul_cancel free] at left
  rw [P.mul_inv_cancel free] at right
  exact ⟨left, right⟩

/-- On the elements that are generic over `b`, the map `f` behaves like multiplication from the left. -/
structure IsTranslation (b : B) (f : T → T) : Prop where
  det : ∀ {ξ}, M.rk ξ b = 1 → M.Determines (b, ξ) (f ξ) ∧ M.Determines (b, f ξ) ξ
  map_mul : ∀ {ξ ζ}, M.rk ξ b = 1 → M.rk ζ (b, ξ) = 1 → f (ξ ⬝ ζ) = f ξ ⬝ ζ

theorem isTranslation_id (b : B) : P.IsTranslation b fun ξ => ξ :=
  ⟨fun _ => ⟨by determined, by determined⟩, fun _ _ => rfl⟩

variable {P}

/-- The value of a translation at a generic element can be multiplied by a further letter. -/
theorem IsTranslation.independent (hf : P.IsTranslation b f) (generic : M.rk ξ b = 1) (a : T)
    (ha : M.Determines b a := by determined) : 2 ≤ M.rank (a, f ξ) := by ranks [hf.det generic, P.rank_eq a]

/-- Equation (12.2): a word acts as a translation. -/
theorem IsTranslation.cons (hf : P.IsTranslation b f) (a : T) (ha : M.Determines b a := by determined) :
    P.IsTranslation b fun ξ => a ⬝ f ξ where
  det generic :=
    have := And.intro (hf.det generic) (P.cancel (hf.independent generic a))
    ⟨by determined, by determined⟩
  map_mul generic further := by
    rw [hf.map_mul generic further, P.mul_assoc (by ranks [hf.det generic, hf.independent generic a])]

/-- A translation acts like a word of two letters, which is read off from one generic value. -/
theorem IsTranslation.eq_word (hf : P.IsTranslation b f) (generic : M.rk ξ b = 1) (further : M.rk ξ' (b, ξ) = 1) :
    f ξ' = f ξ ⬝ (P.inv ξ ⬝ ξ') := by
  have free : 2 ≤ M.rank (P.inv ξ, ξ') := by ranks [P.rank_eq (P.inv ξ)]
  rw [← hf.map_mul generic (ζ := P.inv ξ ⬝ ξ') (by ranks [P.cancel free])]
  simpa only [P.inv_inv] using congrArg f (P.inv_mul_cancel free).symm

/-- Two translations that agree at one generic element agree at all of them. -/
theorem IsTranslation.agree_iff (hf : P.IsTranslation c f) (hg : P.IsTranslation c g) (generic : M.rk ξ b = 1)
    (hc : M.Determines b c) : (∃ ξ', M.rk ξ' c = 1 ∧ f ξ' = g ξ') ↔ f ξ = g ξ := by
  replace generic : M.rk ξ c = 1 := by ranks [P.rank_eq ξ]
  refine ⟨fun ⟨ξ', generic', e⟩ => ?_, fun e => ⟨ξ, generic, e⟩⟩
  obtain ⟨ζ, beyond⟩ := P.exists_generic (c, ξ, ξ')
  obtain ⟨h₁, h₂, h₃⟩ : M.rk ζ c = 1 ∧ M.rk ζ (c, ξ') = 1 ∧ M.rk ξ (c, ζ) = 1 := by ranks [P.rank_eq ζ]
  rw [hf.eq_word h₁ h₃, hg.eq_word h₁ h₃, hf.eq_word generic' h₂, hg.eq_word generic' h₂, e]

end GroupChunk

end PolynomialFactoring.Coloring
