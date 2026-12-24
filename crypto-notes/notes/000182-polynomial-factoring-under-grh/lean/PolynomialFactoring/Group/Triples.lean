import PolynomialFactoring.Group.GenericProduct

/-!
# The product of triples (equation (12.1) and Lemma 12.7)

Fix an element `e`, and attach to each `a` a value `a'` of `e⁻¹ * a` and a value `a''` of `a * e`. Then `a * b` can be
formed a second time, as `a'' * b'`, and the two have exactly one value in common.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

namespace GenericProduct

variable {Ω S : Type} [Fintype Ω] [Coding Ω S] {M : Coloring Ω} (P : M.GenericProduct S)

/-- `(a, a', a'')`, with `a ∈ e * a'` and `a'' ∈ a * e`. -/
def Triple (e : S) (α : S × S × S) : Prop := P.Mul e α.2.1 α.1 ∧ P.Mul α.1 e α.2.2

/-- `(c, c', c'')` is the product of `(a, a', a'')` and `(b, b', b'')`:
`c ∈ a * b`, `c ∈ a'' * b'`, `c' ∈ a' * b` and `c'' ∈ a * b''`. -/
def Law (α β γ : S × S × S) : Prop :=
  P.Mul α.1 β.1 γ.1 ∧ P.Mul α.2.2 β.2.1 γ.1 ∧ P.Mul α.2.1 β.1 γ.2.1 ∧ P.Mul α.1 β.2.2 γ.2.2

/-- The inverse of a triple. -/
def invert (α : S × S × S) : S × S × S := (P.inv α.1, P.inv α.2.2, P.inv α.2.1)

variable {P} {e : S} {α β γ γ' δ κ φ ψ : S × S × S}

theorem invert_invert : P.invert (P.invert α) = α := by simp only [invert, P.inv_inv]

theorem Triple.invert (h : P.Triple e α) : P.Triple e (P.invert α) := ⟨P.right (P.left h.2), P.left (P.right h.1)⟩

/-- The first identity of Lemma 12.7: `α⁻¹(αβ) = β`. -/
theorem Law.left : P.Law α β γ → P.Law (P.invert α) γ β :=
  fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨P.left h₁, P.left h₃, P.left h₂, P.left h₄⟩

/-- The second identity of Lemma 12.7: `(αβ)β⁻¹ = α`. -/
theorem Law.right : P.Law α β γ → P.Law γ (P.invert β) α :=
  fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨P.right h₁, P.right h₄, P.right h₃, P.right h₂⟩

variable [M.Short 900 S]

/-- The product exists, by three uses of associativity. -/
theorem exists_law (hα : P.Triple e α) (hβ : P.Triple e β) (free : 3 ≤ M.rank (e, α.1, β.1)) :
    ∃ γ, P.Triple e γ ∧ P.Law α β γ := by
  obtain ⟨c, h₂, h₁⟩ := P.assoc hα.2 hβ.1 (by ranks [(P.collinear hβ.1).det])
  obtain ⟨c', h₃, left⟩ := P.assoc_right hα.1 h₁ (by ranks [(P.collinear hα.1).det])
  obtain ⟨c'', right, h₄⟩ := P.assoc h₁ hβ.2 (by ranks)
  exact ⟨(c, c', c''), ⟨left, right⟩, h₁, h₂, h₃, h₄⟩

/-- The product is unique: each entry lies on two distinct lines. -/
theorem Law.unique (separated : P.Separated) (hα : P.Triple e α) (hβ : P.Triple e β) (hγ : P.Triple e γ)
    (hγ' : P.Triple e γ') (h : P.Law α β γ) (h' : P.Law α β γ') (free : 3 ≤ M.rank (e, α.1, β.1)) : γ = γ' := by
  obtain ⟨⟨a, a', a''⟩, ⟨b, b', b''⟩, ⟨c, c', c''⟩, ⟨d, d', d''⟩⟩ := α, β, γ, γ'
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, k₁, k₂, k₃, k₄⟩ := h, h'
  have line (s t : S) : M.rank (s, t) < M.rank (e, a, b) := (P.rank_pair_le s t).trans_lt free
  have on {s t u : S} (h : P.Mul s t u) := (P.collinear h).det
  obtain rfl : c = d := separated.eq h₁ k₁ _ _ (line a'' b') (by determined [on hα.2]) (by determined [on h₂, on k₂])
  obtain rfl : c' = d' := separated.eq h₃ k₃ _ _ (line e c) (by determined [on hα.1])
    (by determined [on hγ.1, on hγ'.1])
  obtain rfl : c'' = d'' := separated.eq h₄ k₄ _ _ (line e c) (by determined [on hβ.2])
    (by determined [on hγ.2, on hγ'.2])
  rfl

/-- **Lemma 12.7.** The product is associative: each entry of `(αβ)δ` and of `α(βδ)` lies where a line meets a plane. -/
theorem Law.assoc (separated : P.Separated) (hα : P.Triple e α) (hβ : P.Triple e β) (hδ : P.Triple e δ)
    (hφ : P.Triple e φ) (hψ : P.Triple e ψ) (αβ : P.Law α β γ) (βδ : P.Law β δ κ) (γδ : P.Law γ δ φ)
    (ακ : P.Law α κ ψ) (free : 4 ≤ M.rank (e, α.1, β.1, δ.1)) : φ = ψ := by
  obtain ⟨⟨a, a', a''⟩, ⟨b, b', b''⟩, ⟨d, d', d''⟩, ⟨f, f', f''⟩, ⟨g, g', g''⟩⟩ := α, β, δ, φ, ψ
  obtain ⟨⟨c₁, c₂, c₃, c₄⟩, ⟨k₁, k₂, k₃, k₄⟩, ⟨f₁, f₂, f₃, f₄⟩, g₁, g₂, g₃, g₄⟩ := αβ, βδ, γδ, ακ
  have plane (s t u : S) : M.rank (s, t, u) < M.rank (e, a, b, d) := (P.rank_triple_le s t u).trans_lt free
  have on {s t u : S} (h : P.Mul s t u) := (P.collinear h).det
  obtain ⟨m, m₁, m₂⟩ := P.assoc c₁ k₁ (by ranks [P.rank_eq e])
  -- These are the four rows of the table in the paper's proof.
  obtain rfl : m = f := separated.eq m₁ f₁ _ _ (plane a b'' d') (by determined [on c₁, on hδ.1])
    (by determined [on f₂, on c₄, on m₂, on k₂])
  obtain rfl : m = g := separated.eq m₂ g₁ _ _ (plane a'' b' d) (by determined [on hα.2, on hβ.1])
    (by determined [on g₂, on k₃, on m₁, on c₂])
  obtain rfl : f' = g' := separated.eq (P.left hφ.1) (P.left hψ.1) _ _ (plane a' b d)
    (by determined [P.inv_determines e, on hα.1]) (by determined [on f₃, on c₃, on g₃, on k₁])
  obtain rfl : f'' = g'' := separated.eq hφ.2 hψ.2 _ _ (plane a b d'') (by determined [on hδ.2])
    (by determined [on f₄, on c₁, on g₄, on k₄])
  rfl

end GenericProduct

end PolynomialFactoring.Coloring
