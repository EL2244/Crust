import RandomWiring.Depth
import RandomWiring.Trees.Rules

/-!
# Formulas on trees (Section 10)

The word at the root port of a tree can be given by any formula in some bits, while the word at each leaf port depends
only on a sum of two of these bits. The radius of the tree is a constant times the depth of the formula.

The condition (Quartets) reduces a pair of bits to single bits. With the rules for one node, it reduces three bits to
pairs of them. That takes a formula apart, one level at a time.
-/

namespace RandomWiring
open Complexity Finset Function

variable {F Ω : Type} [Words F] {a t t₀ : ℕ} {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} {leaf : (Ω → F) → Prop}

/-- What this section assumes: the standing conditions, and (Quartets) for the trees of radius `t₀`. -/
structure HasQuartets (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) (t₀ : ℕ) : Prop where
  three_le : 3 ≤ a
  mds : IsMDS M
  pos : 0 < t₀
  quartets : ∀ (T : Tree F a t₀) (p : Port a) (σ : Fin 4 → F), T.Extends S M Paired p σ

theorem Admissible.exists_hasQuartets (admissible : Admissible S M) : ∃ t₀, HasQuartets S M t₀ :=
  let ⟨t, quartets⟩ := admissible.quartets
  ⟨t + 1, admissible.three_le, admissible.mds, t.succ_pos, quartets⟩

/-- The number with two given binary digits. -/
def twoBits : F2 × F2 ≃ Fin 4 := finProdFinEquiv (m := 2) (n := 2)

omit [Words F] in
/-- The three ways to pair four points are the three nonzero linear forms in two bits. -/
theorem Paired.linear_form {τ : Fin 4 → F} (paired : Paired τ) :
    (∀ b c, τ (twoBits (b, c)) = τ (twoBits (b, 0))) ∨ (∀ b c, τ (twoBits (b, c)) = τ (twoBits (0, c))) ∨
      ∀ b c, τ (twoBits (b, c)) = τ (twoBits (0, b + c)) := by
  refine Or.imp ?_ (Or.imp ?_ ?_) paired <;> rintro ⟨first, second⟩ b c <;>
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one c with rfl | rfl <;>
    first | rfl | exact first.symm | exact second.symm

namespace HasQuartets

/-- **Equation (10.1).** Any function of two bits `f` and `g` reduces to `f`, `g` and `f + g`. -/
theorem pair (h : HasQuartets S M t₀) {f g : Ω → F2} (first : Produces S M leaf t f) (second : Produces S M leaf t g)
    (sum : Produces S M leaf t fun x => f x + g x) : Produces S M leaf (t + t₀) fun x => (f x, g x) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  refine Produces.of_determines (f := fun x => twoBits (f x, g x)) ?_ fun x y same => twoBits.injective same
  intro p σ determined
  obtain ⟨φ, rfl⟩ := (factorsThrough_iff σ).1 determined
  refine ExtendableAt.of_trees (s := s) (t := t) fun T =>
    (h.quartets T p φ).comp (fun x => twoBits (f x, g x)) fun τ paired => ?_
  rcases paired.linear_form with form | form | form
  · exact first.of_determines fun x y same => by rw [form (f x), form (f y), same]
  · exact second.of_determines fun x y same => by rw [form (f x), form (f y), same]
  · exact sum.of_determines fun x y same => by rw [form (f x), form (f y), same]

/-- Two points of the cube lie on a line, which is cut out by two affine equations and parametrized by a linear form. -/
theorem exists_line (u v : Fin 3 → F2) : ∃ (w w' w'' : Fin 3 → F2), w ⬝ᵥ v = w ⬝ᵥ u ∧ w' ⬝ᵥ v = w' ⬝ᵥ u ∧
    ∀ x y, w ⬝ᵥ x = w ⬝ᵥ y → w' ⬝ᵥ x = w' ⬝ᵥ y → w'' ⬝ᵥ x = w'' ⬝ᵥ y → x = y := by
  obtain ⟨i, differ⟩ : ∃ i, ∀ k, u i = v i → u k = v k := by
    by_cases same : ∀ k, u k = v k
    · exact ⟨0, fun k _ => same k⟩
    · exact (not_forall.1 same).imp fun i ne _ eq => absurd eq ne
  let w (k : Fin 3) : Fin 3 → F2 := Pi.single k 1 + Pi.single i (u k + v k)
  have form (k x) : w k ⬝ᵥ x = x k + (u k + v k) * x i := by simp [w, add_dotProduct]
  have bits : ∀ b c b' c' : F2, (b' = c' → b = c) → c + (b + c) * c' = b + (b + c) * b' := by decide
  have on_line (k) : w k ⬝ᵥ v = w k ⬝ᵥ u := by rw [form, form, bits _ _ _ _ (differ k)]
  refine ⟨w (i + 1), w (i + 2), Pi.single i 1, on_line _, on_line _, fun x y first second third => funext fun k => ?_⟩
  replace third : x i = y i := by simpa using third
  rw [form, form, third] at first second
  obtain rfl | rfl | rfl : k = i ∨ k = i + 1 ∨ k = i + 2 := by omega
  · exact third
  · exact add_right_cancel first
  · exact add_right_cancel second

/-- **Lemma 10.3.** Any function of three bits reduces to the pairs of these bits. The paper starts from functions that
are constant outside three points. We start from two, and our radius is `2 t₀ + 7` in place of `2 t₀ + 5`. -/
theorem triple (h : HasQuartets S M t₀) {f₁ f₂ f₃ : Ω → F2} (h₁₂ : Produces S M leaf t fun x => (f₁ x, f₂ x))
    (h₁₃ : Produces S M leaf t fun x => (f₁ x, f₃ x)) (h₂₃ : Produces S M leaf t fun x => (f₂ x, f₃ x)) :
    Produces S M leaf (t + (2 * t₀ + 7)) fun x => (f₁ x, f₂ x, f₃ x) := by
  let f (x : Ω) : Fin 3 → F2 := ![f₁ x, f₂ x, f₃ x]
  -- A linear form is a sum of three bits.
  have linear (w) : Produces S M leaf (t + 1) fun x => w ⬝ᵥ f x := by
    have sum := Produces.sum (f₁ := fun x => w 0 * f x 0) (f₂ := fun x => w 1 * f x 1) (f₃ := fun x => w 2 * f x 2)
      h.mds h.three_le (h₁₂.map fun b => (w 0 * b.1, w 1 * b.2)) (h₁₃.map fun b => (w 0 * b.1, w 2 * b.2))
      (h₂₃.map fun b => (w 1 * b.1, w 2 * b.2))
    simpa only [dotProduct, Fin.sum_univ_three] using sum
  -- An affine function on a plane, extended by zero, is a function of two linear forms.
  have plane (w c w' c') : Produces S M leaf (t + 1 + t₀) fun x => if w ⬝ᵥ f x = c then w' ⬝ᵥ f x + c' else 0 :=
    (h.pair (linear w) (linear w') (by simpa only [add_dotProduct] using linear (w + w'))).map
      fun b => if b.1 = c then b.2 + c' else 0
  -- Two such functions on one plane single out any two points.
  have two (u v) : Produces S M leaf (t + 1 + t₀ + t₀) fun x => identityOn {u, v} (f x) := by
    obtain ⟨w, w', w'', on_w, on_w', coordinates⟩ := exists_line u v
    have sum := plane w (w ⬝ᵥ u) (w' + w'') (1 - w' ⬝ᵥ u)
    refine (h.pair (plane w (w ⬝ᵥ u) w' (1 - w' ⬝ᵥ u)) (plane w (w ⬝ᵥ u) w'' 0) ?_).of_determines fun x y same => ?_
    · refine sum.of_determines fun x y => ?_
      simp only [add_dotProduct]
      split_ifs <;> intro same <;> linear_combination same
    · have := coordinates (f x) (f y)
      have one_ne : (1 : F2) ≠ 0 := one_ne_zero
      simp only [identityOn_eq_iff, mem_insert, mem_singleton, Prod.mk.injEq] at same ⊢
      clear * - this one_ne same on_w on_w'
      grind
  -- Each further point takes one more node.
  have more (k : ℕ) (A : Finset (Fin 3 → F2)) (card : A.card = k + 2) :
      Produces S M leaf (t + 1 + t₀ + t₀ + k) fun x => identityOn A (f x) := by
    induction k generalizing A with
    | zero =>
      obtain ⟨u, v, -, rfl⟩ := card_eq_two.1 card
      exact two u v
    | succ k ih =>
      exact Produces.of_erase h.mds h.three_le (by omega) fun u mem => ih _ (by rw [card_erase_of_mem mem]; omega)
  refine ((more 6 univ (by simp)).mono (by omega)).of_determines fun x y same => ?_
  simpa [identityOn_eq_iff, f] using same

/-- A pair of gates reduces to the pairs of their inputs. -/
theorem gates (h : HasQuartets S M t₀) {A : Set (Ω → F2)}
    (pairs : ∀ f ∈ A, ∀ g ∈ A, Produces S M leaf t fun x => (f x, g x)) {f f' g g' : Ω → F2} (hf : f ∈ A)
    (hf' : f' ∈ A) (hg : g ∈ A) (hg' : g' ∈ A) (op op' : F2 → F2 → F2) :
    Produces S M leaf (t + (4 * t₀ + 14)) fun x => (op (f x) (f' x), op' (g x) (g' x)) := by
  have mixed (g) (hg : g ∈ A) : Produces S M leaf (t + (2 * t₀ + 7)) fun x => (op (f x) (f' x), g x) :=
    (h.triple (pairs f hf f' hf') (pairs f hf g hg) (pairs f' hf' g hg)).map fun b => (op b.1 b.2.1, b.2.2)
  have three := h.triple (mixed g hg) (mixed g' hg') ((pairs g hg g' hg').mono (Nat.le_add_right ..))
  exact (three.map fun b => (b.1, op' b.2.1 b.2.2)).mono (by omega)

end HasQuartets

/-- The words depend only on a sum of at most two of the input bits. -/
def OnTwoBits [Bits Ω] (σ : Ω → F) : Prop := ∃ f ∈ inputs Ω, ∃ g ∈ inputs Ω, σ.FactorsThrough fun x => f x + g x

/-- **Proposition 10.4.** Trees of radius `O(e)` evaluate the formulas of depth `e`. -/
theorem trees_evaluate_formulas (admissible : Admissible S M) :
    ∃ C, ∀ (Ω : Type) [Bits Ω] (e : ℕ) (Φ : Ω → F2), HasDepth e Φ → Produces S M OnTwoBits (C * (e + 1)) Φ := by
  obtain ⟨t₀, h⟩ := admissible.exists_hasQuartets
  refine ⟨4 * t₀ + 14, fun Ω _ e => ?_⟩
  suffices pairs : ∀ f : Ω → F2, HasDepth e f → ∀ g, HasDepth e g →
      Produces S M OnTwoBits ((4 * t₀ + 14) * (e + 1)) fun x => (f x, g x) from
    fun Φ depth => (pairs Φ depth Φ depth).map Prod.fst
  induction e with
  | zero =>
    intro f hf g hg
    have sum {f g : Ω → F2} (hf : f ∈ inputs Ω) (hg : g ∈ inputs Ω) : Produces S M OnTwoBits 0 fun x => f x + g x :=
      .of_leaf h.mds fun σ determined => ⟨f, hf, g, hg, determined⟩
    have single {f : Ω → F2} (hf : f ∈ inputs Ω) : Produces S M OnTwoBits 0 f := by
      simpa only [add_zero] using sum hf (g := fun _ => 0) (.inr ⟨0, rfl⟩)
    exact (h.pair (single hf.mem_inputs) (single hg.mem_inputs) (sum hf.mem_inputs hg.mem_inputs)).mono (by omega)
  | succ e ih =>
    intro _ first _ second
    obtain ⟨op, f, f', hf, hf', rfl⟩ := first.eq_gate
    obtain ⟨op', g, g', hg, hg', rfl⟩ := second.eq_gate
    exact h.gates (A := {f | HasDepth e f}) ih hf hf' hg hg' op op'

end RandomWiring
