import ThreeXors.Background.Circuits.AffineMapsOfGroups

/-! # Triangular systems of equations

A system is triangular (`Triangular`) if each coordinate is computed from coordinates of lower level. When the levels
are bounded, iteration reaches a fixed point (`Triangular.iterate_fixed`). This is how the data of the unknown terms are
defined (Proposition 26.40). Fixed points of two systems can be compared by induction on the level. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

variable {D M M' A : Type} {mk : D → ℕ} {Φ : (D → M) → D → M}

/-- The coordinate `d` of `Φ x` depends only on those coordinates of `x` whose level is below that of `d`. -/
def Triangular (mk : D → ℕ) (Φ : (D → M) → D → M) : Prop :=
  ∀ d x x', (∀ d', mk d' < mk d → x d' = x' d') → Φ x d = Φ x' d

/-- Strong induction on the level. -/
theorem level_induction (mk : D → ℕ) {P : D → Prop} (step : ∀ d, (∀ d', mk d' < mk d → P d') → P d) (d : D) : P d :=
  (InvImage.wf mk Nat.lt_wfRel.wf).induction d step

/-- On a coordinate whose level is below the number of iterations, the iterates no longer change. -/
theorem Triangular.iterate_eq (h : Triangular mk Φ) (x₀ x₁ : D → M) (d : D) {n n' : ℕ} (hn : mk d < n)
    (hn' : mk d < n') : Φ^[n] x₀ d = Φ^[n'] x₁ d := by
  induction d using level_induction mk generalizing n n' with
  | step d ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hn)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hn')
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h d _ _ fun d' lt => ih d' lt (by omega) (by omega)

/-- The fixed point equation holds for the iterate `Φ^[K + 1] x₀` at each coordinate of level at most `K`. -/
theorem Triangular.apply_iterate (h : Triangular mk Φ) {K : ℕ} (x₀ : D → M) {d : D} (hd : mk d ≤ K) :
    Φ (Φ^[K + 1] x₀) d = Φ^[K + 1] x₀ d :=
  (congrFun (Function.iterate_succ_apply' Φ _ x₀).symm d).trans (h.iterate_eq _ _ d (by omega) (by omega))

/-- A triangular system with levels up to `K` reaches a fixed point in K + 1 steps, from any start. -/
theorem Triangular.iterate_fixed (h : Triangular mk Φ) {K : ℕ} (hK : ∀ d, mk d ≤ K) (x₀ : D → M) :
    Φ (Φ^[K + 1] x₀) = Φ^[K + 1] x₀ := funext fun d => h.apply_iterate x₀ (hK d)

/-- A relation holds between the fixed points of two systems if one step carries it from lower levels to each
coordinate. -/
theorem fixed_rel (mk : D → ℕ) {Ψ : (D → M') → D → M'} {x : D → M} {y : D → M'} (hx : Φ x = x) (hy : Ψ y = y)
    {R : D → M → M' → Prop} (step : ∀ d, (∀ d', mk d' < mk d → R d' (x d') (y d')) → R d (Φ x d) (Ψ y d)) (d : D) :
    R d (x d) (y d) :=
  level_induction mk (P := fun d => R d (x d) (y d)) (fun d ih => by simpa only [hx, hy] using step d ih) d

/-- Two fixed points agree on a set `G` of coordinates if one step carries agreement on the lower levels of `G` to each
of its coordinates. -/
theorem fixed_congr (mk : D → ℕ) {Ψ : (D → M) → D → M} {x y : D → M} (hx : Φ x = x) (hy : Ψ y = y) {G : D → Prop}
    (step : ∀ d, G d → (∀ d', G d' → mk d' < mk d → x d' = y d') → Φ x d = Ψ y d) (d : D) (hd : G d) : x d = y d :=
  fixed_rel mk hx hy (R := fun d a b => G d → a = b) (fun d ih hd => step d hd fun d' hd' lt => ih d' lt hd') d hd

variable [AddCommGroup A] [AddCommGroup M]

/-- If a map sends affine functions of the parameter to affine functions, then so do its iterates. -/
theorem isAddAffine_iterate {N : Type} [AddCommGroup N] {Φ : A → N → N}
    (step : ∀ x : A → N, IsAddAffine x → IsAddAffine fun a => Φ a (x a)) {x₀ : A → N} (h₀ : IsAddAffine x₀) (n : ℕ) :
    IsAddAffine fun a => (Φ a)^[n] (x₀ a) := by
  induction n with
  | zero => exact h₀
  | succ n ih => simpa only [Function.iterate_succ_apply'] using step _ ih

end Pke.IndependentFactors.Shift
