import RangeAvoidance.Layers.Rules
import RangeAvoidance.Proximity.Vanishing

/-!
# A constraint as an identity between polynomials (Section 10.4)

Tables satisfy a quadratic constraint at *every* position exactly when the constraint, applied to their extensions, is a
multiple of the vanishing polynomial. That is an identity between polynomials of low degree, so it holds as soon as it
holds at *half* of the points.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

variable {F κ : Type} [Field F] {h d d' : ℕ} {b : ℕ → F} {f g : F → F}

/-- `f` is a polynomial function of degree at most `d`. -/
def LowDegree (d : ℕ) (f : F → F) : Prop := ∃ P : F[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x

namespace LowDegree

theorem const (c : F) : LowDegree d fun _ => c := ⟨C c, by simp, by simp⟩

theorem self : LowDegree (d + 1) fun x : F => x := ⟨X, natDegree_X_le.trans (by omega), by simp⟩

theorem mono (hf : LowDegree d f) (le : d ≤ d') : LowDegree d' f := let ⟨P, deg, eq⟩ := hf; ⟨P, deg.trans le, eq⟩

theorem add : LowDegree d f → LowDegree d g → LowDegree d fun x => f x + g x
  | ⟨P, hP, eq⟩, ⟨Q, hQ, eq'⟩ => ⟨P + Q, (natDegree_add_le P Q).trans (max_le hP hQ), by simp [eq, eq']⟩

theorem mul : LowDegree d f → LowDegree d' g → LowDegree (d + d') fun x => f x * g x
  | ⟨P, hP, eq⟩, ⟨Q, hQ, eq'⟩ => ⟨P * Q, natDegree_mul_le.trans (Nat.add_le_add hP hQ), by simp [eq, eq']⟩

theorem const_mul (hf : LowDegree d f) (c : F) : LowDegree d fun x => c * f x :=
  ((const (d := 0) c).mul hf).mono (by omega)

theorem sum {ι : Type} [Fintype ι] {f : ι → F → F} (hf : ∀ i, LowDegree d (f i)) : LowDegree d fun x => ∑ i, f i x := by
  choose P deg eq using hf
  exact ⟨∑ i, P i, natDegree_sum_le_of_forall_le _ _ fun i _ => deg i, by simp [eval_finsetSum, eq]⟩

theorem translate (P : F[X]) (deg : P.natDegree ≤ d) (c : F) : LowDegree d fun x => P.eval (x + c) :=
  ⟨P.comp (X + C c), natDegree_comp_le.trans (by simpa using deg), by simp⟩

end LowDegree

variable [Algebra F2 F]

/-- The point of the field for the position `a` in the coset `s`. -/
def site (b : ℕ → F) (a : Str h) (s : Str 3) : F := point b (Fin.append a s)

/-- A constraint on a family of tables, indexed by `κ`. It is a function of the point and of the entries around it, and is
satisfied where it is zero. -/
abbrev Constraint (h : ℕ) (κ F : Type) : Type := F → Around h (κ → F) → F

/-- The constraint is satisfied at every position. -/
def Constraint.Holds (c : Constraint h κ F) (b : ℕ → F) (u : Str h → κ → F) : Prop := ∀ a, c (site b a 0) (around u a) = 0

/-- The constraint is quadratic in the entries and linear in the point, so that it about doubles degrees. -/
def Constraint.IsQuadratic (c : Constraint h κ F) : Prop :=
  ∀ (d : ℕ) (v : F → Around h (κ → F)), (∀ j k, LowDegree d fun x => v x j k) → LowDegree (d + d + 1) fun x => c x (v x)

/-- The constraint applied to the extensions of the tables. Going to a neighbour is a translation of the field. -/
def Constraint.extended (c : Constraint h κ F) (b : ℕ → F) (u : Str h → κ → F) (x : F) : F :=
  c x fun j k => (extension b 0 fun a => u a k).eval (x + site b (neighbour 0 j) 0)

/-- Its quotient by the vanishing polynomial, found from the values on a coset where that polynomial is not zero. -/
def Constraint.quotient (c : Constraint h κ F) (b : ℕ → F) (u : Str h → κ → F) : F[X] :=
  extension b 1 fun a : Str h => c.extended b u (site b a 1) * ((vanishing b h).eval (site b a 1))⁻¹

variable {c : Constraint h κ F} {u : Str h → κ → F}

theorem site_neighbour (a : Str h) (j : Option (Fin h)) (s : Str 3) :
    site b (neighbour a j) s = site b a s + site b (neighbour 0 j) 0 := by
  rw [site, site, site, ← point_add]
  refine congrArg _ (funext fun k => ?_)
  induction k using Fin.addCases <;> simp [neighbour]

theorem vanishing_site_zero (a : Str h) : (vanishing b h).eval (site b a 0) = 0 := by
  rw [site, eval_vanishing_congr (y := 0), point_zero, eval_zero_vanishing]
  intro k
  induction k using Fin.addCases with
  | left k => exact fun le => absurd k.2 (Nat.not_lt.2 le)
  | right k => simp

theorem vanishing_site_one (hb : Independent b (h + 3)) (a : Str h) : (vanishing b h).eval (site b a 1) ≠ 0 := fun zero => by
  simpa using hb.eq_of_vanishing (zero.trans (vanishing_site_zero a).symm) (Fin.natAdd h 0) (Nat.le_add_right _ _)

theorem Constraint.extended_site (a : Str h) (s : Str 3) : c.extended b u (site b a s) =
    c (site b a s) fun j k => (extension b 0 fun a => u a k).eval (site b (neighbour a j) s) := by
  simp only [Constraint.extended, site_neighbour a]

theorem Constraint.extended_site_zero (hb : Independent b (h + 3)) (a : Str h) :
    c.extended b u (site b a 0) = c (site b a 0) (around u a) := by
  rw [Constraint.extended_site]
  exact congrArg _ (funext fun j => funext fun k => eval_extension hb 0 _ _)

/-- Both sides have degree less than `2 * 2 ^ h`, so the identity follows from as many of its instances. -/
theorem Constraint.IsQuadratic.identity (hc : c.IsQuadratic) (hb : Independent b (h + 3)) {Q : F[X]}
    (hQ : Q.natDegree < 2 ^ h) (A : Finset (Str h)) (B : Finset (Str 3)) (many : 2 * 2 ^ h ≤ A.card * B.card)
    (eq : ∀ a ∈ A, ∀ s ∈ B, c.extended b u (site b a s) = (vanishing b h).eval (site b a s) * Q.eval (site b a s)) (x : F) :
    c.extended b u x = (vanishing b h).eval x * Q.eval x := by
  have := Nat.two_pow_pos h
  obtain ⟨P, deg, hP⟩ : LowDegree (2 ^ h - 1 + (2 ^ h - 1) + 1) (c.extended b u) :=
    hc (2 ^ h - 1) _ fun j k => .translate _ (Nat.le_sub_one_of_lt (natDegree_extension_lt b 0 _)) _
  have zero : P - vanishing b h * Q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun z : A × B => site b z.1.1 z.2.1) (fun z z' same => ?_)
      (fun z => by rw [eval_sub, eval_mul, ← hP, eq _ z.1.2 _ z.2.2, sub_self]) ?_
    · have same := congrFun (hb.injective same)
      exact Prod.ext (Subtype.ext (funext fun t => by simpa using same (Fin.castAdd 3 t)))
        (Subtype.ext (funext fun t => by simpa using same (Fin.natAdd h t)))
    · have := natDegree_sub_le P (vanishing b h * Q)
      have := natDegree_mul_le (p := vanishing b h) (q := Q)
      have := natDegree_vanishing_le b h
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      omega
  rw [hP, sub_eq_zero.1 zero, eval_mul]

/-- **Completeness.** If the constraint holds everywhere, then so does the identity. -/
theorem Constraint.Holds.identity (holds : c.Holds b u) (hc : c.IsQuadratic) (hb : Independent b (h + 3)) (x : F) :
    c.extended b u x = (vanishing b h).eval x * (c.quotient b u).eval x := by
  have ne : (0 : Str 3) ≠ 1 := fun eq => zero_ne_one (congrFun eq 0)
  refine hc.identity hb (natDegree_extension_lt b 1 _) Finset.univ {0, 1}
    (by rw [Finset.card_univ, card_str, Finset.card_pair ne, mul_comm]) (fun a _ s mem => ?_) x
  rcases Finset.mem_insert.1 mem with rfl | mem
  · rw [Constraint.extended_site_zero hb, holds, vanishing_site_zero, zero_mul]
  · obtain rfl := Finset.mem_singleton.1 mem
    have value := eval_extension hb 1 (fun a : Str h => c.extended b u (site b a 1) * ((vanishing b h).eval (site b a 1))⁻¹) a
    rw [← site] at value
    rw [value, mul_left_comm, mul_inv_cancel₀ (vanishing_site_one hb a), mul_one]

/-- **Soundness.** If the identity holds, for some quotient, at more than half of the positions, then the constraint holds
everywhere. -/
theorem Constraint.IsQuadratic.holds (hc : c.IsQuadratic) (hb : Independent b (h + 3)) {Q : F[X]} (hQ : Q.natDegree < 2 ^ h)
    (often : 1 / 2 < (unif (Str h)).pr fun a =>
      ∀ s, c.extended b u (site b a s) = (vanishing b h).eval (site b a s) * Q.eval (site b a s)) : c.Holds b u := by
  intro a
  obtain ⟨A, hA⟩ : ∃ A : Finset (Str h), ∀ a, a ∈ A ↔
      ∀ s, c.extended b u (site b a s) = (vanishing b h).eval (site b a s) * Q.eval (site b a s) :=
    (Set.toFinite {a | _}).exists_finset
  rw [← Law.pr_congr _ hA, pr_unif_mem, card_str, lt_div_iff₀ (by positivity)] at often
  have many : 2 ^ h < 2 * A.card := by exact_mod_cast (by linarith : ((2 ^ h : ℕ) : ℝ) < 2 * A.card)
  rw [← Constraint.extended_site_zero (c := c) hb, hc.identity hb hQ A Finset.univ (by rw [Finset.card_univ, card_str]; omega)
    (fun a mem s _ => (hA a).1 mem s), vanishing_site_zero, zero_mul]

end RangeAvoidance
