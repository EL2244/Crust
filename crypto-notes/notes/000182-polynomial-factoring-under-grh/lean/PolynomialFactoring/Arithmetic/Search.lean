import PolynomialFactoring.Arithmetic.Splitting
import PolynomialFactoring.Arithmetic.Coordinates
import Shared.Algebra.Polynomial.Roots

/-!
# Searching for a split

Whether a polynomial splits a set of unknown roots can be tested. So an algorithm may try polynomially many candidates,
and may look for them in an extension field.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Tests

variable {K : Type} [Field K] {S : Finset K} {g : K[X]} {x : K}

/-- The polynomial `g` vanishes at every element of `S`. -/
def VanishesOn (g : K[X]) (S : Finset K) : Prop := ∀ x ∈ S, g.eval x = 0

theorem eval_modByMonic_vanishing (hx : x ∈ S) : (g %ₘ vanishing S).eval x = g.eval x :=
  eval₂_modByMonic_eq_self_of_root (eval_vanishing_eq_zero.2 hx)

theorem vanishing_dvd_iff : vanishing S ∣ g ↔ VanishesOn g S :=
  ⟨fun ⟨q, hq⟩ x hx => by simp [hq, hx], prod_X_sub_C_dvd_of_eval_eq_zero⟩

theorem isCoprime_vanishing_iff : IsCoprime (vanishing S) g ↔ ∀ x ∈ S, g.eval x ≠ 0 := by
  simp only [vanishing_eq_prod, IsCoprime.prod_left_iff, (irreducible_X_sub_C (_ : K)).coprime_iff_not_dvd,
    dvd_iff_isRoot, IsRoot.def]

end Tests

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {S : ∀ a, Finset (K a)}
  {g : ∀ a, (K a)[X]} {P Q : α → Prop}

theorem PTime.card_of_vanishing (hS : PTime e fun a => vanishing (S a)) : PTime e fun a => (S a).card := by
  simpa using PTime.natDegree hS

@[effective] theorem PDec.vanishesOn (hK : Effective e K) (hg : PTime e g) (hS : PTime e fun a => vanishing (S a)) :
    PDec e fun a => VanishesOn (g a) (S a) :=
  .congr (p := fun a => g a % vanishing (S a) = 0) (by effective) fun _ => by
    rw [EuclideanDomain.mod_eq_zero, vanishing_dvd_iff]

@[effective] theorem PDec.separates (hK : Effective e K) (hg : PTime e g) (hS : PTime e fun a => vanishing (S a)) :
    PDec e fun a => Separates (g a) (S a) := by
  classical
  refine .congr (p := fun a => 1 % EuclideanDomain.gcd (vanishing (S a)) (g a) ≠ 0 ∧ ¬VanishesOn (g a) (S a))
    (by effective) fun a => ?_
  rw [Ne, EuclideanDomain.mod_eq_zero, ← isUnit_iff_dvd_one, EuclideanDomain.gcd_isUnit_iff, isCoprime_vanishing_iff]
  simp [Separates, VanishesOn]

/-- An algorithm runs in polynomial time, and splits the set `S a` whenever `P a` holds. -/
def SplitsWhen (e : α → Tree) (S : ∀ a, Finset (K a)) (P : α → Prop) : Prop :=
  ∃ g : ∀ a, (K a)[X], PTime e g ∧ ∀ a, P a → Separates (g a) (S a)

namespace SplitsWhen

theorem of_candidate (hg : PTime e g) : SplitsWhen e S fun a => Separates (g a) (S a) := ⟨g, hg, fun _ h => h⟩

theorem mono (h : SplitsWhen e S P) (imp : ∀ a, Q a → P a) : SplitsWhen e S Q :=
  let ⟨g, hg, splits⟩ := h
  ⟨g, hg, fun a ha => splits a (imp a ha)⟩

/-- Trying all numbers up to a bound. -/
theorem search {P : α → ℕ → Prop} {n : α → ℕ}
    (h : SplitsWhen (ext e fun _ => ℕ) (fun p => S p.1) fun p => P p.1 p.2) (hK : Effective e K)
    (hS : PTime e fun a => vanishing (S a)) (hn : PTime e n) : SplitsWhen e S fun a => ∃ i ≤ n a, P a i := by
  classical
  obtain ⟨g, hg, splits⟩ : ∃ g : ∀ a, ℕ → (K a)[X], (PTime (ext e fun _ => ℕ) fun p => g p.1 p.2) ∧
      ∀ a i, P a i → Separates (g a i) (S a) :=
    let ⟨g, hg, splits⟩ := h
    ⟨fun a i => g ⟨a, i⟩, hg, fun a i => splits ⟨a, i⟩⟩
  refine ⟨fun a => (((List.range (n a + 1)).map fun i => g a i).find? fun t => decide (Separates t (S a))).getD 0,
    by effective, fun a ⟨i, hi, hP⟩ => ?_⟩
  dsimp only
  cases found : List.find? _ _ with
  | none => exact absurd (splits a i hP) (by
      simpa using List.find?_eq_none.1 found _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))))
  | some t => simpa using List.find?_some found

/-- A condition that can be tested may be assumed. -/
theorem of_test {c : α → Prop} (hK : Effective e K) (hc : PDec e c)
    (h : SplitsWhen (sub e c) (fun p => S p.1) fun p => P p.1) : SplitsWhen e S fun a => c a ∧ P a := by
  classical
  obtain ⟨g, hg, splits⟩ := h
  exact ⟨fun a => if h : c a then g ⟨a, h⟩ else 0, .dite hc hg (PTime.zeroPolynomial hK).restrict,
    fun a ha => by simpa [ha.1] using splits ⟨a, ha.1⟩ ha.2⟩

/-- If a polynomial over an extension field splits the set, then so does one of its coordinates. -/
theorem of_extension {h : ∀ a, (K a)[X]} [∀ a, Fact (Irreducible (h a))] (hK : Effective e K) (hh : Modulus e h)
    (hS : PTime e fun a => vanishing (S a))
    (above : SplitsWhen e (fun a => (S a).image (AdjoinRoot.of (h a))) P) : SplitsWhen e S P := by
  obtain ⟨g, hg, splits⟩ := above
  have := hh.ptime
  refine (search (P := fun a j => Separates (coordinate (g a) j) (S a)) (n := fun a => (h a).natDegree)
    (of_candidate (by effective)) hK hS (by effective)).mono fun a ha => ?_
  obtain ⟨⟨x, hx, zero⟩, y, hy, ne⟩ : (∃ x ∈ S a, (g a).eval (AdjoinRoot.of (h a) x) = 0) ∧
      ∃ y ∈ S a, (g a).eval (AdjoinRoot.of (h a) y) ≠ 0 := by
    simpa only [Separates, Finset.exists_mem_image] using splits a ha
  obtain ⟨j, hj, ne⟩ := exists_coeff_remainder_ne_zero (hh.monic a) ne
  exact ⟨j, hj, ⟨x, hx, by simp [eval_coordinate (hh.monic a), zero, remainder_eq (hh.monic a)]⟩, y, hy,
    by rwa [eval_coordinate (hh.monic a)]⟩

end SplitsWhen

end PolynomialFactoring
