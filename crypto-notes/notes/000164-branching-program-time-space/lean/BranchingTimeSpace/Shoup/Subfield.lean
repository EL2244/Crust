import BranchingTimeSpace.Shoup.Relations
import BranchingTimeSpace.Shoup.Roots

/-!
# Passing to a subfield whose degree is a prime power

The subfield of degree `d` consists of the solutions of the linear equation `γ ^ 2 ^ d = γ`. If `d` is a power of the prime
`q`, every smaller subfield lies in the one of degree `d / q`, so any solution outside that one is a generator. A second
linear system gives its minimal polynomial.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial

variable {f : Poly} {d d' q : ℕ}

/-- A residue modulo `f` that lies in the subfield of degree `d` and not in that of degree `d'`. -/
def subfieldElement (f : Poly) (d d' : ℕ) : Poly :=
  solveMod f f.natDegree (fun h => squareRepeatedly f d h - h) fun h => f ∣ squareRepeatedly f d' h - h

/-- The field of residues modulo `f` has an element of each degree that divides its own. -/
theorem exists_period (hf : Irreducible f) (dvd : d ∣ f.natDegree) : ∃ γ : AdjoinRoot f, ∀ n, γ ^ 2 ^ n = γ ↔ d ∣ n := by
  have := Fact.mk hf
  have := AdjoinRoot.finite_of_ne_zero hf.ne_zero
  obtain ⟨g, -, hg, rfl⟩ := FiniteField.exists_irreducible Bit (Nat.pos_of_dvd_of_pos dvd hf.natDegree_pos).ne'
  obtain ⟨γ, root⟩ := FiniteField.exists_aeval_eq_zero (AdjoinRoot f) hg (by rwa [AdjoinRoot.finrank_eq_natDegree hf.ne_zero])
  exact ⟨γ, pow_two_pow_eq_self_iff hg root⟩

theorem subfieldElement_spec (hf : Irreducible f) (dvd : d ∣ f.natDegree) (proper : ¬d ∣ d') :
    let γ := AdjoinRoot.mk f (subfieldElement f d d')
    γ ^ 2 ^ d = γ ∧ γ ^ 2 ^ d' ≠ γ := by
  have fixed (n : ℕ) (h : Poly) : f ∣ squareRepeatedly f n h - h ↔ AdjoinRoot.mk f h ^ 2 ^ n = AdjoinRoot.mk f h := by
    rw [← AdjoinRoot.mk_eq_mk, mk_squareRepeatedly hf.ne_zero]
  have additive (x y : AdjoinRoot f) (n : ℕ) : (x + y) ^ 2 ^ n = x ^ 2 ^ n + y ^ 2 ^ n := by
    simpa only [ZMod.card] using FiniteField.add_pow_card_pow Bit x y n
  have found : Found _ (subfieldElement f d d') := found_solveMod hf.ne_zero _
    (fun g h => by simp only [map_sub, map_add, mk_squareRepeatedly hf.ne_zero, additive]; ring)
    ((fixed ..).2 (by simp)) fun g h hg hh => by rw [fixed] at hg hh ⊢; rw [map_add, additive, hg, hh]
  obtain ⟨γ, period⟩ := exists_period hf dvd
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective γ
  simp only [fixed] at found
  refine (found.of_exists (h := h %ₘ f) ?_).imp_left And.right
  rw [AdjoinRoot.mk_eq_mk.2 (dvd_modByMonic_sub h f), period, period]
  exact ⟨⟨natDegree_modByMonic_le h (monic_of_ne_zero hf.ne_zero), dvd_rfl⟩, proper⟩

/-- The minimal polynomial of the residue `h` modulo `f`, given that its degree is `d`. -/
def minimalPolynomial (f h : Poly) (d : ℕ) : Poly := solveMod f d (fun g => g.comp h) fun g => g = 0

theorem minimalPolynomial_spec {h m : Poly} (hf : Irreducible f) (hm : Irreducible m) (root : aeval (AdjoinRoot.mk f h) m = 0) :
    IrreducibleOfDegree (minimalPolynomial f h m.natDegree) m.natDegree := by
  have := Fact.mk hf
  have value (g : Poly) : f ∣ g.comp h ↔ aeval (AdjoinRoot.mk f h) g = 0 := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq]
  have found : Found _ (minimalPolynomial f h m.natDegree) :=
    found_solveMod hf.ne_zero _ (fun _ _ => by rw [add_comp]) rfl fun _ _ hg hh => by rw [hg, hh, add_zero]
  obtain ⟨⟨le, dvd⟩, ne⟩ := found.of_exists (h := m) ⟨⟨le_rfl, (value m).2 root⟩, hm.ne_zero⟩
  exact irreducibleOfDegree_of_root ne ((value _).1 dvd) le fun n => (pow_two_pow_eq_self_iff hm root n).1

/-- An irreducible polynomial of degree `d`, a power of the prime `q`, from one whose degree is a multiple of `d`. -/
def subfield (f : Poly) (q d : ℕ) : Poly := minimalPolynomial f (subfieldElement f d (d / q)) d

theorem subfield_spec {k : ℕ} (hf : Irreducible f) (hq : q.Prime) (dvd : q ^ (k + 1) ∣ f.natDegree) :
    IrreducibleOfDegree (subfield f q (q ^ (k + 1))) (q ^ (k + 1)) := by
  have := Fact.mk hf
  have := AdjoinRoot.finite_of_ne_zero hf.ne_zero
  obtain ⟨inside, outside⟩ := subfieldElement_spec (d' := q ^ k) hf dvd (by rw [Nat.pow_dvd_pow_iff_le_right hq.one_lt]; omega)
  rw [subfield, show q ^ (k + 1) / q = q ^ k from Nat.mul_div_cancel _ hq.pos]
  generalize subfieldElement f _ _ = h at *
  have irreducible := minpoly.irreducible (IsIntegral.of_finite Bit (AdjoinRoot.mk f h))
  have root := minpoly.aeval Bit (AdjoinRoot.mk f h)
  have period := pow_two_pow_eq_self_iff irreducible root
  obtain ⟨i, le, degree⟩ := (Nat.dvd_prime_pow hq).1 ((period _).1 inside)
  obtain rfl : i = k + 1 := by_contra fun ne => outside ((period _).2 (degree ▸ pow_dvd_pow q (by omega)))
  exact degree ▸ minimalPolynomial_spec hf irreducible root

variable {α : Type} {e : α → Complexity.Tree} {f : α → Poly} {q d : α → ℕ}

@[ptime] theorem ptime_subfield (hf : PTime e f) (hq : PTime e q) (hd : PTime e d) :
    PTime e fun a => subfield (f a) (q a) (d a) := by polytime

end BranchingTimeSpace.Shoup
