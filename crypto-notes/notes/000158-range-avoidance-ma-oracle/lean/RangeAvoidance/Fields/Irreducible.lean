import RangeAvoidance.Fields.Field
import Shared.Algebra.Fields.Subfields
import Shared.Algebra.Polynomial.Factorization

/-!
# Irreducible polynomials exist, and can be recognized

A polynomial of degree `r` is irreducible if and only if it is prime to `X ^ 2 ^ k - X` for all `0 < k < r`. Modulo an
irreducible polynomial every unit has order dividing `2 ^ r - 1`, so this can be tested by repeated squaring.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

theorem exists_irreducible_monicWith (r : ℕ) : ∃ f : Str (r + 1), Irreducible (monicWith f) := by
  obtain ⟨p, monic, irreducible, degree⟩ := FiniteField.exists_irreducible (K := F2) (Nat.add_one_ne_zero r)
  exact ⟨_, (monicWith_coeff monic degree).symm ▸ irreducible⟩

theorem irreducible_iff_pow_eq_one {r : ℕ} (f : Str r) (pos : 0 < r) :
    Irreducible (monicWith f) ↔ ∀ k < r, 0 < k → (Residue.root f ^ 2 ^ k + Residue.root f) ^ (2 ^ r - 1) = 1 := by
  have eq (k : ℕ) : Residue.root f ^ 2 ^ k + Residue.root f = AdjoinRoot.mk _ (X ^ 2 ^ k - X) := by
    rw [map_sub, map_pow, AdjoinRoot.mk_X, ZModModule.sub_eq_add]
  have divides {g : Polynomial F2} (hg : Irreducible g) (k : ℕ) : g ∣ X ^ 2 ^ k - X ↔ g.natDegree ∣ k := by
    simpa only [ZMod.card] using FiniteField.dvd_X_pow_card_pow_sub_X_iff hg k
  constructor
  · intro irreducible k lt hk
    have ne : Residue.root f ^ 2 ^ k + Residue.root f ≠ 0 := by
      rw [eq, Ne, AdjoinRoot.mk_eq_zero, divides irreducible, natDegree_monicWith]
      exact Nat.not_dvd_of_pos_of_lt hk lt
    have := Fact.mk irreducible
    exact Residue.card f ▸ FiniteField.pow_card_sub_one_eq_one _ ne
  · intro units
    obtain ⟨g, monic, irreducible, dvd⟩ := exists_monic_irreducible_factor (monicWith f)
      fun unit => pos.ne' ((natDegree_monicWith f).symm.trans (natDegree_eq_zero_of_isUnit unit))
    suffices r ≤ g.natDegree by
      rwa [eq_of_monic_of_dvd_of_natDegree_le monic (monic_monicWith f) dvd (by rwa [natDegree_monicWith])]
    refine not_lt.1 fun lt => irreducible.not_isUnit (isUnit_of_dvd_one ?_)
    have one := units _ lt irreducible.natDegree_pos
    rw [eq, ← map_pow, ← map_one (AdjoinRoot.mk (monicWith f)), AdjoinRoot.mk_eq_mk] at one
    exact (dvd_sub_right (dvd_pow ((divides irreducible _).2 dvd_rfl)
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow pos.ne')))).1 (dvd.trans one)

@[ptime] theorem pdec_irreducible {α : Type} {e : α → Tree} {r : α → ℕ} {f : ∀ a, Str (r a)} (hf : PTime e f) :
    PDec e fun a => Irreducible (monicWith (f a)) := by
  have hr : PTime e r := .of_listed_fin hf.listed
  refine (PDec.dand (p := fun a => 0 < r a) (q := fun a _ => Irreducible (monicWith (f a))) (by ptime) ?_).congr
    fun a => ⟨fun h => ⟨Modulus.pos ⟨f a, h⟩, h⟩, fun h => h.2⟩
  refine (PDec.ballLT hr.restrict ?_).congr fun p => irreducible_iff_pow_eq_one (f p.1) p.2
  have hf' : PTime (ext (sub e fun a => 0 < r a) fun _ => ℕ) fun p => f p.1.1 := hf.restrict.weaken
  have root := ptime_residue_root hf' fun p => p.1.2
  have mul := pmul_residue hf'
  exact .imp (by ptime) <| .eq (ptime_pow_two_pow_sub_one mul (.add (padd_residue hf') (ptime_pow_two_pow mul root .var) root)
    hr.restrict.weaken) mul.one

end RangeAvoidance
