import EquivalenceEncryption.Implementation.SelfDualCodes
import Shared.Cryptography.Approximate.Permutations

/-! # Key generation

A uniform element of one of the three groups is a uniform permutation together with independent uniform entries. With a uniform
self-dual code, this gives a key pair. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Equiv

namespace Symmetry
variable (G : Symmetry) (p : OddPrime) (n : ℕ)

/-- The entries that the group allows. -/
abbrev Entry : Type := {a : 𝔽 p // G.Allows a}

instance : Nonempty (G.Entry p) := ⟨⟨1, G.allows_one⟩⟩

theorem uniform_eq :
    G.uniform p n = law fun x : Perm (Fin n) × (Fin n → G.Entry p) => monomialMatrix x.1 fun i => (x.2 i).val := by
  let make (x : Perm (Fin n) × (Fin n → G.Entry p)) : {M : Table p n // G.Contains M} :=
    ⟨_, contains_monomialMatrix x.1 fun i => (x.2 i).2⟩
  have bijective : make.Bijective := by
    refine ⟨fun ⟨π, d⟩ ⟨σ, c⟩ same => ?_, fun ⟨M, hM⟩ => ?_⟩
    · have entry (i : Fin n) : (d i).val = if π i = σ i then (c i).val else 0 := by
        simpa [monomialMatrix_apply] using congrFun₂ (Subtype.mk.inj same) i (π i)
      obtain rfl : π = σ := Equiv.ext fun i => by_contra fun ne => (d i).2.ne_zero ((entry i).trans (ite_eq_right ne))
      exact congrArg _ (funext fun i => Subtype.ext ((entry i).trans (ite_eq_left rfl)))
    · obtain ⟨π, d, hd, rfl⟩ := hM
      exact ⟨(π, fun i => ⟨d i, hd i⟩), rfl⟩
  have := Nonempty.map make inferInstance
  rw [uniform, unif_cond_eq_law, ← law_comp (law_bijective bijective)]

end Symmetry

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {n : α → ℕ}

/-- A uniform entry can be drawn: from a random sign, or from a random field element. -/
@[ptime] theorem puniform_entry (G : Symmetry) (hp : PTime e p) : PUniform e fun a => G.Entry (p a) := by
  classical
  have allowed : PApprox e fun a => (unif (𝔽 (p a))).cond G.Allows := by
    obtain rfl | hG := eq_or_ne G .monomial
    · refine papprox_cond (by polytime) (by polytime) (.const 2) fun a => ?_
      have rare : (1 : ℝ) / (p a).val ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast (p a).two_lt.le)
      change 1 ≤ _ * (unif (𝔽 (p a))).pr fun x => ¬x = 0
      rw [Law.pr_not, pr_unif_eq, ZMod.card, Nat.cast_ofNat]
      linarith
    have half (a : α) (x : 𝔽 (p a)) (hx : G.Allows x) : (law fun b : Bool => if b then 1 else -1).mass x = 1 / 2 := by
      have ne : (-1 : 𝔽 (p a)) ≠ 1 := fun eq => two_ne_zero (α := 𝔽 (p a)) (by linear_combination -eq)
      rcases hx.sign hG with rfl | rfl <;> simp [Law.mass_def, Law.pr_eq, ex_unif_bool, ne, ne.symm]
    refine papprox_unif_cond (μ := fun a => law fun b : Bool => if b then (1 : 𝔽 (p a)) else -1) (by polytime) (by polytime)
      (.const 2) (fun a => ?_) fun a x y hx hy => (half a x hx).trans (half a y hy).symm
    rw [Nat.cast_ofNat]
    linarith [(half a 1 G.allows_one).ge.trans (Law.mass_le_pr _ (E := G.Allows) G.allows_one)]
  refine ⟨inferInstance, inferInstance, (allowed.map (Y := fun a => G.Entry (p a))
    (f := fun a x => ⟨if G.Allows x then x else 1, by split_ifs with h; exacts [h, G.allows_one]⟩) (by polytime)).congr fun a => ?_⟩
  rw [unif_cond_eq_law, law_map]
  exact law_id.symm.trans (law_congr fun x => Subtype.ext (ite_eq_left x.2).symm)

@[ptime] theorem ptime_monomialMatrix {π : ∀ a, Perm (Fin (n a))} {d : ∀ a, Fin (n a) → 𝔽 (p a)} (hp : PTime e p)
    (hn : PTime e n) (hπ : PTime e π) (hd : PTime e d) : PTime e fun a => monomialMatrix (π a) (d a) :=
  PTime.congr (f := fun a => Matrix.of fun i j => if j = π a i then d a i else 0) (by polytime) fun _ =>
    Matrix.ext (monomialMatrix_apply _ _)

theorem papprox_uniform (G : Symmetry) (hp : PTime e p) (hn : PTime e n) : PApprox e fun a => G.uniform (p a) (n a) := by
  simp only [Symmetry.uniform_eq]
  polytime

/-- **A key pair can be drawn in time polynomial in `n` and `log p`.** -/
theorem papprox_randomInstance (G : Symmetry) (hp : PTime e p) (hn : PTime e n) (four : ∀ a, 4 ∣ n a) :
    PApprox e fun a => randomInstance G (p a) (n a) := by
  have code := papprox_uniformSelfDual hp hn four
  have secret := papprox_uniform G hp hn
  polytime

end EquivalenceEncryption
