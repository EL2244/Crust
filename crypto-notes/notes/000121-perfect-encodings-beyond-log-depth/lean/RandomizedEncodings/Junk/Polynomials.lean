import RandomizedEncodings.Calls.Rules
import RandomizedEncodings.Junk.Shrinking
import RandomizedEncodings.Junk.Encoding
import Shared.Algebra.MvPolynomial.Functions

/-! # Polynomials from lookups (Lemma 8.5)

Shrink the junk of each variable, take the union bound over the variables, form tensor products for the monomials, and
lay all the monomials on top of each other. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset
open scoped Pointwise

namespace Junk

variable {Y N : Type} [Fintype N]

open Classical in
/-- The monomials of degree at most `d` are the products of `d` factors, each a variable or `1`. -/
def monomials (v : N → Y → F2) (d : ℕ) : Finset (Y → F2) := insert 1 (univ.image v) ^ d

theorem coe_monomials (v : N → Y → F2) (d : ℕ) : ↑(monomials v d) = insert 1 (Set.range v) ^ d := by simp [monomials]

theorem card_monomials_le (v : N → Y → F2) (d : ℕ) : #(monomials v d) ≤ (Fintype.card N + 1) ^ d := by
  classical
  grw [monomials, card_pow_le, card_insert_le, card_image_le, card_univ]

theorem mem_span_monomials {v : N → Y → F2} {d : ℕ} {f : Y → F2} (hf : HasDegreeLEIn (fun y i => v i y) f d) :
    f ∈ Submodule.span F2 (monomials v d : Set (Y → F2)) := by
  rw [coe_monomials]
  induction hf using HasDegreeLEIn.induction with
  | const c d =>
    rw [show (fun _ : Y => c) = c • 1 from Algebra.algebraMap_eq_smul_one (A := Y → F2) c]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.one_mem_pow (Set.mem_insert 1 _)))
  | add f g d _ _ hf hg => exact Submodule.add_mem _ hf hg
  | mul_coord f d i _ hf =>
    rw [pow_succ, ← Submodule.span_mul_span]
    exact Submodule.mul_mem_mul hf (Submodule.subset_span (.inr ⟨i, rfl⟩))

/-- Lookups of arity `d · O(r² k)` compute all monomials of degree `d` in `2 ^ k` variables with a fraction `1 / 2 ^ k`
of junk. -/
theorem computes_monomials {Ω : Type} [Fintype Ω] {q : Ω → Y → F2} {v : N → Y → F2} {n r d a k : ℕ}
    (hq : IsFamily q n r v) (hr : 1 ≤ r) (hk : 1 ≤ k) (hN : Fintype.card N ≤ 2 ^ k) (hdk : d ≤ 2 ^ k)
    (ha : 32 * r ^ 2 * k ≤ a) :
    ComputesWithJunk (fun (ω : Fin (d * a) → Ω) y l => q (ω l) y) (1 / 2 ^ k) (monomials v d) := by
  classical
  have := hq.nonempty
  have two : (2 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.pow_le_pow_right two_pos hk
  have wires := (ComputesWithJunk.range fun i => shrink (hq.represents i) hr (a := a) (t := k * 4) (by linarith)).mono
    (δ' := 1 / (2 ^ k) ^ 2) (calc
      _ ≤ (2 : ℝ) ^ k * (2 ^ k / 2 ^ (k * 4)) := by gcongr; exact_mod_cast hN
      _ = _ := by rw [pow_mul]; field_simp) subset_rfl
  refine ((wires.insert_one.products ((div_le_one (by positivity)).2 (by nlinarith)) d).reindex
    ((finProdFinEquiv.symm.arrowCongr (Equiv.refl Ω)).trans (Equiv.curry _ _ _))
    fun ω y y' e => funext₂ fun l l' => congrFun e (finProdFinEquiv (l, l'))).mono ?_ (coe_monomials v d).subset
  calc _ ≤ (2 : ℝ) ^ k * (1 / (2 ^ k) ^ 2) := by gcongr; exact_mod_cast hdk
    _ = _ := by field_simp

end Junk

/-- **Lemma 8.5.** Polynomial calls of degree `d` in `2 ^ k` variables have a linear encoding by lookups of arity
`d · O(r² k)`, at a rate close to `1`. -/
theorem polynomials_from_lookups {Y Ω N : Type} [Fintype Ω] [Fintype N] {q : Ω → Y → F2} {v : N → Y → F2}
    {n r d a k : ℕ} (hq : IsFamily q n r v) (hn : 1 ≤ n) (hr : 1 ≤ r) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hN : Fintype.card N ≤ 2 ^ k) (hdk : d ≤ 2 ^ k) (ha : 32 * r ^ 2 * k ≤ a) :
    ∃ m : ℕ, (1 - 1 / 2 ^ k : ℝ) * Fintype.card Ω ^ (d * a) ≤ m ∧
      ∃ (ρ : Type) (_ : Finite ρ) (E : Encoder Y (Fin m) ρ (Fin (d * a) → Ω))
        (dec : ((Fin (d * a) → Ω) → F2) →ₗ[F2] Fin m → F2),
        IsEncoding (calls fun _ => polynomial v d) (allLookups q (d * a)) E (fun _ => dec) ∧
        IsLinearMap F2 (Function.uncurry E) ∧ EncoderDepth E (4 * n * (d * a)) := by
  have hka : k + 1 ≤ a := by nlinarith [Nat.one_le_pow 2 r hr]
  have monomials : #(Junk.monomials v d) ≤ 2 ^ (d * a) := by
    grw [Junk.card_monomials_le, pow_mul']
    exact Nat.pow_le_pow_left (hN.trans_lt (Nat.pow_lt_pow_right one_lt_two hka)) d
  have lookups : Fintype.card (Fin (d * a) → Ω) ≤ 2 ^ (n * (d * a)) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul 2 n]
    exact Nat.pow_le_pow_left hq.card_le _
  obtain ⟨m, hm, ρ, hρ, E, dec, h, linear, depth⟩ := (Junk.computes_monomials hq hr hk hN hdk ha).encoding
    (C := polynomial v d) (fun _ => Junk.mem_span_monomials) monomials lookups
  have : 0 < d * a := Nat.mul_pos hd (by omega)
  exact ⟨m, by simpa using hm, ρ, hρ, E, dec, h, linear, depth.mono (by nlinarith)⟩

end RandomizedEncodings
