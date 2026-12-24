import AppendixWeights
import FormatAllCoefficients
import SubspaceCounting
import FractionFits
/-! The shared rounds with the byte format's weights. Kc is free on dead gates. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL linInv wL frob unpack wd
variable {P ι X Rw Y Y' Dd Sp H Cl : Type} [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Rw] [DecidableEq Rw]
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Dd] [DecidableEq Dd] [Fintype Sp] [Fintype H]
  [DecidableEq H] {κ a m q η l : ℕ}
  (z : Lay K LL ι X Rw Y Dd Sp κ a m q 3 3) (lv : Cube a × Cube m × ι → LL)
  (wb : Cube a × Cube m × ι → (Rows Rw Y Dd × Cube κ) × Fin 8)
  (xc : Cube a × Cube m × ι → (Rows Rw Y Dd × Cube κ) × Fin 8 → B) (cc : X → (Rows Rw Y Dd × Cube κ) × Fin 8 → LL)

variable (hφ : z.φ = frob) (hA : ∀ t b h, z.A t b h = lv (t, b, h) • fL' fun β => eL (xc (t, b, h) β))
  (hB : ∀ t b h, z.B t b h = lv (t, b, h) • fB (wb (t, b, h)))
  (hC : ∀ t b h, z.C t b h = lv (t, b, h) • fC (wb (t, b, h)) (xc (t, b, h))) (hL : ∀ x, z.Lin x = fL' (cc x))
include hφ hA hB hC hL

theorem shared_hints_fmt {π ν g lg : ℕ} (h1 : 1 ≤ π) (h4 : π ≤ 4) (hg : g ≤ 2 ^ lg)
    (k : Fin g → Coins K LL P X Rw Dd κ a m 3 3 η l) (ε : Fin g → Cube a → LL)
    (rw : Cube π ⊕ Y' → Rows Rw Y Dd) (em : (Fin 3 × Cube a × Cube m × ι) ⊕ X ↪ Cube ν)
    (Kc : (Cube π ⊕ Y') × Cube κ → ℕ → Cube ν → LL) (hK : ∀ s J y, Sum.elim (fun u => lv u.2 = 0) (fun _ => False) y ∨ Kc s J (em y) = coefA wb xc cc y (rw s.1, s.2) J)
    (gV : Fin g → (Cube π ⊕ Y' → LL) → Cl → LL) (gR : Fin g → Cl → H → LL) (i : Fin g) (x : Cl)
    (bad : ¬ (gV i (fun r => mle (k i).ρ fun j => z.g (k i) (ε i) (rw r) j - padA z (k i) (rw r) j) x = 0 ∧ ∀ e, gR i x e = 0)) :
    Doomed ((sharedHints frob 5 (fun i => delA (k i)) (fun i => (k i).ρ)
        (fun i => Function.extend em (tabA z lv (k i) (ε i)) 0) Kc gV gR).gr
      (2 :: (List.replicate κ 0 ++ (List.replicate 5 0 ++ (lg :: (List.replicate ν 1 ++ []))))))
      (List.replicate (1 + κ + 5 + 1 + ν) (1 / 2 ^ 128)) := by
  refine Doomed.mono _ _ _ ?_ (Doomed.gr _ _ _ (by simp) (shared_hints_sound frob h1 5 _ _ _ Kc gV gR i x ?_))
  · have r : ∀ n (x y : ℚ), x ≤ y → List.Forall₂ (· ≤ ·) (List.replicate n x) (List.replicate n y) := fun n x y h => by
      induction n <;> simp [List.replicate_succ, *]
    rw [List.zipWith_cons_cons, List.zipWith_append (by simp), List.zipWith_append (by simp), List.zipWith_cons_cons,
      List.append_nil, List.append_nil]
    simp only [List.zipWith_replicate, min_self, card_L, List.replicate_add, List.append_assoc, List.replicate_one,
      List.singleton_append, List.cons_append, List.nil_append]
    have a1 : (π : ℚ) ≤ 4 := by exact_mod_cast h4
    have a2 : (g : ℚ) ≤ 2 ^ lg := by exact_mod_cast hg
    refine .cons ?_ (List.rel_append (r _ _ _ (by norm_num)) (List.rel_append (r _ _ _ (by norm_num))
      (.cons ?_ (r _ _ _ (by norm_num)))))
    · push_cast; linarith
    · rw [div_right_comm]; push_cast
      exact div_le_div_of_nonneg_right (div_le_one_of_le₀ a2 (by positivity)) (by positivity)
  · have : ∀ s J, ∑ c, Function.extend em (tabA z lv (k i) (ε i)) 0 c * Kc s J c =
        ∑ y, tabA z lv (k i) (ε i) y * coefA wb xc cc y (rw s.1, s.2) J := fun s J =>
      (Fintype.sum_of_injective em em.injective _ _ (fun c hc => by
        rw [Function.extend_apply' _ _ _ hc, Pi.zero_apply, zero_mul]) fun y => by
          rw [em.injective.extend_apply]
          rcases hK s J y with h | h
          · rcases y with u | x
            · have h : lv u.2 = 0 := h
              simp only [tabA, Sum.elim_inl, h, zero_mul, mul_zero]
            · exact h.elim
          · rw [h]).symm
    simp only [weights_A z lv wb xc cc hφ hA hB hC hL, add_sub_cancel_right, dC_mir] at bad
    simpa only [this, dC_mir] using bad

omit hφ hA hB hC hL
attribute [local irreducible] evF tblS pack om xin fcl fL' fB fC
example : Nonempty ((Fin 3 × Cube 2 × Cube 5 × Fin 4) ⊕ Unit ↪ Cube 11) := Function.Embedding.nonempty_of_card_le (by simp [Cube])
example : @TailVanishing.Fits = @MultiplierTest.Fits := rfl
end AesProofSig
#print axioms AesProofSig.shared_hints_fmt
