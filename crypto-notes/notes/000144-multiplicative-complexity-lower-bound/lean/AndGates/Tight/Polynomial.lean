import AndGates.Tight.Digest

/-!
# A random polynomial of the digest

In a test, almost all of the pairs `x, x + d` have two different digests, and no two pairs share one. A random polynomial
takes independent values at all these digests, so its first bit is very unlikely to fail the test.
-/

noncomputable section

namespace AndGates.Tight

open Complexity Finset Module Polynomial
open scoped fwdDiff

variable {n s l p m c u : ℕ} {H : Vec n → Vec s}

/-- One bit of a random polynomial of degree less than `2 · 2^l` fails a given test with probability at most
`2^(p - 2^l)`. -/
theorem IsDigest.pr_fails {K : BinaryField m} {D : Vec n → K} (hD : IsDigest H l p D) (bit : K →ₗ[𝔽₂] 𝔽₂)
    (onto : Function.Surjective bit) (T : Test H l) :
    ((unif (degreeLT K (2 * 2 ^ l))).pr fun P => Fails (fun x => bit (P.1.eval (D x))) T) ≤ 2 ^ p / 2 ^ 2 ^ l := by
  classical
  let Good := {z // ¬D (pointAt T.E z) = D (pointAt T.E z + T.d)}
  have count : 2 ^ l < Fintype.card Good + p ∧ Fintype.card Good ≤ 2 ^ l := by
    have few := hD.separates T
    have total : Fintype.card (Vec l) = 2 ^ l := by simp
    rw [Nat.card_eq_fintype_card] at few
    rw [Fintype.card_subtype_compl]
    omega
  let digest (a : Good × 𝔽₂) : K := D (pointAt T.E a.1 + a.2 • T.d)
  have distinct : Function.Injective digest := by
    rintro ⟨z, b⟩ ⟨z', b'⟩ same
    obtain rfl : z = z' := Subtype.ext (T.keys _ _ _ _ (hD.key same))
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one b' with rfl | rfl <;>
      simp [digest, z.2, Ne.symm z.2] at same ⊢
  -- By interpolation, the derivative has independent uniform values at the good points.
  let values : degreeLT K (2 * 2 ^ l) →+ Good → 𝔽₂ :=
    .mk' (fun P z => Δ_[T.d] (fun x => bit (P.1.eval (D x))) (pointAt T.E z)) fun P Q => funext fun z => by
      simp [fwdDiff, add_sub_add_comm]
  have uniform : law values = unif (Good → 𝔽₂) := law_of_surjective values fun t => by
    choose a ha using fun z => onto (t z)
    obtain ⟨P, degree, hP⟩ := exists_mem_degreeLT_eval_eq (s := univ) distinct.injOn fun i => i.2 • a i.1
    refine ⟨⟨P, degreeLT_mono (by rw [card_univ, Fintype.card_prod, ZMod.card]; omega) degree⟩, funext fun z => ?_⟩
    simpa [digest, ha, values, fwdDiff] using congrArg₂ (bit · - bit ·) (hP (z, 1) (mem_univ _)) (hP (z, 0) (mem_univ _))
  calc _ ≤ (unif (degreeLT K (2 * 2 ^ l))).pr fun P => ∃ b : 𝔽₂, values P = fun _ => b :=
        Law.pr_mono _ fun P => Exists.imp fun b constant => funext fun z => constant z
    _ ≤ Nat.card 𝔽₂ * (1 / Fintype.card (Good → 𝔽₂)) := union_bound _ fun b => (pr_eq_of_unif uniform _).le
    _ = 2 ^ 1 / 2 ^ Fintype.card Good := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)

/-- Some cheap function of the digest fails no test. -/
theorem IsDigest.exists_passing {D : Vec n → Vec s × Vec c} (hD : IsDigest H l p D) (pos : 0 < s)
    (enough : n * (l + 2) + p < 2 ^ l) (root : 2 * 2 ^ l ≤ u * u) :
    ∃ g : Vec s × Vec c → 𝔽₂, HasAnds g ((2 * u + 1) * (s + c) ^ 2) ∧ ∀ T : Test H l, ¬Fails (fun x => g (D x)) T := by
  obtain ⟨K⟩ := BinaryField.nonempty (n := s + c) (by omega)
  have read : (Vec s × Vec c) ≃ₗ[𝔽₂] K := .ofFinrankEq _ _ (by simp [K.finrank_eq])
  let bit : K →ₗ[𝔽₂] 𝔽₂ := .proj ⟨0, K.pos⟩ ∘ₗ K.ofBits.symm.toLinearMap
  have digest : IsDigest H l p fun x => read (D x) :=
    ⟨fun same => hD.key (read.injective same), by simpa only [read.injective.eq_iff] using hD.separates⟩
  obtain ⟨P, passes⟩ := avoid_all _ (mul_two_pow_lt card_tests_le enough)
    (digest.pr_fails bit fun b => ⟨K.ofBits fun _ => b, by simp [bit]⟩)
  exact ⟨fun y => bit (P.1.eval (read y)),
    ((hasAnds_eval K (degreeLT_mono root P.2)).comp_linear read.toLinearMap).map bit, passes⟩

end AndGates.Tight
