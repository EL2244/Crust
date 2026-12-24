import PerfectCorrectness.MaskedTable

/-!
# The commitment (Sections 2.1 and 8.1)

To commit to 0, send the table of `F_k`. To commit to 1, send the table of `F_k ⊕ h`. Keys have `κ` bits (the paper's
`λ`), and the inputs of `h` have `ℓ`.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

variable {κ ℓ t : ℕ}

/-- **Equation (8.1).** The commitment to `x` with the key `k`. -/
def commit (F : Str κ → Str κ → F2) (h : Str ℓ → F2) (x : F2) (k : Str κ) : Str (2 ^ ℓ) := maskedTable F (x * h ·) k

/-- **Two openings would make a small circuit** (Lemma 8.1 (a)), since they would give `h = F_k ⊕ F_k'`. -/
theorem hasCirc_of_two_openings {F : Str κ → Str κ → F2} {h : Str ℓ → F2} {k k' : Str κ} (small : ∀ k, HasCirc (F k) t)
    (both : commit F h 0 k = commit F h 1 k') : HasCirc h (t + t + 1) := by
  have formula (i : Str ℓ) : h i = F k (resize ℓ κ i) - F k' (resize ℓ κ i) :=
    eq_sub_of_add_eq' (by simpa [commit, maskedTable] using (congrFun both ⟨num i, num_lt i⟩).symm)
  exact (((small k).comp_proj isProj_resize).op (· - ·) ((small k').comp_proj isProj_resize)).congr formula

/-- A one-way function and a hard function give a non-interactive commitment. -/
theorem commitmentExists_of_parameters {L : Level} [L.IsStandard] (owf : OneWayFunctionExists L)
    (hard : ∀ b, Nonempty (Parameters L b)) : CommitmentExists := by
  obtain ⟨F, hF, secure⟩ := owf.generatorExists.prf_on Str fun _ => F2
  obtain ⟨t, ht, small⟩ := exists_size_hardwired F hF
  replace ht := polyBounded_of_pbound ht.pbound
  -- Take `h` too hard for the circuit that two openings would make.
  obtain ⟨b, tooHard⟩ := (Parameters.eventually_hard (L := L) ((ht.add ht).add (.const 1))).exists
  obtain ⟨p⟩ := hard b
  have binding (n k k') : commit (F (p.keyLength n)) (p.h n) 0 k ≠ commit (F _) (p.h n) 1 k' := fun both =>
    tooHard p n (hasCirc_of_two_openings (small _) both)
  have looksRandom (x : F2) := p.pseudorandom_maskedTable secure (.const _) p.polyBounded_table
    (fun n => (Nat.le_self_pow two_ne_zero _).trans (p.inputLength_le n)) fun n i => x * p.h n i
  refine ⟨p.keyLength, _, fun n => commit (F _) (p.h n), p.ptime_keyLength.polyTime, ?_, binding,
    (looksRandom 0).trans (looksRandom 1).symm⟩
  have hκ := p.ptime_keyLength
  have hℓ := p.ptime_inputLength
  have table := PTime.powNat (.const 2) hℓ (pbound_of_polyBounded p.polyBounded_table)
  unfold commit maskedTable
  efficient [hF.call₂, p.efficient.call, ptime_resize]

end PerfectCorrectness
