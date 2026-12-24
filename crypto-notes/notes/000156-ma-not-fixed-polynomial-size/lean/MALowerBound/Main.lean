import MALowerBound.Statements
import MALowerBound.Arithmetization
import MALowerBound.Exponent
import MALowerBound.Protocol
import MALowerBound.Diagonalization
import MALowerBound.Background.Padding
import MALowerBound.LargerClasses.Quantum
import MALowerBound.LargerClasses.ZeroError
import Shared.Complexity.Machines.SpaceCounting

/-!
# The theorems (Sections 10 and 11)

A computation in polynomial space is a sequence of polynomials (`exists_family`). Small circuits for one language in NP
give small circuits for all of them (`Family.small_circuits`, with its parameters chosen in `Exponent.lean`).
Merlin can send those circuits (`Family.Decides.mem_MAWith`). But polynomial space can diagonalize against circuits of
any fixed polynomial size (`exists_hard_language`).

The paper quotes "PSPACE ⊆ P/poly implies PSPACE = MA" for the third step. We use the direct protocol of its Section 11
for the ordinary theorems too.
-/

namespace MALowerBound

open Complexity Filter

theorem SIZEWith_power_mono (A : Lang) {k k' : ℝ} (le : k ≤ k') : SIZEWith A (power k) ⊆ SIZEWith A (power k') :=
  SIZEWith_mono ((eventually_ge_atTop 1).mono fun _ => power_mono le)

/-! ## With oracles -/

namespace World

variable (W : World)

/-- **The main step.** For a language `H` in space `n ^ a` there is a language `U` in NP such that, if the padded
version of `U` has circuits of size `n ^ k`, then `H` is in MA and has circuits of size `n ^ (2 a k + ε)`. -/
theorem main_step {H : Lang} {a : ℕ} (ha : 1 ≤ a) (space : H ∈ DSPACEWith W.A fun n => n ^ a) :
    ∃ U ∈ NPWith W.O, ∀ k : ℝ, 1 ≤ k → padded U (2 * ⌈k⌉₊) ∈ SIZEWith W.A (power k) →
      H ∈ MAWith W.O ∧ ∀ ε, 0 < ε → H ∈ SIZEWith W.A (power (2 * a * k + ε)) := by
  obtain ⟨𝓕, decides, c, sizes⟩ := exists_family W ha space
  obtain ⟨U, hU, circuits⟩ := 𝓕.circuits_at_all_lengths ha sizes
  refine ⟨U, hU, fun k hk small => ⟨?_, fun ε hε => decides.mem_SIZEWith (circuits k hk small ε hε)⟩⟩
  exact decides.mem_MAWith ((circuits k hk small 1 one_pos).mono fun _ => power_le_pow (Nat.le_ceil _))

/-- If NP has circuits of size `n ^ k`, then PSPACE has circuits of polynomial size and lies in MA. -/
theorem collapse {k : ℝ} (small : NPWith W.O ⊆ SIZEWith W.A (power k)) :
    PSPACEWith W.A ⊆ PPolyWith W.A ∧ PSPACEWith W.A ⊆ MAWith W.O := by
  refine Set.subset_inter_iff.1 fun H hH => ?_
  obtain ⟨a, ha, space⟩ := exists_exponent_of_mem_PSPACEWith hH
  obtain ⟨U, hU, step⟩ := W.main_step ha space
  obtain ⟨verified, circuits⟩ := step (max k 1) (le_max_right ..)
    (SIZEWith_power_mono _ (le_max_left ..) (small ((padded_reduces U _).mem hU)))
  exact ⟨⟨_, power_natCast _ ▸ SIZEWith_power_mono _ (Nat.le_ceil _) (circuits 1 one_pos)⟩, verified⟩

/-- If MA had circuits of size `n ^ k`, then so would NP. Then MA would contain the hard language of PSPACE. -/
theorem lower_bound (k : ℝ) : ¬MAWith W.O ⊆ SIZEWith W.A (power k) := fun small => by
  have collapse := (W.collapse (NPWith_subset_MAWith.trans small)).2
  obtain ⟨H, -, diagonal⟩ := exists_hard_language W.A
  obtain ⟨space, hard⟩ := diagonal (⌈k⌉₊ + 1) (Nat.le_add_left ..)
  have le : k ≤ (⌈k⌉₊ + 1 : ℕ) := (Nat.le_ceil k).trans (by simp)
  exact not_mem_SIZEWith hard (power_natCast _ ▸ SIZEWith_power_mono _ le (small (collapse space)))

end World

/-- **Proposition 11.1.** -/
theorem algebrization : Algebrization := fun k _ _ Ã =>
  ⟨(World.ofExtension Ã).collapse, (World.ofExtension Ã).lower_bound k⟩

/-! ## Without oracles -/

attribute [local simp] World.plain NPWith_empty MAWith_empty SIZEWith_empty PPolyWith_empty

/-- **Theorem 1.1.** -/
theorem lowerBoundForMA : LowerBoundForMA := fun k => by simpa using World.plain.lower_bound k

theorem collapse {k : ℝ} (small : NP ⊆ SIZE (power k)) : PSPACE ⊆ PPoly ∧ PSPACE ⊆ MA := by
  have plain := PSPACE_subset_PSPACEWith ∅
  simpa using (World.plain.collapse (k := k) (by simpa using small)).imp plain.trans plain.trans

theorem collapseToMA : CollapseToMA := fun _ small => (collapse small).2.antisymm MA_subset_PSPACE

/-- The main step for linear space. -/
theorem main_step {H : Lang} (space : H ∈ DSPACE fun n => n) : ∃ U ∈ NP, ∀ k : ℝ, 1 ≤ k →
    padded U (2 * ⌈k⌉₊) ∈ SIZE (power k) → H ∈ MA ∧ ∀ ε, 0 < ε → H ∈ SIZE (power (2 * k + ε)) := by
  simpa using World.plain.main_step (H := H) le_rfl (DSPACE_subset_DSPACEWith _ _ (by simpa using space))

/-- **Theorem 1.2.** -/
theorem circuitsForPSPACE : CircuitsForPSPACE := fun k hk small => by
  refine ⟨(collapse small).1, fun ε hε H space => ?_⟩
  obtain ⟨U, hU, step⟩ := main_step space
  exact (step k hk (small ((padded_reduces U _).mem hU))).2 ε hε

/-- **Corollary 10.1.** -/
theorem oneLanguageSuffices : OneLanguageSuffices := fun H space => by
  obtain ⟨𝓕, decides, _, sizes⟩ :=
    exists_family .plain (H := H) le_rfl (DSPACE_subset_DSPACEWith _ _ (by simpa using space))
  obtain ⟨U, hU, each⟩ := 𝓕.circuits_at_each_length le_rfl sizes
  obtain ⟨c, time⟩ := padded_mem_NTIME (U := U) (by simpa using hU)
  refine ⟨c * 2, fun k hk => ⟨padded U (2 * ⌈k⌉₊), ?_, fun ε hε => ?_⟩⟩
  · rw [mul_assoc]
    exact time _ (Nat.mul_pos two_pos (Nat.ceil_pos.2 (one_pos.trans_le hk)))
  refine (and_iff_right_of_imp fun byLength small => ?_).2 fun η pos below => ?_
  · have k_pos : 0 < k := one_pos.trans_le hk
    have pos : 0 < ε / (2 * k) := by positivity
    filter_upwards [byLength _ pos (by field_simp; linarith), (tendsto_power (add_pos two_pos pos)).eventually small]
      with m step circuit using step circuit
  obtain ⟨_, step⟩ := each k hk (2 + η) (2 * k + ε) (by simpa using pos) (by linarith)
  filter_upwards [step] with m step _ circuit
  obtain ⟨κ, -, -, circuits⟩ := step (inSize_gatesWith_empty.2 circuit)
  exact inSize_gatesWith_empty.1 (decides.inSize (circuits _ le_rfl))

/-- **Proposition 10.2.** The hard languages of PSPACE are the padded versions of a single language `H`. If `H` is in
MA, we take them. If not, then by the main step the padded versions of one language in NP are hard. -/
theorem lowerBoundForMATIME : LowerBoundForMATIME := by
  obtain ⟨H, hH, diagonal⟩ := exists_hard_language ∅
  by_cases verified : H ∈ MA
  · obtain ⟨c, time⟩ := padded_mem_MATIME verified
    exact ⟨c, fun k hk small => not_mem_SIZEWith (diagonal k hk).2 (by simpa using small (time k hk))⟩
  obtain ⟨a, ha, space⟩ := exists_exponent_of_mem_PSPACEWith hH
  obtain ⟨U, hU, step⟩ := World.plain.main_step ha space
  obtain ⟨c, time⟩ := padded_mem_MATIME (U := U) (by simpa using NPWith_subset_MAWith hU)
  refine ⟨c * 2, fun k hk small => verified ?_⟩
  have circuits := small (mul_assoc c 2 k ▸ time (2 * k) (by omega))
  simpa using (step k (by exact_mod_cast hk) (by simpa using circuits)).1

/-- **Corollary 10.3.** Each of the three classes contains MA. -/
theorem lowerBoundForLargerClasses : LowerBoundForLargerClasses := fun k =>
  ⟨fun small => lowerBoundForMA k (MA_subset_AM.trans small),
    fun small => lowerBoundForMA k (MA_subset_QMA.trans small),
    fun small => lowerBoundForMA k (MA_subset_ZPPParallelNP.trans small)⟩

end MALowerBound
