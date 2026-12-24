import SmallMemory.Definitions.Eavesdroppers
import SmallMemory.Paths.Programs
import Shared.Quantum.Mixed.Dilation

/-!
# Eve's program (Section 6.3)

Once her view and her coins are fixed, purifying Eve's channels turns her into a program. If its final states for two oracles are
close, then she cannot tell these oracles apart.
-/

noncomputable section
namespace SmallMemory
open Matrix Finset Shared.Quantum
open scoped Kronecker ComplexOrder

section
variable {W Ω : Type} [Fintype W] [DecidableEq W]

/-- Stinespring's theorem, with the discarded register written as a uniform coin. -/
theorem exists_purified_map {Φ : Op W → Op W} (hΦ : IsChannel Φ) [Nonempty W] :
    ∃ K : W × W → Op W, ∀ M ρ, expectation M (Φ ρ) = (unif (W × W)).ex fun e => expectation M (K e * ρ * (K e)ᴴ) := by
  obtain ⟨V, -, hV⟩ := hΦ.exists_isometry
  let K (e : W × W) : Op W := of fun r w => V (r, e) w
  have kraus (ρ) : Φ ρ = ∑ e, K e * ρ * (K e)ᴴ := by
    ext r r'
    simp [hV, traceRight, Matrix.sum_apply, Matrix.mul_apply, K]
  have pos : (0 : ℝ) < Fintype.card (W × W) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun e => √(Fintype.card (W × W)) • K e, fun M ρ => ?_⟩
  simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt pos.le,
    expectation_smul_right, Law.ex_const_mul]
  rw [kraus, expectation_sum_right, sum_eq_card_mul_ex_unif]

/-- A measurement of Eve's register hardly distinguishes two final states that are close. -/
theorem abs_ex_expectation_sub_le [Fintype Ω] [Nonempty Ω] {M : Op W} (hM : IsEffect M) {A B : Ω → Op W} {ψ : Ket W}
    (hA : weight A ψ ≤ 1) (hB : weight B ψ ≤ 1) :
    |((unif Ω).ex fun e => expectation M (ketbra (A e *ᵥ ψ) (A e *ᵥ ψ))) -
      (unif Ω).ex fun e => expectation M (ketbra (B e *ᵥ ψ) (B e *ᵥ ψ))| ≤ 2 * √(weight (A - B) ψ) := by
  obtain ⟨R, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hM.posSemidef
  have measure (φ : Ket W) : expectation (Rᴴ * R) (ketbra φ φ) = normSq (R *ᵥ φ) := by
    rw [expectation_ketbra, ← mulVec_mulVec, ← braket_mulVec_left, normSq_eq_re]
  have shrinks (φ : Ket W) : normSq (R *ᵥ φ) ≤ normSq φ := by
    rw [← measure, normSq_eq_re, ← trace_ketbra]
    exact hM.expectation_le_trace (posSemidef_ketbra φ)
  let accepted (C : Ω → Op W) := stack ((fun _ => R) * C) *ᵥ ψ
  have prob (C : Ω → Op W) : ((unif Ω).ex fun e => normSq (R *ᵥ C e *ᵥ ψ)) = ‖accepted C‖₂ ^ 2 := by
    simp only [accepted, ← weight_eq, weight, Pi.mul_apply, mulVec_mulVec]
  have le (C : Ω → Op W) : ‖accepted C‖₂ ≤ √(weight C ψ) :=
    Real.le_sqrt_of_sq_le ((prob C).ge.trans (Law.ex_mono _ fun e => shrinks _))
  have close : |‖accepted A‖₂ - ‖accepted B‖₂| ≤ √(weight (A - B) ψ) :=
    (abs_norm₂_sub_le _ _).trans (by simpa only [accepted, mul_sub, map_sub, sub_mulVec] using le (A - B))
  simp only [measure, prob]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm₂_nonneg _) (norm₂_nonneg _))]
  refine mul_le_mul ?_ close (abs_nonneg _) zero_le_two
  linarith [(le A).trans (Real.sqrt_le_sqrt hA), (le B).trans (Real.sqrt_le_sqrt hB), Real.sqrt_one]

end

variable {X Y View Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The maps of `P` are purifications of the channels that `E` uses with this view and these coins. -/
structure Eavesdropper.HasProgram (E : Eavesdropper X Y View Out) (view : View) (c : E.Coins) (P : Program X Y E.Work) : Prop where
  length : P.length = E.queries
  start : P.start = E.start
  channel : ∀ i M ρ, (i = 0 → ρ = ketbra (ket E.start) (ket E.start)) →
    expectation M (E.channel view c i ρ) = (unif P.Junk).ex fun e => expectation M (P.map i e * ρ * (P.map i e)ᴴ)

namespace Eavesdropper
variable (E : Eavesdropper X Y View Out) (view : View) (c : E.Coins)

theorem exists_program : ∃ P, E.HasProgram view c P := by
  have : Nonempty ((X × Y) × E.Work) := ⟨E.start⟩
  choose K hK using fun i => exists_purified_map (E.isChannel view c i)
  have isometry (i ψ) : weight (K i) ψ = normSq ψ := by
    simpa only [expectation_one_left, (E.isChannel view c i).trace_eq, conj_ketbra, trace_ketbra,
      ← normSq_eq_re, weight] using (hK i 1 (ketbra ψ ψ)).symm
  have keep (i : ℕ) (w) : proj (fun r => i = 0 → r = E.start) *ᵥ ket w = if i = 0 → w = E.start then ket w else 0 := by
    ext r
    rw [proj_mulVec]
    by_cases h : r = w <;> split_ifs <;> simp_all [ket_apply]
  refine ⟨⟨E.queries, _, fun i e => K i e * proj fun r => i = 0 → r = E.start, fun i ψ => ?_, E.start, fun e w hw => ?_⟩,
    rfl, rfl, fun i M ρ first => (hK i M ρ).trans (Law.ex_congr _ fun e => ?_)⟩
  · simp only [weight, ← mulVec_mulVec]
    exact (isometry i _).trans_le (norm₂_le_norm₂.1 (norm₂_proj_mulVec_le _ ψ))
  · rw [← mulVec_mulVec, keep, ite_eq_right fun h => hw (h rfl), mulVec_zero]
  · dsimp only
    by_cases hi : i = 0
    · rw [first hi, conj_ketbra, conj_ketbra, ← mulVec_mulVec, keep, ite_eq_left fun _ => rfl]
    · simp [proj, hi]

variable [AddCommGroup Y]

/-- Her register just before her channel number `q`. -/
def before (H : X → Y) : ℕ → Op ((X × Y) × E.Work)
  | 0 => ketbra (ket E.start) (ket E.start)
  | q + 1 => query (fun x => some (H x)) * E.state H view c q * (query fun x => some (H x))ᴴ

theorem state_eq_channel_before (H : X → Y) (q : ℕ) : E.state H view c q = E.channel view c q (E.before view c H q) := by
  cases q <;> simp only [state, before, query_some]

variable {E view c} {P : Program X Y E.Work}

/-- Discarding the program's registers gives back Eve's density matrix. -/
theorem HasProgram.expectation_before (hP : E.HasProgram view c P) (H : X → Y) {q : ℕ} (hq : q ≤ P.length) (M) :
    expectation M (E.before view c H q) = (unif _).ex fun e =>
      let φ := P.run (fun x => some (H x)) 0 q e *ᵥ ket P.start
      expectation M (ketbra φ φ) := by
  induction q generalizing M with
  | zero => simp only [before, Program.run, Pi.one_apply, one_mulVec, hP.start, Law.ex_const]
  | succ q ih =>
    have lt : q < P.length + 1 := by omega
    have earlier (e j) : P.run (fun x => some (H x)) 0 q (Function.update e ⟨q, lt⟩ j) = P.run (fun x => some (H x)) 0 q e :=
      P.during_run _ 0 q fun i hi => Function.update_of_ne (Fin.ne_of_val_ne (hi.2.trans_eq (zero_add q)).ne) _ _
    rw [before, expectation_conj, state_eq_channel_before, hP.channel q _ _ (by rintro rfl; rfl),
      ← ex_unif_comp (law_update (K := fun _ => P.Junk) (⟨q, lt⟩ : Fin (P.length + 1))), ex_unif_pair, Law.ex_comm]
    refine Law.ex_congr _ fun j => ?_
    rw [expectation_conj, ih (by omega)]
    simp only [← expectation_conj, conj_ketbra, Program.run, Pi.mul_apply, Program.step, zero_add, dite_eq_left lt,
      Function.update_self, earlier, ← mulVec_mulVec]

/-- Eve's output depends on the oracle only as much as the final state of her program does. -/
theorem HasProgram.abs_sub_le (hP : E.HasProgram view c P) (H H' : X → Y) (event : (X × Y) × E.Work → Prop) :
    |expectation (proj event) (E.state H view c E.queries) - expectation (proj event) (E.state H' view c E.queries)| ≤
      2 * √(weight (P.run (fun x => some (H x)) 0 E.queries - P.run (fun x => some (H' x)) 0 E.queries) (ket P.start)) := by
  obtain ⟨M, hM, last⟩ := (E.isChannel view c E.queries).exists_effect (isEffect_proj event)
  have bounded (O) : weight (P.run O 0 E.queries) (ket P.start) ≤ 1 := by
    simpa using weight_le_sq (P.gain_run_le O 0 E.queries) (isState_ket P.start)
  simp only [state_eq_channel_before, last, hP.expectation_before _ hP.length.ge]
  exact abs_ex_expectation_sub_le hM (bounded _) (bounded _)

end Eavesdropper
end SmallMemory
