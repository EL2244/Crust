import EkexMemory.Run.Circuits
import EkexMemory.Run.TalkCircuits
import EkexMemory.Run.Numbers
import EKEX.Run.HonestMoves

/-! # The honest moves have small circuits

The rounds are those of eKEX. In the final phase a party uses a syndrome in place of the opening that it does not know. -/

noncomputable section
namespace EkexMemory
open Complexity Matrix EKEX EKEX.Run Schedule
set_option synthInstance.maxSize 2048

instance {last : ℕ} : Bits (AliceSecrets last) := writtenAs fun s => (s.bit, s.inRound, s.shift, s.own)

theorem length_vectors (p d : ℕ) : (vectors p d).length = p ^ d := by simp [vectors, FinEnum.toList, FinEnum.card_eq_fintypeCard]

theorem coeff_mul_range (G H : PowerSeries 𝔽) (T : ℕ) :
    PowerSeries.coeff T (G * H) = ∑ t ∈ Finset.range (T + 1), PowerSeries.coeff t G * PowerSeries.coeff (T - t) H := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- A coefficient of the product with a fixed series. -/
theorem circuit_coeff {α : Type} [Bits α] {T : ℕ} (early : T ≤ 128) (G : PowerSeries 𝔽) (H : α → ℕ → 𝔽)
    (h : ∀ t ≤ T, HasCirc (fun x => H x t) (2 ^ 45)) : HasCirc (fun x => PowerSeries.coeff T (G * PowerSeries.mk (H x))) (2 ^ 60) := by
  have sum (c : ℕ → 𝔽) : HasCirc (fun v : Fin (T + 1) → 𝔽 => ∑ t, c t.val * v t) (2 ^ 40) := by clear h; circuit
  refine Circuit.congr (Circuit.mono (Circuit.after (sum (PowerSeries.coeff · G)) _ (Circuit.table (n := 129)
    (fun x (t : Fin (T + 1)) => H x (T - t)) (by simp; omega) fun t => h _ (Nat.sub_le ..))) (by norm_num)) fun x => ?_
  simp only [coeff_mul_range, PowerSeries.coeff_mk, Finset.sum_range]

section
variable {last : ℕ} (few : last ≤ 127)
include few

theorem circuit_aliceScript (r : ℕ) : HasCirc (fun s : AliceSecrets last => (s.script.relays r, s.script.value r)) (2 ^ 40) := by
  circuit [AliceSecrets.script]

theorem circuit_bobScript (r : ℕ) : HasCirc (fun s : BobSecrets last => (s.script.turn r, s.script.shift r)) (2 ^ 40) := by
  let M (b : Fin 8 → Bool) := (BobSecrets.script (last := last) fun i => (b i, 0)).turn r
  have same (s : BobSecrets last) : (s.script.turn r, s.script.shift r) = (caseOn (fun i => (s i).1) fun b => M b, withForms fun i =>
    if (form (last + 1) i).T - r = 0 then 0 else (s i).2 (Fin.ofNat _ ((form (last + 1) i).T - r))) := rfl
  clear_value M
  circuit [same]

/-- Each number of a dialogue is a fixed linear function of what its sender knows. -/
theorem circuit_aliceNumber (i g G) : HasCirc (fun x : AliceSecrets last × (Fin 4 → 𝔽) =>
    PowerSeries.coeff (form (last + 1) i).T (G * Dialogue.aliceSeries (x.1.knows x.2 i) g)) (2 ^ 60) := by
  have := form_time last i
  obtain ⟨drew, same⟩ : ∃ drew : AliceSecrets last → ℕ → 𝔽, ∀ s v, (s.knows v i).drew = drew s := ⟨fun s => (s.knows 0 i).drew, fun _ _ => rfl⟩
  have known (t) : HasCirc (fun s => drew s t) (2 ^ 25) := by
    simp only [← same _ 0]
    cases t <;> circuit [AliceSecrets.knows]
  have decoded (s : AliceSecrets last) (v) : (s.knows v i).decoded = v (Fin.ofNat 4 i) := rfl
  refine circuit_coeff (by omega) G _ fun t le => ?_
  obtain _ | t := t
  · circuit [same, decoded]
  · have : t ≤ 127 := by omega
    circuit [same, coeff_mul_range, PowerSeries.coeff_mk]

theorem circuit_bobNumber (i g G) :
    HasCirc (fun s : BobSecrets last => PowerSeries.coeff (form (last + 1) i).T (G * Dialogue.bobSeries (s.knows i) g)) (2 ^ 60) := by
  simp only [Dialogue.bobSeries, ← mul_assoc]
  exact circuit_coeff (by have := form_time last i; omega) _ _ fun t _ => by circuit [BobSecrets.knows]

theorem samples_forcing (i γ) :
    Samples (fun _ : Unit => (Dialogue.forcingErrors (F := 𝔽) (form (last + 1) i).T γ).map fun e (l : Fin 66) => e l) (2 ^ 45) := by
  rw [Dialogue.forcingErrors, Law.map_map]
  exact (drawn_newton _ ((form (last + 1) i).T / 2 + 3)).mono (by have := form_time last i; omega)

end

namespace Parameters
variable {P : Parameters} (valid : P.Valid)
include valid

/-- Alice draws her bits again until they are almost balanced. -/
theorem Valid.samples_aliceSecrets (likely : 1 / 2 ≤ (unif _).pr P.AlmostBalanced) :
    Samples (fun _ : Unit => (uniformOn P.AlmostBalanced).bind fun a => Law.pi fun i => AliceSecrets.draw P.last (a i)) (2 ^ 83) := by
  have := valid.few
  have : P.last ≤ 127 := valid.schedule.1
  have bits : Samples (fun _ : Unit => uniformOn P.AlmostBalanced) (2 ^ 70) := by
    rw [uniformOn_eq_cond (Law.exists_of_pr_pos (unif _) (by linarith))]
    exact (Samples.cond (s := 2 ^ 50) (t := 2 ^ 50) (l := 2 ^ 40) 2 (fun _ => by push_cast; linarith) (by circuit)
      (by circuit [AlmostBalanced]) (by circuit)).mono (by norm_num)
  circuit [AliceSecrets.draw]

theorem Valid.samples_lastAnswer :
    Samples (fun x : BobSecrets P.last × Commitment 53 (Fin 8 ⊕ Fin (P.n P.last)) => lastAnswer x.1 x.2) (2 ^ 76) := by
  have := valid.short
  have same (g : Mask (P.n P.last)) (M c) (B : Commitment 53 (Fin 8 ⊕ Fin (P.n P.last))) :
      (B.map fun z => g.apply (Sum.elim (M *ᵥ (z ∘ Sum.inl) + c) (z ∘ Sum.inr))) = if echelon B.code *ᵥ B.syndrome = B.syndrome then
        commit (push (signed (after _ g)) (push (onValue M) B.code)) (g.apply (Sum.elim (M *ᵥ (B.syndrome ∘ Sum.inl) + c) (B.syndrome ∘ Sum.inr)))
      else .ofCoset ∅ := by
    split_ifs with h
    · rw [push_push]
      refine (congrArg _ (commit_syndrome h).symm).trans (map_commit _ fun z => ?_)
      ext (i | k) <;> simp [onValue, Mask.apply, after, signsAfter, Function.comp_def, ← Pi.zero_def]
    · exact map_malformed h _
  have move : Samples (fun x : (Matrix (Fin 8) (Fin 8) 𝔽 × Values) × Commitment 53 (Fin 8 ⊕ Fin (P.n P.last)) => law fun g : Mask (P.n P.last) =>
    x.2.map fun z => g.apply (Sum.elim (x.1.1 *ᵥ (z ∘ Sum.inl) + x.1.2) (z ∘ Sum.inr))) (2 ^ 75) := by circuit [same]
  exact (move.after _ (Circuit.pair (Circuit.after (circuit_bobScript (last := P.last) valid.schedule.1 P.last) _ Circuit.fst) Circuit.snd)).mono
    (by norm_num)

theorem Valid.samples_cosets :
    Samples (fun x : AliceSecrets P.last × Commitment 53 (Fin 8 ⊕ Fin (P.n P.last)) => aliceCosets x.1 x.2) (2 ^ 76) := by
  obtain ⟨-, _, -, _, -⟩ := valid.final_sizes
  have span (X : Code 53 (Fin 8 ⊕ Fin (P.n P.last))) (f : Fin 4 → _) (a) (g : Mask (P.n P.last)) :
      Submodule.span 𝔽 {y | ∃ x ∈ X, ∃ α, y = g.apply (arrange a α (x + ∑ i, α i • f i))} =
        push (signed (after _ g)) ((lengthen X f).restrict (arrangement a)) :=
    (congrArg _ (Set.ext fun _ => mem_final.symm)).trans (Submodule.span_eq _)
  simp only [aliceCosets, span]
  circuit [arrange]

theorem Valid.samples_sample :
    Samples (fun x : BobSecrets P.last × Cosets (P.n P.last) => bobSample P.ℓ₁ P.ℓ₂ x.1 x.2) (2 ^ 60) := by
  obtain ⟨-, _, _, _, -⟩ := valid.final_sizes
  circuit [bobSample, Pi.mul_def]

/-- Alice decodes by trying all 53⁴ vectors. -/
theorem Valid.circuit_decode : HasCirc (fun y : Fin P.samples → (Fin 4 → 𝔽) × 𝔽 => EkexMemory.decode y) (2 ^ 82) := by
  have := valid.samples
  have : (vectors 53 4).length ≤ 2 ^ 23 := by rw [length_vectors]; norm_num
  obtain ⟨better, same⟩ : ∃ better : _ → _ → _ → Fin 4 → 𝔽, ∀ (e : Fin P.samples → (Fin 4 → 𝔽) × 𝔽) y z,
    (if leeDistance e y < leeDistance e z then y else z) = better e y z := ⟨_, fun _ _ _ => rfl⟩
  have step : HasCirc (fun x : _ × _ × _ => better x.1 x.2.1 x.2.2) (3 * 2 ^ 57) := by
    simp only [← same]
    exact Circuit.mono (Circuit.ite (l := 100) (circuit_closer valid.samples) (Circuit.first Circuit.snd)
      (Circuit.second Circuit.snd) (by circuit)) (by norm_num)
  have scan (e) : List.argAux (leeDistance e · < leeDistance e ·) = fun best y => some (better e y (best.getD y)) := by
    funext best y
    cases best <;> simp [List.argAux, ← same, apply_ite some]
  simp only [EkexMemory.decode, List.argmin, scan]
  generalize vectors 53 4 = candidates at *
  circuit

end Parameters

theorem eKEX402_balanced : 1 / 2 ≤ (unif _).pr eKEX402.AlmostBalanced := by
  refine le_trans (by norm_num) ((le_pr_almostBalanced (ι := Fin eKEX402.runs) (Fintype.card_fin _)).trans (Law.pr_mono _ fun a weight => ?_))
  have : eKEX402.runs = 400 ∧ eKEX402.imbalance = 8 := ⟨rfl, rfl⟩
  rw [Parameters.AlmostBalanced, abs_le]
  omega

end EkexMemory
