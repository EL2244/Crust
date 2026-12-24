import NearLinearGoldreich.Definitions
import NearLinearGoldreich.Parities.SparseLpn
import BlockCiphers.Standard.Translation.Foundations
import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Noise.Local

/-! # The two assumptions in the form that the proof uses

In the statements a position is a number below 2^v, and in the proof it is the string of its digits. The proof also wants
a noise bit to be a function of a uniform coin, so its rate has to be rational. We get there by adding a little noise. -/

noncomputable section
namespace NearLinearGoldreich.Recovery
open Complexity Cryptography
open BlockCiphers.Standard (hasCirc_iff pr_unif_eq_pr)

variable {n v k m S T : ℕ} {η η' : ℝ}

/-! ## Positions as strings -/

theorem isProj_binEquiv : IsProj (binEquiv v) := fun ⟨i, _⟩ => by
  refine .inl ⟨i.cast (Nat.clog_pow 2 v one_lt_two).symm, funext fun x => ?_⟩
  show ((x.val / 2 ^ i.val : ℕ) : F2) = if x.val.testBit i then 1 else 0
  rw [Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with digit | digit <;> simp [digit]

def keyEquiv : Str (2 ^ v) ≃ Secret v := (binEquiv v).arrowCongr (.refl F2)

def tuplesEquiv : Tuples (2 ^ v) m k ≃ (Fin m → Tuple v k) := .piCongrRight fun _ => .piCongrRight fun _ => binEquiv v

theorem keyEquiv_tuplesEquiv (x : Str (2 ^ v)) (a : Tuples (2 ^ v) m k) (i : Fin m) (l : Fin k) :
    keyEquiv x (tuplesEquiv a i l) = x (a i l) := congrArg x ((binEquiv v).symm_apply_apply _)

/-- An attacker of the proof, as one of the statements. -/
def onNumbers (A : (Fin m → Tuple v k) × Str m → Secret v) (shown : Tuples (2 ^ v) m k × Str m) : Str (2 ^ v) :=
  keyEquiv.symm (A (tuplesEquiv shown.1, shown.2))

theorem hasCirc_onNumbers {A : (Fin m → Tuple v k) × Str m → Secret v} (h : Pke.HasCirc A S) : HasCirc (onNumbers A) S := by
  have input : IsProj (tuplesEquiv (v := v) (m := m) (k := k)) :=
    IsProj.pi fun i => IsProj.pi fun l => isProj_binEquiv.comp (f := fun a : Tuples (2 ^ v) m k => a i l) (by fun_prop)
  have output : IsProj (keyEquiv (v := v)).symm := IsProj.pi fun j => IsProj.apply (binEquiv v j)
  exact output.comp_circ ((hasCirc_iff.1 h).comp_proj ((input.comp IsProj.id.fst).prodMk IsProj.id.snd))

/-! ## Goldreich's function -/

theorem inv_of_oneWay {P : Str k → F2} (h : OneWayFamily (unif (Tuples (2 ^ v) m k)) (localFunction P) S (1 / 2)) :
    AnyPredicate.Inv P v m S := fun A hA => by
  have same (a : Tuples (2 ^ v) m k) (x) : localFunction P a x = AnyPredicate.labs P (keyEquiv x) (tuplesEquiv a) :=
    funext fun i => congrArg P (funext fun l => (keyEquiv_tuplesEquiv x a i l).symm)
  have half := h _ (hasCirc_onNumbers hA)
  simp only [same, onNumbers, Equiv.apply_symm_apply] at half
  rw [pr_unif_eq_pr, ← pr_unif_equiv (tuplesEquiv.prodCongr keyEquiv), pr_unif_prod]
  exact half

/-! ## Sparse LPN -/

theorem hidden_of_keyHidden {N : Type} [Finite N] [Nonempty N] {ν : N → F2} (h : KeyHidden (2 ^ v) m k η S)
    (rate : bias ν = 1 - 2 * η) : Hidden k ν v m S := fun A hA => by
  obtain rfl : (unif N).pr (ν · = 1) = η := by rw [bias_eq, pr_unif_eq_pr] at rate; linarith
  have noise : bernoulliBits (Fin m) ((unif N).pr (ν · = 1)) = law fun (coins : Fin m → N) i => ν (coins i) := by
    rw [bernoulliBits, ← Law.map_eq_bernoulliBit]
    exact (law_pi_eq_pi fun _ => ν).symm
  let regroup : Tuples (2 ^ v) m k × Str (2 ^ v) × (Fin m → N) ≃ (Fin m → Tuple v k × N) × Secret v :=
    { toFun ω := (fun i => (tuplesEquiv ω.1 i, ω.2.2 i), keyEquiv ω.2.1)
      invFun ω := (tuplesEquiv.symm fun i => (ω.1 i).1, keyEquiv.symm ω.2, fun i => (ω.1 i).2)
      left_inv ω := by simp
      right_inv ω := by simp }
  refine le_trans ?_ (h _ (hasCirc_onNumbers hA))
  rw [pr_unif_eq_pr, ← pr_unif_equiv regroup, plantedLocal_noisyXor, noise, pr_unif_prod, Law.pr_bind]
  refine Law.ex_mono _ fun a => ?_
  rw [pr_unif_prod, Law.pr_bind]
  refine Law.ex_mono _ fun x => ?_
  rw [Law.pr_map, pr_law]
  refine Law.pr_mono _ fun coins found => ?_
  have shown : NoisyPredicate.view (NoisyPredicate.par k ν) (regroup (a, x, coins)).2 (regroup (a, x, coins)).1 =
      (tuplesEquiv a, (incidence a).mulVec x + fun i => ν (coins i)) :=
    Prod.ext rfl <| funext fun i => by
      simp [regroup, NoisyPredicate.view, NoisyPredicate.par, incidence_mulVec, keyEquiv_tuplesEquiv]
  rw [shown] at found
  exact found.imp keyEquiv.symm_apply_eq.2 (And.imp Nat.even_iff.2 fun flipped => keyEquiv.symm_apply_eq.2 flipped)

/-- An attacker can add noise of its own, at the cost of a gate for each parity. -/
theorem _root_.NearLinearGoldreich.KeyHidden.more_noise [NeZero n] (h : KeyHidden n m k η T) (size : S + m ≤ T) (le : η ≤ η')
    (half : η' ≤ 1 / 2) : KeyHidden n m k η' S := fun A hA => by
  obtain ⟨extra, eq⟩ := exists_plantedLocal_more_noise (unif (Tuples n m k)) le half
  rw [eq, Law.pr_bind]
  refine extra.ex_le_const fun e => h (fun shown => A (shown.1, shown.2 + e)) ?_
  exact (hA.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
    ((IsProj.id.snd.hasCirc (s := 0)).add ((IsProj.const e).hasCirc (s := 0))))).mono (by simpa using size)

/-- The key stays hidden under a noise bit of rational rate that has at least half the bias. -/
theorem exists_hidden (h : KeyHidden (2 ^ v) m k η T) (size : S + m ≤ T) (nonneg : 0 ≤ η) (half : η < 1 / 2) :
    ∃ (N : Type) (_ : Finite N) (_ : Nonempty N) (ν : N → F2), 1 - 2 * η ≤ 2 * bias ν ∧ Hidden k ν v m S := by
  obtain ⟨q, above, below⟩ := exists_rat_btwn (show η < (η + 1 / 2) / 2 by linarith)
  lift q to ℚ≥0 using Rat.cast_nonneg.1 (nonneg.trans above.le)
  rw [Rat.cast_nnratCast, NNRat.cast_def] at above below
  have : Nonempty (Fin q.den) := ⟨⟨0, q.den_pos⟩⟩
  have le : (q.num : ℝ) ≤ q.den := (div_le_one (Nat.cast_pos.2 q.den_pos)).1 (by linarith)
  have rate := bias_threshold (Nat.cast_le.1 le)
  exact ⟨Fin q.den, inferInstance, this, _, by rw [rate]; linarith,
    hidden_of_keyHidden (h.more_noise size above.le (by linarith)) rate⟩

end NearLinearGoldreich.Recovery
