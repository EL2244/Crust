import OneUnknown.Background.Samples
import Shared.Probability.Coupling

/-!
# Widening narrow errors into interval errors

An interval error is a mixture (Figure 2). Usually it is a narrow error plus a uniform shift, and occasionally it comes
from the two corners. The reduction marks the samples that are to fall in a corner, and exchanges each of them for an
error-free sample, to which it can add any error it likes.

The paper's reduction gives up if the error-free samples run out. Ours keeps them in a queue, and puts each marked
sample at the back. So it only permutes the samples, and a random instance stays exactly uniform.
-/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

/-! ## The mixture -/

theorem mass_interval (k : ℕ) [NeZero k] (last x : ℤ) :
    (interval k last).mass x = if last - k < x ∧ x ≤ last then (k : ℝ)⁻¹ else 0 := by
  show (unif (Fin k)).pr (fun i => last - i.val = x) = _
  split_ifs with inside
  · let place : Fin k := ⟨(last - x).toNat, by omega⟩
    have only (i : Fin k) : last - i.val = x ↔ i = place := by simp only [Fin.ext_iff, place]; omega
    rw [Law.pr_congr _ only, pr_unif_eq]
    simp
  · exact Law.pr_eq_zero _ fun i => by omega

/-- Figure 2: except with probability `2 η / k`, an interval error is a narrow error plus an independent shift. -/
theorem interval_is_mixture {k η : ℕ} [NeZero k] {ψ : Law ℤ} (narrow : Narrow η ψ) (wide : 2 * η < k) (last : ℤ) :
    ∃ shift corners : Law ℤ,
      interval k last = (coin (2 * η / k)).bind fun marked => if marked then corners else convolution ψ shift := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt wide
  let shift := interval (d + 1) (last - η)
  have positive : (0 : ℝ) < (2 * η + d + 1 : ℕ) := by positivity
  have flat : 1 - 2 * η / (2 * η + d + 1 : ℕ) = (d + 1 : ℕ) / ((2 * η + d + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff positive.ne', sub_mul, div_mul_cancel₀ _ positive.ne']
    push_cast
    ring
  have rare : (0 : ℝ) ≤ 2 * η / (2 * η + d + 1 : ℕ) := by positivity
  have usual : (0 : ℝ) ≤ 1 - 2 * η / (2 * η + d + 1 : ℕ) := by rw [flat]; positivity
  -- A narrow error plus a shift stays in the interval, and gives no value more than its share.
  obtain ⟨corners, mixture⟩ :=
    Law.exists_eq_mixture (μ := interval (2 * η + d + 1) last) (ν := convolution ψ shift) usual
    fun x => by
      rw [show (convolution ψ shift).mass x = 𝔼 e ← ψ, shift.mass (x - e) from
        ψ.ex_congr fun e => shift.pr_congr fun t => eq_sub_iff_add_eq'.symm, ← Law.ex_const_mul, flat]
      refine ψ.ex_le_const_support fun e mem => ?_
      have := abs_le.1 (narrow e mem)
      rw [mass_interval, mass_interval]
      split_ifs
      · exact le_of_eq (by field_simp)
      · omega
      · rw [mul_zero]; positivity
      · rw [mul_zero]
  refine ⟨shift, corners, mixture.trans (Law.ext' fun F => ?_)⟩
  rw [Law.ex_bind, Law.ex_bind, ex_coin usual (by linarith), ex_coin rare (by linarith)]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ## Exchanging the marked samples -/

variable {m J q c : ℕ} {α κ : Type}

/-- Exchange each marked entry of `x` for the front of the queue, and put it at the back. -/
def swapMarked : {m : ℕ} → (marks : Fin m → Bool) → (x : Fin m → α) → (queue : Fin (J + 1) → α) → Fin m → α
  | 0, _, x, _ => x
  | _ + 1, marks, x, queue => Fin.cons (if marks 0 then queue 0 else x 0)
      (swapMarked (Fin.tail marks) (Fin.tail x) (if marks 0 then Fin.snoc (Fin.tail queue) (x 0) else queue))

theorem swapMarked_steps [Data α] [Finite α] [Nonempty α] [Residues q α c] :
    Computes q (fun x : (Fin m → Bool) × (Fin m → α) × (Fin (J + 1) → α) => swapMarked x.1 x.2.1 x.2.2)
      (m * (J + 2) * c) := by
  induction m with
  | zero => simp only [swapMarked]; program; cost
  | succ m ih => simp only [swapMarked]; program [ih]; cost

def markCount (marks : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => marks i).card

/-- The entries of `x` have the law `μ`. The `j`th item to leave the queue has the law `ρ j`, which is `μ` once the
displaced entries come round. If the marks use up only items with the law `μ₀`, then the result has independent entries,
with the law `μ₀` where marked and `μ` elsewhere. -/
theorem ex_swapMarked (μ μ₀ : Law α) (marks : Fin m → Bool) (ρ : ℕ → Law α) (fresh : ∀ j < markCount marks, ρ j = μ₀)
    (displaced : ∀ j > J, ρ j = μ) (F : (Fin m → α) → ℝ) :
    𝔼 x ← μ.iid (Fin m), 𝔼 queue ← Law.pi fun j : Fin (J + 1) => ρ j, F (swapMarked marks x queue) =
      𝔼 y ← Law.pi fun i => if marks i then μ₀ else μ, F y := by
  induction m generalizing ρ with
  | zero => simp only [swapMarked, Law.ex_const, Law.iid, Law.pi_of_isEmpty _ (Fin.elim0 : Fin 0 → α)]
  | succ m ih =>
    have count : markCount marks = (if marks 0 then 1 else 0) + markCount (Fin.tail marks) := by
      simp only [markCount, Finset.card_filter]
      exact Fin.sum_univ_succ _
    rw [ex_pi_cons, ex_pi_cons (fun i => if marks i then μ₀ else μ)]
    simp only [swapMarked, Fin.cons_zero, Fin.tail_cons]
    split_ifs at count ⊢
    · have rest := ih (Fin.tail marks) (fun j => ρ (j + 1)) (fun j _ => fresh _ (by omega))
        fun j _ => displaced _ (by omega)
      simp only [ex_pi_snoc, Fin.val_castSucc, Fin.val_last, displaced (J + 1) J.lt_succ_self] at rest
      simp only [ex_pi_cons, Fin.cons_zero, Fin.tail_cons, Fin.val_zero, fresh 0 (by omega)]
      calc 𝔼 a ← μ, 𝔼 x ← μ.iid _, 𝔼 b ← μ₀, 𝔼 queue ← Law.pi fun j : Fin J => ρ (j + 1),
            F (Fin.cons b (swapMarked (Fin.tail marks) x (Fin.snoc queue a)))
        _ = 𝔼 b ← μ₀, 𝔼 x ← μ.iid _, 𝔼 queue ← Law.pi fun j : Fin J => ρ (j + 1), 𝔼 a ← μ,
            F (Fin.cons b (swapMarked (Fin.tail marks) x (Fin.snoc queue a))) := by fix a b
        _ = _ := μ₀.ex_congr fun b => rest fun y => F (Fin.cons b y)
    · exact μ.ex_congr fun a => ih _ ρ (fun j _ => fresh _ (by omega)) displaced fun y => F (Fin.cons a y)

/-! ## The reduction -/

variable [NeZero q] [Fintype κ] (shift corners : Law (ZMod q))

/-- Add to a label a draw from the corners if the sample is marked, and a shift if it is not. -/
def addError (marked : Bool) (y : Sample κ q) : Law (Sample κ q) := do
  let a ← corners
  let b ← shift
  pure (y.1, y.2 + if marked then a else b)

def widenErrors (marks : Fin m → Bool) (x : Samples (Fin m) κ q × Samples (Fin (J + 1)) κ q) :
    Law (Samples (Fin m) κ q) :=
  let rows := swapMarked marks (row x.1) (row x.2)
  (Law.pi fun i => addError shift corners (marks i) (rows i)).map stack

/-- The error of a widened sample, if the two blocks had errors from `χ` and `χ₀`. -/
def widened (χ χ₀ : Law (ZMod q)) (marked : Bool) : Law (ZMod q) :=
  if marked then χ₀.bind fun e => corners.map (e + ·) else χ.bind fun e => shift.map (e + ·)

theorem widenErrors_samples (χ χ₀ : Law (ZMod q)) (marks : Fin m → Bool) (enough : markCount marks ≤ J + 1 ∨ χ = χ₀)
    (s : κ → ZMod q) :
    (twoBlocks (χ.iid (Fin m)) (χ₀.iid (Fin (J + 1))) s).bind (widenErrors shift corners marks) =
      samples (.pi fun i => widened shift corners χ χ₀ (marks i)) s := by
  have one (marked : Bool) : sample (widened shift corners χ χ₀ marked) s =
      (if marked then sample χ₀ s else sample χ s).bind (addError shift corners marked) :=
    Law.ext' fun F => by cases marked <;> simp [sample, widened, addError, add_assoc]
  simp only [twoBlocks, samples_pi, one, Law.pi_bind]
  refine Law.ext' fun F => ?_
  have swapped :=
    ex_swapMarked (J := J) (sample χ s) (sample χ₀ s) marks (fun j => if j ≤ J then sample χ₀ s else sample χ s)
      (by grind) (by grind) fun rows => 𝔼 y ← Law.pi fun i => addError shift corners (marks i) (rows i), F (stack y)
  simp only [Fin.is_le, ite_true] at swapped
  exact swapped

/-- With `J + 1` error-free samples, narrow errors can be widened into interval errors, unless too many are marked. -/
theorem widen_errors {k η : ℕ} [NeZero k] {ψ : Law ℤ} (narrow : Narrow η ψ) (wide : 2 * η < k)
    (last : ℤ) (σ : Law (κ → ZMod q)) :
    ReducesBoth σ (twoBlocks ((modulo q ψ).iid (Fin m)) (.pure (0 : Fin (J + 1) → ZMod q)))
      σ (samples ((modulo q (interval k last)).iid (Fin m)))
      q (m * ((J + 2) * (card κ + 1) + 5)) ((binomial m (2 * η / k)).pr (J + 1 < ·)) := by
  obtain ⟨shift, corners, mixture⟩ := interval_is_mixture narrow wide last
  set marking := coin (2 * η / k)
  refine .of_close (fun x => (marking.iid (Fin m)).bind (widenErrors (modulo q shift) (modulo q corners) · x))
    (by program [swapMarked_steps]; cost) (fun s => ?_) ?_
  · have errors : modulo q (interval k last) =
        marking.bind (widened (modulo q shift) (modulo q corners) (modulo q ψ) (.pure 0)) := by
      rw [mixture, modulo, Law.bind_map]
      exact marking.bind_congr fun marked => Law.ext' fun F => by cases marked <;> simp [widened, modulo, convolution]
    have target : samples ((modulo q (interval k last)).iid (Fin m)) s = (marking.iid (Fin m)).bind fun marks =>
        samples (.pi fun i => widened (modulo q shift) (modulo q corners) (modulo q ψ) (.pure 0) (marks i)) s := by
      rw [errors, Law.iid, Law.pi_bind]
      simp only [samples, Law.bind_eq, Law.bind_bind]
      exact Law.bind_comm ..
    rw [Law.bind_comm, target, ← iid_zero (Fin (J + 1))]
    exact .of_bad (marking.iid _) (bad := fun marks => J + 1 < markCount marks) fun marks few =>
      widenErrors_samples _ _ _ _ marks (.inl (not_lt.1 few)) s
  · have absorbs (extra : Law (ZMod q)) : (unif (ZMod q)).bind (fun e => extra.map (e + ·)) = unif _ :=
      (Law.bind_comm _ extra _).trans ((extra.bind_congr law_add_right).trans (Law.bind_const _ _))
    have uniform (marks) :=
      widenErrors_samples (m := m) (J := J) (modulo q shift) (modulo q corners) (unif _) (unif _) marks
        (.inr rfl) (0 : κ → ZMod q)
    simp only [widened, absorbs, ite_self, ← unif_pi, twoBlocks_unif, samples_unif] at uniform
    rw [Law.bind_comm]
    simp only [uniform, Law.bind_const]

end OneUnknown
