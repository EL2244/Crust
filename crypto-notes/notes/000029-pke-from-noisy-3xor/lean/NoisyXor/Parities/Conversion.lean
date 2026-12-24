import NoisyXor.Parities.HiddenParity
import NoisyXor.Parities.Intervals
import NoisyXor.Parities.Makes
import NoisyXor.Parities.ProductSets
import Shared.Cryptography.ExtraGates.Rejection

/-! # From samples of the predicate to parity samples

Divide the key into blocks, and give each argument of the predicate a block of its own. Wait for a sample in which every
argument lies in its block, and every forgotten argument lies in a balanced interval. The forgotten bits are then exactly
uniform, so what remains after redrawing the output is a noisy parity with one position in each of several blocks. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography Fintype

variable {G : GateSet} {k u J E τ : ℕ} {μ : ℝ} {P : Predicate k} {X B : Type}

/-- Waiting for a sample that passes a test, if one in `Q` does. -/
theorem makes_cond {K α : Type} [Bits α] [Faithful α] [Fintype α] [Nonempty α] {good : K → Prop} {source : K → Law α}
    {passes : α → Prop} {Q : ℕ} (often : ∀ x, 1 ≤ Q * (source x).pr passes) (short : len α ≤ τ) (tries : Q * E ≤ 2 ^ τ) :
    Makes G good source (fun x => (source x).cond passes) (Q * E) (6 * (2 ^ τ) ^ 3) (1 / 2 ^ E) := by
  obtain ⟨fallback⟩ := ‹Nonempty α›
  refine ⟨_, ((hasCirc_firstPassing_table passes fallback (Q * E)).mono ?_).with.prob,
    fun x _ => close_firstPassing (source x) fallback (often x) le_rfl⟩
  have : τ < 2 ^ τ := Nat.lt_two_pow_self
  have card : card α ≤ 2 ^ τ := card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos short)
  have square := Nat.le_mul_self (2 ^ τ)
  calc _ ≤ 2 ^ τ * (2 ^ τ * (3 * 2 ^ τ) + 3 * (2 ^ τ * 2 ^ τ)) := by gcongr ?_ * (?_ * ?_ + 3 * ?_) <;> omega
    _ = _ := by ring

/-- If the positions are independent and the forgotten ones give uniform bits, then a redrawn sample is a noisy parity. -/
theorem HiddenParity.sample_redraw (hp : HiddenParity P μ) (position : Fin k → Law X) {x : X → F2}
    (uniform : ∀ l ∉ hp.set, (position l).map x = unif F2) :
    ((sample (Law.pi position) P x).bind fun p => (hp.redraw p.2).map (fun l : hp.set => p.1 l, ·)) =
      (Law.pi fun l : hp.set => position l).bind fun a => (bernoulliBit μ).map fun e => (a, ∑ l, x (a l) + e) := by
  -- Draw the forgotten positions again, after all the others.
  rw [← Law.pi_map_comp position Subtype.val_injective, sample, joint]
  conv_lhs => rw [← Law.pi_resample position (· ∉ hp.set)]
  simp only [Law.bind_bind, Law.map_bind]
  refine Law.bind_congr _ fun a => ?_
  have kept (a' : Fin k → X) : (fun l : hp.set => if l.1 ∉ hp.set then a' l else a l) = fun l : hp.set => a l :=
    funext fun l => ite_eq_right (not_not.2 l.2)
  have arguments : forget hp.set (x ∘ a) = (Law.pi position).map fun a' l => x (if l ∉ hp.set then a' l else a l) := by
    rw [← Law.pi_map position fun l v => x (if l ∉ hp.set then v else a l)]
    refine congrArg Law.pi (funext fun l => ?_)
    by_cases h : l ∈ hp.set
    · simp only [h, ite_true, not_true_eq_false, ite_false, Law.map_const, Function.comp_apply]
    · simp only [h, ite_false, not_false_eq_true, ite_true, uniform l h]
  have parity := congrArg (·.map (fun l : hp.set => a l, ·)) (hp.parity (x ∘ a))
  simp only [arguments, ← Finset.sum_coe_sort hp.set] at parity
  simp only [kept]
  exact parity

/-- **Samples of the predicate make parity samples** for the blocks `place l`, if every block `h` of the key is balanced
on the set `I h`. -/
theorem HiddenParity.makes_parity [Bits X] [Faithful X] [Fintype X] [Nonempty X] [Fintype B] (hp : HiddenParity P μ)
    (model : Positions) (e : B × Str u ≃ X) (place : Fin k ↪ B) {I : B → Finset (Str u)} {good : (X → F2) → Prop}
    (hJ : 0 < J) (share : ∀ h, (unif (Str u)).pr (· ∈ I h) = 1 / J)
    (balanced : ∀ x, good x → ∀ h, Balanced (I h) fun v => x (e (h, v)))
    (short : len ((Fin k → X) × F2) ≤ τ) (shorter : len ((hp.set → Str u) × F2) ≤ τ) (tries : (card B * J) ^ k * E ≤ 2 ^ τ) :
    Makes G good (sample (model.tuple k X) P) (fun x => paritySample μ fun (l : hp.set) v => x (e (place l, v)))
      ((card B * J) ^ k * E) (9 * (2 ^ τ) ^ 3) (1 / 2 ^ E) := by
  classical
  let allowed (l : Fin k) : Finset (Str u) := if l ∈ hp.set then .univ else I (place l)
  let C (l : Fin k) : X → Prop := InBlock e (place l) (allowed l)
  have disjoint (l l' a) (h : C l a) (h' : C l' a) : l = l' := place.injective (h.1.symm.trans h'.1)
  have blocks : 0 < card B := card_pos_iff.2 ⟨place hp.nonempty.choose⟩
  have wide (l : Fin k) : 1 / J ≤ (unif (Str u)).pr (· ∈ allowed l) :=
    (share (place l)).ge.trans (Law.pr_mono _ fun v hv => by by_cases h : l ∈ hp.set <;> simp [allowed, h, hv])
  have likely (l : Fin k) : 1 / (card B * J) ≤ (unif X).pr (C l) := by
    rw [pr_inBlock, ← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_left (wide l) (by positivity)
  have often : (1 / (card B * J) : ℝ) ^ k ≤ (model.tuple k X).pr fun a => ∀ l, C l (a l) := by
    refine le_trans ?_ (prod_le_pr_tuple disjoint model)
    exact le_of_eq_of_le (by rw [Finset.prod_const, Finset.card_univ, card_fin])
      (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l _ => likely l)
  -- Wait for a tuple in the product of the sets `C l`, and then convert its sample.
  have wait := makes_cond (G := G) (good := good) (source := sample (model.tuple k X) P)
    (passes := fun p => ∀ l, C l (p.1 l)) (Q := (card B * J) ^ k) (fun x => by
      rw [sample, pr_joint_fst _ _ fun a : Fin k → X => ∀ l, C l (a l), ← div_le_iff₀' (by positivity)]
      simpa only [Nat.cast_pow, Nat.cast_mul, one_div_pow] using often) short tries
  have convert := (HasProbCirc.table (G := G) fun p : (Fin k → X) × F2 =>
    (hp.redraw p.2).map (fun l : hp.set => (e.symm (p.1 l)).2, ·)).mono (table_size short shorter)
  refine ((wait.bind convert).congr fun x hx => ?_).mono ?_ le_rfl
  · have position (l : Fin k) : (unif X).cond (C l) = ((unif (Str u)).cond (· ∈ allowed l)).map fun v => e (place l, v) :=
      cond_inBlock e _ _ (lt_of_lt_of_le (by positivity) (wide l))
    have kept (l : hp.set) : (unif X).cond (C l) = (unif (Str u)).map fun v => e (place l, v) := by
      rw [position, Law.cond_eq_self fun v _ => by simp [allowed]]
    have parity := hp.sample_redraw (fun l => (unif X).cond (C l)) (x := x) fun l hl => by
      rw [position, show allowed l = I (place l) from ite_eq_right hl]
      exact balanced x hx (place l)
    rw [sample, joint_cond_fst (E := fun a : Fin k → X => ∀ l, C l (a l)) _ (lt_of_lt_of_le (by positivity) often),
      tuple_cond disjoint model fun l => lt_of_lt_of_le (by positivity) (likely l)]
    refine (congrArg (·.map fun p => (fun l => (e.symm (p.1 l)).2, p.2)) parity).trans ?_
    simp only [kept, Law.pi_map, ← unif_pi, Law.map_bind, Law.bind_map, Law.map_map, Equiv.symm_apply_apply, paritySample]
  · have := Nat.pow_le_pow_right (Nat.two_pow_pos τ) (show 2 ≤ 3 by decide)
    omega

end NoisyXor.Parities
