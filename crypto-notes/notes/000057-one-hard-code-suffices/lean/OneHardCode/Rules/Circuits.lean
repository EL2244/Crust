import OneHardCode.Rules.Near
import Shared.Cryptography.Indist
import Shared.Complexity.Bits.Linear

/-! # AND gates against all gates

The two measures of size differ by a polynomial, and so do the two notions of indistinguishability. -/

namespace OneHardCode
open Complexity Cryptography

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {n S : ℕ} {ε : ℝ}

theorem Affine.isAffine [Bits X] [LinearBits X] [Bits Y] [LinearBits Y] {f : X → Y} (h : Affine f) : IsAffine f := by
  obtain ⟨ℓ, c, h⟩ := h
  rw [funext h]
  exact (IsAffine.of_additive (map_add ℓ)).add (.const c)

/-- Few AND gates give a small circuit. -/
theorem Ands.hasCirc {D : X → F2} (h : Ands D n) : ∀ [Bits X] [LinearBits X], HasCirc D ((2 * n + 1) * (len X + n + 1)) := by
  induction h with
  | of_affine h => exact (Affine.isAffine h).hasCirc.mono (Nat.mul_le_mul (by simp) (by omega))
  | @gate X _ a b g n ha hb _ ih =>
    intro _ _
    refine (((Affine.isAffine ha).hasCirc.mul (Affine.isAffine hb).hasCirc).share ih).mono ?_
    simp only [len_prod, len_F2]
    nlinarith

variable [Bits X] [LinearBits X] [Bits Y] [LinearBits Y] {μ ν : Law X}

/-- Any gate of two inputs costs one AND gate. -/
theorem Ands.of_hasCirc {f : X → Y} (h : HasCirc f S) : Ands f S := by
  obtain ⟨n, le, wires, built, outputs⟩ := h
  have : ∃ (V : Type) (_ : AddCommGroup V) (v : X → V), Ands v n ∧ ∀ w ∈ wires, AffineIn v w := by
    clear le outputs
    induction built with
    | start =>
      refine ⟨X, inferInstance, fun x => x, .of_affine (.refl _), ?_⟩
      rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
      exacts [(AffineIn.refl _).additive (bit i) (LinearBits.bit_add i), .const c]
    | @gate n wires a b op _ ha hb ih =>
      obtain ⟨V, _, v, hv, old⟩ := ih
      obtain ⟨α, c, ea⟩ := old a ha
      obtain ⟨β, d, eb⟩ := old b hb
      have new := AffineIn.refl fun x => (v x, a x * b x)
      refine ⟨V × F2, inferInstance, fun x => (v x, a x * b x), ?_, ?_⟩
      · exact (((Ands.gate (a := (α · + c)) (b := (β · + d)) ⟨α, c, fun _ => rfl⟩ ⟨β, d, fun _ => rfl⟩
          (.affine _ (.refl _))).comp hv).mono (by omega)).congr fun x => by rw [ea, eb]
      rintro w (rfl | hw)
      · have scale (k : F2) {u : X → F2} (h : AffineIn (fun x => (v x, a x * b x)) u) := h.additive (k * ·) (mul_add k)
        refine ((((AffineIn.const (op 0 0)).add (scale (op 1 0 - op 0 0) (new.fst.trans (old a ha)))).add
          (scale (op 0 1 - op 0 0) (new.fst.trans (old b hb)))).add
          (scale (op 1 1 - op 1 0 - op 0 1 + op 0 0) new.snd)).congr fun x => ?_
        rcases F2.eq_zero_or_one (a x) with p | p <;> rcases F2.eq_zero_or_one (b x) with q | q <;> simp only [p, q] <;> ring
      · exact new.fst.trans (old w hw)
  obtain ⟨V, _, v, hv, all⟩ := this
  exact (hv.mono le).of_affineIn (((AffineIn.pi (f := fun x j => bit j (f x)) fun j => all _ (outputs j)).additive
    (bitsEquiv Y).symm (map_add _)).congr fun x => ((bitsEquiv Y).symm_apply_apply (f x)).symm)

/-- From the proof's notion of indistinguishability to that of the statements. -/
theorem Near.indist (h : μ ∼[ε] ν) (S : ℕ) : μ ≈[S, (S + 1) * ε] ν := fun D hD => h S D (.of_hasCirc hD)

/-- And back. Circuits with `M` AND gates or more are covered for a trivial reason. -/
theorem Near.of_indist {M : ℕ} (h : μ ≈[S, ε] ν) (pos : 0 < M) (size : 2 * M * (len X + M) ≤ S) (small : ε ≤ 1 / M) :
    μ ∼[1 / M] ν := fun n D hD => by
  rcases lt_or_ge n M with lt | ge
  · exact (h D (hD.hasCirc.mono ((Nat.mul_le_mul (by omega) (by omega)).trans size))).trans
      (small.trans (le_mul_of_one_le_left (by positivity) (by simp)))
  · refine (close_one μ ν _).trans ?_
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.le_succ_of_le ge

end OneHardCode
