import Vrf.Lattice.Proof.Moves.Digits
import Vrf.Lattice.Proof.Bytes.Coef
/-! # What a move adds to a state and to a phase, and Lemma 3 -/
namespace Vrf.Lattice.Moves
open Finset

theorem coef_mod (q : ℤ) (f : R) : coef (· % q) f = f - (q : R) * coef (· / q) f := Digest.Poly.ext fun k => by
  rw [Digest.Poly.sub_apply, Math.Ring.intCast_mul_apply]; exact Int.emod_def ..

/-- If the input of a layer gains γ·(1, s), its phase gains γ·(message + noise) modulo q. -/
theorem phase_gain {r n n' : ℕ} (q : ℕ) (A : Mat r n n') (M e : Blocks r n) (s z : Vec n') (c γ : R) (a i k) :
    (Layer.make q A M e s).phase (c + γ) (z + fun l => γ * s l) a i k ≡
      (Layer.make q A M e s).phase c z a i k + (γ * M a i) k + (γ * e a i) k [ZMOD q] := by
  have : (Layer.make q A M e s).phase c z a i + γ * M a i + γ * e a i - (Layer.make q A M e s).phase (c + γ) (z + fun l => γ * s l) a i =
      ((q : ℤ) : R) * (γ * coef (· / (q : ℤ)) (M a i + e a i - A.app s a i)) := by
    simp only [Layer.phase, Layer.make, coef_mod, Mat.app, Pi.add_apply, mul_add, sum_add_distrib, mul_left_comm _ γ, ← mul_sum]
    ring
  refine Int.modEq_of_dvd ⟨(γ * coef (· / (q : ℤ)) (M a i + e a i - A.app s a i)) k, ?_⟩
  exact (congrFun this k).trans (Math.Ring.intCast_mul_apply ..)

variable {P : Params} (S : Secrets P) (γ : Fin P.T → ℤ) (y : State P)
theorem moved_c : (moved S γ y).1 = y.1 + γ := by
  funext j; simp [moved, move, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
theorem moved_z (hT : P.T ≤ 256) : (moved S γ y).2.1 = y.2.1 + fun i => low γ * S.s0 i := by
  funext i; simp [moved, move, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, low_eq_sum hT, sum_mul, mul_assoc]
theorem moved_m1 (hT : P.T ≤ 256) :
    (moved S γ y).2.2.1 = y.2.2.1 + fun d i => low γ * Fin.snoc (α := fun _ => Vec P.n1) S.e1 S.s1 d i := by
  funext d i; simp [moved, move, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, low_eq_sum hT, sum_mul, mul_assoc]
theorem moved_m2 (hT : P.T ≤ 256) :
    (moved S γ y).2.2.2 = y.2.2.2 + fun d i => low γ * Fin.snoc (α := fun _ => Vec P.n2) S.e2 S.s2 d i := by
  funext d i; simp [moved, move, Prod.snd_sum, Finset.sum_apply, low_eq_sum hT, sum_mul, mul_assoc]

/-- One layer of Stretch under an honest key. -/
theorem layer_moves (M : Masked) {n n' : ℕ} (hM : M.logB * M.ℓ ≤ M.logq) (A : Mat M.ℓ n n') (e : Blocks M.ℓ n) (s : Vec n) (s' z : Vec n')
    (m : Blocks (M.ℓ + 1) n) (c γ : R) :
    result M (m + fun d i => γ * Fin.snoc (α := fun _ => Vec n) e s d i)
        ((Layer.make M.q A (M.message s) e s').phase (c + γ) (z + fun l => γ * s' l)) =
      result M m ((Layer.make M.q A (M.message s) e s').phase c z) + fun i => γ * s i := by
  have := digitsMove M n ((Layer.make M.q A (M.message s) e s').phase c z) _ m
    (m + fun d i => γ * Fin.snoc (α := fun _ => Vec n) e s d i) (fun i => γ * s i) hM (fun d i k => by
      have e1 : M.message (fun i => γ * s i) d i = γ * M.message s d i := by simp only [Masked.message, coef_mul]; ring
      convert (phase_gain M.q A (M.message s) e s' z c γ d i k).sub_right (m d.castSucc i k + (γ * e d i) k) using 1
      · simp only [Pi.add_apply, Fin.snoc_castSucc]; rfl
      · rw [e1]; ring) (by funext i; simp)
  simp only [digits_masked] at this
  exact this

theorem stretch_eq (K : Head P) : y.stretch K =
    result P.L2 y.2.2.2 (K.K2.phase (low y.1) (result P.L1 y.2.2.1 (K.K1.phase (low y.1) y.2.1))) := by
  simp only [State.stretch, stretch, digits_masked, pure_bind]; rfl

theorem stretchMoves : StretchMoves := fun P A S γ y h => by
  have hT := h.T_le
  rw [stretch_eq, stretch_eq, moved_c, moved_z _ _ _ hT, moved_m1 _ _ _ hT, moved_m2 _ _ _ hT, low_add]
  simp only [Head.make]
  rw [layer_moves _ h.digits.1, layer_moves _ h.digits.2.1]
end Vrf.Lattice.Moves
