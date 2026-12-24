import NodeHiding.FreeFold
import NodeHiding.FamilyFoldBounds
/-! The fold bounds do not depend on how claims are laid out. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding
variable {K F Z : Type} [Field K] [Field F] {n : ℕ}
theorem foldQ_inj (G : (ℕ → F) → _) (w M π π' c) (e : ℕ)
    (h : ∀ i < e, (foldQ G n w M π c e).1 i = (foldQ G n w M π' c e).1 i) :
    foldQ G n w M π c e = foldQ G n w M π' c e ∧ ∀ i < e, π i = π' i := by
  induction e with
  | zero => exact ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | succ e ih =>
    obtain ⟨a, b⟩ := ih fun i hi => by
      have := h i (by omega)
      simp only [foldQ] at this
      rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at this
    have c' := h e (by omega)
    simp only [foldQ, Function.update_self, a] at c'
    have d := add_left_cancel c'
    exact ⟨by simp only [foldQ, a, d], fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (b i) fun q => q ▸ d⟩

/-- if the combined claim is true, the last assertion holds for all draws -/
theorem fold_valid_free [CharP F 2] {e : ℕ} (R : Fold K F Z n e)
    (h : ∀ μ, (R.cl μ).2 = ∑ p ∈ range (2 ^ n), (R.cl μ).1 p * R.M p) (d) :
    ext n (R.run d).2.1 (R.run d).1 0 * ext n (R.run d).2.1 R.M 0 = (R.run d).2.2.2 := by
  simp only [Fold.run, Fold.on, h]
  generalize R.G _ _ _ = G
  generalize (R.cl _).1 = w
  have k : ∀ e ≤ n, let s := foldQ G n w R.M (nat d.1) (∑ p ∈ range (2 ^ n), w p * R.M p) e
      s.2.2 = St n 1 (fun _ => w) (fun _ => R.M) s.1 e := fun e he => by
    induction e with
    | zero => simp [foldQ, St_zero]
    | succ e ih =>
      have a := ih (by omega)
      simp only [foldQ] at a ⊢
      generalize foldQ G n w R.M (nat d.1) _ e = s at a ⊢
      rw [← hS_y, Function.update_self, hS_cg (y := Function.update s.1 e _) (y' := s.1)
        (fun i hi => Function.update_of_ne hi.ne _ _), a,
        ← hS_01 _ _ _ _ _ (by omega : e < n), quad (hS_deg ..), quad (hS_deg ..), quad (hS_deg ..)]
      generalize hS n 1 (fun _ => w) (fun _ => R.M) s.1 e = h
      generalize G _ _ + nat d.1 e = t
      linear_combination (t * (h.coeff 0 + h.coeff 2)) * two0 (F := F)
  rw [k n le_rfl, St_end, sum_range_one]

variable [Finite K] [Finite F] [Finite Z] (hK : Nat.card K = 2 ^ 64) (hZ : Nat.card Z = 2 ^ 256)
include hK hZ
theorem fold_point_close_free (R : Fold K F Z n 8) : KLle ((unif _).map fun d (i : Fin n) => (R.run d).2.1 i) (unif _) δ := by
  let g := fun κ k (π : Fin n → F) d (i : Fin n) => (R.on (R.G κ k d) π).2.1 i
  have gi : ∀ κ k d, Function.Injective fun π => g κ k π d := fun κ k d π π' h => funext fun i => by
    simpa [nat] using (foldQ_inj _ _ _ (nat π) (nat π') _ _ fun i hi => congrFun h ⟨i, hi⟩).2 i i.2
  have b := leaf_hiding_chi2 (hankel_univ (F := K) (a := 4) (e := 8)) (unif (Fin 8 → K)) R.H'
    (m := (Nat.card (Fin 8 → K) : ℝ)⁻¹) fun s => by simp
  rw [E_map] at b
  have a := (DV.bindR (unif (Fin (4 + 8 - 1) → K)) fun κ _ => DV.bindR (unif (Fin n → F)) fun π _ =>
    DV.bindR (unif (Fin 4 → K)) fun k _ =>
      (DV.of_chi2 (leaf_ac (unif (Fin 8 → K)) R.H' (hankel κ) (R.H'' π + k))).map (g κ k π)).mono
    (le_trans (E_congr _ fun κ => (E_congr _ fun π => E_unif_add (R.H'' π)
      fun v => chi2 (leafLaw (unif _) R.H' (hankel κ) v) (meanLaw _ _)).trans (E_const _ _)).le b)
  refine DV.kl ?_
  convert a using 1
  · refine ext_E fun f => ?_
    simp only [E_map, E_bind, E_unif_prod, leafLaw]
    rw [E_comm]; rfl
  · refine ext_E fun f => ?_
    simp only [E_bind, E_map]
    have e' : ∀ κ k d, ((unif (Fin n → F)).E fun π => f (g κ k π d)) = (unif _).E f :=
      fun κ k d => E_unif_inj (gi κ k d) f
    simp only [E_comm (unif (Fin n → F)) (unif (Fin 4 → K)),
      E_comm (unif (Fin n → F)) (meanLaw (unif (Fin 8 → K)) R.H'), e', E_const]
  · rw [← delta_is hK hZ]; simp [Nat.card_pi, div_eq_mul_inv]

/-- one id and root: x is any function of the point; D serves every fold whose tables satisfy the circuit -/
theorem wi_one_root_free {X W Ω Msg C J : Type} [Fintype J] [Finite Ω] [Nonempty Ω] (hJ : Nat.card J = n0) {a : ℕ}
    (I : IOP X W Ω Msg C J (Fin a → K)) (hI : Hid' I) (h : Hsh X Msg C J K Z a 8) (x : (Fin n → F) → X) :
    ∃ D, ∀ (R : Fold K F Z n 8) (tb : _ → W), let p := fun d (i : Fin n) => (R.run d).2.1 i
      (∀ d, I.R (x (p d)) (tb d)) →
      KLle ((unif _).bind fun d => (unif _).map fun d' => (p d, prec I h (x (p d)) (tb d) d')) D ((n0 + 1) * δ) := by
  obtain ⟨D, hD⟩ := prec_law I h hI
  rw [delta_is hK hZ, hJ] at hD
  refine ⟨(unif _).bind fun p => (D (x p)).map fun r => (p, r), ?_⟩
  intro R tb p v
  refine DV.kl (((fold_point_close_free hK hZ R).dv.chain (e := fun _ => n0 * δ) fun d _ => ?_).mono (le_of_eq (by rw [E_const]; ring)))
  simpa only [Reproofs.map_map] using (hD _ _ (v d)).map fun r => (p d, r)
end NodeHiding.HidingResults
