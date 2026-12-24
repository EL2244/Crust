import Vrf.Lattice.Proof.Secrecy.EnterForms
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Math.UnifHom
import Vrf.Math.Ring
/-! # The laws of the last layer's draws, modulo Q′ and modulo q -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Streams Function Claims Qrom Vrf.Streams Subgaussian
open scoped ENNReal

theorem each_castAdd {α : Type} (p : PMF α) (n m : ℕ) :
    (each (n + m) fun _ => p).map (fun v i => v (.castAdd m i)) = each n fun _ => p := by
  have : each (n + m) (fun _ => p) = (pi fun _ : Fin n ⊕ Fin m => p).map (Equiv.arrowCongr finSumFinEquiv (.refl _)) := by
    ext v; rw [map_equiv_apply, pi_apply, each_apply]; simp [Fintype.prod_sum_type, Fin.prod_univ_add]
  rw [this, pi_sum, ← pi_eq_each]
  refine ext_mean fun φ => ?_
  simp only [mean_map, mean_bind]
  refine mean_congr _ fun y _ => .trans (mean_congr _ fun w _ => congrArg φ (funext fun i => ?_)) (mean_const ..)
  simp
theorem mem_each {α : Type} {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n p).support) (i : Fin n) :
    v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
theorem tern_abs {a : ℤ} (h : a ∈ tern.support) : |a| ≤ 1 := by
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have := v.2; rw [abs_le]; omega
/-- The secrets that the last layer reads. -/
theorem mean_secrets (P : Params) (g : Vec P.n6 → Blocks 1 P.bind → ℝ≥0∞) : mean (idealSecrets P) (fun S => g S.k S.e7) =
    mean (vecLaw tern P.n6) fun k => mean (vecLaw tern P.bind) fun e => g k fun _ => e := by
  simp only [idealSecrets, mean_bind', mean_pure', mean_const]
  refine mean_congr _ fun k _ => ?_
  simp only [blocksLaw, each, mean_bind', mean_pure']
  exact mean_congr _ fun e _ => congrArg _ (funext fun a => by fin_cases a; rfl)
theorem mean_plantMat (P : Params) [NeZero P.q] (g : P.Stream → ℝ≥0∞) : mean (unif P.Stream) g =
    mean (unif (Fin 1 → Fin P.bind → Fin P.n6 → Ring P.q)) fun A => mean (unif P.Stream) fun σ => g (plantMat σ A) := by
  rw [mean_comm]
  refine (congrArg (mean · g) (plant P.stream P.q 1 P.bind P.n6).2.1).symm.trans ?_
  simp only [mean_bind, mean_map]

variable (S : Step6) [NeZero S.P.q]
def downHom : Ring S.Q' →+* Ring S.P.q := Digest.Poly.map (ZMod.castHom (Dvd.intro_left _ rfl) _)
theorem down_eq (a : Ring S.Q') : S.down a = downHom S a := Digest.Poly.ext fun u => ZMod.natCast_val (a u)
theorem down_onto : Surjective S.down := by
  rw [funext (down_eq S)]; exact Vrf.Math.Ring.map_surjective (ZMod.castHom_surjective _)
abbrev Wide := Matrix (Fin S.P.bind) (Fin S.P.n6) (Ring S.Q')
def matOf (M : Wide S) : Fin 1 → Fin S.P.bind → Fin S.P.n6 → Ring S.P.q := fun _ i l => -S.down (M i l)
theorem mean_matOf (g : _ → ℝ≥0∞) : mean (unif (Wide S)) (fun M => g (matOf S M)) = mean (unif _) g := by
  rw [← Vrf.Math.unif_map_hom (G := Wide S) (.mk' (matOf S) fun a b => by funext _ i l; simp [matOf, down_eq, add_comm]) fun A =>
    ⟨fun i l => surjInv (down_onto S) (-A 0 i l), by
      funext a i l; rw [Subsingleton.elim a 0]; simp [matOf, surjInv_eq]⟩, mean_map]; rfl
theorem mean_last (g : _ → ℝ≥0∞) : mean (unif (Fin S.P.bind → Ring S.Q')) (fun u => g fun (_ : Fin 1) => liftVec fun i => S.down (u i)) =
    mean (uniformT S.P.q 1 S.P.bind) g := by
  rw [uniformT, mean_map, ← Vrf.Math.unif_map_hom (G := Fin S.P.bind → Ring S.Q') (.mk' (fun u (_ : Fin 1) i => S.down (u i))
    fun a b => by funext _ i; simp [down_eq]) fun t => ⟨fun i => surjInv (down_onto S) (t 0 i), by
      funext a i; rw [Subsingleton.elim a 0]; simp [surjInv_eq]⟩, mean_map]; rfl
/-- Samples modulo Q′ give an honest t_7. -/
theorem last_honest (M : Wide S) (k : Vec S.P.n6) (e : Vec S.P.bind) :
    (Layer.make S.P.q (liftMat (matOf S M)) 0 (fun _ => e) k).t = last7 S (M, M.mulVec (modq _ k) + modq _ e) := by
  funext a i; refine Digest.Poly.ext fun u => ?_
  let c : R →+* Ring S.P.q := Digest.Poly.map (Int.castRingHom _)
  have lift (b : Ring S.P.q) : c (.of fun u => (b u).val) = b := Digest.Poly.ext fun u => by simp [c]
  have dn (a : R) : downHom S (Digest.Poly.map (Int.castRingHom _) a) = c a := Digest.Poly.ext fun u =>
    map_intCast (ZMod.castHom (Dvd.intro_left _ rfl) (ZMod S.P.q)) (a u)
  have : c (0 + e i - ∑ l, liftMat (matOf S M) a i l * k l) = S.down (M.mulVec (modq _ k) i + modq _ e i) := by
    simp only [map_sub, zero_add, map_sum, map_mul, liftMat, liftVec, lift, matOf, down_eq, Pi.add_apply, map_add, Matrix.mulVec,
      dotProduct, modq, dn, neg_mul, Finset.sum_neg_distrib]
    ring
  show (0 + e i - ∑ l, liftMat (matOf S M) a i l * k l) u % S.P.q = ((S.down _ u).val : ℤ)
  erw [← this, ← ZMod.val_intCast]; rfl
theorem key_modq (big : 2 < S.P.q) {k : Vec S.P.n6} (h : k ∈ (vecLaw tern S.P.n6).support) :
    (fun l => .of fun u => (modq S.Q' k l u).valMinAbs) = k := by
  funext l; refine Digest.Poly.ext fun u => ?_
  have := abs_le.1 (tern_abs (mem_each (mem_each h l) u))
  have b : (2 : ℤ) < S.Q' := by exact_mod_cast big.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
/-- A planted b is read back, since Q is a power of two. -/
theorem input_planted {P : Params} (h : Long P) (σ : P.Stream) (y : Fin P.n6 → Ring P.Q) : inputVec P (plantVec σ y) = liftVec y := by
  refine (plant P.stream P.Q 0 P.n6 0).1.2.1 σ y (Main.rare.2 _ _ _ _ ?_ σ)
  have r : Room P.stream 0 P.Q (256 * P.n6) 3000 := h.1 (0, P.Q, 256 * P.n6) (by simp [uses])
  have b : 2 ^ bits P.Q = P.Q := by
    unfold bits Params.Q; rcases P.logQ with _ | n
    · rfl
    · congr 1; refine le_antisymm (Nat.size_le.2 (by have := Nat.one_le_two_pow (n := n); omega)) (Nat.lt_size.2 (by have := Nat.one_le_two_pow (n := n); omega))
  rw [Room, b, Nat.sub_self] at r
  have := Nat.le_of_mul_le_mul_right (by simpa using r) (Nat.pos_of_ne_zero (NeZero.ne P.Q))
  show _ ≤ room _ _ P.Q
  omega
end Vrf.Lattice.Secrecy
