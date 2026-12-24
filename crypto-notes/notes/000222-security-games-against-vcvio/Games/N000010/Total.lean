import Frm.GameSecEx
import Frm.InvCurve
import Frm.InvPin
import Frm.UovRank
import Games.N000010.Cma
/-! The premises and the error term of `Cma.lean` and `Cca.lean`, for schemes of note 000010 whose coins do not stop the run, or do so only
under few keys. -/
open Games.Rational Frm Comp
namespace Games.N000010
attribute [local instance 5000] Classical.propDecidable

/-- The note's own premise. -/
theorem total_of_tot {Q A α : Type} {T : Prog Q A α} {p} (h : Tot any anyA T p) : Total T := by
  induction T with
  | ret a => trivial
  | ask q k ih => exact fun a => ih a (h.2 a trivial)
  | coin d k ih => exact ⟨h.1, fun b s => ih b (h.2 b s)⟩

/-- ElGamal with a test of validity, under the premises of `elgamal_secret`. -/
theorem elgamal_total {K G Pr HX HY : Type} [Lean.Grind.CommRing K] [Mod K G] {u : List K} (hu : u ≠ []) (gen g valid)
    (pf : G → K → G → Prog HX HY Pr) (hp : ∀ p r μ, Tot any anyA (pf p r μ) fun _ => True) :
    (∀ p m, Total (Sec.egEnc u g pf p m)) ∧ ∀ k c, Total ((Ev.elgamal (HX := HX) (HY := HY) (Pr := Pr) (K := K) gen g valid).alg.eval k c) :=
  ⟨fun _ _ => ⟨Skel.Dist.mass_unif hu, fun _ _ => (total_of_tot (hp ..)).bind fun _ => trivial⟩,
    fun _ _ => (total_of_tot (tot_hp _)).bind fun _ => trivial⟩

section
variable {Pt Ky Pk In X O Out HX HY : Type} (uY : List HY)

/-- A signer that hashes and then draws, if it always draws under the keys that key generation gives. -/
theorem plain_stops {D : Inv.Cls Ky Pk Unit In X O HX HY} (L : Inv.Plain D Out) {vf} (hv : ∀ p m s, Total (vf p m s))
    (he : ∀ k, D.gen.Supp k → ∀ m y, (L.ev k m y).mass = 1) : (scheme (L.alg (Pt := Pt)) vf).stops uY = 0 := by
  rw [stops_eq]
  exact (Skel.Dist.E_congr_supp fun k s => congrArg ind (@decide_eq_false _ (_) fun n =>
    n ⟨fun m y => ⟨he k s m y, fun _ _ => trivial⟩, hv _⟩)).trans (Skel.Dist.E_zero _)

variable {K F G G₂ GT : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [Mod K G] [Mod K G₂] [Mod K GT] {u : List K} (hu : Inv.All u) (pt : In → HX)
include hu

/-- ECDSA with the nonce drawn until `r ≠ 0` and `s ≠ 0`, at the sizes of P-256 and secp256k1. -/
theorem ecdsa_stops {p q : ℕ} [Lean.Grind.IsCharP K p] (hc : (p, q) ∈ [Inv.p256, Inv.secp256k1]) (E : Inv.Curve F G q) (hl : u.length = p)
    {g : G} (hg : g ≠ 0) (hs : HY → K) :
    (scheme ((Inv.ecdsaStd u g (E.conv K) pt hs).alg (Pt := Pt)) (Inv.ecdsaVf g (E.conv K) pt hs)).stops uY = 0 := by
  have ht := Inv.curve_fibres (hl ▸ List.length_pos_of_mem (hu.mem 0)) E hu.nodup hg
  have b : Inv.slotErr u (2 * Inv.ceilDiv q p) < 1 / 2 ^ 253 := by
    unfold Inv.slotErr; rw [Inv.nz_length hu, hl]; exact (Inv.curve_numbers _ hc).2.2
  refine plain_stops uY _ (by rintro (_ | _) _ _ <;> first | trivial | exact fun _ => trivial) fun k s m y => (Unif.map_mass _ _).trans
    (Skel.Dist.mass_unif fun z => ?_)
  have := Inv.ecdsaStd_accepts (Pt := Pt) u g _ (fun _ : Unit => ()) (fun _ : Unit => hs y) (uY := [()]) hg ht
    (by linarith [show (1 / 2 ^ 253 : ℚ) < 1 / 2 by norm_num]) (by simp) (Inv.nz_ne hu) (Inv.supp_nz s) () []
  rw [Inv.accepts_eq] at this
  simp [Inv.ecdsaStd, z, Skel.Dist.Pr, Skel.Dist.E_unif, Skel.Dist.E_zero] at this

/-- Boneh–Boyen with the randomizer drawn until the denominator is not zero, and, in odd characteristic, until neither is zero. -/
theorem bb_stops (E : Pairing K G G₂ GT) (g₂ : G₂) (g : G) (sc : In → HY → K) :
    (scheme ((Inv.bbStd u g₂ pt g sc).alg (Pt := Pt)) (Inv.bbFullVf E g₂ pt g sc Pt)).stops uY = 0 ∧
      ((1 : K) + 1 ≠ 0 → (scheme ((Inv.bbStar u g₂ pt g sc).alg (Pt := Pt)) (Inv.bbFullVf E g₂ pt g sc Pt)).stops uY = 0) := by
  have v : ∀ p m s, Total (Inv.bbFullVf E g₂ pt g sc Pt p m s) := by rintro (_ | _) _ _ <;> first | trivial | exact fun _ => trivial
  refine ⟨plain_stops uY _ v fun (k : K × K) s m y => mass_bind_supp (Skel.Dist.mass_unif (Inv.again_ne u hu
    (p := fun t => k.1 + t * k.2 + sc m y ≠ 0) (a := -(k.1 + sc m y) * k.2⁻¹) fun e => by have := Inv.std_key u g₂ pt g sc s; grind))
      fun _ _ => E_pure .., fun two => plain_stops uY _ v fun (k : K × K) s m y => mass_bind_supp (Skel.Dist.mass_unif ?_) fun _ _ => E_pure ..⟩
  have := Inv.std_key u g₂ pt g sc s
  have := Lean.Grind.Field.zero_ne_one (α := K)
  obtain ⟨t, h⟩ : ∃ t, t ≠ 0 ∧ k.1 + t * k.2 + sc m y ≠ 0 := by
    by_cases k.1 + 1 * k.2 + sc m y = 0
    exacts [⟨-1, by grind, by grind⟩, ⟨1, by grind, ‹_›⟩]
  exact List.ne_nil_of_mem (a := t) (by simp [Inv.having, Inv.nz, hu.mem, h])
end

/-- The signer with an oil space stops only under a key without a vinegar value of full rank. -/
theorem oil_stops {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Mod K U] [Mod K V] [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J]
    [Mod K Sa] [Mod K Key] (S : Oil K Key Pk Sa Vn U V J) (h : S.Ok) (hs : S.salt.mass = 1) (uY) :
    (scheme (S.alg Pt In) S.vf).stops uY ≤ S.gen.Pr fun k => decide ¬∃ v, S.Full k (S.vin v) := by
  rw [stops_eq]
  simp only [Oil.alg, Skel.Dist.Pr, E_map]
  refine E_mono _ fun k => ?_
  by_cases full : ∃ v, S.Full k (S.vin v)
  · refine (congrArg ind (@decide_eq_false _ (_) fun n => n ⟨fun _ => ⟨hs, fun _ _ t => ⟨Ov.cond_mass full, fun v m =>
      ⟨Ov.cond_mass (Oil.solvable h (Ov.supp_cond m :) t), fun _ _ => trivial⟩⟩⟩, fun _ _ _ => trivial⟩)).trans_le (Skel.ind_nonneg _)
  · exact (Skel.ind_le_one _).trans_eq (congrArg ind (decide_eq_true full)).symm

/-- UOV has such keys at each size, so `cma_eq_euf` does not apply to it. -/
theorem uov_not_total {K Sa Pt In : Type} [Lean.Grind.Field K] [Arith.FinT K] [Mod K Sa] [Nonempty In] {v o m : ℕ}
    (gen : Skel.Dist (Oil.UKey K (v + 1) o (m + 1))) {salt : Skel.Dist Sa} (hs : salt.mass = 1) :
    let S := Oil.uov gen salt; ¬(scheme (S.alg Pt In) S.vf).Total := by
  intro S h
  let k : Oil.UKey K (v + 1) o (m + 1) := Oil.key (fun _ _ => 0) fun _ _ => False
  have e : Ov.cond (fun x => S.Full k (S.vin x)) = unif [] := congrArg unif (List.filter_eq_nil_iff.2 fun x _ z => by
    obtain ⟨y, e⟩ := of_decide_eq_true z fun _ => 1
    have := (Oil.key_A gen salt _ _ x y 0).symm.trans (congrFun e 0)
    rw [show Oil.sum (Fin o) _ = (0 : K) from Arith.lsum_eq_zero fun _ _ => if_neg id] at this
    exact Lean.Grind.Field.zero_ne_one (α := K) (by grind))
  have : salt.mass = salt.E fun _ => 0 := Skel.Dist.E_congr_supp fun s m => by
    have : (Ov.cond fun x => S.Full k (S.vin x)).mass = 1 :=
      ((h.sign (.inr []) (0, 0, 0, k) Classical.ofNonempty).2 s m fun _ => 0).1
    rw [e] at this; exact absurd this (by simp [Skel.Dist.mass, Skel.Dist.E_unif])
  rw [hs, Skel.Dist.E_zero] at this
  exact one_ne_zero this

/-- UOV with uniform keys, for 256 elements, 68 vinegar variables and 44 equations, and for 16 elements, 96 and 64. -/
theorem uov_stops {K Sa Pt In : Type} [Lean.Grind.Field K] [Arith.FinT K] [Mod K Sa] (salt : Skel.Dist Sa) (hs : salt.mass = 1) :
    (Arith.card K = 256 → let S := Oil.uov (Unif.unifT (Oil.UKey K 68 44 44)) salt
      ∀ uY, (scheme (S.alg Pt In) S.vf).stops uY ≤ 1 / 2 ^ 270) ∧
    (Arith.card K = 16 → let S := Oil.uov (Unif.unifT (Oil.UKey K 96 64 64)) salt
      ∀ uY, (scheme (S.alg Pt In) S.vf).stops uY ≤ 1 / 2 ^ 187) := by
  refine ⟨fun c => ?_, fun c => ?_⟩ <;> intro S uY
  · have a := (oil_stops (Pt := Pt) (In := In) S (Oil.uov_ok ..) hs uY).trans (S.none_full 34)
    have b := (Oil.uov_numbers salt 34).1 c le_rfl
    rw [show 270 = 206 + 64 from rfl, pow_add, ← div_div, le_div_iff₀ (by positivity)]
    simp only [S] at a b ⊢; push_cast at b; linarith
  · have a := (oil_stops (Pt := Pt) (In := In) S (Oil.uov_ok ..) hs uY).trans (S.none_full 48)
    have b := (Oil.uov_numbers salt 48).2 c le_rfl
    simp only [S] at a b ⊢; push_cast at b; linarith

end Games.N000010
