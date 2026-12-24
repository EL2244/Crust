import Verifier.ProofLayers.LastLayerRounds
import KeccakJunctionFront
/-! TerminalVerifier.middle: lags, the layer's rounds (given), field map, ring = tr.bind (.. FG.fin). -/
open Finset Module
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers FieldLiftQuotients
open UniformProbability (Pr Pr_mono Pr_false)
theorem Ref.lags {α β I : Type} {e0 c} {H : I → Prop} {p : I → M β} {t : Pt α} {R} (h : Ref e0 c H p t R) : ∀ n, Ref e0 c H (fun i => lags n >>= fun _ => p i) t R
  | 0 => h
  | n + 1 => by simp only [TerminalVerifier.lags, bind_assoc]; exact .lag (h.lags n)
variable (fs K : GF) [Fact (fs.ok = true)] [Fact (K.ok = true)]
/-- error of the field map: 1/|K| if K is the smaller field (map drawn), else 0 (map X^i ↦ X^i) -/
noncomputable def εm : ℚ := if K.s < fs.s then 1 / Fintype.card K.K else 0
noncomputable def Θm (c : fs.K →ₗ[Z2] K.K) : fs.K →ₗ[Z2] K.K := if K.s < fs.s then c else (bas _ _).constr Z2 fun i => K.x ^ i.1
theorem Θm_ok (e) (h : e ≠ 0) : Pr (fun c => Θm fs K c e = 0) ≤ εm fs K := by
  unfold Θm εm; split
  · exact Pr_map h 0
  · refine (Pr_false fun _ z => h ?_).le
    have := Fintype.linearIndependent_iff.1 ((bas K.s K.low.toBitVec.getLsbD).linearIndependent.comp _ (Fin.castLE_injective (show fs.s ≤ K.s by omega))) (fun i => (bas fs.s _).repr e i)
      (by simpa [Basis.constr_apply_fintype, bas_eq] using z)
    exact (bas _ _).repr.map_eq_zero_iff.1 (Finsupp.ext this)
variable {fs K} {P' U G E I : Type} [Fintype P'] [DecidableEq P'] [Fintype G] {ua : List ℕ} {e0 : ℚ} {c : Ch} {C : Circ}
theorem middle_ref (Γ : FG fs.K P' U (Fin K.s) G E I ua) (ix : P' → ℕ) (L : Last e0 c K) {hs ra} (h : Steps 1 K.s hs) (e : hs = steps ra 1 64 0 K.s)
    (h9 : ∀ s ∈ hs, s.1 ≤ 9999) {tr} (go : Ref e0 c (fun _ : Unit => True) (fun _ => C.go fs K) tr fun _ md o => ∃ s, o = some s ∧ md.T0.size = 0 ∧ fs.i md.v.c = s.2.2 ∧
      ∀ (ph : Map) yw (T : fs.K →+ K.K), (∀ a, K.i (ph a) = T (fs.i a)) → fs.i (md.sym ph yw).2 = 0 ∧
        ∀ x, K.i ((md.sym ph yw).1.getD (ix x) 0) = ∑ u : Fin K.s, K.i K.bs[u.1]! * T (∑ i, ∑ g with Γ.cell i g = some (x, u), s.1 i * s.2.1 g)) :
    Ref e0 c (fun _ : Unit => True) (fun _ => middle C fs K ra) (tr.bind fun o => o.elim (ret (False, 0, 0)) (Γ.fin (K.fb hs h) (εm fs K) (Θm fs K)))
      fun _ u s => s.1 ∧ K.i u.2.2.c = s.2.2 ∧ ∀ x, K.i (u.2.1.getD (ix x) 0) = s.2.1 x := by
  refine .lags (.bind go fun o => ?_) _
  obtain _ | s := o
  · exact .dead fun _ _ _ _ _ x _ => by simp at x
  set HH : Unit × Mid → Prop := fun j => True ∧ _
  have k : ∀ (T : Array F) (θ : fs.K →ₗ[Z2] K.K), T.size = fs.s → (∀ j < fs.s, K.i T[j]! = θ (fs.x ^ j)) → Ref e0 c HH (fun j : Unit × Mid => ring K ra j.2 T)
      ((TerminalLayers.desc (K.fb hs h).fr hs (θ s.2.2)).bind fun o => ret (True, (K.fb hs h).sw 0 (fun p u => θ (∑ i, ∑ g with Γ.cell i g = some (p, u), s.1 i * s.2.1 g)) o.1, o.2))
      fun _ u s => s.1 ∧ K.i u.2.2.c = s.2.2 ∧ ∀ x, K.i (u.2.1.getD (ix x) 0) = s.2.1 x := fun T θ a b => by
    have m := GF.map_lin GF.i_zero GF.i_add θ.toAddMonoidHom a b
    refine .bind (frobenius_ref L (K.fb hs h) rfl e h9 fun j x => ?_) fun o => .ret fun j x => ?_
    · obtain ⟨-, _, ⟨⟩, x, y, -⟩ := x
      simp [x, m, y]
    obtain ⟨⟨-, _, ⟨⟩, -, -, x⟩, y, z⟩ := x
    have := x _ j.2.2.2 ((AddMonoidHom.mk' ((K.fb hs h).ph o.1) fun a b => by simp [FB.ph, mul_add, sum_add_distrib]).comp θ.toAddMonoidHom)
      (GF.map_lin GF.i_zero GF.i_add _ (im := T.map (Map.build j.2.1)) (by simpa) fun u l => by rw [map_get _ _ (by omega), y, b u l]; rfl)
    exact ⟨trivial, by simp [m, this.1, z], fun p => (this.2 p).trans (by simp [FB.sw, -map_sum]; rfl)⟩
  have z := GF.sz (f := fs)
  unfold Option.elim FG.fin εm Θm
  by_cases l : K.s < fs.s <;> simp only [l, ite_true, ite_false]
  · rw [← Nat.cast_one (R := ℚ)]
    refine .draw L (by omega) ((bas _ _).constr Z2).toEquiv fun y => k _ _ (cns_size ..) fun j e => ?_
    rw [← show bas _ _ ⟨j, e⟩ = fs.x ^ j from bas_eq _, LinearEquiv.coe_toEquiv, Basis.constr_basis]
  · exact .free () 0 (k _ _ (by simp) fun j e => by
      rw [← show bas _ _ ⟨j, e⟩ = fs.x ^ j from bas_eq _, Basis.constr_basis, ← GF.i_pow2 (by omega)]; simp [e])
end TerminalVerifier
#print axioms TerminalVerifier.middle_ref
