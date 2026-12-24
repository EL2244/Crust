import StaggeredFlaggedCandidates
import StaggeredLivingVectors

/-! Main step of staggered_bound. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K] {x : ι → F} {v : ι → R → F} {κ a t0 : ℕ}

section Two
variable {A A' β : Type} [AddCommGroup A] [Module F A] [Finite A] [AddCommGroup A'] [Module F A'] [Finite A']
  (W0 : ι → A) (W : ι → A') (O : Finset β) (T : β → Finset ι) (c : β → ℚ) (r0 r : β → ℕ)
open Classical in
variable (x κ) in
/-- weight of the objects killed by γ1 -/
noncomputable def Zf (g : A →ₗ[F] F) : ℚ :=
  ∑ o ∈ O, if KR x κ W0 (T o) (r0 o) g then c o / Fintype.card F ^ r o else 0
open Classical in
variable (x κ) in
def E2 (g : A →ₗ[F] F) (γ : A' →ₗ[F] F) : Prop :=
  (1 : ℚ) ≤ ∑ o ∈ O, if KR x κ W0 (T o) (r0 o) g ∧ KR x κ W (T o) (r o) γ then c o else 0
variable (hc : ∀ o, 0 ≤ c o)
include hc
lemma Zf_nonneg (g) : 0 ≤ Zf x κ W0 O T c r0 r g := sum_nonneg fun o _ => by
  have := hc o; split_ifs <;> positivity
lemma Zf_ex : Ex (Zf x κ W0 O T c r0 r) ≤ ∑ o ∈ O, c o / Fintype.card F ^ (r0 o + r o) := by
  unfold Zf
  rw [Ex_sum]
  refine sum_le_sum fun o _ => ?_
  have := mul_le_mul_of_nonneg_left (Pr_KR (G := F) x κ W0 (T o) (r0 o))
    (show 0 ≤ c o / Fintype.card F ^ r o by have := hc o; positivity)
  rw [Pr_eq_Ex, ← Ex_mul] at this
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this.trans (le_of_eq (by ring))
lemma Pr_E2 (g) : Pr (E2 x κ W0 W O T c r0 r g) ≤ Zf x κ W0 O T c r0 r g := by
  refine (markov O c (fun o _ => hc o) (fun o γ => KR x κ W0 (T o) (r0 o) g ∧ KR x κ W (T o) (r o) γ) one_pos _
    fun _ h => by unfold E2 at h; convert h).trans ?_
  rw [div_one]
  refine sum_le_sum fun o _ => ?_
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left ((Pr_mono fun _ e => e.2).trans (Pr_KR x κ W _ _)) (hc o)).trans
      (mul_one_div _ _).le
  · rw [Pr_false fun _ e => h e.1, mul_zero]
variable {W0 W O T c r0 r} in
lemma E2_of {g γ} {U : Finset (Finset ι)} {k : ℕ} (k0 : 0 < k) (hk : k ≤ U.card) (e : Finset ι → β)
    (he : Function.Injective e) (h : ∀ S ∈ U, e S ∈ O ∧ c (e S) = 1 / k ∧
      KR x κ W0 (T (e S)) (r0 (e S)) g ∧ KR x κ W (T (e S)) (r (e S)) γ) : E2 x κ W0 W O T c r0 r g γ := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := U.map ⟨e, he⟩) (fun o m => by
    obtain ⟨S, a, rfl⟩ := mem_map.1 m; exact (h S a).1) fun o _ _ => by split_ifs; exacts [hc o, le_rfl])
  rw [sum_map]
  refine le_trans ?_ (sum_congr rfl fun S a => (ite_eq_left (h S a).2.2).trans (h S a).2.1).ge
  rw [sum_const, nsmul_eq_mul,
    mul_one_div, one_le_div (by positivity)]
  exact_mod_cast hk
end Two

lemma uu_le {E : Finset ι} (hE : Tr x E) (π : PG F R) : uu x v E.card π ≤ (E \ Ag x v π).card := by
  classical
  have k1 := card_le_card (image_subset_image (f := x) (inter_subset_right (s₁ := E) (s₂ := Ag x v π)))
  rw [card_image_of_injOn (hE.mono inter_subset_left)] at k1
  have := card_sdiff_add_card_inter E (Ag x v π)
  unfold uu
  omega

section Liv
variable {A M : Type} [CommRing A] [Algebra F A] [Finite A] [AddCommGroup M] [Module F M] [Finite M]
  {W0 : ι → A} {Θ Y : A} {Φ : R → A} {W : ι → A × M} {γ : A × M →ₗ[F] F} {z : F[X]}
lemma live_satu (cl : Cl Θ γ) {S : Set (PG F R)} (h : ∀ b ∈ S, Live Θ Φ Y (γ ∘ₗ LinearMap.inl F A M) z b) {c}
    (hc : c ∈ satu (Submodule.span F[X] S)) : Live Θ Φ Y (γ ∘ₗ LinearMap.inl F A M) z c := by
  obtain ⟨f, f0, hf⟩ := hc
  refine Live.sat cl f0 ?_
  generalize f • c = u at hf
  induction hf using Submodule.span_induction with
  | mem b m => exact h b m
  | zero => exact ⟨zero_mem _, by simp [Np, cm]⟩
  | add _ _ _ _ p q => exact p.add q
  | smul t _ _ p => exact p.smul t

variable (x κ t0 Θ Φ Y W) in
/-- c lives with a z that agrees on a set of rank in [ρ1, t0) -/
def LU (ρ1 : ℕ) (c : PG F R) (γ : A × M →ₗ[F] F) : Prop := c.1 ≠ 0 ∧ ∃ z ∈ degreeLT F κ, ∃ T ρ, ρ1 ≤ ρ ∧ ρ < t0 ∧
  ρ ≤ finrank F (I x κ W T) ∧ Live Θ Φ Y (γ ∘ₗ LinearMap.inl F A M) z c ∧ ∀ s ∈ T, z.eval (x s) = γ (W s)
lemma agree_kill {T} (z1 : z ∈ degreeLT F κ) (z3 : ∀ s ∈ T, z.eval (x s) = γ (W s)) : ∀ b ∈ I x κ W T, γ b = 0 :=
  chk_kill (z := fun t : Fin κ => z.coeff t) fun s hs => by
    rw [Chk, ← z3 s hs]
    conv_rhs => rw [eval_eq_sum_degreeLTEquiv z1]
    exact sum_congr rfl fun t _ => mul_comm _ _
lemma Pr_LU (ρ1 c) : Pr (LU x κ t0 Θ Y Φ W ρ1 c) ≤ tailB (Fintype.card ι) t0 ρ1 (Fintype.card F) := by
  have : Module.Finite F (A × M) := Module.Finite.of_finite
  obtain ⟨D, hD⟩ : ∃ D, D = DU x κ W (Np Φ Y c /ₘ (X - C Θ)) c.1 := ⟨_, rfl⟩
  refine (union ((Ico ρ1 t0).sigma fun ρ => (range (ρ + 1)).sigma fun u => powersetCard u (univ : Finset ι))
    (fun j (γ : _ →ₗ[F] F) => j.1 ≤ finrank F (D j.2.2).dualCoannihilator ∧ ∀ b ∈ (D j.2.2).dualCoannihilator, γ b = 0)
    (fun j => 1 / (Fintype.card F : ℚ) ^ j.1) (fun j _ => by
      by_cases h : j.1 ≤ finrank F (D j.2.2).dualCoannihilator
      · exact (Pr_mono fun _ h => h.2).trans (Pr_kill _ h)
      · rw [Pr_false fun _ e => h e.1]; positivity) _ ?_).trans ?_
  · rintro γ ⟨c1, z, z1, T, ρ, r1, r2, r3, l, z3⟩
    have fr := fun U => Subspace.finrank_add_finrank_dualCoannihilator_eq (D U)
    have := Submodule.finrank_mono (show I x κ W T ≤ (D T).dualCoannihilator from fun a ha =>
      (Submodule.mem_dualCoannihilator _).2 fun g hg => by
        rw [hD] at hg; obtain ⟨z, z1, -, z3⟩ := hg; exact agree_kill z1 z3 a ha)
    obtain ⟨U, u1, u2, u3⟩ := cut_few (T := T) D
      (by rw [hD]; exact fun s U g ⟨z, a, b, c⟩ => ⟨z, a, b, fun t h => c t (mem_insert_of_mem h)⟩)
      (by
        rw [hD]
        intro U h g hg
        obtain ⟨z, a, b, -⟩ := id hg
        refine ⟨z, a, b, fun s hs => ?_⟩
        obtain ⟨z', -, b', d⟩ := h s hs hg
        rw [mul_right_cancel₀ c1 (b.symm.trans b')]; exact d s (mem_insert_self _ _)) ρ
      (by have := fr T; rw [Subspace.dual_finrank_eq]; omega)
    rw [Subspace.dual_finrank_eq] at u3
    exact ⟨⟨ρ, U.card, U⟩, by simp; omega, by have := fr U; dsimp only; omega, fun b hb =>
      (Submodule.mem_dualCoannihilator _).1 hb γ (by rw [hD]; exact ⟨z, z1, l.2, fun s h => z3 s (u1 h)⟩)⟩
  · rw [sum_sigma, tailB]
    refine le_of_eq (sum_congr rfl fun ρ _ => ?_)
    simp [div_eq_mul_inv]

variable (hWm : ∀ s, W0 s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y)
  (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) (hW : ∀ s, W s = (W0 s, 0))
include hWm hU hW
lemma live_of {T m} (hT : Tr x T) (hc : T.card = κ + m) (z1 : z ∈ degreeLT F κ)
    (z2 : ∀ s ∈ T, z.eval (x s) = γ (W s)) {b} (h : b ∈ Lv x v κ T (KD0 F Θ Φ Y) m) :
    Live Θ Φ Y (γ ∘ₗ LinearMap.inl F A M) z b := by
  obtain ⟨z', a1, a2, a3⟩ := DU_mem hWm hU hW hT hc h.2 one_ne_zero
    (by rw [one_smul]; exact Submodule.subset_span h) γ z1 z2
  obtain rfl : z' = z := sub_eq_zero.1 (eq_zero_of_degree_lt_of_eval_index_eq_zero T hT
    ((mem_degreeLT.1 (sub_mem a1 z1)).trans_le (by exact_mod_cast (by omega : κ ≤ T.card)))
    fun s h => by rw [eval_sub, a3 s h, z2 s h, sub_self])
  exact ⟨h.2, a2⟩
lemma codim' {T m} (hT : Tr x T) (hc : T.card = κ + m) :
    dl x v κ T (KD0 F Θ Φ Y) m + finrank F (I x κ W T) ≤ m := by
  obtain ⟨_, t⟩ := Vs_top (v := v) hT hc.ge
  let f := LinearMap.inl F A M ∘ₗ LinearMap.mulLeft F (-Ring.inverse (aeval Θ (Z x T))) ∘ₗ DlL (F := F) Θ Φ Y
  have r := rank_null f (Vs x v κ T m)
  have a := Submodule.finrank_mono (show I x κ W T ≤ (Vs x v κ T m).map f by
    rintro _ ⟨l, h, rfl⟩
    exact ⟨_, pg_Vs hc h, ((Fintype.linearCombination_apply _ _ _).trans (W_sum hWm hU hW h)).symm⟩)
  have b := Submodule.finrank_mono (show Lv x v κ T (KD0 F Θ Φ Y) m ≤ Vs x v κ T m ⊓ LinearMap.ker f from
    fun a h => ⟨h.1, by
      have : DlL Θ Φ Y a = 0 := h.2
      simp [f, this]⟩)
  unfold dl; omega
omit hWm hU hW in
lemma pg_ne {E l} (hE : Tr x E) (l1 : l ∈ dual x κ E) (l2 : l ≠ 0) : (pg x v E l).1 ≠ 0 := fun e => by
  obtain ⟨s, hs⟩ := Function.ne_iff.1 l2
  have sE : s ∈ E := by_contra fun n => hs (l1.1 s n)
  have := P_eval (x := x) sE l
  rw [show P x E l = 0 from e, eval_zero] at this
  exact mul_ne_zero hs (Z_ne hE sE) this.symm

variable (x v κ a t0 W γ z) in
omit hWm hU hW in
def Alive (π : PG F R) : Prop := Red π ∧ ∃ E, Tr x E ∧ E.card = a ∧ (∀ s ∈ E, z.eval (x s) = γ (W s)) ∧
  finrank F (I x κ W E) < t0 ∧ Ker x v κ W E π ∧ nrm κ π + (E \ Ag x v π).card ≤ finrank F (I x κ W E)
lemma Alive.live (cl : Cl Θ γ) (ha : κ + t0 ≤ a) (z1 : z ∈ degreeLT F κ) {π} (h : Alive x v κ a t0 W γ z π) :
    Live Θ Φ Y (γ ∘ₗ LinearMap.inl F A M) z π := by
  obtain ⟨-, E, e1, e2, e3, -, ⟨⟨l, l1, l2, l3⟩, k⟩, -⟩ := h
  have hc : E.card = κ + (a - κ) := by omega
  refine live_satu cl (fun b h => live_of hWm hU hW e1 hc z1 e3 h) ⟨_, pg_ne (v := v) e1 l1 l2, ?_⟩
  rw [show (pg x v E l).1 • π = π.1 • pg x v E l from Prod.ext (mul_comm _ _) (funext fun i => by
    have : _ - _ = _ := congrFun (k l l1 l3) i
    show _ * π.2 i = _ * (pg x v E l).2 i
    simp only [Pi.zero_apply] at this
    linear_combination this)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨pg_Vs hc l1, (ker_iff hWm hU hW l1).1 l3⟩)
lemma Alive.deg (ha : κ + t0 ≤ a) {π} (h : Alive x v κ a t0 W γ z π) {ω P} (H : IsPl κ ω P) (m : π ∈ P)
    (k : P ≤ KD0 F Θ Φ Y) : nrm κ π ≤ ω := by
  obtain ⟨r, E, e1, e2, -, e4, e5, e6⟩ := h
  have := card_sdiff_add_card_inter E (Ag x v π)
  have t := e1.mono (inter_subset_left (s₂ := Ag x v π))
  have hc : (E ∩ Ag x v π).card = κ + ((E ∩ Ag x v π).card - κ) := by omega
  refine plane_norm_le H m r t inter_subset_right hc (by omega) fun b b1 b2 => ?_
  obtain ⟨l, l1, rfl⟩ := (pg_onto t hc).2 b b2
  have := e5.2 l (dual_mono inter_subset_left l1) ((ker_iff hWm hU hW l1).2 (k b1))
  rw [pg_sub inter_subset_left l1] at this
  refine funext fun i => mul_left_cancel₀ (Z_monic (x := x) (S := E \ (E ∩ Ag x v π))).ne_zero ?_
  have := congrFun this i
  simp only [cross, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  linear_combination this
lemma Live.ag {π} (h : Live Θ Φ Y (γ ∘ₗ LinearMap.inl F A M) z π) (r : Red π) {s} (hs : s ∈ Ag x v π) :
    z.eval (x s) = γ (W s) := by
  obtain ⟨G, p, q⟩ := live_iff.1 h
  have e : G.eval (algebraMap F A (x s)) = π.1.eval (x s) • W0 s := (hU (x s)).mul_left_cancel (by
    have := congrArg (eval (algebraMap F A (x s))) p
    rw [eval_mul, eval_sub, eval_X, eval_C] at this
    rw [this, mul_smul_comm, mul_comm, hWm]
    simp [Np, eval_finsetSum, aeval_algebraMap_apply_eq_algebraMap_eval, ← mem_Ag.1 hs, Algebra.smul_def, mul_sub, mul_sum, mul_comm, mul_left_comm])
  have := congrArg (eval (x s)) q
  rw [cm_eval, e, map_smul, eval_mul, smul_eq_mul, mul_comm] at this
  rw [hW, ← mul_right_cancel₀ (fit_p r hs) this]; rfl
/-- all of Xc lives and one member is alive -/
lemma Pr_LX {Xc : PG F R → Prop} {wX : ℚ} (hX : 0 ≤ wX)
    (h : ∀ π, Xc π → wt (Fintype.card ι) (Fintype.card F) t0 (nrm κ π) (uu x v a π) ≤ wX) :
    Pr (fun γ : A × M →ₗ[F] F => ∃ z ∈ degreeLT F κ, ∃ π, Xc π ∧ Alive x v κ a t0 W γ z π ∧
      ∀ c, Xc c → Live Θ Φ Y (γ ∘ₗ LinearMap.inl F A M) z c) ≤ t0 * wX := by
  have : Module.Finite F (A × M) := Module.Finite.of_finite
  let D := fun U => (⨅ c : Subtype Xc, DU x κ W (Np Φ Y c.1 /ₘ (X - C Θ)) c.1.1 U).dualCoannihilator
  refine (union ((range t0).sigma fun u => powersetCard u (univ : Finset ι))
    (fun j (γ : _ →ₗ[F] F) => (∃ ρ ≤ finrank F (D j.2), 1 / (Fintype.card F : ℚ) ^ ρ ≤ wX / (Fintype.card ι).choose j.1) ∧
      ∀ b ∈ D j.2, γ b = 0) (fun j => wX / (Fintype.card ι).choose j.1) (fun j _ => ?_) _ ?_).trans ?_
  · by_cases c : ∃ ρ ≤ finrank F (D j.2), 1 / (Fintype.card F : ℚ) ^ ρ ≤ wX / (Fintype.card ι).choose j.1
    · obtain ⟨ρ, a, b⟩ := c
      exact ((Pr_mono fun _ h => h.2).trans (Pr_kill _ a)).trans b
    · rw [Pr_false fun _ e => c e.1]; positivity
  · rintro γ ⟨z, z1, π, p, ⟨r, E, e1, e2, e3, e4, -, e6⟩, l⟩
    have u := uu_le (v := v) e1 π
    rw [e2] at u
    refine ⟨⟨(E \ Ag x v π).card, E \ Ag x v π⟩, mem_sigma.2 ⟨mem_range.2 (by dsimp only; omega), mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩,
      ⟨_, e6.trans (Submodule.finrank_mono fun b hb => (Submodule.mem_dualCoannihilator _).2 fun g hg => ?_), ?_⟩,
      fun b hb => (Submodule.mem_dualCoannihilator _).1 hb γ ((Submodule.mem_iInf _).2 fun c =>
        ⟨z, z1, (l c c.2).2, fun s k => e3 s (mem_sdiff.1 k).1⟩)⟩
    · obtain ⟨z', a1, a2, a3⟩ := (Submodule.mem_iInf _).1 hg ⟨π, p⟩
      refine agree_kill a1 (fun s k => ?_) b hb
      by_cases c : s ∈ Ag x v π
      exacts [Live.ag hWm hU hW ⟨(l π p).1, a2⟩ r c, a3 s (mem_sdiff.2 ⟨k, c⟩)]
    · rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (card_le_univ _)), one_div_mul_eq_div]
      exact (single_le_sum (f := fun u => ((Fintype.card ι).choose u : ℚ) / (Fintype.card F : ℚ) ^ (nrm κ π + u))
        (fun _ _ => by positivity) (mem_Ico.2 ⟨u, by omega⟩)).trans (h π p)
  · rw [sum_sigma]
    refine (sum_le_card_nsmul _ _ wX fun u _ => ?_).trans (by simp)
    dsimp only
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_comm]
    by_cases c : ((Fintype.card ι).choose u : ℚ) = 0
    · rwa [c, mul_zero]
    · exact (div_mul_cancel₀ _ c).le
end Liv

lemma I_canon {A : Type} [AddCommGroup A] [Module F A] [Finite A] {W : ι → A} {E U S : Finset ι} (c3 : E \ U ⊆ S)
    (c6 : I x κ W (S ∪ U) = I x κ W E) : (E \ S).card ≤ U.card ∧ I x κ W (S ∪ E \ S) = I x κ W E :=
  have u : E \ S ⊆ U := fun s h => by_contra fun n => (mem_sdiff.1 h).2 (c3 (mem_sdiff.2 ⟨(mem_sdiff.1 h).1, n⟩))
  ⟨card_le_card u, le_antisymm (c6 ▸ I_mono' x κ W (union_subset_union_right u))
    (I_mono' x κ W (by rw [union_sdiff_self_eq_union]; exact subset_union_right))⟩

lemma Pr_cl {D : ℕ} (hK : finrank F K = D) {ξ : J → K} (hS : Sep F ξ D) :
    Pr (fun γ : (J → K) × Unit →ₗ[F] F => ¬ Cl ξ γ) ≤ Fintype.card J / (Fintype.card F : ℚ) ^ D := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  let f : J → K →ₗ[F] (J → K) × Unit := fun j => LinearMap.inl F _ _ ∘ₗ LinearMap.single F (fun _ : J => K) j
  refine (union univ (fun j (γ : _ →ₗ[F] F) => ∀ a ∈ LinearMap.range (f j), γ a = 0) _
    (fun j _ => Pr_kill (ρ := D) _ (by
      rw [LinearMap.finrank_range_of_inj fun a b e => by simpa [f] using e, hK])) _ fun γ h => ?_).trans
    (by simp [div_eq_mul_inv])
  simp only [Cl, not_forall] at h
  obtain ⟨Y, h1, h2, h3⟩ := h
  obtain ⟨b, b1, b2⟩ := (Submodule.ne_bot_iff _).1 h3
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b2
  refine ⟨j, mem_univ _, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨p, hp⟩ := sep_surj hS hK (Pi.single j (t / b j))
  have st : ∀ p : F[X], aeval ξ p * b ∈ Y := fun p => by
    induction p using Polynomial.induction_on with
    | C c => rw [aeval_C, ← Algebra.smul_def]; exact Y.smul_mem c b1
    | add p q a b => rw [map_add, add_mul]; exact add_mem a b
    | monomial n c a => rw [pow_succ', mul_left_comm, map_mul, aeval_X, mul_assoc]; exact h1 _ a
  refine h2 _ (show Pi.single j t ∈ Y from ?_)
  convert st p using 1
  funext i
  rw [Pi.mul_apply, Fold.aeval_pi', hp]
  by_cases c : i = j
  · subst c; simp [div_mul_cancel₀ _ hj]
  · simp [c]

set_option maxHeartbeats 1600000 in
theorem staggered_bound_base {Ω : Type} [Fintype Ω] (ξ : Ω → J → K) (φ : Ω → J → R → K) {D D' δm ρ1 om : ℕ} (σ0 t' : ℕ)
    {e0 mu ε β εH βH wX εB βB : ℚ} {Em : ℕ → ℚ → ℚ} {La w sB : ℕ → ℕ → ℚ} {Lx : ℕ → ℕ → ℕ → ℚ} {p : ℕ → ℚ}
    {low : ℕ → ℕ → Bool} {xx : ℕ → ℕ → ℕ → ℕ}
    (H : SGen F ξ φ D δm e0 Em) (hδ : t0 ≤ δm) (hK : finrank F K = D) (hD : 2 ≤ D) (hD' : 2 ≤ D')
    (ha : κ + t0 ≤ a) (hmu : 0 < mu) (hε : 0 < ε) (hβ : 0 < β) (hX : 0 ≤ wX)
    (hw : ∀ σ u, wt (Fintype.card ι) (Fintype.card F) t0 σ u ≤ w σ u) (p0 : ∀ ω, 0 ≤ p ω)
    (L0 : ∀ k σ u, 0 ≤ Lx k σ u) (hLa : ClassBound x v κ a t0 La) (hLx : ClassX x v κ a t0 Lx)
    (hom : ∀ σ u σ' u', low σ u → low σ' u' → κ + σ + σ' < om)
    (hx : ∀ ω σ u, 0 < xx ω σ u → xx ω σ u + 2 * ω + u ≤ a)
    (hp : ∀ ω P π, IsPl κ ω P → π ∈ P → π ∈ Cand x v κ a t0 →
      Pr (fun o : Ω × ((J → K) →ₗ[F] F) => KP κ P (ξ o.1) (φ o.1) o.2) ≤ p ω)
    (s0 : ∀ ρ ρ', 0 ≤ sB ρ ρ')
    (hB : ∀ ρ ρ' (T T' : Finset ι), ρ < t0 → ρ' < t0 → Tr x T → Tr x T' → T.card = κ + (ρ + 2) →
      T'.card = κ + (ρ' + 2) → Pr (fun ω => EvB x v κ T (ρ + 1) T' (ρ' + 1) ρ ρ' (ξ ω) (φ ω)) ≤ sB ρ ρ')
    (hH : HighSpec x v κ a t0 ξ φ low εH βH wX) (hF : FullSpec x v κ a t0 ξ φ ρ1 t' εB βB) :
    PinST ξ φ x v κ a D' σ0 t'
      (e0 + (splS (Fintype.card F) (Fintype.card ι) κ a (min ρ1 t0) (Fintype.card F ^ 2) Em / β +
        (sumI (Fintype.card F) (Fintype.card ι) κ a t0 ρ1 sB / β ^ 2 + (εH + (εB +
          sumP (Fintype.card ι) κ a t0 om low xx La Lx w p mu / ε)))))
      (epsG1 (Fintype.card F) (Fintype.card ι) κ a t0 ρ1 (Fintype.card J) D mu ε β βH βB wX)
      (epsG2 (Fintype.card F) (Fintype.card ι) t0 D' σ0 mu wX) := by
  classical
  have hQ : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have : Module.Finite F K := Module.Finite.of_finite
  have mC : ∀ π, π ∈ Cand x v κ a t0 ↔ _ := fun π => mem_Cand x v κ a t0 (π := π)
  obtain ⟨bI, pI, hI⟩ := items x v κ a t0 ξ φ ρ1 s0 hβ hB
  obtain ⟨bH, pH, hH⟩ := hH
  obtain ⟨bF, pF, hF⟩ := hF
  obtain ⟨bU, pU, hU'⟩ := ups _ hmu (fun σ u => (wt_nonneg _ (by positivity) _ _ _).trans (hw σ u)) p0 L0 hLa hLx
    hom hx hp
  let JS := (range (min ρ1 t0)).sigma fun ρ => powersetCard (κ + ρ) (univ : Finset ι)
  let cS' : (Σ _ : ℕ, Finset ι) → ℚ := fun j => 1 / ((a - j.1).choose κ : ℚ)
  refine ⟨fun ω => ¬ Sep F (ξ ω) D ∨ (β ≤ ∑ j ∈ JS, if Spl x v κ ξ φ j.2 ω then
      cS' j / (Fintype.card F : ℚ) ^ (j.1 + j.1) else 0) ∨ bI ω ∨ bH ω ∨ bF ω ∨ ε ≤ Pr fun g => bU (ω, g),
    Pr_or H.sep (Pr_or ?_ (Pr_or pI (Pr_or pH (Pr_or pF ?_)))), fun ω hω y0 => ?_⟩
  · refine (markov JS (fun j => cS' j / (Fintype.card F : ℚ) ^ (j.1 + j.1)) (fun _ _ => by positivity)
      (fun j ω => Spl x v κ ξ φ j.2 ω) hβ _ fun ω h => h).trans (div_le_div_of_nonneg_right ?_ hβ.le)
    rw [sum_sigma, splS]
    refine sum_le_sum fun ρ hρ => (sum_le_card_nsmul _ _ _ fun S hS => mul_le_mul_of_nonneg_left
      (Pr_Spl x v κ ξ φ H (ρ := ρ) (by have := mem_range.1 hρ; omega) (mem_powersetCard.1 hS).2)
      (a := 1 / ((a - ρ).choose κ : ℚ) / (Fintype.card F : ℚ) ^ (ρ + ρ)) (by positivity)).trans (le_of_eq ?_)
    rw [card_powersetCard, card_univ, nsmul_eq_mul]; ring
  · refine (markovE _ (fun _ => Pr_nonneg _) hε).trans (div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) pU) hε.le)
    simp only [Pr_eq_Ex, Ex_prod]
  simp only [not_or, not_le, not_not] at hω
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hω
  have U1 := sep_unit b1 hD
  let Φ : R → J → K := fun i j => φ ω j i
  let W0 : ι → (J → K) × Unit := fun s => (fun j => quo (ξ ω j) (φ ω j) (y0 j) (x s) (v s), 0)
  have hWm0 : ∀ s, (W0 s).1 * (algebraMap F (J → K) (x s) - ξ ω) = ∑ i, v s i • Φ i - y0 := fun s => by
    funext j; simpa [W0, Φ] using quo_mul (U1 j (x s)) (v s)
  have hU0 : ∀ c, IsUnit (algebraMap F (J → K) c - ξ ω) := fun c => Pi.isUnit_iff.2 fun j => U1 j c
  have hW0 : ∀ s, W0 s = ((W0 s).1, 0) := fun s => rfl
  have nk : KD0 F (ξ ω) Φ y0 ≤ KK ⊤ (ξ ω) (φ ω) y0 := fun π h => mem_KK.2 ⟨trivial, fun j => sub_eq_zero.1 (by
    simpa [Dl, Φ, Fold.aeval_pi'] using congrFun h j)⟩
  obtain ⟨c0, c1, c2⟩ := hI ω b3 y0 _ nk
  obtain ⟨Xc, n2, n3, n4⟩ := hH ω b4 y0
  obtain ⟨π1, f1⟩ := hF ω b5 y0
  generalize hO3 : @filter _ _ (_) (JI ι κ a t0 ρ1) = O3 at c2
  generalize hO4 : @filter _ _ (_) (Cand x v κ a t0) = O4 at n2
  generalize hO5 : @filter _ _ (_) (Ico (a - κ - t') t0 ×ˢ powersetCard a (univ : Finset ι)) = O5 at f1
  let O4' := O4.sigma fun π => (Ico (uu x v a π) (t0 - nrm κ π)).sigma fun u => powersetCard u (univ : Finset ι)
  let Z1 := Zf x κ W0 (powersetCard (κ + t0) univ) id (fun _ => 1 / ((a - t0).choose κ : ℚ)) (fun _ => t0) fun _ => t0
  let Z2 := Zf x κ W0 (JS.filter fun j => Spl x v κ ξ φ j.2 ω) (·.2) cS' (·.1) (·.1)
  let Z3 := Zf x κ W0 O3 (·.2) (fun j => 1 / ((a - j.1 - 2).choose κ : ℚ)) (·.1) (·.1)
  let Z4 := Zf x κ W0 O4' (fun j => Ag x v j.1 ∪ j.2.2) (fun _ => 1) (fun j => nrm κ j.1 + j.2.1)
    fun j => nrm κ j.1 + j.2.1
  let Z5 := Zf x κ W0 O5 (·.2) (fun _ => 1) (·.1) fun _ => a - κ
  have up : ∀ P : ((J → K) × Unit →ₗ[F] F) → Prop,
      Pr (fun g : (J → K) →ₗ[F] F => P (g ∘ₗ LinearMap.fst F _ _)) = Pr P := Pr_bij
    ⟨fun g g' e => LinearMap.ext fun u => LinearMap.congr_fun e (u, 0),
      fun γ => ⟨γ ∘ₗ LinearMap.inl F _ _, LinearMap.ext fun u => rfl⟩⟩
  have pZ : Pr (fun γ => mu ≤ Z1 γ + Z2 γ + Z3 γ + Z4 γ + Z5 γ) ≤ (((Fintype.card ι).choose (κ + t0) : ℚ) *
      (1 / ((a - t0).choose κ : ℚ) / Fintype.card F ^ (t0 + t0)) + β + β + βH + βB) / mu := by
    refine (markovE _ (fun γ => ?_) hmu).trans (div_le_div_of_nonneg_right ?_ hmu.le)
    · refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
        exact Zf_nonneg _ _ _ _ _ _ (fun _ => by positivity) _
    rw [Ex_add, Ex_add, Ex_add, Ex_add]
    refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_ <;>
      refine (Zf_ex _ _ _ _ _ _ fun _ => by positivity).trans ?_
    · simp
    · rw [sum_filter]; exact b2.le
    · exact c2
    · refine le_trans (le_of_eq ?_) n2
      simp only [O4', sum_sigma, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, wt]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · exact f1
  have pL := fun c => (up _).le.trans (Pr_LU (x := x) (κ := κ) (t0 := t0) (Θ := ξ ω) (Y := y0) (Φ := Φ) (W := W0) ρ1 c)
  refine ⟨_, (Pr_or ((up _).le.trans (Pr_cl hK b1)) (Pr_or (Pr_or (pL c0) (Pr_or ((up _).le.trans (Pr_LX hWm0 hU0 hW0 hX n3)) (pL π1)))
    (Pr_or b6.le ((up _).le.trans pZ)))).trans (le_of_eq (by unfold epsG1; ring)), fun g hg z1 => ?_⟩
  simp only [not_or, not_le, not_not] at hg
  obtain ⟨cl, ⟨l1, l2, l3⟩, g4, g5⟩ := hg
  set g1 := g ∘ₗ LinearMap.fst F (J → K) Unit with hg1
  let z : F[X] := ∑ t : Fin κ, monomial t (z1 t)
  have zd : z ∈ degreeLT F κ := Submodule.sum_mem _ fun t _ => mem_degreeLT.2
    ((degree_monomial_le _ _).trans_lt (by exact_mod_cast t.2))
  have lv : ∀ {π}, Alive x v κ a t0 W0 g1 z π → _ := Alive.live hWm0 hU0 hW0 cl ha zd
  have lv2 : ∀ {π π' c}, Alive x v κ a t0 W0 g1 z π → Alive x v κ a t0 W0 g1 z π' →
      c ∈ satu (Submodule.span F[X] {π, π'}) → _ := fun p r h => live_satu cl (by
    rintro _ (rfl | rfl); exacts [lv p, lv r]) h
  obtain ⟨π2, h2⟩ := hU' (ω, g) g4 (fun π => Alive x v κ a t0 W0 g1 z π ∧ low (nrm κ π) (uu x v a π))
    (fun _ h => h.2) fun π π' o P p r q m m' s => ⟨⟨y0, z, zd, fun c h => lv2 p.1 r.1 (s c h)⟩,
      p.1.deg hWm0 hU0 hW0 ha q m fun c h => (lv2 p.1 r.1 (s c h)).1,
      r.1.deg hWm0 hU0 hW0 ha q m' fun c h => (lv2 p.1 r.1 (s c h)).1⟩
  obtain ⟨π0, r0, n0, u0⟩ : ∃ π0 : PG F R, Red π0 ∧ nrm κ π0 ≤ σ0 ∧ (Red π2 → nrm κ π2 ≤ σ0 → π2 = π0) := by
    by_cases h : Red π2 ∧ nrm κ π2 ≤ σ0
    · exact ⟨π2, h.1, h.2, fun _ _ => rfl⟩
    · exact ⟨(1, 0), ⟨monic_one, 1, 0, by simp⟩, nrm_le'.2 (by simp), fun c1 c2 => absurd ⟨c1, c2⟩ h⟩
  refine ⟨π0, r0, n0, fun B _ _ _ θ ψ y hθ hB' => ?_⟩
  have : Module.Finite F B := Module.Finite.of_finite
  set W := Wk x v (ξ ω) (φ ω) y0 θ ψ y (0 : _ →ₗ[F] Unit) with hW
  have eZ := (Pr_or (Pr_or (Pr_or (Pr_or (Pr_E2 W0 W _ _ _ _ _ (fun _ => by positivity) g1)
    (Pr_E2 W0 W _ _ _ _ _ (fun _ => by positivity) g1)) (Pr_E2 W0 W _ _ _ _ _ (fun _ => by positivity) g1))
    (Pr_E2 W0 W _ _ _ _ _ (fun _ => by positivity) g1)) (Pr_E2 W0 W _ _ _ _ _ (fun _ => by positivity) g1)).trans g5.le
  have e3 := (union _ (fun π => One (G := F) x v κ a t0 W π 0) (fun π => w (nrm κ π) (uu x v a π))
    (fun π _ => (Pr_One x v κ a t0 W π 0).trans (by simpa using hw _ _)) _ fun _ h => h).trans h2
  have eX : Pr (fun γ => ∃ π, (Xc π ∧ Alive x v κ a t0 W0 g1 z π) ∧ One (G := F) x v κ a t0 W π 0 γ) ≤ wX := by
    by_cases h : ∃ π, Xc π ∧ Alive x v κ a t0 W0 g1 z π
    · obtain ⟨π, h1, h2⟩ := h
      refine (Pr_mono fun γ ⟨π', k, o⟩ => ?_).trans ((Pr_One x v κ a t0 W π 0).trans (by simpa using n3 π h1))
      by_cases e : π = π'
      · rwa [e]
      exact absurd ⟨z, zd, π, h1, h2, fun c h => lv2 h2 k.2 (n4 _ _ _ h1 k.1 h e)⟩ l2
    · rw [Pr_false fun _ ⟨π, k, _⟩ => h ⟨π, k⟩]; exact hX
  have e4 := (Pr_One (G := F) x v κ a t0 W π2 (min (σ0 + 1) D' - nrm κ π2)).trans (wt_shift _ hQ _ _ _ _)
  refine le_trans (Pr_mono ?_) (Pr_or eZ (Pr_or e3 (Pr_or eX e4)))
  rintro γ ⟨z2, E, hE, hc, chk, hn⟩
  have ag : ∀ s ∈ E, z.eval (x s) = g1 (W0 s) := fun s h => Eq.trans (by
    simp [z, eval_finsetSum, mul_comm]) (chk s h).1
  have kl0 := agree_kill zd ag
  have kl := chk_kill fun s h => (chk s h).2
  let L : ((J → K) × B) × Unit →ₗ[F] (J → K) × Unit := (LinearMap.fst F _ _).prodMap LinearMap.id
  have LW : ∀ l : ι → F, L (∑ s, l s • W s) = ∑ s, l s • W0 s := fun l => by
    simp only [map_sum, map_smul]; rfl
  have IL : ∀ T, (I x κ W T).map L = I x κ W0 T := fun T => by
    unfold I
    rw [← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun l => by simpa only [LinearMap.comp_apply, Fintype.linearCombination_apply] using LW l
  have kr : ∀ ρ, ∀ T ⊆ E, ρ ≤ finrank F (I x κ W0 T) → KR x κ W0 T ρ g1 ∧ KR x κ W T ρ γ := fun ρ T h1 h2 =>
    ⟨⟨h2, fun b hb => kl0 b (I_mono' x κ W0 h1 hb)⟩, h2.trans (IL T ▸ Submodule.finrank_map_le _ _),
      fun b hb => kl b (I_mono' x κ W h1 hb)⟩
  by_cases hf : t0 ≤ finrank F (I x κ W0 E)
  · refine .inl (.inl (.inl (.inl (.inl (E2_of (fun _ => by positivity) (Nat.choose_pos (by omega))
      (bases_count W0 hE (by omega) hf) id Function.injective_id fun T h => ?_)))))
    obtain ⟨c, d⟩ := mem_powersetCard.1 (mem_filter.1 h).1
    exact ⟨mem_powersetCard.2 ⟨subset_univ _, d⟩, by rw [hc], kr _ T c (mem_filter.1 h).2⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = finrank F (I x κ W0 E) := ⟨_, rfl⟩
  have sw := fun S0 => split_or_whole2 (S0 := S0) hWm0 hU0 0 W0 (fun s => rfl) hE hρ (by omega)
  obtain ⟨S, g1', g2⟩ := exists_subset_card_eq (s := E) (n := κ) (by omega)
  by_cases hs : ¬ ∃ π : PG F R, ∃ U ⊆ E, ∃ h : F[X], h ≠ 0 ∧ Red π ∧ E \ U ⊆ Ag x v π ∧
      aeval (ξ ω) h * Dl (ξ ω) Φ y0 π = 0 ∧
      Ker x v κ W0 E π ∧ I x κ W0 (Ag x v π ∪ U) = I x κ W0 E ∧ nrm κ π + U.card + h.natDegree ≤ ρ
  · refine .inl (.inl (.inl ?_))
    by_cases hn : ρ < ρ1
    · refine .inl (.inr (E2_of (fun _ => by positivity) (Nat.choose_pos (by omega))
        (bases_count W0 hE (by omega) hρ.le) (fun T => ⟨ρ, T⟩) (fun _ _ e => by simpa using e) fun T h => ?_))
      obtain ⟨c, d⟩ := mem_powersetCard.1 (mem_filter.1 h).1
      obtain ⟨s, -, s', -, -, c1, π, c2, π', c3, c4, c5⟩ := (sw T c d (mem_filter.1 h).2).resolve_right hs
      refine ⟨mem_filter.2 ⟨mem_sigma.2 ⟨mem_range.2 (by dsimp only; omega), mem_powersetCard.2 ⟨subset_univ _, d⟩⟩,
        s, mem_univ _, s', mem_univ _, c1, π, c2, π', c3, c4, miss_zero.2 fun j => ?_⟩, by rw [hc],
        kr _ T c (mem_filter.1 h).2⟩
      simpa [Φ, Fold.aeval_pi'] using congrFun c5 j
    obtain ⟨S0, s1, -, s3, s4⟩ := greedy (W := W0) hE g1' g2 ρ hρ.le
    obtain ⟨s, hs1, s', hs2, kk, ne, -⟩ := (sw S0 s1 s3 s4).resolve_right hs
    have two := one_lt_card.2 ⟨s, hs1, s', hs2, ne⟩
    rw [card_sdiff_of_subset s1] at two
    have kE := kk.mono (insert_subset (mem_sdiff.1 hs1).1 (insert_subset (mem_sdiff.1 hs2).1 s1))
    refine .inr (E2_of (fun _ => by positivity) (Nat.choose_pos (by omega))
      (good_count (m := ρ + 2) hWm0 hU0 0 W0 (fun s => rfl) hE hρ le_rfl (by omega) kE) (fun T => ⟨ρ, T⟩)
      (fun _ _ e => by simpa using e) fun T h => ?_)
    obtain ⟨a1, b, b'⟩ := mem_filter.1 h
    obtain ⟨c, d⟩ := mem_powersetCard.1 a1
    have t := hE.mono c
    have k1 := dl_two t (l := ρ + 1) d.ge (b'.rk hWm0 hU0 hW0 t d)
    have k2 := codim' hWm0 hU0 hW0 t d
    have k3 := dl_lr (x := x) (v := v) (κ := κ) (T := T) (N := KD0 F (ξ ω) Φ y0) (ρ + 1)
    rw [show ρ + 1 + 1 = ρ + 2 from rfl] at k1 k3
    refine ⟨?_, ?_, kr _ T c b⟩
    · rw [← hO3]
      exact mem_filter.2 ⟨by simp [JI, rI, d]; omega, ⟨t, cl.clean hWm0 hU0 hW0 t d (kr _ T c b).1.2,
        by dsimp only; omega, by dsimp only; omega⟩, fun n => l1 ⟨c1, z, zd, T, ρ, by omega, by omega, b,
          live_satu cl (fun _ h => live_of hWm0 hU0 hW0 t d zd (fun s e => ag s (c e)) h) n, fun s e => ag s (c e)⟩⟩
    · rw [hc, show a - κ - (ρ + 2) = a - ρ - 2 - κ by omega, Nat.choose_symm (by omega)]
  obtain ⟨π, U, -, h, -, c2', c3, -, c5, c6, c7⟩ := not_not.1 hs
  obtain ⟨i1, i2⟩ := I_canon c3 c6
  have al : Alive x v κ a t0 W0 g1 z π := ⟨c2', E, hE, hc, ag, by omega, c5, by omega⟩
  have hu := uu_le (v := v) hE π
  rw [hc] at hu
  have hC := (mC π).2 ⟨c2', by omega⟩
  have kd := (mem_KK.1 (nk (lv al).1)).2
  obtain ⟨ρ', hρ'⟩ : ∃ ρ, ρ = finrank F (I x κ W E) := ⟨_, rfl⟩
  by_cases fu : a ≤ κ + ρ'
  · have r := rank_null L (I x κ W E)
    have r2 : finrank F (I x κ W E ⊓ LinearMap.ker L : Submodule F _) ≤ finrank F B :=
      (Submodule.finrank_mono (s := I x κ W E ⊓ LinearMap.ker L) (t := LinearMap.range (LinearMap.inl F _ Unit ∘ₗ LinearMap.inr F (J → K) B))
        fun u h => ⟨u.1.2, Prod.ext (Prod.ext (congrArg Prod.fst h.2).symm rfl) rfl⟩).trans
        (LinearMap.finrank_range_le _)
    rw [IL] at r
    refine .inl (.inr (E2_of (fun _ => by positivity) one_pos (card_singleton E).ge (fun T => (ρ, T))
      (Prod.mk_right_injective ρ) fun T h => ?_))
    obtain rfl := mem_singleton.1 h
    refine ⟨?_, by simp, ⟨hρ.le, kl0⟩, by dsimp only; omega, kl⟩
    rw [← hO5]
    refine mem_filter.2 ⟨by simp [hc]; omega, hE, π, c2', kd, by dsimp only; omega,
      or_iff_not_imp_right.2 fun n e => l3 ?_⟩
    exact e ▸ ⟨c2'.1.ne_zero, z, zd, T, ρ, not_lt.1 n, by omega, hρ.le, lv al, ag⟩
  have U2 := hθ.unit hD'
  have a2 : ∀ f : F[X], (aeval (ξ ω, θ) f).2 = aeval θ f := fun f =>
    (aeval_algHom_apply (AlgHom.snd F (J → K) B) (ξ ω, θ) f).symm
  have hWm : ∀ s, (W s).1 * (algebraMap F ((J → K) × B) (x s) - (ξ ω, θ)) =
      ∑ i, v s i • ((fun j => φ ω j i, ψ i) : (J → K) × B) - (y0, y) := fun s => by
    ext j
    · simpa [hW, Wk, Prod.fst_sum] using quo_mul (U1 j (x s)) (v s)
    · simpa [hW, Wk, Prod.snd_sum] using quo_mul (U2 (x s)) (v s)
  have k0 : ∀ l : ι → F, ∑ s, l s • W s = 0 → ∑ s, l s • W0 s = 0 := fun l e => by rw [← LW, e, map_zero]
  obtain ⟨S0, s1, -, s3, s4⟩ := greedy (W := W) hE g1' g2 ρ' hρ'.le
  obtain ⟨π', U', -, h', h0, d2, d3, d4, d5, d6, d7⟩ := (split_or_whole2 hWm (fun c => Prod.isUnit_iff.2
    ⟨hU0 c, U2 c⟩) 0 W (fun s => rfl) hE hρ' (by omega) s1 s3 s4).resolve_left (by
      rintro ⟨s, hs1, s', hs2, kk, -⟩
      obtain ⟨l, a, l', a', b, b', c⟩ := kk.mono (insert_subset (mem_sdiff.1 hs1).1
        (insert_subset (mem_sdiff.1 hs2).1 s1))
      exact RankTwoOn.not_ker ⟨l, a, l', a', k0 l b, k0 l' b', c⟩ c2' c5)
  obtain rfl : π = π' := by
    obtain ⟨l, l1, l2, l3⟩ := d5.1
    refine red_eq c2' d2 (funext fun i => mul_left_cancel₀ (pg_ne (v := v) hE l1 l2) ?_)
    have e := congrFun (c5.2 l l1 (k0 l l3)) i
    have e' := congrFun (d5.2 l l1 l3) i
    simp only [cross, Pi.zero_apply] at e e' ⊢
    linear_combination π'.1 * e - π.1 * e'
  obtain ⟨j1, j2⟩ := I_canon d3 d6
  have one : ∀ d ≤ h'.natDegree, One x v κ a t0 W π d γ := fun d hd =>
    ⟨_, hu, by omega, by rw [j2]; omega, by rw [j2]; exact kl⟩
  by_cases lo : low (nrm κ π) (uu x v a π)
  swap
  · by_cases xc : Xc π
    · exact .inr (.inr (.inl ⟨π, ⟨xc, al⟩, one 0 (Nat.zero_le _)⟩))
    refine .inl (.inl (.inr (E2_of (fun _ => by positivity) one_pos (card_singleton (E \ Ag x v π)).ge
      (fun T => ⟨π, (E \ Ag x v π).card, T⟩) (fun _ _ e => by simpa using e) fun T h => ?_)))
    obtain rfl := mem_singleton.1 h
    refine ⟨mem_sigma.2 ⟨hO4 ▸ mem_filter.2 ⟨hC, lo, kd, xc⟩, by simp; omega⟩, by simp, ?_, ?_⟩ <;> unfold KR
    · rw [i2]; exact ⟨by dsimp only; omega, kl0⟩
    · rw [j2]; exact ⟨by dsimp only; omega, kl⟩
  by_cases e : π = π2
  swap
  · exact .inr (.inl ⟨π, mem_erase.2 ⟨e, by simp only [mem_filter]; exact ⟨hC, al, lo⟩⟩, one 0 (Nat.zero_le _)⟩)
  subst e
  refine .inr (.inr (.inr (one _ ?_)))
  by_contra hlt
  obtain rfl := u0 c2' (by omega)
  refine hn ⟨?_, d5⟩
  have e : aeval θ h' * Dl θ ψ y π = 0 := by simpa [Dl, Prod.snd_sum, a2] using congrArg Prod.snd d4
  exact sub_eq_zero.1 ((hθ h' h0 (by omega)).mul_right_eq_zero.1 e)
end SampledLists
#print axioms SampledLists.staggered_bound_base
