import Support.DeepPinDefs
import Mathlib.Algebra.Group.Pi.Units

/-! Splitting rows into components, for any monic T. -/
open Polynomial Finset
namespace Fold
open PinProtocolCounts
open UniformProbability (Pr)
set_option linter.unusedSectionVars false
variable {F R : Type} [Field F] [Fintype R]

/-- Σ X^c G_c(T) -/
noncomputable def asm {b : ℕ} (T : F[X]) (G : Fin b → F[X]) : F[X] := ∑ c : Fin b, X ^ (c : ℕ) * (G c).comp T

lemma blocks {b : ℕ} {T : F[X]} (hm : T.Monic) (hT : T.natDegree = b) (hb : 1 ≤ b) :
    ∀ (m : ℕ) (f : F[X]), f.natDegree < b * (m + 1) →
      ∃ G : Fin b → F[X], f = asm T G ∧ ∀ c, (G c).natDegree ≤ m := by
  have base : ∀ f : F[X], f.natDegree < b → f = asm T fun c : Fin b => C (f.coeff c) := fun f h => by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' f h, Finset.sum_range]
    exact sum_congr rfl fun c _ => by rw [C_comp, mul_comm]
  intro m
  induction m with
  | zero => exact fun f h => ⟨_, base f (by simpa using h), fun c => by simp⟩
  | succ m ih =>
    intro f h
    obtain ⟨G, h1, h2⟩ := ih (f /ₘ T) (by
      rw [natDegree_divByMonic f hm, hT]
      have : 0 < b * (m + 1) := by positivity
      rw [mul_add b (m+1)] at h; omega)
    have h3 := base (f %ₘ T) (hT ▸ natDegree_modByMonic_lt f hm (by rintro rfl; simp at hT; omega))
    refine ⟨fun c => C ((f %ₘ T).coeff c) + X * G c, ?_, fun c => ?_⟩
    · conv_lhs => rw [← modByMonic_add_div f T, h1, h3]
      simp only [asm, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by simp; ring
    · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      have := h2 c
      rw [natDegree_X]; omega

/-- minimal polynomial of T on F[X]/p (divides the norm) -/
noncomputable def nu (T p : F[X]) : F[X] := minpoly F (AdjoinRoot.mk p T)

lemma aeval_mk (T p h : F[X]) : aeval (AdjoinRoot.mk p T) h = AdjoinRoot.mk p (h.comp T) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, aeval_comp]

lemma nu_spec (T : F[X]) {p : F[X]} (hp : p ≠ 0) :
    nu T p ≠ 0 ∧ (nu T p).natDegree ≤ p.natDegree ∧ p ∣ (nu T p).comp T := by
  have := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_, ?_⟩
  · refine (minpoly.natDegree_le _).trans ?_
    rw [(AdjoinRoot.powerBasis hp).finrank]; simp
  · rw [← AdjoinRoot.mk_eq_zero, ← aeval_mk]; exact minpoly.aeval _ _

section Ring
variable {S : Type} [CommRing S] [Algebra F S] [Nontrivial S] {b : ℕ}

/-- S[X]/(T - ζ) -/
abbrev Rt (T : F[X]) (ζ : S) := AdjoinRoot (T.map (algebraMap F S) - C ζ)
noncomputable abbrev th (T : F[X]) (ζ : S) : Rt T ζ := AdjoinRoot.root _

structure Blk (T : F[X]) (b : ℕ) : Prop where
  mon : T.Monic
  deg : T.natDegree = b
  pos : 1 ≤ b

variable {T : F[X]}
lemma Blk.deg' (h : Blk T b) (ζ : S) : (T.map (algebraMap F S) - C ζ).natDegree = b := by
  rw [natDegree_sub_C, h.mon.natDegree_map, h.deg]

lemma Blk.mon' (h : Blk T b) (ζ : S) : (T.map (algebraMap F S) - C ζ).Monic :=
  (h.mon.map _).sub_of_left (degree_C_le.trans_lt (by
    rw [← natDegree_pos_iff_degree_pos, h.mon.natDegree_map, h.deg]; exact h.pos))

/-- coefficient of θ^c -/
noncomputable def co (h : Blk T b) (ζ : S) (c : ℕ) : Rt T ζ →ₗ[S] S :=
  lcoeff S c ∘ₗ AdjoinRoot.modByMonicHom (h.mon' ζ)

lemma co_mk (h : Blk T b) (ζ : S) (c : ℕ) (f : S[X]) (hf : f.natDegree < b) :
    co h ζ c (AdjoinRoot.mk _ f) = f.coeff c := by
  simp only [co, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  rw [(modByMonic_eq_self_iff (h.mon' ζ)).2 (degree_lt_degree (by rwa [h.deg']))]

lemma co_pow (h : Blk T b) (ζ : S) (c : ℕ) (d : ℕ) (hd : d < b) :
    co h ζ c (th T ζ ^ d) = if c = d then 1 else 0 := by
  rw [th, ← AdjoinRoot.mk_X, ← map_pow, co_mk h ζ c _ (by simpa using hd), coeff_X_pow]

lemma aeval_T (T : F[X]) (ζ : S) : aeval (th T ζ) T = algebraMap S _ ζ := by
  have := AdjoinRoot.mk_self (f := T.map (algebraMap F S) - C ζ)
  rw [← AdjoinRoot.aeval_eq, map_sub, aeval_map_algebraMap, aeval_C] at this
  exact sub_eq_zero.1 this

lemma aeval_cmp (T h : F[X]) (ζ : S) : aeval (th T ζ) (h.comp T) = algebraMap S _ (aeval ζ h) := by
  rw [aeval_comp, aeval_T, aeval_algebraMap_apply]

/-- places of θ have degree ≥ D when those of ζ do -/
theorem gen_th (T : F[X]) {ζ : S} {D : ℕ} (hζ : Gen F ζ D) : Gen F (th T ζ) D := fun p hp hd => by
  obtain ⟨h0, h1, r, hr⟩ := nu_spec T hp
  have := (hζ _ h0 (h1.trans_lt hd)).map (algebraMap S (Rt T ζ))
  rw [← aeval_cmp, hr, map_mul] at this
  exact isUnit_of_mul_isUnit_left this

end Ring

section Main
variable {S : Type} [CommRing S] [Algebra F S] [Nontrivial S] {b m κ σ : ℕ} {T : F[X]}

lemma Pr_root {K' : Type} [Field K'] [Algebra F K'] (Zs : Finset K') {Q : F[X]} (hQ : Q ≠ 0) {d : ℕ}
    (hd : Q.natDegree ≤ d) : Pr (fun ζ : Zs => aeval ζ.1 Q = 0) ≤ (d : ℚ) / Zs.card := by
  classical
  unfold Pr
  rw [Fintype.card_coe]
  gcongr
  refine le_trans (card_le_card_of_injOn (t := (Q.aroots K').toFinset) (fun ζ => ζ.1) (fun ζ h => ?_)
    fun _ _ _ _ e => Subtype.ext e) ?_
  · have := UniformProbability.mf (mem_coe.1 h)
    simpa [hQ] using this
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hd))

lemma gen_of_minpoly {K' : Type} [Field K'] [Algebra F K'] {ζ : K'} {D : ℕ}
    (h : D ≤ (minpoly F ζ).natDegree) : Gen F ζ D := fun p hp hd =>
  Ne.isUnit fun e => absurd (natDegree_le_of_dvd (minpoly.dvd F ζ e) hp) (by omega)

lemma aeval_pi' {K J : Type} [Field K] [Algebra F K] (ζ : J → K) (p : F[X]) (j : J) :
    aeval ζ p j = aeval (ζ j) p := (aeval_algHom_apply (Pi.evalAlgHom F (fun _ => K) j) ζ p).symm

lemma gen_pi {K J : Type} [Field K] [Algebra F K] {ζ : J → K} {D : ℕ} (h : ∀ j, Gen F (ζ j) D) :
    Gen F ζ D := fun p hp hd => Pi.isUnit_iff.2 fun j => by
  rw [aeval_pi']; exact h j p hp hd

end Main
end Fold
#print axioms Fold.gen_th
