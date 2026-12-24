import SeededPolynomialPin.SetSizeTightness
/-! Perfect witness indistinguishability (WI) at fixed challenges. This is the opening of Theorem 4. -/
set_option linter.unusedSectionVars false
namespace SeededPinCounts
open Polynomial Finset
variable {B F B2 J α : Type*} [Field B] [Field F] [Field B2] [Algebra B F] [Algebra B B2]
  [Fintype J] [Fintype α] {w t : ℕ}

lemma tailfix (x : Fin t → F) (q : F[X]) :
    ∃ ρ : F[X], ρ.degree < (t : ℕ) ∧ ∀ s, ρ.eval (x s) = q.eval (x s) := by
  have hm : (Lagrange.nodal univ x).Monic := Lagrange.nodal_monic
  refine ⟨q %ₘ Lagrange.nodal univ x, ?_, fun s => ?_⟩
  · simpa [Lagrange.degree_nodal] using degree_modByMonic_lt q hm
  · conv_rhs => rw [← modByMonic_add_div q (Lagrange.nodal univ x)]
    simp [Lagrange.eval_nodal_at_node]

lemma desc_add (f : F →ₗ[B] B) (p q : F[X]) : desc f (p + q) = desc f p + desc f q := by
  ext n; simp [desc_coeff]

/-- fixed challenges and layout -/
structure Chal (B F B2 J α : Type*) [Field B] [Field F] [Field B2] [Algebra B F] (w t : ℕ) where
  k : ℕ
  r : ℕ
  z : Fin w → B2[X]
  zp : α → B2[X]
  zm : α → B2[X]
  co : α → F →ₗ[B] B        -- B-components of F
  rr : Fin w → F            -- row-fold weights r_i
  a : F[X] →ₗ[F] F          -- <a', .>
  col : J → ℕ               -- pad columns of p
  lam : J → F               -- l = ∑ lam_j e_(col j)
  cs : ℕ                    -- filler column c*
  c0 : ℕ                    -- column c°
  b : F
  x : Fin t → B             -- query points

abbrev Rows (B F B2 : Type*) [Field B] [Field F] [Field B2] (w : ℕ) :=
  (Fin w → B[X]) × F[X] × F[X] × B2[X]

namespace Chal
variable (c : Chal B F B2 J α w t)

noncomputable def l : F[X] →ₗ[F] F := ∑ j, c.lam j • lcoeff F (c.col j)
noncomputable def fr (f : Fin w → B[X]) : F[X] := ∑ i, c.rr i • (f i).map (algebraMap B F)
noncomputable def Z (f : Fin w → B[X]) (p m : F[X]) : B2[X] :=
  ∑ i, c.z i * (f i).map (algebraMap B B2) + ∑ a, c.zp a * (desc (c.co a) p).map (algebraMap B B2)
    + ∑ a, c.zm a * (desc (c.co a) m).map (algebraMap B B2)

/-- everything the verifier sees in the opening half (all clear messages of the last step are functions
of G): g, padded row-round coefficients (tv = true coefficients), e1, e2, e3, G, opened leaves -/
noncomputable def view (tv : J → F) (ω : Rows B F B2 w) :
    B2[X] × (J → F) × F × F × F × F[X] × (Fin t → (Fin w → B) × F × F × B2) :=
  (ω.2.2.2 + c.Z ω.1 ω.2.1 ω.2.2.1, fun j => tv j + ω.2.1.coeff (c.col j),
    c.a ω.2.1 + c.l ω.2.2.1, c.l (c.fr ω.1), c.a ω.2.2.1,
    c.fr ω.1 + c.b • ω.2.1 + c.b ^ 2 • ω.2.2.1,
    fun s => (fun i => (ω.1 i).eval (c.x s), ω.2.1.eval (algebraMap B F (c.x s)),
      ω.2.2.1.eval (algebraMap B F (c.x s)), ω.2.2.2.eval (algebraMap B B2 (c.x s))))

/-- prover states with data W: tails, filler, p, m, U_0 free -/
def Om (W : Fin w → B[X]) : Set (Rows B F B2 w) :=
  {ω | (∀ i, (ω.1 i).degree < (c.k : ℕ) ∧ ∀ d, t ≤ d → d ≠ c.cs → (ω.1 i).coeff d = (W i).coeff d) ∧
    ω.2.1.degree < (c.k : ℕ) ∧ ω.2.2.1.degree < (c.k : ℕ) ∧ ω.2.2.2.degree < (c.k + c.r : ℕ)}

/-- layout and the public Good event -/
structure Good : Prop where
  hz : ∀ i, (c.z i).natDegree ≤ c.r
  hzp : ∀ i, (c.zp i).natDegree ≤ c.r
  hzm : ∀ i, (c.zm i).natDegree ≤ c.r
  tk : t ≤ c.k
  colinj : Function.Injective c.col
  colr : ∀ j, t ≤ c.col j ∧ c.col j < c.k
  csk : c.cs < c.k
  c0k : c.c0 < c.k
  c0J : ∀ j, c.col j ≠ c.c0
  atail : ∀ q : F[X], q.degree < (t : ℕ) → c.a q = 0
  acs : c.a (X ^ c.cs) = 0
  hb : c.b ≠ 0
  lcs : c.l (X ^ c.cs) ≠ 0
  ac0 : c.a (X ^ c.c0) ≠ 0
  span : ∀ y : F, ∃ φ : Fin w → B, ∑ i, c.rr i * algebraMap B F (φ i) = y

lemma fr_add (f g : Fin w → B[X]) : c.fr (f + g) = c.fr f + c.fr g := by
  simp [fr, sum_add_distrib]
lemma fr_sub (f g : Fin w → B[X]) : c.fr (f - g) = c.fr f - c.fr g := by
  simp [fr, smul_sub]
lemma fr_deg {f : Fin w → B[X]} {n : ℕ} (h : ∀ i, (f i).degree < (n : ℕ)) : (c.fr f).degree < (n : ℕ) :=
  mem_degreeLT.1 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (mem_degreeLT.2 (by rw [degree_map]; exact h i)))

lemma view_add (tv tv' : J → F) (ω ω' : Rows B F B2 w) :
    c.view (tv + tv') (ω + ω') = c.view tv ω + c.view tv' ω' := by
  simp only [view, Z, Prod.fst_add, Prod.snd_add, fr_add, desc_add, Prod.mk_add_mk, Prod.mk.injEq,
    Pi.add_apply, Polynomial.map_add, mul_add, sum_add_distrib, map_add, coeff_add, smul_add,
    eval_add]
  refine ⟨by abel, ?_, by abel, trivial, trivial, by abel, rfl⟩
  funext j; simp only [Pi.add_apply]; abel

lemma Om_add {W W' : Fin w → B[X]} {ω ω' : Rows B F B2 w} (h : ω ∈ c.Om W) (h' : ω' ∈ c.Om W') :
    ω + ω' ∈ c.Om (W + W') :=
  ⟨fun i => ⟨deg_add_lt (h.1 i).1 (h'.1 i).1, fun d h1 h2 => by
      simp [(h.1 i).2 d h1 h2, (h'.1 i).2 d h1 h2]⟩,
    deg_add_lt h.2.1 h'.2.1, deg_add_lt h.2.2.1 h'.2.2.1, deg_add_lt h.2.2.2 h'.2.2.2⟩

lemma Om_sub {W W' : Fin w → B[X]} {ω ω' : Rows B F B2 w} (h : ω ∈ c.Om W) (h' : ω' ∈ c.Om W') :
    ω - ω' ∈ c.Om (W - W') :=
  ⟨fun i => ⟨deg_sub_lt (h.1 i).1 (h'.1 i).1, fun d h1 h2 => by
      simp [(h.1 i).2 d h1 h2, (h'.1 i).2 d h1 h2]⟩,
    deg_sub_lt h.2.1 h'.2.1, deg_sub_lt h.2.2.1 h'.2.2.1, deg_sub_lt h.2.2.2 h'.2.2.2⟩

lemma exists_shift (h : c.Good) (Δ : Fin w → B[X]) (hΔ : ∀ i, (Δ i).degree < (c.k : ℕ)) (τ : J → F)
    (hc : c.a (c.fr Δ) = ∑ j, c.lam j * τ j) : ∃ δ ∈ c.Om Δ, c.view τ δ = 0 := by
  classical
  have tk : ((t : ℕ) : WithBot ℕ) ≤ (c.k : ℕ) := by exact_mod_cast h.tk
  have ctail : ∀ {q : F[X]}, q.degree < (t : ℕ) → ∀ j, q.coeff (c.col j) = 0 := fun hq j =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq (by exact_mod_cast (h.colr j).1))
  have lapp : ∀ q, c.l q = ∑ j, c.lam j * q.coeff (c.col j) := fun q => by
    simp [l, LinearMap.sum_apply]
  -- filler, tails of f
  obtain ⟨φ, hφ⟩ := h.span (- c.l (c.fr Δ) / c.l (X ^ c.cs))
  let fi : Fin w → B[X] := fun i => C (φ i) * X ^ c.cs
  have hfi : c.fr fi = (- c.l (c.fr Δ) / c.l (X ^ c.cs)) • X ^ c.cs := by
    rw [← hφ, Finset.sum_smul]
    exact sum_congr rfl fun i _ => by simp [fi, smul_eq_C_mul, mul_assoc]
  choose ρ hρ hρx using fun i => tailfix c.x (Δ i + fi i)
  obtain ⟨f, hf⟩ : ∃ f, f = Δ + fi - ρ := ⟨_, rfl⟩
  have hρr := c.fr_deg hρ
  have lf : c.l (c.fr f) = 0 := by
    rw [hf, fr_sub, fr_add, hfi, map_sub, map_add, map_smul, lapp (c.fr ρ)]
    have := h.lcs
    simp [ctail hρr]; field_simp; ring
  have af : c.a (c.fr f) = ∑ j, c.lam j * τ j := by
    rw [hf, fr_sub, fr_add, hfi, map_sub, map_add, map_smul, h.acs, h.atail _ hρr, hc]; simp
  have df : ∀ i, (f i).degree < (c.k : ℕ) := fun i => by
    rw [hf]
    exact deg_sub_lt (deg_add_lt (hΔ i) (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast h.csk))) (lt_of_lt_of_le (hρ i) tk)
  have ef : ∀ i s, (f i).eval (c.x s) = 0 := fun i s => by
    rw [hf, Pi.sub_apply, Pi.add_apply, eval_sub, hρx, sub_self]
  -- p on J, at c°, tail
  let p0 : F[X] := ∑ j, C (- τ j) * X ^ c.col j
  let γ : F := (- c.a (c.fr f) / c.b - c.a p0) / c.a (X ^ c.c0)
  obtain ⟨σ, hσ, hσx⟩ := tailfix (fun s => algebraMap B F (c.x s)) (p0 + γ • X ^ c.c0)
  obtain ⟨p, hp⟩ : ∃ p, p = p0 + γ • X ^ c.c0 - σ := ⟨_, rfl⟩
  have pc : ∀ j, p.coeff (c.col j) = - τ j := fun j => by
    rw [hp, coeff_sub, coeff_add, ctail hσ, coeff_smul, coeff_X_pow, ite_eq_right (h.c0J j)]
    simp only [p0, finsetSum_coeff, coeff_C_mul_X_pow, h.colinj.eq_iff]
    simp
  have ap : c.a p = - c.a (c.fr f) / c.b := by
    rw [hp, map_sub, map_add, map_smul, h.atail _ hσ, smul_eq_mul, div_mul_cancel₀ _ h.ac0]; ring
  have lp : c.l p = - c.a (c.fr f) := by rw [lapp, af]; simp [pc]
  have dp : p.degree < (c.k : ℕ) := by
    rw [hp]
    refine deg_sub_lt (deg_add_lt ?_ ?_) (lt_of_lt_of_le hσ tk)
    · exact mem_degreeLT.1 (Submodule.sum_mem _ fun j _ => mem_degreeLT.2
        (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast (h.colr j).2)))
    · rw [smul_eq_C_mul]
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast h.c0k)
  have ep : ∀ s, p.eval (algebraMap B F (c.x s)) = 0 := fun s => by
    rw [hp, eval_sub, hσx, sub_self]
  -- m, U_0
  obtain ⟨m, hm⟩ : ∃ m, m = (-(c.b ^ 2)⁻¹) • (c.fr f + c.b • p) := ⟨_, rfl⟩
  have dm : m.degree < (c.k : ℕ) := by
    rw [hm, ← mem_degreeLT]
    exact Submodule.smul_mem _ _ (add_mem (mem_degreeLT.2 (c.fr_deg df))
      (Submodule.smul_mem _ _ (mem_degreeLT.2 dp)))
  have em : ∀ s, m.eval (algebraMap B F (c.x s)) = 0 := fun s => by
    simp [hm, fr, eval_finsetSum, ep, eval_map, ef]
  have hb := h.hb
  have dZ : (c.Z f p m).degree < (c.k + c.r : ℕ) := by
    refine deg_add_lt (deg_add_lt ?_ ?_) ?_ <;>
      refine mem_degreeLT.1 (Submodule.sum_mem _ fun j _ => mem_degreeLT.2 ?_)
    · exact deg_mul_lt (h.hz j) (by rw [degree_map]; exact df j) le_rfl
    · exact deg_mul_lt (h.hzp j) (by rw [degree_map]; exact lt_of_le_of_lt (desc_deg _ _) dp) le_rfl
    · exact deg_mul_lt (h.hzm j) (by rw [degree_map]; exact lt_of_le_of_lt (desc_deg _ _) dm) le_rfl
  refine ⟨(f, p, m, - c.Z f p m), ⟨fun i => ⟨df i, fun d h1 h2 => ?_⟩, dp, dm, by rwa [degree_neg]⟩, ?_⟩
  · have : (ρ i).coeff d = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hρ i) (by exact_mod_cast h1))
    simp [hf, fi, this, coeff_X_pow, h2]
  · simp only [view, Prod.mk_eq_zero]
    refine ⟨neg_add_cancel _, ?_, ?_, lf, ?_, ?_, ?_⟩
    · funext j; simp [pc]
    · rw [hm, map_smul, map_add, map_smul, lf, lp, ap]; simp only [smul_eq_mul]; field_simp; ring
    · rw [hm, map_smul, map_add, map_smul, ap]; simp only [smul_eq_mul]; field_simp; ring
    · rw [hm, smul_smul, mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 hb), neg_smul, one_smul, add_neg_cancel]
    · funext s
      simp only [Pi.zero_apply, Prod.mk_eq_zero]
      refine ⟨funext fun i => ef i s, ep s, em s, ?_⟩
      simp [Z, eval_finsetSum, eval_map, ef, desc_eval, ep, em]

/-- **Opening half.** Two data tables W, W' whose row sumchecks start from the same
public claim (a'(W_r) - ∑ lam_j tv_j is that claim times a public factor) give identical views:
a bijection of the coin spaces preserves the view. -/
theorem wi_open (h : c.Good) (W W' : Fin w → B[X]) (hW : ∀ i, (W i).degree < (c.k : ℕ))
    (hW' : ∀ i, (W' i).degree < (c.k : ℕ)) (tv tv' : J → F)
    (hc : c.a (c.fr W) - ∑ j, c.lam j * tv j = c.a (c.fr W') - ∑ j, c.lam j * tv' j) :
    ∃ e : c.Om W ≃ c.Om W', ∀ ω, c.view tv' (e ω) = c.view tv ω := by
  obtain ⟨δ, hδ, hv⟩ := c.exists_shift h (W' - W) (fun i => deg_sub_lt (hW' i) (hW i)) (tv' - tv) (by
    simp only [fr_sub, map_sub, Pi.sub_apply, mul_sub, sum_sub_distrib]; linear_combination -hc)
  refine ⟨⟨fun ω => ⟨ω.1 + δ, by simpa using c.Om_add ω.2 hδ⟩,
    fun ω => ⟨ω.1 - δ, by simpa using c.Om_sub ω.2 hδ⟩, fun ω => by simp, fun ω => by simp⟩,
    fun ω => ?_⟩
  have := c.view_add tv (tv' - tv) ω.1 δ
  simpa [hv] using this

/-- leaves are marginally uniform for the only tree: any leaf value can be shifted freely -/
theorem leaf_unif (ht : 1 ≤ t) (hk : 1 ≤ c.k) (W : Fin w → B[X]) (x : B)
    (d : (Fin w → B) × F × F × B2) :
    let leaf : Rows B F B2 w → (Fin w → B) × F × F × B2 := fun ω =>
      (fun i => (ω.1 i).eval x, ω.2.1.eval (algebraMap B F x), ω.2.2.1.eval (algebraMap B F x),
        ω.2.2.2.eval (algebraMap B B2 x))
    ∃ e : c.Om W ≃ c.Om W, ∀ ω, leaf (e ω) = leaf ω + d := by
  intro leaf
  let δ : Rows B F B2 w := (fun i => C (d.1 i), C d.2.1, C d.2.2.1, C d.2.2.2)
  have hδ : δ ∈ c.Om 0 := by
    refine ⟨fun i => ⟨?_, fun n h1 _ => ?_⟩, ?_, ?_, ?_⟩
    on_goal 2 => simp [δ, coeff_C, show n ≠ 0 by omega]
    all_goals exact lt_of_le_of_lt degree_C_le (by norm_cast <;> omega)
  refine ⟨⟨fun ω => ⟨ω.1 + δ, by simpa using c.Om_add ω.2 hδ⟩,
    fun ω => ⟨ω.1 - δ, by simpa using c.Om_sub ω.2 hδ⟩, fun ω => by simp, fun ω => by simp⟩,
    fun ω => ?_⟩
  ext <;> simp [leaf, δ]
end Chal

/-- Good can hold, in a toy case -/
theorem good_ex (F : Type*) [Field F] : ∃ c : Chal F F F Unit Unit 1 1, c.Good := by
  refine ⟨⟨3, 0, 1, 1, 1, fun _ => LinearMap.id, 1, lcoeff F 2, fun _ => 1, 1, 1, 2, 1, 0⟩,
    by simp, by simp, by simp, by simp, fun _ _ _ => rfl, by simp, by simp, by simp, by simp,
    fun q hq => coeff_eq_zero_of_degree_lt (lt_trans hq (by norm_cast)), by simp [coeff_X], by simp,
    by simp [Chal.l], by simp, fun y => ⟨fun _ => y, by simp⟩⟩

#print axioms good_ex
#print axioms Chal.wi_open
#print axioms Chal.leaf_unif
end SeededPinCounts
