import FlatLedger.MaskReach
/-! The honest prover, its view, and perfect completeness. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
namespace FlatLedger.PaymentProof
open TapeTheorems
namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)

/-- The further hypotheses of the payment proof that completeness and the uniform-view property use. H = entries below t'; wd i: f_i holds wide rows;
i' is the index of f', which holds row b0 of N at component c0. -/
structure Hid extends P.Ranges where
  t' : ℕ
  t'_le : t' ≤ P.k0
  ht' : P.t ≤ P.μ * t'
  ht : P.t + Module.finrank k K ≤ P.k0
  /-- no symbol reads H -/
  blind : ∀ s (v v' : Fin P.k0 → K) (c : P.Nc → K), (∀ j : Fin P.k0, t' ≤ j → v j = v' j) →
    MvPolynomial.eval (Sum.elim v c) (P.sym s) = MvPolynomial.eval (Sum.elim v' c) (P.sym s)
  dq : ∀ i, P.d i < Fintype.card K
  zb : Module.Basis P.Z k K
  hζ : ∀ b, P.ζ b = zb b
  kb : Module.Basis P.S B F
  hκ : ∀ s, P.κ s = kb s
  small : Module.finrank k B < Module.finrank k K
  /-- components of phase 0: constants have no other -/
  ph0 : P.C → Prop
  ph0_spec : ∀ b c, ¬ ph0 c → P.R.comp c (Polynomial.C b) = 0
  wd : P.I → Prop
  loc_inj : ∀ row row' ic, P.loc row = some ic → P.loc row' = some ic → row = row'
  loc_cell : ∀ a ic, P.loc (.inl (.inl a)) = some ic → ¬ wd ic.1
  loc_wide : ∀ row, (∀ a, row ≠ .inl (.inl a)) → ∃ ic, P.loc row = some ic ∧ wd ic.1 ∧ ¬ ph0 ic.2
  (i' : P.I) (b0 : P.Z) (c0 : P.C) (e0 : B)
  loc0 : P.loc (.inl (.inr b0)) = some (i', c0)
  only : ∀ row c, P.loc row = some (i', c) → c = c0
  ζ0 : P.ζ b0 = 1
  du0 : P.R.du c0 = Polynomial.C e0
  e0_ne : e0 ≠ 0
  /-- strata have disjoint images under sigma -/
  apart : ∀ q q' j j', (P.R.io X).eval (P.x (P.pt q j)) = (P.R.io X).eval (P.x (P.pt q' j')) → q = q'

/-- An oracle: the f_i and the U_p. -/
abbrev Orc := P.Tup × (P.S → B[X])
/-- All challenges of a run. -/
structure Coins where
  α : Option P.I → F
  u : Fin P.nv → K
  r : Pt K
  hr : ∀ i, r i ∉ P.D i
  θ : K
  hθ : (minpoly k θ).natDegree = Module.finrank k K
  ξ : K
  s : Fin P.t → Fin P.n
/-- Messages and opened columns. -/
@[ext] structure View where
  g : F[X]
  p : Fin 3 → K[X]
  v : Fin P.k0 → K
  v0 : Fin P.k0 → K
  z : B[X]
  col : Fin P.t → P.Col
noncomputable def colAt (ω : P.Orc) (p : ℕ) : P.Col := (fun i => (ω.1 i).eval (P.x p), fun s => (ω.2 s).eval (P.x p))
noncomputable def gg (α : Option P.I → F) (ω : P.Orc) : F[X] :=
  ∑ s, Polynomial.C (P.κ s) * (ω.2 s).map (algebraMap B F) + ∑ i, Polynomial.C (α i) * (ω.1 i).map (algebraMap B F)
noncomputable def TT (X : Inst) (u : Fin P.nv → K) (r : Pt K) (W : P.Tab) : Fin 3 → K → K :=
  ![P.T0 X u W, P.T1 X u W (r 0), P.T2 X u W (r 0) (r 1)]
/-- The view that the prover's rules give on the oracle. -/
noncomputable def view (X : Inst) (ρ : P.Coins) (ω : P.Orc) : P.View where
  g := P.gg ρ.α ω
  p i := Lagrange.interpolate univ id (P.TT X ρ.u ρ.r (P.tab ω.1) i)
  v := P.w (P.tab ω.1) ρ.r
  v0 := P.w0 (P.tab ω.1) ρ.r
  z := P.zz ρ.r ρ.θ ρ.ξ ω.1
  col q := P.colAt ω (P.pt q (ρ.s q))
/-- The verifier's checks on a view. -/
def Accept (X : Inst) (ρ : P.Coins) (V : P.View) : Prop :=
  P.Checks X ρ.u ρ.r ρ.θ ρ.ξ V.g V.p V.v V.v0 V.z ∧
    ∀ q, P.FitG ρ.α V.g (P.pt q (ρ.s q)) (V.col q) ∧ P.FitZ ρ.r ρ.θ ρ.ξ V.z (P.pt q (ρ.s q)) (V.col q)
variable {P}
/-- The oracles of the honest prover on a witness; it draws one uniformly. What is not fixed here is a coin:
H in all components of the f_i with cells, N, Q on its ranges given the grid sum, f_M, U, phases 0, all of f'. -/
structure Hid.Hon (H : P.Hid) (wt : P.Wit) (ω : P.Orc) : Prop where
  df : ∀ i, (ω.1 i).degree < P.kk
  du : ∀ s, (ω.2 s).degree < P.kk
  cell : ∀ a (j : Fin P.k0), H.t' ≤ j → P.tab ω.1 (.inl (.inl a)) j = wt a j
  free : ∀ i c, (∀ row, P.loc row ≠ some (i, c)) → ∀ j : Fin P.k0,
    (¬ H.wd i ∧ H.t' ≤ j) ∨ (H.wd i ∧ i ≠ H.i' ∧ ¬ H.ph0 c) → P.co (P.R.comp c (ω.1 (some i))) j = 0
  q0 : ∀ b (j : Fin P.k0), P.Δ ≤ j → P.tab ω.1 (.inr (none, b)) j = 0
  q : ∀ e b (j : Fin P.k0), ¬ ((j : ℕ) < P.Δ ∧ H.ax j = e.1) → P.tab ω.1 (.inr (some e, b)) j = 0
  pad : P.pad (P.tab ω.1) = 0

theorem eta (r : Pt K) : ![r 0, r 1, r 2] = r := by funext i; fin_cases i <;> rfl
theorem poly_eval (T : K → K) (a : K) : (Lagrange.interpolate univ id T).eval a = T a :=
  Lagrange.eval_interpolate_at_node (v := id) T (Set.injOn_id _) (mem_univ a)
theorem poly_of {T : K → K} {p : K[X]} (d : p.natDegree < Fintype.card K) (e : ∀ a, p.eval a = T a) :
    Lagrange.interpolate univ id T = p :=
  (Lagrange.eq_interpolate_of_eval_eq (v := id) T (Set.injOn_id _) (degree_le_natDegree.trans_lt (by exact_mod_cast d))
    fun a _ => e a).symm
theorem TT_pd (X u r W i) : PD (P.d i) (P.TT X u r W i) := by
  fin_cases i
  exacts [P.T0_pd _ _ _, P.T1_pd _ _ _ _, P.T2_pd _ _ _ _ _]
theorem fitG (α) (ω : P.Orc) (p) : P.FitG α (P.gg α ω) p (P.colAt ω p) := by
  simp [FitG, gg, colAt, eval_finset_sum, eval_map, eval₂_hom]
theorem fitZ (r θ ξ) (ω : P.Orc) (p) : P.FitZ r θ ξ (P.zz r θ ξ ω.1) p (P.colAt ω p) := by
  simp only [FitZ, zz, colAt, eval_finset_sum, eval_mul]
theorem Hid.lhs_eq (H : P.Hid) {wt wt' : P.Wit} (h : ∀ a (j : Fin P.k0), H.t' ≤ j → wt a j = wt' a j) (X ι) :
    P.lhs X wt ι = P.lhs X wt' ι :=
  sum_congr rfl fun a _ => sum_congr rfl fun s _ => by rw [H.blind s _ _ _ fun j hj => by rw [h a j hj]]

/-- **Completeness**: perfect, at all challenges. -/
theorem Hid.complete (H : P.Hid) {X : Inst} {wt : P.Wit} (rel : P.Rel X wt) {ω : P.Orc} (h : H.Hon wt ω) (ρ : P.Coins) :
    P.Accept X ρ (P.view X ρ ω) := by
  refine ⟨⟨?_, fun i => ?_, P.zz_deg ρ.hθ _ _ h.df, fun j hj => ?_, ?_, ?_, ?_, ?_, P.read ρ.hθ _ _ h.df⟩,
    fun q => ⟨fitG _ _ _, fitZ _ _ _ _ _⟩⟩
  · exact PolyMultLevels.deg_add_lt (PolyMultLevels.deg_sum_lt _ fun s _ => PolyMultLevels.deg_mul_lt (d := 0) (by simp) (degree_map_le.trans_lt (h.du s)) le_rfl)
      (PolyMultLevels.deg_sum_lt _ fun s _ => PolyMultLevels.deg_mul_lt (d := 0) (by simp) (degree_map_le.trans_lt (h.df s)) le_rfl)
  · obtain ⟨p, d, e⟩ := TT_pd X ρ.u ρ.r (P.tab ω.1) i
    exact (congrArg natDegree (poly_of (d.trans_lt (H.dq i)) e)).trans_le d
  · have : ∀ e b, P.tab ω.1 (.inr (some e, b)) j = 0 := fun e b => h.q e b j fun z => absurd z.1 (not_lt.2 hj)
    simp [view, w0, wide, h.q0 _ j hj, this]
  · simp only [view, poly_eval, TT, Matrix.cons_val_zero]
    rw [P.total, h.pad, add_zero]
    exact sum_congr rfl fun ι _ => by rw [H.lhs_eq h.cell, rel.2]
  · simp only [view, poly_eval]; rfl
  · simp only [view, poly_eval]; rfl
  · simp only [view, poly_eval]
    exact congrArg (P.Φ X ρ.u (P.tab ω.1)) (eta ρ.r)

/-- The challenges of a transcript of the IOP. -/
def coinsOf (ρ1 ρ2 ρ3 ρ4 ρ5 ρ : P.Chal) : P.Coins where
  α := ρ1.α
  u := ρ1.u
  r := ![ρ2.r0, ρ3.r1, ρ4.r2]
  hr i := by fin_cases i; exacts [ρ2.2.1.1.2, ρ3.2.1.2.1.2, ρ4.2.1.2.2.2]
  θ := ρ5.θ
  hθ := ρ5.2.2.1.1.2
  ξ := ρ5.ξ
  s := ρ.2.2.2
/-- Accept is the verifier of the IOP. -/
theorem V_iff (half : P.Half) (X : Inst) (e1 e2 e3 e4 e5 : P.Chal × P.Msg) (ρ : P.Chal) (f : ℕ → P.Col) :
    (P.iop half).V X [e5, e4, e3, e2, e1] ρ f ↔ P.Accept X (coinsOf e1.1 e2.1 e3.1 e4.1 e5.1 ρ)
      ⟨e1.2.g, ![e1.2.p, e2.2.p, e3.2.p], e4.2.v, e4.2.v0, e5.2.z, fun q => f (P.pt q (ρ.2.2.2 q))⟩ :=
  and_congr Iff.rfl ⟨fun h q => h _ (mem_image_of_mem _ (mem_univ q)), fun h p hp => by
    obtain ⟨q, -, rfl⟩ := mem_image.1 hp; exact h q⟩

/-! Linear structure. -/
theorem co_add (p p' : k[X]) : P.co (p + p') = P.co p + P.co p' := funext fun j => by simp [co]
theorem co_sub (p p' : k[X]) : P.co (p - p') = P.co p - P.co p' := funext fun j => by simp [co]
theorem co_zero : P.co 0 = 0 := funext fun j => by simp [co]
theorem co_low {p : k[X]} {m : ℕ} (h : p.degree < m) {j : Fin P.k0} (hj : m ≤ j) : P.co p j = 0 := by
  have hc : ∀ i, IsUnit (P.xb i).leadingCoeff := fun i => (leadingCoeff_ne_zero.2 (P.xb.ne_zero i)).isUnit
  have m : p ∈ Submodule.span k ((P.xb.basis hc) '' Set.Iio m) := by
    rw [show (P.xb.basis hc : ℕ → k[X]) = P.xb from funext (P.xb.basis_eq_self hc), P.xb.span_degreeLT fun i _ => hc i]
    exact mem_degreeLT.2 h
  rw [Module.Basis.mem_span_image] at m
  by_contra z
  exact absurd (m (Finsupp.mem_support_iff.2 z)) (not_lt.2 hj)
theorem co_enc (v : Fin P.k0 → k) : P.co (∑ j, v j • P.xb j) = v := funext fun j => by
  have hc : ∀ i, IsUnit (P.xb i).leadingCoeff := fun i => (leadingCoeff_ne_zero.2 (P.xb.ne_zero i)).isUnit
  simp only [co, ← P.xb.basis_eq_self hc, map_sum, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, Fin.val_inj]
theorem tab_add (φ φ' : P.Tup) : P.tab (φ + φ') = P.tab φ + P.tab φ' := funext fun row => by
  simp only [tab, Pi.add_apply]; cases P.loc row <;> simp [co_add]
theorem tab_sub (φ φ' : P.Tup) : P.tab (φ - φ') = P.tab φ - P.tab φ' := funext fun row => by
  simp only [tab, Pi.sub_apply]; cases P.loc row <;> simp [co_sub]
theorem w_add (W W' : P.Tab) (z) : P.w (W + W') z = P.w W z + P.w W' z := funext fun j => by
  simp only [w, wide, interp, Pi.add_apply, map_add, add_mul, mul_add, sum_add_distrib]; ring
theorem w0_add (W W' : P.Tab) (z) : P.w0 (W + W') z = P.w0 W z + P.w0 W' z := funext fun j => by
  simp only [w0, wide, Pi.add_apply, map_add, add_mul, mul_add, sum_add_distrib]; ring
theorem Ψ_add (z) (v v' : Fin P.k0 → K) : P.Ψ z (v + v') = P.Ψ z v + P.Ψ z v' := by
  simp only [Ψ, Pi.add_apply, mul_add, sum_add_distrib]
theorem pad_add (W W' : P.Tab) : P.pad (W + W') = P.pad W + P.pad W' := by
  simp only [pad, w0_add, Ψ_add, sum_add_distrib]
theorem gg_add (α) (ω δ : P.Orc) : P.gg α (ω + δ) = P.gg α ω + P.gg α δ := by
  simp only [gg, Prod.fst_add, Prod.snd_add, Pi.add_apply, Polynomial.map_add, mul_add, sum_add_distrib]; ring
theorem zz_add (r θ ξ) (φ φ' : P.Tup) : P.zz r θ ξ (φ + φ') = P.zz r θ ξ φ + P.zz r θ ξ φ' := by
  simp only [zz, Pi.add_apply, mul_add, sum_add_distrib]
theorem colAt_add (ω δ : P.Orc) (p) : P.colAt (ω + δ) p = P.colAt ω p + P.colAt δ p := by
  ext <;> simp [colAt]
theorem Hid.Hon.add {H : P.Hid} {wt : P.Wit} {ω δ : P.Orc} (h : H.Hon wt ω) (h' : H.Hon 0 δ) : H.Hon wt (ω + δ) where
  df i := PolyMultLevels.deg_add_lt (h.df i) (h'.df i)
  du i := PolyMultLevels.deg_add_lt (h.du i) (h'.du i)
  cell a j hj := by simp [tab_add, h.cell a j hj, h'.cell a j hj]
  free i c n j hj := by simp [co_add, h.free i c n j hj, h'.free i c n j hj]
  q0 b j hj := by simp [tab_add, h.q0 b j hj, h'.q0 b j hj]
  q e b j hj := by simp [tab_add, h.q e b j hj, h'.q e b j hj]
  pad := by rw [Prod.fst_add, tab_add, pad_add, h.pad, h'.pad, add_zero]
theorem Hid.Hon.sub {H : P.Hid} {wt : P.Wit} {ω ω' : P.Orc} (h : H.Hon wt ω) (h' : H.Hon wt ω') : H.Hon 0 (ω - ω') where
  df i := PolyMultLevels.deg_sub_lt (h.df i) (h'.df i)
  du i := PolyMultLevels.deg_sub_lt (h.du i) (h'.du i)
  cell a j hj := by simp [tab_sub, h.cell a j hj, h'.cell a j hj]
  free i c n j hj := by simp [co_sub, h.free i c n j hj, h'.free i c n j hj]
  q0 b j hj := by simp [tab_sub, h.q0 b j hj, h'.q0 b j hj]
  q e b j hj := by simp [tab_sub, h.q e b j hj, h'.q e b j hj]
  pad := by
    have := pad_add (P.tab (ω - ω').1) (P.tab ω'.1)
    rw [← tab_add, ← Prod.fst_add, sub_add_cancel, h.pad, h'.pad, add_zero] at this
    exact this.symm

variable (P) in
/-- The partial sums of Psi alone. -/
noncomputable def SS (r : Pt K) (W : P.Tab) : Fin 3 → K → K :=
  ![fun a => ∑ b ∈ P.D 1, ∑ c ∈ P.D 2, P.Ψ ![a, b, c] (P.w0 W ![a, b, c]),
    fun b => ∑ c ∈ P.D 2, P.Ψ ![r 0, b, c] (P.w0 W ![r 0, b, c]), fun c => P.Ψ ![r 0, r 1, c] (P.w0 W ![r 0, r 1, c])]
theorem Hid.TT_add (H : P.Hid) (X u r) (W W' : P.Tab) (h : ∀ z (j : Fin P.k0), H.t' ≤ j → P.w W' z j = 0) :
    P.TT X u r (W + W') = P.TT X u r W + P.SS r W' := by
  have : ∀ z, P.Φ X u (W + W') z = P.Φ X u W z + P.Ψ z (P.w0 W' z) := fun z => by
    rw [Φ, Φ, w0_add, Ψ_add, add_assoc]
    congr 1
    exact sum_congr rfl fun s _ => by rw [H.blind s _ (P.w W z) _ fun j hj => by simp [w_add, h z j hj]]
  funext i a
  fin_cases i <;> simp [TT, SS, T0, T1, T2, this, sum_add_distrib]
/-- The shifts of the oracle that keep the view at coins ρ; they read neither instance nor witness. -/
def Hid.Ker (H : P.Hid) (ρ : P.Coins) (δ : P.Orc) : Prop :=
  H.Hon 0 δ ∧ P.gg ρ.α δ = 0 ∧ P.SS ρ.r (P.tab δ.1) = 0 ∧ P.w (P.tab δ.1) ρ.r = 0 ∧ P.w0 (P.tab δ.1) ρ.r = 0 ∧
    P.zz ρ.r ρ.θ ρ.ξ δ.1 = 0 ∧ ∀ q, P.colAt δ (P.pt q (ρ.s q)) = 0
theorem Hid.view_add (H : P.Hid) (X) (ρ : P.Coins) (ω : P.Orc) {δ : P.Orc} (h : H.Hon 0 δ) :
    P.view X ρ (ω + δ) = P.view X ρ ω ↔ H.Ker ρ δ := by
  have key : P.w (P.tab δ.1) ρ.r = 0 → P.TT X ρ.u ρ.r (P.tab ω.1 + P.tab δ.1) =
      P.TT X ρ.u ρ.r (P.tab ω.1) + P.SS ρ.r (P.tab δ.1) := fun e => H.TT_add _ _ _ _ _ fun z j hj => by
    have := congrFun e j
    simp only [w, interp, h.cell _ j hj, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, zero_add, mul_eq_zero] at this ⊢
    exact Or.inr (this.resolve_left (P.L_ne (ρ.hr 2)))
  simp only [View.ext_iff, view, Prod.fst_add, tab_add, gg_add, w_add, w0_add, zz_add, colAt_add, add_eq_left, Hid.Ker, h,
    true_and, funext_iff (f := fun q : Fin P.t => _ + _)]
  refine and_congr_right fun _ => and_congr_left fun e => ?_
  rw [key e.1]
  refine ⟨fun z => funext fun i => funext fun a => ?_, fun z => by rw [z, add_zero]⟩
  simpa only [poly_eval, Pi.add_apply, add_eq_left, Pi.zero_apply] using congrArg (eval a) (congrFun z i)
end Par
end FlatLedger.PaymentProof
