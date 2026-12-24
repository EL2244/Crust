import Join.EightRoundType
import Join.NodesNest
/-! The eight-round node as a type of a Kit: its verifier is hash-linear with one vector and one form on bits, and a node
whose slots are laid out meets all that a node type must meet. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.NodeRounds.Sys Seven
variable {C : Car} {B K' Cp : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype Cp]
namespace Eight
variable {k1 k2 : ℕ} (Y : Eight C F2 B K' k1 k2)
/-- Where the messages stand among the symbols V; their lengths give the degrees. -/
structure Enc (V : Type) where
  g : (V → B) →ₗ[B] K'[X]
  P : Fin 4 → Option (Fin Y.N0.cb) → (V → B) →ₗ[B] C.K[X]
  Jw : (V → B) →ₗ[B] C.K[X]
  v : Fin Y.N0.k → (V → B) →ₗ[B] C.K
  g' : (V → B) →ₗ[B] B[X]
  col : Y.P.Q' → Y.I1 × Y.I2 → V
  dg : ∀ s, (g s).degree < (Y.P.μ * Y.N0.k + Y.N0.r : ℕ) ∧ (g' s).natDegree ≤ Y.P.μ * Y.N0.k - 1 + (Y.P.μ * (Y.N0.w + 1) - 1)
  dP : ∀ s (c : Fin Y.N0.cb), (P 0 c s).natDegree ≤ (Y.N0.d + 1) * k1 ∧ (P 1 c s).natDegree ≤ (Y.N0.d + 1) * (Fintype.card Y.A2 - 1) ∧
    (P 2 c s).natDegree ≤ 2 * (Y.N0.m + Y.nf) - 2
  dE : ∀ s, (P 0 none s).natDegree ≤ k1 ∧ (P 1 none s).natDegree ≤ Y.np - 1 + (Fintype.card Y.A2 - 1) ∧
    (Jw s).natDegree ≤ Y.N0.d * (Y.N0.cb - 1) ∧ (P 3 none s).natDegree ≤ 2 * (Y.N0.cb - 1)
variable {Y} {V : Type} [Fintype V] (e : Y.Enc V) (nv : C.Rec → Fin Y.N0.cb → C.K)
structure Enc.Reads (r : C.Rec) (s : V → B) (b : C.Body) : Prop where
  g : Y.mg (b.m 1) = e.g s
  P : ∀ c, Y.mP 0 (b.m 2) c = e.P 0 c s ∧ Y.mP 1 (b.m 3) c = e.P 1 c s ∧ Y.mP 2 (b.m 4) c = e.P 2 c s ∧ Y.mP 3 (b.m 5) c = e.P 3 c s
  Jw : Y.mJ (b.m 5) = e.Jw s
  v : Y.mv (b.m 6) = fun n => e.v n s
  g' : Y.m8 (b.m 7) = e.g' s
  col : ∀ q i, Y.orc b.col i (Y.P.op (Y.c8 (r.st 7).ρ) q) = s (e.col q i)
section
variable (r : C.Rec)
variable (Y) in
def x (i : ℕ) : C.K := Y.cK (r.st i).ρ
/-- The affine tests: four a slot, four for the evaluation, two a column. -/
noncomputable def Enc.lin : (Fin Y.N0.cb × Fin 4) ⊕ Fin 4 ⊕ Y.P.Q' × Bool → Af B C.K V
  | .inl (c, i) => (![∑ a, evB (Y.N0.p1 a) (e.P 0 c), ∑ b, evB (Y.N0.p2 b) (e.P 1 c) - evB (Y.x r 2) (e.P 0 c),
      (lcoeff _ (Y.N0.m + Y.nf - 1)).restrictScalars B ∘ₗ e.P 2 c - evB (Y.x r 3) (e.P 1 c),
      evB (Y.x r 4) (e.P 2 c) - nv r c • evB (Y.z c) e.Jw] i, 0)
  | .inr (.inl i) => ![(∑ a, (Y.c2 (r.st 1).ρ).2.1 a • evB (Y.N0.p1 a) (e.P 0 none), -Y.ev (r.st 2).cl),
      (∑ b, evB (Y.N0.p2 (Y.pi b)) (e.P 1 none) - evB (Y.x r 2) (e.P 0 none), 0),
      (∑ c, evB (Y.z c) (e.P 3 none) - evB (Y.x r 3) (e.P 1 none), 0),
      (evB (Y.x r 5) (e.P 3 none) - ∑ n, (Y.X r.hd).UZ (Y.c2 (r.st 1).ρ).2.2 (Y.x r 3) (Y.x r 5) n • e.v n, 0)] i
  | .inr (.inr (q, false)) => let p := algebraMap B K' (Y.P.op (Y.c8 (r.st 7).ρ) q).1
      ((IsScalarTower.toAlgHom B K' C.K).toLinearMap ∘ₗ ((leval p).restrictScalars B ∘ₗ e.g -
        ∑ i, (psi (Y.c1 (r.st 0).ρ) i).eval p • Algebra.linearMap B K' ∘ₗ LinearMap.proj (e.col q i)), 0)
  | .inr (.inr (q, true)) => let p : B := (Y.P.op (Y.c8 (r.st 7).ρ) q).1
      (Algebra.linearMap B C.K ∘ₗ (leval p ∘ₗ e.g' - ∑ i, (Y.P.ψu (Y.N r.hd) ((Y.X r.hd).u (Y.x r 2) (Y.x r 3) (Y.x r 5))
        (Y.c7 (r.st 6).ρ) i).eval p • LinearMap.proj (e.col q i)), 0)
end
/-- The test on gates and the test on bits. -/
noncomputable def Enc.two : HLin (gates Y.N0) fun (r : C.Rec) (s : V → B) =>
    (e.Jw s).eval (Y.x r 5) = (vp ((Y.X r.hd).gs (Y.c2 (r.st 1).ρ).1 (Y.x r 2) (Y.x r 3) fun n => e.v n s)).eval (Y.x r 4) ∧
    aeval (Y.c7 (r.st 6).ρ).1 (Y.P.y.rd (e.g' s)) = ∑ n, e.v n s * (Y.c7 (r.st 6).ρ).1 ^ (n : ℕ) where
  Bf := Unit
  Ve := Unit
  Cn := Bool
  ub x _ := cond x 1 0
  a r x := (cond x (-∑ n : Fin _, (Y.c7 (r.st 6).ρ).1 ^ (n : ℕ) • e.v n) (∑ φ : Fin Y.nf, Y.x r 4 ^ (Y.N0.m + φ) •
    ∑ n, (Y.X r.hd).Ul (Y.c2 (r.st 1).ρ).1 (Y.x r 2) (Y.x r 3) φ n • e.v n - evB (Y.x r 5) e.Jw), 0)
  γ r _ := (aeval (Y.c7 (r.st 6).ρ).1).toLinearMap ∘ₗ Y.P.y.rd ∘ₗ e.g'.restrictScalars F2
  va _ _ n := (e.v n, 0)
  g r x _ j := cond x 0 (Y.x r 4 ^ (j : ℕ))
  iff r s := by
    simp only [Bool.forall_bool, Af.ev, cond_true, cond_false, add_zero, zero_mul, one_mul, sum_const_zero, Fintype.sum_unique,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, evB_eq,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, gates, vp, eval_finset_sum, eval_mul,
      eval_C, eval_pow, eval_X, Fin.sum_univ_add, Wide.gs, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
      Fin.val_natAdd, eval_add]
    simp only [mul_comm _ (_ ^ _)]
    refine and_congr ?_ ?_ <;> constructor <;> intro h <;> first | linear_combination h | linear_combination -h
noncomputable def Enc.hlin := (HLin.lin (gates Y.N0) fun r => e.lin nv r).and e.two
theorem Enc.lin_iff (cb : 0 < Y.N0.cb) {r s b} (h : e.Reads r s b) : ((∀ x, (e.lin nv r x).ev s = 0) ∧
    (e.Jw s).eval (Y.x r 5) = (vp ((Y.X r.hd).gs (Y.c2 (r.st 1).ρ).1 (Y.x r 2) (Y.x r 3) fun n => e.v n s)).eval (Y.x r 4) ∧
    aeval (Y.c7 (r.st 6).ρ).1 (Y.P.y.rd (e.g' s)) = ∑ n, e.v n s * (Y.c7 (r.st 6).ρ).1 ^ (n : ℕ)) ↔
    ∀ c, Y.acc r.hd b.col c (nv r c) (b.τ 7) (r.past 7) (r.st 7).ρ := by
  simp only [Body.τ, Rec.past, acc, h.g, h.P, h.Jw, h.v, h.g', Sum.forall, Prod.forall, Fin.forall_fin_succ, Bool.forall_bool,
    IsEmpty.forall_iff, and_true, lin, Af.ev, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, evB_eq, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, map_eq_zero, sub_eq_zero, add_neg_eq_zero, lcoeff_apply, Algebra.linearMap_apply,
    LinearMap.proj_apply, ← h.col]
  obtain ⟨d1, d2, d3, d4⟩ := e.dE s
  exact ⟨fun ⟨⟨a, ⟨b1, b2, b3, b4⟩, d⟩, g1, g2⟩ c => ⟨by simpa using (e.dP s c).1, by simpa using d1, (e.dP s c).2.1, d2,
      (e.dP s c).2.2, d3, d4, by simpa using (a c).1, (a c).2.1, (a c).2.2.1, (a c).2.2.2, g1, b1, b2, b3, b4,
      (e.dg s).1, (e.dg s).2, g2, d⟩,
    fun a => have z := a ⟨0, cb⟩
      ⟨⟨fun c => ⟨by simpa using (a c).c1, (a c).c2, (a c).c3, (a c).c4⟩, ⟨z.e1, z.e2, z.e3, z.e4⟩, z.tail.c6⟩, z.c5, z.tail.c5⟩⟩
variable (Y)
/-- The point of block c, the coins of the other blocks, and their share of the evaluation. -/
def pt (c : Fin Y.N0.cb) (ρ : C.Chal) := ((Y.c2 ρ).2.1, fun t => (Y.c2 ρ).2.2 (c, t))
def off (c : Fin Y.N0.cb) (ρ : C.Chal) (t : Fin Y.N0.cb × Fin (k2 + 1)) : C.K := if t.1 = c then 0 else (Y.c2 ρ).2.2 t
def side (hd : C.Hd) (W : (Y.N hd).Rows) (c : Fin Y.N0.cb) (ρ : C.Chal) : C.K :=
  ∑ a, (Y.c2 ρ).2.1 a * ∑ t : Fin Y.N0.cb × Fin (k2 + 1), (Y.N hd).word W t.1 a t.2 * Y.off c ρ t
theorem joint_eq (hd W c ρ) : Y.joint hd W ρ =
    ∑ a, ∑ t, (Y.pt c ρ).1 a * (Y.N hd).word W c a t * (Y.pt c ρ).2 t + Y.side hd W c ρ := by
  simp only [joint, side, pt, off, ← sum_add_distrib, mul_assoc, ← mul_sum, ← mul_add, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => congrArg _ ?_
  rw [← add_sum_erase _ _ (mem_univ c), ← add_sum_erase _ _ (mem_univ c)]
  simp only [if_true, mul_zero, sum_const_zero, zero_add]
  exact congrArg _ (sum_congr rfl fun c' h => by simp only [if_neg (ne_of_mem_erase h)])
theorem pt_unif {μ : Law C.Chal} (u : Unif μ Y.c2) (c p p' r) :
    μ.P (fun ρ => Y.pt c ρ = p ∧ Y.off c ρ = r) = μ.P fun ρ => Y.pt c ρ = p' ∧ Y.off c ρ = r := by
  refine (unif_pr u fun x => (x.2.1, fun t => x.2.2 (c, t)) = p ∧ (fun t => if t.1 = c then 0 else x.2.2 t) = r).trans
    (Eq.trans ?_ (unif_pr u fun x => (x.2.1, fun t => x.2.2 (c, t)) = p' ∧ (fun t => if t.1 = c then 0 else x.2.2 t) = r).symm)
  rw [← ClaimLayer.Pr_equiv (Equiv.addRight (0, p.1 - p'.1, fun t => if t.1 = c then p.2 t.2 - p'.2 t.2 else 0))]
  refine ClaimLayer.Pr_congr fun x => and_congr ?_ (iff_of_eq (congrArg (· = r) (funext fun t => by split_ifs with h <;> simp [h])))
  have : ∀ a b c : C.K, a + (b - c) = b ↔ a = c := fun a b c => ⟨fun h => by linear_combination h, fun h => by simp [h]⟩
  simp [Prod.ext_iff, funext_iff, this]
noncomputable abbrev nd (law : ℕ → Law C.Chal) (ε : ℕ → ℝ) : Nd C k1 k2 :=
  ⟨7, Fintype.card Y.P.Q', Y.pos, fun _ hd f c => Y.acc hd f (Y.sl c), fun hd c l p => Y.nat hd c l p.tail, fun _ => Y.bad law ε,
    fun c => Y.pt (Y.sl c), fun _ hd f c τ l => (Y.N hd).word (Y.named hd f τ l) (Y.sl c), fun c => canon (Y.off (Y.sl c)),
    fun hd f c τ l => Y.side hd (Y.named hd f τ l) (Y.sl c)⟩
end Eight

variable {R : Kit C} {Z : Sponge B C.K Cp} {Y : Bytes R.sys Z} {id : C.Ty}
/-- A child that is an eight-round node. -/
noncomputable def Lay.eight (L : Lay Y id) {Gk Gm : Type} [Fintype Gm] {ga : Gm → (Gk → C.K) → C.K}
    {N : Eight C F2 B K' _ _} {law ε} (k : R.kind id = .inr (N.nd law ε))
    (cb : 0 < N.N0.cb) (ls : Fin N.N0.cb → C.Sl) (sl : ∀ c, N.sl (ls c) = c) (slots : ∀ c, c ∈ R.slots id ↔ ∃ x, ls x = c)
    (e : N.Enc _) (m : Among ga (gates N.N0)) (rd : ∀ r u ys b, r.id = id → L.Range r → L.Shows r u ys b → e.Reads r u b)
    {q} (fix : L.Fixed q 7) : L.Ver ga where
  A := _
  t := (HLin.pure ga q).and ((e.hlin fun r c => R.dn (r.nv (ls c))).regate m)
  acc r u ys b h g s := by
    subst h
    simp only [Sys.Accepts, Rec.pre, k, Sum.elim_inr, slots, forall_exists_index, forall_apply_eq_imp_iff, sl]
    exact and_congr (fix r u ys b rfl g s) (e.lin_iff _ cb (rd r u ys b rfl g s))
variable {R0 : Kit C} {Y : Bytes R0.sys Z}
variable (R Y id) in
/-- What an eight-round type must meet. Each slot is laid out, or its equations are assumed to give validity (Laid). -/
structure EightOK (N : Eight C F2 B K' (R.rd id).k1 (R.rd id).k2) : Prop where
  kind : R.kind id = .inr (N.nd (R.law id) (R.ε id))
  emb_inj : Function.Injective (R.emb id)
  en_inj : Function.Injective R.en
  ok : N.OK (R.law id) (R.ε id)
  tr : N.N0.tr = Algebra.trace F2 B
  ev : ∀ cl c, R.ev cl c = N.ev cl
  ix : ∀ z, N.ix z < R.ℓ id
  laid : ∀ hd, ∀ c ∈ R.slots id, Laid Y id R hd c (N.N hd) (N.sl c) (N.Γ hd c) fun Ω => R.emb id fun z => Ω z.1 z.2
theorem EightOK.ty {N : Eight C F2 B K' _ _} (h : EightOK R id Y N) : R.TyOK id where
  last := by simp [h.kind]
  pos ρ := by
    simp only [h.kind, Sum.elim_inr]
    exact ⟨univ_nonempty.image _, image_subset_iff.mpr fun _ _ => mem_range.mpr (h.ix _), card_image_le⟩
  loc r b f f' e p a := by
    subst e
    have := a.2
    refine ⟨a.1, ?_⟩
    simp only [Sys.rpos, Rec.pre, h.kind, Sum.elim_inr] at this p ⊢
    exact fun c hc => N.acc_local p (this c hc)
  small p c l e := by subst e; simp only [h.kind, Sum.elim_inr]; exact Eight.small h.ok _ _ _ _ _ _ _
  ε0 := h.ok.ε0
  ev := by simp [h.kind]
  leaf l := absurd l (by simp [Kit.leaf, h.kind])
  node _ := by
    refine ⟨fun hd c p p' q => by simp only [h.kind, Sum.elim_inr]; exact canon_pt (N.pt_unif h.ok.coins.2.1 _ p p') q,
      fun p c l e => ?_, ?_⟩
    · subst e
      refine ⟨fun ρ a => ∑ t, (N.N p.hd).word (N.named p.hd p.f p.τ p.past) t.1 a t.2 * N.off (N.sl c) ρ t, fun ρ => ?_⟩
      simp only [h.kind, Sum.elim_inr, canon_eq (N.off (N.sl c))]; rfl
    intro r b f c l e hc ad acc nv nb
    subst e
    have a := acc.2
    simp only [Sys.NoBad, Rec.pre, h.kind, Sum.elim_inr] at a nv nb
    replace a := a c hc
    rw [nv, Kit.dn, Function.leftInverse_invFun h.en_inj] at a
    obtain ⟨e2, e3⟩ := Eight.node h.ok (R := l) a nb
    simp only [Rec.pre, Sys.eval, h.kind, Sum.elim_inr, Function.leftInverse_invFun h.emb_inj _, h.ev]
    have := (h.laid r.hd c hc).valid (h.ok.wide r.hd).ok h.tr b.y ad e2
    beta_reduce at this
    exact ⟨this, e3.trans (N.joint_eq _ _ _ _)⟩
end LoggedLedger
