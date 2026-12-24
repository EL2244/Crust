import PinKnowledgeSoundness
import BlockFoldResidueForm
import Support.UnequalClassBounds
import QueryRoundCoverage

/-! Round-by-round knowledge soundness with an explicit verifier and an explicit extractor.
T = σ, b = deg σ, κ = d = k-1, λ = co hT ζ (b-1), {r} = rep hT ζ r. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts PinRoundKnowledge Pt Fold
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- same tree, leaves implied -/
inductive Sim : Pt Prop → Pt Prop → Prop
  | ret {a b : Prop} : (a → b) → Sim (.ret a) (.ret b)
  | round {ε M C fin k k'} : (∀ m c, Sim (k m c) (k' m c)) →
      Sim (.round ε M C fin k) (.round ε M C fin k')
lemma Sim.bind {α : Type} (t : Pt α) {f g : α → Pt Prop} (h : ∀ a, Sim (f a) (g a)) :
    Sim (t.bind f) (t.bind g) := by
  induction t with
  | ret a => exact h a
  | round ε M C fin k ih => exact .round ih
lemma Sim.holds {t t' : Pt Prop} (h : Sim t t') : Holds id t → Holds id t' := by
  induction h with
  | ret h => intro k; cases k with | ret k => exact .ret (h k)
  | round _ ih => intro k; cases k with | round bad a b => exact .round bad a fun m c e => ih m c (b m c e)
lemma Sim.wins {t t' : Pt Prop} (h : Sim t t') : Wins id t → Wins id t' := by
  induction h with
  | ret h => intro k; cases k with | ret k => exact .ret (h k)
  | round _ ih => intro k; cases k with | round m b => exact .round m fun c => ih m c (b c)

section Ext
variable {F ι R A : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [AddCommGroup A] [Module F A]
open Classical in
/-- The extractor: any transversal a-set E of passing points, any nonzero kernel vector l on E,
(p_l, g_l) divided by the gcd. -/
noncomputable def ext (x : ι → F) (v : ι → R → F) (κ a : ℕ) (W : ι → A) (ok : ι → Prop) : PG F R :=
  let E := epsilon fun E : Finset ι => Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s
  let l := epsilon fun l : ι → F => l ∈ dual x κ E ∧ l ≠ 0 ∧ ∑ s, l s • W s = 0
  epsilon fun π : PG F R => ∃ d, Red π ∧ (pg x v E l).1 = d * π.1 ∧ ∀ i, (pg x v E l).2 i = d * π.2 i

theorem good_ext {x : ι → F} {v : ι → R → F} {κ a : ℕ} {W : ι → A} {ok : ι → Prop}
    {Pw : PG F R → Prop} (h : Good x v κ a W ok Pw) : Pw (ext x v κ a W ok) := by
  unfold ext
  extract_lets E l
  obtain ⟨e1, e2, e3⟩ : Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s := Classical.epsilon_spec h.1
  obtain ⟨π, r, k, w⟩ := h.2 E e1 e2 e3
  obtain ⟨l1, l2, l3⟩ : l ∈ dual x κ E ∧ l ≠ 0 ∧ ∑ s, l s • W s = 0 := Classical.epsilon_spec k.1
  obtain ⟨s, hs⟩ := Function.ne_iff.1 l2
  have sE : s ∈ E := by_contra fun n => hs (l1.1 s n)
  have hp : (pg x v E l).1 ≠ 0 := fun e => by
    have := P_eval (x := x) sE l
    rw [show P x E l = 0 from e, eval_zero] at this
    exact mul_ne_zero hs (Z_ne e1 sE) this.symm
  obtain ⟨d, r', a1, a2⟩ := Classical.epsilon_spec (p := fun π : PG F R => ∃ d, Red π ∧
    (pg x v E l).1 = d * π.1 ∧ ∀ i, (pg x v E l).2 i = d * π.2 i) (exists_comm.1 (reduce _ hp))
  refine (PinProtocolCounts.red_eq r r' (funext fun i => ?_)) ▸ w
  have d0 : d ≠ 0 := fun e => hp (by rw [a1, e, zero_mul])
  have := congrFun (k.2 l l1 l3) i
  simp only [cross, Pi.zero_apply] at this ⊢
  rw [a1, a2] at this
  refine (mul_eq_zero.1 ?_).resolve_left d0
  linear_combination this
end Ext

/-- public data.  X statements, St end states of Π, H the message before ζ, Im mask rows. -/
structure XP (F R J K Im Ω X St H Qs : Type) [Field F] [Field K] (b : ℕ) where
  T : F[X]
  hT : Blk T b
  Xc : Fin b → F[X]
  hX : ∀ c, (Xc c).degree = (c : ℕ)
  Xs : Fin b → F[X]
  hS : DualB hT Xc Xs
  ξ : Ω → J → K
  φ : Ω → J → R → K
  mid : X → Ω → (J → K) → Pt St
  Bh : St → R → Fin b → K[X]
  dB : ℕ
  hB : ∀ s i c, (Bh s i c).natDegree ≤ dB
  hp : H → K[X]
  dh : ℕ
  ck : X → St → H → Prop
  Zs : Finset K
  im : Im → R
  pos : Qs → Finset F

variable {F ι R J K Im Ω X St H Qs : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K] [Fintype Im] [DecidableEq Im]
  [Fintype Ω] [Fintype Qs] {b : ℕ} (P : XP F R J K Im Ω X St H Qs b)

instance (ζ : K) : Finite (Rt P.T ζ) := rt_finite P.hT ζ

namespace XP
/-- {r}(x) -/
noncomputable def ev (ζ : K) (r : Rt P.T ζ) (x : F) : K := (rep P.hT ζ r).eval (algebraMap F K x)
/-- λ -/
noncomputable def la (ζ : K) (r : Rt P.T ζ) : K := co P.hT ζ (b - 1) r
/-- ψ_i = Σ_c B_ic(ζ) X*_c -/
noncomputable def psi (s : St) (ζ : K) (i : R) : Rt P.T ζ :=
  ∑ c, (P.Bh s i c).eval ζ • aeval (th P.T ζ) (P.Xs c)

/-- a form of the claim test: claim vector, functional checked against h(ζ), numerator (δ, y', x, v) -/
structure Form where
  ψ : St → ∀ ζ : K, R → Rt P.T ζ
  lam : St → ∀ ζ : K, Rt P.T ζ → K
  num : St → ∀ ζ : K, Rt P.T ζ → Rt P.T ζ → F → (R → F) → K

/-- the reduced test: Σ {δψ_i}(x) v_i - {δ y'}(x) -/
noncomputable def reduced : P.Form where
  ψ := P.psi
  lam _ := P.la
  num s ζ δ y' x w := ∑ i, w i • P.ev ζ (δ * P.psi s ζ i) x - P.ev ζ (δ * y') x
/-- constant ψ: ψ_i = u_i ∈ K, check <ta, coordinates of y'> = h(ζ), g'(x)(<u,v> - y'(x)) -/
noncomputable def const (u : St → R → K) (ta : St → Fin b → K) : P.Form where
  ψ s _ i := algebraMap K _ (u s i)
  lam s ζ y' := ∑ c, ta s c * P.la ζ (aeval (th P.T ζ) (P.Xs c) * y')
  num s ζ δ y' x w := P.ev ζ δ x * (∑ i, w i • u s i - P.ev ζ y' x)

/-- coins of the projection: per row l, (γ_j)_j, δ, (γ''_i)_i -/
abbrev Coin (η : ℕ) (ζ : K) := Fin η → ((J → K) × Rt P.T ζ) × (Im → F)
noncomputable instance (η : ℕ) (ζ : K) : Fintype (P.Coin η ζ) := Fintype.ofFinite _

variable {P} (Φ : P.Form) (η κ : ℕ)

/-- the column check at the point (x, w); z t l is coefficient t of z_l -/
def Form.col (ω : Ω) (y0 : J → K) (s : St) (ζ : K) (y' : Rt P.T ζ) (c : P.Coin η ζ)
    (z : Fin κ → Fin η → F) (x : F) (w : R → F) : Prop :=
  ∀ l, ∑ t : Fin κ, x ^ (t : ℕ) * z t l =
    Algebra.trace F K (∑ j, (c l).1.1 j * ((∑ i, w i • P.φ ω j i - y0 j) / (algebraMap F K x - P.ξ ω j)) +
      Φ.num s ζ (c l).1.2 y' x w / (algebraMap F K (P.T.eval x) - ζ)) + ∑ i, (c l).2 i * w (P.im i)

variable (ι) in
/-- The protocol.  First message: statement, points (x,v), set of points that can be opened.
Leaf: cl statement accept (extracted fraction). -/
noncomputable def Form.xtree (a : ℕ) (εp εζ εg εQ : ℚ) (cl : X → Prop → PG F R → Prop) : Pt Prop :=
  .round εp (X × (ι → F) × (ι → R → F) × (ι → Prop)) Ω inferInstance fun m ω =>
  .round 0 (J → K) Unit inferInstance fun y0 _ =>
  (P.mid m.1 ω y0).bind fun s =>
  .round εζ H P.Zs inferInstance fun h ζ =>
  .round εg (Rt P.T ζ.1) (P.Coin η ζ.1) inferInstance fun y' c =>
  .round εQ (Fin κ → Fin η → F) Qs inferInstance fun z q =>
  let ok := fun i => m.2.2.2 i ∧ Φ.col η κ ω y0 s ζ.1 y' c z (m.2.1 i) (m.2.2.1 i)
  .ret (cl m.1 (((P.hp h).natDegree ≤ P.dh ∧ P.ck m.1 s h) ∧ Φ.lam s ζ.1 y' = (P.hp h).eval ζ.1 ∧
      ∀ u ∈ P.pos q, ∃ i, m.2.1 i = u ∧ ok i)
    (ext m.2.1 m.2.2.1 κ a (Wk m.2.1 m.2.2.1 (P.ξ ω) (P.φ ω) y0 (th P.T ζ.1) (Φ.ψ s ζ.1) y'
      (LinearMap.funLeft F F P.im)) ok))

structure Form.OK : Prop where
  num : ∀ s ζ δ y', ∃ c : Fin κ → F, ∀ (x : F) (_ : IsUnit (algebraMap F _ x - th P.T ζ)) (w : R → F),
    Algebra.trace F K (co P.hT ζ (b - 1) (δ * quo (th P.T ζ) (Φ.ψ s ζ) y' x w)) =
      Algebra.trace F K (Φ.num s ζ δ y' x w / (algebraMap F K (P.T.eval x) - ζ)) +
        ∑ t : Fin κ, x ^ (t : ℕ) • c t
  lam : ∀ s ζ, ∃ ρ : Rt P.T ζ, (∀ y', Φ.lam s ζ y' = co P.hT ζ (b - 1) (ρ * y')) ∧
    ∀ i c, co P.hT ζ (b - 1) (ρ * Φ.ψ s ζ i * aeval (th P.T ζ) (P.Xc c)) = (P.Bh s i c).eval ζ

variable (P)
theorem reduced_ok : P.reduced.OK κ :=
  ⟨fun s ζ δ y' => ⟨0, fun x hu w => by rw [res_quo P.hT ζ hu]; simp [reduced, ev]⟩,
   fun s ζ => ⟨1, fun y' => by simp [reduced, la], fun i c => by
    rw [one_mul]; exact P.hS.psi ζ (fun c => (P.Bh s i c).eval ζ) c⟩⟩
theorem const_ok (hb : b ≤ κ + 1) (u : St → R → K) (ta : St → Fin b → K)
    (hB : ∀ s i c, P.Bh s i c = C (u s i * ta s c)) : (P.const u ta).OK κ :=
  ⟨fun s ζ δ y' => (res_const (R := R) P.hT ζ hb (Algebra.trace F K) δ y').imp
      fun _ h x hu w => h x hu _ w,
   fun s ζ => ⟨∑ c, ta s c • aeval (th P.T ζ) (P.Xs c), fun y' => by
      simp [const, la, sum_mul], fun i c => by
      show co _ _ _ (_ * algebraMap K _ (u s i) * _) = _
      rw [mul_comm _ (algebraMap K _ (u s i)), mul_assoc, ← Algebra.smul_def, map_smul, P.hS.psi, hB]
      simp⟩⟩

variable {P Φ κ}
noncomputable def Form.OK.back (O : Φ.OK κ) : Back F R J K (Fin η → F) (Im → F) Ω X St H P.Zs Qs
    (fun ζ => Rt P.T ζ.1) (fun ζ => P.Coin η ζ.1) κ where
  mid := P.mid
  θ ζ := th P.T ζ.1
  ψ s _ ζ := Φ.ψ s ζ.1
  ck1 st s h := (P.hp h).natDegree ≤ P.dh ∧ P.ck st s h
  ck2 s h ζ y' := Φ.lam s ζ.1 y' = (P.hp h).eval ζ.1
  mask := LinearMap.funLeft F F P.im
  g ζ c := LinearMap.pi fun l => ((trc F (c l).1.1).coprod (resF P.hT ζ.1 (c l).1.2)).coprod (dot (c l).2)
  hg ζ := bij_pi (H := Fin η) (bij_prod (bij_prod (trc_bij (F := F) (J := J) (K := K))
    (resF_bij P.hT ζ.1)) (dot_bij (F := F) (J := Im)))
  sh s _ ζ y' c t l := (O.num s ζ.1 (c l).1.2 y').choose t
  pos := P.pos

lemma Form.OK.col_iff (O : Φ.OK κ) (x : ι → F) (v : ι → R → F) (ω y0 s) (h : H) (ζ : P.Zs)
    (hθ : Gen F (th P.T ζ.1) 2) (y' c z i) :
    Chk x (Wk x v (P.ξ ω) (P.φ ω) y0 (th P.T ζ.1) (Φ.ψ s ζ.1) y' (LinearMap.funLeft F F P.im))
      ((O.back η).g ζ c) (z + (O.back η).sh s h ζ y' c) i ↔
    Φ.col η κ ω y0 s ζ.1 y' c z (x i) (v i) := by
  unfold Chk Form.col
  rw [funext_iff]
  refine forall_congr' fun l => ?_
  have := (O.num s ζ.1 (c l).1.2 y').choose_spec (x i) (hθ.unit le_rfl _) (v i)
  have q : ∀ j, quo (P.ξ ω j) (P.φ ω j) (y0 j) (x i) (v i) =
      (∑ r, v i r • P.φ ω j r - y0 j) / (algebraMap F K (x i) - P.ξ ω j) := fun j => by
    rw [quo, Ring.inverse_eq_inv', div_eq_mul_inv]
  simp only [Form.OK.back, Wk, LinearMap.pi_apply, LinearMap.coprod_apply, trc_apply, dot_apply,
    resF_apply, this, q, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
    sum_add_distrib, map_add, map_sum, LinearMap.funLeft_apply]
  constructor <;> intro e <;> linear_combination e

variable {η} {a D' σ0 : ℕ} {εp εg εQ : ℚ}

/-- **Round-by-round knowledge soundness**, explicit.  Errors εp, 0 (y), those of Π, deg Ψ/|Z|, εg, εQ. -/
theorem rbr_knowledge_fold (O : Φ.OK κ) (Wit : X → PG F R → Prop)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) P.ξ P.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ P.Zs, Gen F (th P.T ζ) D')
    (hmid : ∀ st ω y0 π, Red π → nrm κ π ≤ σ0 → Holds (fun s => ¬ Wit st π → ∀ h,
      (P.hp h).natDegree ≤ P.dh → P.ck st s h → Psi P.T P.Xc (P.hp h) (P.Bh s) π ≠ 0) (P.mid st ω y0))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => P.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (Φ.xtree ι η κ a εp (((max P.dh (P.dB + κ / b) + σ0 : ℕ) : ℚ) / P.Zs.card) εg εQ
      fun st acc π => acc → Wit st π) := by
  refine Sim.holds ?_ (rbr_knowledge_form (ι := ι) (O.back η) P.ξ P.φ
    (εζ := ((max P.dh (P.dB + κ / b) + σ0 : ℕ) : ℚ) / P.Zs.card) Wit
    (fun s h π => (P.hp h).natDegree ≤ P.dh ∧ Psi P.T P.Xc (P.hp h) (P.Bh s) π ≠ 0) hpin
    (fun ζ => hZ _ ζ.2) (fun st ω y0 π r n => (hmid st ω y0 π r n).mono
      fun s k w h c => ⟨c.1, k w h c.1 c.2⟩) (by positivity) (fun s h π r n al => ?_) hQ hQ0)
  · refine .round fun m ω => .round fun y0 _ => Sim.bind _ fun s => .round fun h ζ =>
      .round fun y' c => .round fun z q => .ret ?_
    have e := funext fun i => congrArg (m.2.2.2 i ∧ ·) (propext (O.col_iff η m.2.1 m.2.2.1 ω y0 s h ζ
      (fun p a b => hZ _ ζ.2 p a (by omega)) y' c z i))
    intro k acc
    rw [← e]
    exact good_ext (k ⟨acc.1, acc.2.1, fun u hu => (acc.2.2 u hu).imp fun i hi =>
      ⟨hi.1, (congrFun e i).mpr hi.2⟩⟩)
  · choose ρ h1 h2 using O.lam s
    refine le_trans (Pr_mono ?_) (fold_round P.hT P.hX r.1.ne_zero (P.hp h) (P.Bh s) P.Zs
      (fun ζ i => ρ ζ * Φ.ψ s ζ i) (fun ζ _ => h2 ζ) al.2
      (psi_deg P.hT P.hX r.1.ne_zero n al.1 (P.hB s)))
    rintro ζ ⟨y', a1, a2⟩
    refine ⟨ρ ζ.1 * y', (h1 _ _).symm.trans a1, ?_⟩
    have a3 : ∑ i, Φ.ψ s ζ.1 i * aeval (th P.T ζ.1) (π.2 i) = y' * aeval (th P.T ζ.1) π.1 := a2
    simp only [Fit, mul_assoc, ← mul_sum, a3]

/-- **Completeness**: rows Σ_c X_c f_ic(σ) of degree ≤ κ, mask rows of degree < κ. -/
theorem xtree_complete (O : Φ.OK κ) {εζ : ℚ} (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (P.ξ ω j) 2)
    (hZ : ∀ ζ ∈ P.Zs, Gen F (th P.T ζ) 2) (x : ι → F) (hpos : ∀ q, ∀ u ∈ P.pos q, ∃ i, x i = u)
    (st0 : X) (f : R → Fin b → F[X]) (hf : ∀ i, (asmX P.T P.Xc (f i)).natDegree ≤ κ)
    (hm : ∀ i, (asmX P.T P.Xc (f (P.im i))).coeff κ = 0)
    (hmid : ∀ ω y0, Wins (fun s => ∃ h, P.hp h = ∑ i, ∑ c, P.Bh s i c * (f i c).map (algebraMap F K) ∧
      (P.hp h).natDegree ≤ P.dh ∧ P.ck st0 s h) (P.mid st0 ω y0)) :
    Wins id (Φ.xtree ι η κ a εp εζ εg εQ fun st acc _ => st = st0 ∧ acc) := by
  refine Sim.wins ?_ (rbr_knowledge_complete (ι := ι) (O.back η) P.ξ P.φ (a := a) (εp := εp) (εζ := εζ) (εg := εg)
    (εQ := εQ) hκ hξ (fun ζ => hZ _ ζ.2) x hpos st0 (fun i => asmX P.T P.Xc (f i)) hf (funext hm)
    fun ω y0 => (hmid ω y0).mono ?_)
  · refine .round fun m ω => .round fun y0 _ => Sim.bind _ fun s => .round fun h ζ =>
      .round fun y' c => .round fun z q => .ret ?_
    exact fun k => ⟨k.1, k.2.1, k.2.2.1, fun u hu => (k.2.2.2 u hu).imp fun i hi =>
      ⟨hi.1, hi.2.1, (O.col_iff η m.2.1 m.2.2.1 ω y0 s h ζ (hZ _ ζ.2) y' c z i).1 hi.2.2⟩⟩
  · rintro s ⟨h, a1, a2⟩
    refine ⟨h, a2, fun ζ => ?_⟩
    obtain ⟨ρ, h1, h2⟩ := O.lam s ζ.1
    refine (h1 _).trans ?_
    rw [a1, ← fold_completeX P.hT ζ.1 f (P.Bh s) h2, mul_sum]
    simp only [mul_assoc]
    rfl

/-- h and B over F; the check tr(h(t0)) = v is a claim on the array Ω(π). -/
theorem rbr_knowledge_over_f (O : Φ.OK κ) {S V : Type} [CommRing S] [Algebra F S] (t0 : S) {D1 : ℕ}
    (ht : Gen F t0 D1) (hσ : σ0 < D1) (tr : S → V) (val : St → V) (hF : H → F[X])
    (BF : St → R → Fin b → F[X]) (ck0 : X → St → Prop)
    (e1 : ∀ h, P.hp h = (hF h).map (algebraMap F K))
    (e2 : ∀ s i c, P.Bh s i c = (BF s i c).map (algebraMap F K))
    (e3 : ∀ st s h, P.ck st s h → ck0 st s ∧ tr (aeval t0 (hF h)) = val s)
    (Wa : X → (R → Fin b → S) → Prop)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) P.ξ P.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ P.Zs, Gen F (th P.T ζ) D')
    (hmid : ∀ st ω y0 (w : R → Fin b → S), Holds (fun s => ¬ Wa st w → ck0 st s →
      tr (∑ i, ∑ c, aeval t0 (BF s i c) * w i c) ≠ val s) (P.mid st ω y0))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => P.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (Φ.xtree ι η κ a εp (((max P.dh (P.dB + κ / b) + σ0 : ℕ) : ℚ) / P.Zs.card) εg εQ
      fun st acc π => acc → Wa st (Om P.T P.Xc t0 π)) :=
  rbr_knowledge_fold O (fun st π => Wa st (Om P.T P.Xc t0 π)) hpin hD hZ (fun st ω y0 π r n =>
    (hmid st ω y0 (Om P.T P.Xc t0 π)).mono fun s k w h _ c z => k w (e3 _ _ _ c).1 (by
      rw [e1, show P.Bh s = _ from funext₂ (e2 s)] at z
      rw [← claim_of_psi_F ht r.1.ne_zero (n.trans_lt hσ) z]; exact (e3 _ _ _ c).2)) hQ hQ0

/-- constant B, k = b(m+1), deg h ≤ m.  Π must keep any nonzero family of vectors
alive, and reject the true h of a table f that is no witness.  These are separate cases:
the errors of Π are a maximum, not a sum. -/
theorem rbr_knowledge_const_b (O : Φ.OK κ) {m : ℕ} (hk : κ + 1 = b * (m + 1)) (hd : P.dh = m)
    (β : St → R → Fin b → K) (e2 : ∀ s i c, P.Bh s i c = C (β s i c))
    (Wf : X → (R → Fin b → F[X]) → Prop)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) P.ξ P.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ P.Zs, Gen F (th P.T ζ) D')
    (hA : ∀ st ω y0 (V : Type) [AddCommGroup V] [Module K V] (g : R → Fin b → V), g ≠ 0 →
      Holds (fun s => ∀ h, P.ck st s h → ∑ i, ∑ c, β s i c • g i c ≠ 0) (P.mid st ω y0))
    (hB : ∀ st ω y0 (f : R → Fin b → F[X]), (∀ i c, (f i c).natDegree ≤ m) →
      Holds (fun s => ¬ Wf st f → ∀ h, P.ck st s h →
        P.hp h ≠ ∑ i, ∑ c, β s i c • (f i c).map (algebraMap F K)) (P.mid st ω y0))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => P.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (Φ.xtree ι η κ a εp (((max P.dh (P.dB + κ / b) + σ0 : ℕ) : ℚ) / P.Zs.card) εg εQ
      fun st acc π => acc → ∃ f, (∀ i c, (f i c).natDegree ≤ m) ∧
        π = (1, fun i => asmX P.T P.Xc (f i)) ∧ Wf st f) := by
  refine rbr_knowledge_fold O (fun st π => ∃ f, (∀ i c, (f i c).natDegree ≤ m) ∧
    π = (1, fun i => asmX P.T P.Xc (f i)) ∧ Wf st f) hpin hD hZ (fun st ω y0 π r n => ?_) hQ hQ0
  let N : Submodule K K[X] :=
    (degreeLE K m).map (LinearMap.mulRight K ((nu P.T π.1).map (algebraMap F K)))
  by_cases hg : (fun i c => N.mkQ ((Gam P.T P.Xc π i c).map (algebraMap F K))) = 0
  · have inj := (algebraMap F K).injective
    obtain ⟨p1, p2⟩ := reduced_pi_degree (κ := κ) P.hT P.hX r hk fun i c => by
      obtain ⟨q', q1, q2⟩ := (Submodule.Quotient.mk_eq_zero N).1 (congrFun₂ hg i c)
      rw [LinearMap.mulRight_apply] at q2
      obtain ⟨q, e⟩ := (map_dvd_map _ inj (nu_monic r.1.ne_zero)).1 (Dvd.intro_left _ q2)
      refine ⟨q, ?_, e⟩
      rw [e, Polynomial.map_mul, mul_comm] at q2
      have := mul_left_cancel₀ ((nu_monic r.1.ne_zero).map _).ne_zero q2
      rw [← natDegree_map_eq_of_injective inj, ← this]
      exact Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 q1))
    choose f f1 f2 using fun i => blocksX P.hT P.hX m (π.2 i) (by have := p2 i; omega)
    have e : π = (1, fun i => asmX P.T P.Xc (f i)) := Prod.ext p1 (funext f1)
    refine (hB st ω y0 f f2).mono fun s k w h _ c z => k (fun wf => w ⟨f, f2, e, wf⟩) h c ?_
    rw [e, Psi, gam_honest P.hT P.hX, nu_one] at z
    simpa [e2, smul_eq_C_mul, sub_eq_zero] using z
  · refine (hA st ω y0 _ _ hg).mono fun s k _ h d c z => k h c ?_
    simp only [← map_smul, ← map_sum]
    refine (Submodule.Quotient.mk_eq_zero N).2 ⟨P.hp h,
      mem_degreeLE.2 (natDegree_le_iff_degree_le.1 (hd ▸ d)), ?_⟩
    simpa [Psi, e2, smul_eq_C_mul, sub_eq_zero] using z
end XP
end SampledLists
#print axioms SampledLists.good_ext
#print axioms SampledLists.XP.reduced_ok
#print axioms SampledLists.XP.const_ok
#print axioms SampledLists.XP.rbr_knowledge_fold
#print axioms SampledLists.XP.xtree_complete
#print axioms SampledLists.XP.rbr_knowledge_over_f
#print axioms SampledLists.XP.rbr_knowledge_const_b
