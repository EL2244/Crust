import CommitFirst.ClosedFrontAdmission
import CommitFirst.LevelRoutineRefinement
/-! The one-tree form: y, y', z in clear, uniform positions, helper rounds; closed on the dump. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold SampledLists.BuiltInstances
open ByteVerifier (Sh clog)
open T3 (C1)
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F0 F K U R J Ω ι C X S0 : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F0 K] [Algebra F K]
  [Fintype U] [DecidableEq U] [Fintype R] [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype C] {b n l lh : ℕ}
/-- pinP_of without the count of unfitted points -/
theorem pinP0 {x : ι → F} {v : ι → R → F} {κ : ℕ} {G Ω Ω' : Type} [AddCommGroup G] [Module F G] [Fintype G] [Fintype Ω] [Fintype Ω']
    {ξ : Ω → J → K} {φ : Ω → J → R → K} {g : Ω' → Ω} (hg : Function.Injective g) {a D σ0 : ℕ} {εp εg : ℚ}
    (H : SampledLists.PinOK G (fun ω => ξ (g ω)) (fun ω => φ (g ω)) x v κ a D σ0 εp εg)
    (hD : 2 ≤ D) :
    PinP G (· ∈ Set.range g) ξ φ x v κ a D σ0 (σ0 + a) εp εg := by
  obtain ⟨bad, b1, b2⟩ := H
  refine ⟨_, (Pr_widen hg bad).trans b1, ?_⟩
  rintro _ ⟨ω, rfl⟩ n y0
  obtain ⟨π, r, hn, h⟩ := b2 ω (fun b => n ⟨ω, rfl, b⟩) y0
  refine ⟨π, r, hn, fun A _ _ _ Θ Φ Y f hf hΘ => ?_⟩
  have h2 : Gen F Θ 2 := fun p a b => hΘ p a (by omega)
  let e : A →ₗ[F] ((J → K) × A) × PUnit :=
    ((LinearMap.pi fun j => (f j).toLinearMap).prod LinearMap.id).prod 0
  have he : ∀ s, Wk x v (ξ (g ω)) (φ (g ω)) y0 Θ Φ Y (0 : (R → F) →ₗ[F] PUnit) s = e (Wq x v Θ Φ Y s) := fun s =>
    Prod.ext (Prod.ext (funext fun j => by
      show _ = f j (quo Θ Φ Y (x s) (v s))
      rw [quo_map _ h2, (hf j).1, (hf j).2.2, funext (hf j).2.1]; rfl) rfl) rfl
  have bal : Bal fun γ : (((J → K) × A) × PUnit) →ₗ[F] G => γ ∘ₗ e := by
    refine ⟨(J → K) →ₗ[F] G, inferInstance, ⟨0⟩, fun γ => γ ∘ₗ LinearMap.inl F _ _ ∘ₗ LinearMap.inl F _ _,
      fun γ γ' z => LinearMap.ext fun ⟨⟨c, b⟩, u⟩ => ?_, fun ⟨β, α⟩ =>
        ⟨(α.coprod (β - α ∘ₗ LinearMap.pi fun j => (f j).toLinearMap)).coprod 0, ?_⟩⟩
    · have z1 := LinearMap.congr_fun (congrArg Prod.fst z) b
      have z2 := LinearMap.congr_fun (congrArg Prod.snd z) (c - fun j => f j b)
      have : ((c, b), u) = e b + ((c - fun j => f j b, 0), 0) := by
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext j; simp [e]
        · simp [e]
      rw [this, map_add, map_add]
      exact congrArg₂ _ z1 z2
    · refine Prod.ext (LinearMap.ext fun b => ?_) (LinearMap.ext fun b => ?_) <;> simp [e]
  have k0 : ∀ l : ι → F, ∑ s, l s • e (Wq x v Θ Φ Y s) = 0 ↔ ∑ s, l s • Wq x v Θ Φ Y s = 0 := fun l => by
    simp only [← map_smul, ← map_sum]
    exact ⟨fun z => congrArg (fun c => c.1.2) z, fun z => by rw [z, map_zero]⟩
  have h1 := h A PUnit Θ Φ Y 0 hΘ
  rw [funext he] at h1
  have h3 : Pr (fun γ : A →ₗ[F] G => ∃ (z : Fin κ → G) (E : Finset ι), Tr x E ∧ E.card = a ∧
      (∀ s ∈ E, Chk x (Wq x v Θ Φ Y) γ z s) ∧ ¬ (Fit Θ Φ Y π ∧ Ker x v κ (Wq x v Θ Φ Y) E π)) ≤ εg := by
    rw [← bal.pr]
    refine (Pr_mono fun γ ⟨z, E, a1, a2, a3, a4⟩ => ⟨z, E, a1, a2, a3, fun k => a4 ⟨k.1, ?_⟩⟩).trans h1
    simpa only [Ker, k0] using k.2.2
  exact (Pr_mono fun γ ⟨z, E, a1, a2, a3, a4⟩ => ⟨z, E, a1, a2, a3, fun k => a4 ⟨k.1, add_le_add hn ((card_le_card sdiff_subset).trans a2.le), k.2⟩⟩).trans h3

structure T1 (F0 F K U R J Ω ι C X S0 : Type) [Field F0] [Field F] [Field K] [Algebra F0 K] [Algebra F K] [DecidableEq U] (b n l lh : ℕ) where
  L1 : Lv F0 F K U b n l
  P1 : Pins Ω J R K
  p1 : Pos F ι C
  front : X → Pt S0
  ck : S0 → Prop
  val : S0 → K
  W : S0 → Pl R b n → U → K
  Zs : K → Prop
  u0 : K
  r4 : R → Fin lh → Fin 4
  φx : Ω → J → (Fin lh → Fin 4) → K
  (κ a q : ℕ)
namespace T1
variable (P : T1 F0 F K U R J Ω ι C X S0 b n l lh) (t : C1 F K R J Ω ι b n)
noncomputable def Tv (y : J → K) (y' : Rt P.L1.T t.ζ) (i : ι) (w : R → F) : K :=
  P.L1.Tv (P.P1.ξ t.ω) (P.P1.φ t.ω) y t.ζ (P.L1.psi t.Bw t.ζ) y' t.c (P.p1.x i) w
noncomputable def Bx (x : F) (u : Fin lh → Fin 4) : K :=
  ∑ j, t.c.1 j * (P.φx t.ω j u / (algebraMap F K x - P.P1.ξ t.ω j)) +
    P.L1.ev t.ζ (P.L1.el t.ζ t.c.2 * Function.extend P.r4 (P.L1.psi t.Bw t.ζ) 0 u) x / (algebraMap F K (P.L1.T.eval x) - t.ζ)
noncomputable def endv (o : Fin P.q → ι) (gm : K) (e : Fin lh → K) : K :=
  ∑ s, (∑ i, t4 e (P.r4 i) * algebraMap F K (t.tb.1 (o s) i)) * ∑ u, t4 e⁻¹ u * (gm ^ ((s : ℕ) + 1) * P.Bx t (P.p1.x (o s)) u)
open Classical in
/-- from the front on; labels e1, ez, eg2 (the round y'), eQ, em, e6 -/
noncomputable def mid (ε : Eps) (cl : Prop → Prop → (((Pl R b n → K) → Prop) → Prop) → Prop) (st : X) (tb : Tb F ι R) (ω : Ω) (y : J → K) : Pt Prop :=
  (P.front st).bind fun s => (P.L1.B.rounds ε.e1 (P.val s)).bind fun f =>
  .round ε.ez F[X] K inferInstance fun h ζ => if P.Zs ζ then
  .round ε.eg2 (Rt P.L1.T ζ) (Fin 1 → (J → K) × (Fin b → K)) inferInstance fun y' c =>
  let t : C1 F K R J Ω ι b n := ⟨tb, ω, fun p => P.L1.B.wt f.1 (P.W s p), h, ζ, c 0⟩
  .round ε.eQ F[X] (Fin P.q → C) inferInstance fun z Q =>
  let o := fun s => P.p1.ix (Q s)
  .round ε.em (Fin P.q → K) K inferInstance fun Ts gm =>
  (hIter ε.e6 lh (∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * (Ts s - P.Tv t y y' (o s) 0))).bind fun e =>
  .ret (cl (P.ck s ∧ (∀ s, P.p1.rng (Q s)) ∧ ∀ β, e.1 β ≠ 0)
    (P.L1.ckh h f.2 ∧ P.L1.top ζ y' = aeval ζ h ∧ z.degree < P.κ ∧
      (∀ s, tb.2 (o s) ∧ z.eval (P.p1.x (o s)) = prj F P.u0 (Ts s)) ∧ e.2 = P.endv t o gm e.1)
    fun Wit => Good P.p1.x tb.1 P.κ P.a (P.L1.Wv P.p1.x tb.1 (P.P1.ξ ω) (P.P1.φ ω) y ζ (P.L1.psi t.Bw ζ) y')
      (fun i => tb.2 i ∧ z.eval (P.p1.x i) = prj F P.u0 (P.Tv t y y' i (tb.1 i))) fun π => Wit (P.L1.arr π))
  else .ret (cl False False fun _ => False)
open Classical in
noncomputable def tree (ε : Eps) (cl : X → Prop → Prop → (((Pl R b n → K) → Prop) → Prop) → Prop) : Pt Prop :=
  .round ε.e0 (X × Tb F ι R) Ω inferInstance fun m ω => if P.P1.ok ω then
  .round 0 (J → K) Unit inferInstance fun y _ => P.mid ε (cl m.1) m.1 m.2 ω y
  else .ret (cl m.1 False False fun _ => False)
variable {P} (o : Fin P.q → ι) (gm : K)
lemma helper {ε6 : ℚ} (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6) (hr : Function.Injective P.r4)
    (hφ : ∀ ω j i, P.φx ω j (P.r4 i) = P.P1.φ ω j i) :
    Rd (hIter ε6 lh) (fun xs => ∀ b, xs b ≠ 0) (∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * P.Tv t 0 0 (o s) (t.tb.1 (o s))) (P.endv t o gm) := by
  have := quartic_cube (sumB (Fin P.q) (LinearMap.mul K K)) h6 lh
    (Function.extend P.r4 (fun i s => algebraMap F K (t.tb.1 (o s) i)) 0)
    fun u s => gm ^ ((s : ℕ) + 1) * P.Bx t (P.p1.x (o s)) u
  rw [sum_ext hr (fun i s => algebraMap F K (t.tb.1 (o s) i)) (fun u a => sumB (Fin P.q) (LinearMap.mul K K) a
    fun s => gm ^ ((s : ℕ) + 1) * P.Bx t (P.p1.x (o s)) u) (by simp)] at this
  simp only [fun e : Fin lh → K => sum_ext hr (fun i s => algebraMap F K (t.tb.1 (o s) i))
    (fun c a => t4 e c • a) (by simp)] at this
  simp only [sumB_apply, LinearMap.mul_apply', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [sum_comm] at this
  convert this using 2 with s
  swap
  · rfl
  simp only [mul_left_comm _ (gm ^ _), ← mul_sum]
  congr 1
  simp only [Tv, Lv.Tv, Bx, Lv.ev, hφ, hr.extend_apply, Pi.zero_apply, sub_zero, mul_zero, map_zero, eval_zero,
    Algebra.smul_def, sum_div, mul_add, mul_sum, sum_add_distrib, mul_div_assoc]
  rw [sum_comm]
  simp only [mul_left_comm]

lemma Tv_split (y y' i w) : P.Tv t y y' i w = P.Tv t 0 0 i w + P.Tv t y y' i 0 := by
  simp only [Tv, Lv.Tv, Lv.ev, Pi.zero_apply, sub_zero, zero_smul, sum_const_zero, mul_zero, map_zero, eval_zero, sub_div, mul_sub,
    sum_sub_distrib, zero_div]
  ring
variable (P) in
structure OK (ε : Eps) (σ t : ℕ) : Prop where
  h2 : 2 ≤ finrank F K
  hZ : ∀ ζ, P.Zs ζ → Gen F ζ (finrank F K)
  hξ : ∀ ω, P.P1.ok ω → ∀ j, Gen F (P.P1.ξ ω j) (finrank F K)
  het : Gen F P.L1.et (finrank F K)
  hσ : σ < finrank F K
  hu : P.u0 ≠ 0
  pin : ∀ v, PinP (Fin 1 → F) P.P1.ok P.P1.ξ P.P1.φ P.p1.x v P.κ P.a (finrank F K) σ t ε.e0 ε.eg2
  hr : Function.Injective P.r4
  hφ : ∀ ω j i, P.φx ω j (P.r4 i) = P.P1.φ ω j i
  e1 : 1 / (Fintype.card K : ℚ) ≤ ε.e1
  e6 : 6 / (Fintype.card K : ℚ) ≤ ε.e6
  em : P.q / (Fintype.card K : ℚ) ≤ ε.em
  eQ : (((P.a - 1 : ℕ) : ℚ) / Fintype.card C) ^ P.q ≤ ε.eQ
  ez : P.L1.dz P.κ σ / (Fintype.card K : ℚ) ≤ ε.ez
variable {ε : Eps} {σ t1 : ℕ} (O : P.OK ε σ t1) (Wit : X → (Pl R b n → K) → Prop)
  (front : ∀ st om, Holds (fun s => ¬ Wit st om → P.ck s → P.val s ≠ P.L1.tv (P.W s) om) (P.front st))
include O front
/-- off a bad set that reads columns only, (table, pins, y) fix one array before the front's first coin; the extractor returns it -/
theorem named : ∃ bad : Tb F ι R → Ω → Prop, (∀ tb, Pr (bad tb) ≤ ε.e0) ∧ ∀ tb ω y, P.P1.ok ω → ¬ bad tb ω → ∃ om, ∀ st (Q : _ → Prop),
    (Wit st om → Q om) → Holds id (P.mid ε (fun g a got => g → a → got Q) st tb ω y) := by
  choose bad b1 b2 using fun tb : Tb F ι R => O.pin tb.1
  refine ⟨bad, b1, fun tb ω y ok nb => ?_⟩
  obtain ⟨π, r, hn, N⟩ := b2 tb ω ok nb y
  refine ⟨P.L1.arr π, fun st Q hQ => (front st (P.L1.arr π)).bind fun s hs => (rd_imp (P.L1.rd O.e1 (P.W s) (P.L1.arr π))
    (le_trans (by positivity) O.e1) _).bind fun f hf => .round _ (fun h => (P.L1.fold O.het r.1.ne_zero hn O.hσ
      (fun p => P.L1.B.wt f.1 (P.W s p)) h f.2).trans O.ez) fun h ζ nz => ?_⟩
  split_ifs with z
  swap
  · exact .ret False.elim
  refine .round _ (fun y' => P.L1.coin N id (fun _ => ⟨rfl, rfl, rfl⟩) (O.hξ _ ok) (O.hZ ζ z) O.h2 O.hu
    (P.L1.psi (fun p => P.L1.B.wt f.1 (P.W s p)) ζ) y') fun y' c nc => ?_
  let t : C1 F K R J Ω ι b n := ⟨tb, ω, fun p => P.L1.B.wt f.1 (P.W s p), h, ζ, c 0⟩
  refine .round _ (fun z => (P.p1.bad P.a P.q fun i => tb.2 i ∧ z.eval (P.p1.x i) = prj F P.u0 (P.Tv t y y' i (tb.1 i))).trans O.eQ)
    fun z q nq => .round _ (fun Ts => (Pr_gm (fun s => Ts s - P.Tv t y y' (P.p1.ix (q s)) 0)
      (fun s => P.Tv t 0 0 (P.p1.ix (q s)) (tb.1 (P.p1.ix (q s)))) 0 0).trans O.em) fun Ts gm ng =>
    (rd_imp (helper t (fun s => P.p1.ix (q s)) gm O.e6 O.hr O.hφ) (le_trans (by positivity) O.e6) _).bind fun e he => .ret ?_
  rintro ⟨g0, g1, g2⟩ ⟨a0, a1, a2, a3, a4⟩
  have k := (not_not.1 fun k => ng ⟨k, congrArg (· + 0) (he g2 a4)⟩).1
  refine ⟨by_contra fun m => nq ⟨m, fun s => ⟨g1 s, (a3 s).1, ?_⟩⟩, fun E e1 e2 e3 => ?_⟩
  · rw [(a3 s).2, Tv_split, ← congrFun k s, sub_add_cancel]
  obtain ⟨-, o2, -, o4⟩ := not_not.1 fun k => nc ⟨fun _ => z, E, fun _ => a2, e1, e2, fun s hs => Fin.forall_fin_one.2 (e3 s hs).2, k⟩
  exact ⟨π, r, o4, hQ (by_contra fun w => hs w g0 (hf trivial (by_contra fun k => nz ⟨a0, k, y', a1, o2⟩)))⟩
theorem sound : Holds id (P.tree ε fun st g a got => g → a → got (Wit st)) := by
  obtain ⟨bad, b1, b2⟩ := named O Wit front
  refine .round (fun m => bad m.2) (fun m => b1 _) fun m ω nb => ?_
  split_ifs with ok
  swap
  · exact .ret False.elim
  exact .round (fun _ _ => False) (fun _ => (Pr_false fun _ => id).le) fun y _ _ => (b2 _ ω y ok nb).elim fun om h => h _ _ id
end T1

namespace ByteVerifier.Sh
variable (s : Sh)
def epsOne : Eps := { s.eps with ez := s.lab (s.gb (8 * s.J + 3)) }
def ok1 : Prop := 1 ≤ s.J ∧ 1 / 2 ^ 128 ≤ s.epsOne.e1 ∧ 6 / 2 ^ 128 ≤ s.epsOne.e6 ∧ s.q / 2 ^ 128 ≤ s.epsOne.em ∧
  (8 * s.J + 2) / 2 ^ 128 ≤ s.epsOne.ez ∧ (((s.a - 1 : ℕ) : ℚ) / 2 ^ (s.d + clog s.mt)) ^ s.q ≤ s.epsOne.eQ
instance : Decidable s.ok1 := by unfold ok1; infer_instance
/-- a certified one-tree shape -/
def Cert1 : Prop := s.ok1 ∧ CertI s.n1 (4 * s.mu * s.J + 1) s.a 32 4 1 ((s.RD + 3) / 4) s.lam 125 4 3 s.p (2 ^ 128 - 2 ^ 64)
end ByteVerifier.Sh
structure Env1 (F K : Type) [Field F] [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] (s : Sh) where
  hF : finrank (ZMod 2) F = 32
  hK : finrank F K = 4
  L1 : Lv (ZMod 2) F K (Fin 128) s.mu s.J 7
  h1 : L1.et ∈ Aset K ∧ L1.db = 3 ∧ L1.dh = 8 * s.J - 1
  ka : Basis (Fin 4) F K
  u0 : K
  hu : u0 ≠ 0
  om : ℕ → F
  o1 : 0 < s.n1 ∧ Set.InjOn om (Set.Iio s.n1)
  hr : s.RD ≤ s.nr ∧ s.nr ≤ 4 ^ s.nh
variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) F K] {s : Sh} (E : Env1 F K s)
def Env1.r4 : Rows4 s.RD s.nh := ⟨s.nr, E.hr.1, E.hr.2⟩
noncomputable def Env1.t1 (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → K) (W : S0 → Pl (Fin s.RD) s.mu s.J → Fin 128 → K) :
    T1 (ZMod 2) F K (Fin 128) (Fin s.RD) (Fin s.p) (Fin s.p → K × K) (Fin s.n1) (Fin (2 ^ (s.d + clog s.mt))) X S0 s.mu s.J 7 s.nh :=
  ⟨E.L1, raw s.p E.ka (·.1), upos E.om _ E.o1.1 E.o1.2, front, ck, val, W, (· ∈ Aset K), E.u0, E.r4.dig,
    fun ω j u => if num4 u < s.nr then pk4 E.ka (ω j).2 (num4 u) else 0, 4 * s.mu * s.J, s.a, s.q⟩
theorem Env1.ok (H : s.Cert1) (front : X → Pt S0) (ck val W) : (E.t1 front ck val W).OK s.epsOne 3 (3 + s.a) := by
  obtain ⟨⟨a1, c1, c2, c3, c4, c5⟩, C1⟩ := H
  have cq : (Fintype.card K : ℚ) = 2 ^ 128 := by rw [cardK E.hF E.hK]; norm_num
  have g : ∀ ζ, ζ ∈ Aset K → Gen F ζ (finrank F K) := fun ζ h => by rw [E.hK]; exact A_gen E.hF E.hK h
  have hk := E.hK
  refine ⟨by omega, g, fun ω h j => g _ (h j), g _ E.h1.1, by omega, E.hu, fun v => ?_, E.r4.inj, fun ω j i => ?_,
    by rw [cq]; exact c1, by rw [cq]; exact c2, by rw [cq]; exact c3, by rw [Fintype.card_fin]; push_cast; exact c5, ?_⟩
  · obtain ⟨bad, b1, b2⟩ := pinP0 (ξ := (raw s.p E.ka Fin.val).ξ) (φ := (raw s.p E.ka Fin.val).φ)
      (g := fun (ω : Fin s.p → Aset K × K) j => ((ω j).1.1, (ω j).2))
      (fun a b z => funext fun j => Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun z j))) (congrArg Prod.snd (congrFun z j) :))
      (C1 F _ (Fin s.RD) K _ _ _ (cardF E.hF) hk (Fintype.card_fin _) (fun i => by omega) (ind4 E.ka Fin.val_injective)
        (fun _ => A_deg E.hF hk) (A_card E.hF hk) (fun i => E.om i.1) v) (by norm_num)
    rw [hk, show s.epsOne.e0 = 1 / 2 ^ s.lam by simp [Sh.epsOne, Sh.eps, Sh.lab], show s.epsOne.eg2 = 1 / 2 ^ 125 by
      simp only [Sh.epsOne, Sh.eps, Sh.lab, Sh.lam, pow_add]; field_simp]
    exact ⟨bad, b1, fun ω ok => b2 ω ⟨fun j => (⟨_, ok j⟩, (ω j).2), rfl⟩⟩
  · simp only [Env1.t1, E.r4.num, i.2.trans_le E.hr.1, ite_true, raw]
  · show (E.L1.dz (4 * s.mu * s.J) 3 : ℚ) / _ ≤ _
    rw [cq, Lv.dz, E.h1.2.1, E.h1.2.2, mul_right_comm, Nat.mul_div_cancel _ (show 0 < s.mu from Nat.two_pow_pos _),
      show max (8 * s.J - 1) ((3 + 1) * s.J - 1 + 4 * s.J) + 3 = 8 * s.J + 2 by omega]
    push_cast; exact c4

section
open TowerField CompiledCircuits Circ LayoutChecks
variable {l : List ℕ} {d : ByteArray} (V : Env1 F K (shL l (parseF d))) (a : Ax K (parseF d).d.NI (shL l (parseF d)).CBn)
/-- the one-tree protocol on the dump d -/
noncomputable def fc1 (Wit : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop) : Pt Prop :=
  (V.t1 (fun x => (a.fr d (cnOf l) (lk0 (parseF d)) x).run) (·.ok) (·.v) (Ws a.nC)).tree (shL l (parseF d)).epsOne fun x g ac got =>
    g → ac → got fun om => Wit x (vOf (cnOf l) (lk0 (parseF d)) (celOf fun p u => V.L1.B.e.repr (om p) u))
/-- **Soundness of the checker on one tree, closed** -/
theorem fc1_seal (H : (shL l (parseF d)).Cert1) {O cid c i rk h} (A : admitF O cid l d c i rk h = true) :
    let t := fc1 V a fun x v => RelF d (parseF d) (cnOf l) v x ∧ Seal c i rk (Leaf.d4 x 0) (tabOf d (cnOf l) h v)
    Holds id t ∧ ∀ (N : Type) n v, SRVal id [grindL N True (gbits (125 + l[9]!)) t] n v → v ≤ n * (1 / 2 ^ (125 + l[9]!)) := by
  intro t
  have f := (admitF_ok A).2; have k := (fitF_ok (v := 0) (x := 0) f).1.2
  have e : cnOf l = 2 * (2 ^ l[8]! * l[0]!) := Nat.mul_assoc ..
  have : Holds id t := T1.sound (V.ok H _ _ _ _) _ fun x om => by
    have s := fun v => (fitF_ok (v := v) (x := x) f).2
    have w := k.2
    rw [e] at w s ⊢
    exact (front_sym a (e ▸ le_clog _) w k.1 (lk0_ok w) x _).1.mono fun o k n => k fun r => n ⟨r, s _ r⟩
  exact ⟨this, fun N n v hv => sr_sound (by positivity) hv fun _ ht => List.mem_singleton.1 ht ▸ ⟨this.grindL N trivial _, lab_grind N _ _ _⟩⟩
end
/-- an inhabitant: the checker's fields, bases and points, given its run-time tests -/
noncomputable def ByteVerifier.env1 [Fact (ByteVerifier.cOk = true)] (s : Sh) (h : ByteVerifier.lvOk s.m s.J = true) (g : 1 ≤ s.J ∧ s.RD ≤ 1024 ∧ 1 ≤ s.mt ∧ s.mt * 2 ^ s.d ≤ 2 ^ 28) :
    Env1 ByteVerifier.E TerminalVerifier.F s where
  hF := ByteVerifier.rk32
  hK := ByteVerifier.rk4
  L1 := ByteVerifier.mkL ByteVerifier.bit1 h g.1 (8 * s.J - 1)
  h1 := ⟨(ByteVerifier.deg4_iff _).1 ByteVerifier.cs.2.2.2.2.2, rfl, rfl⟩
  ka := ByteVerifier.bit2.e
  u0 := ByteVerifier.bit2.es 0
  hu e := by simpa [e] using ByteVerifier.bit2.dual 0 0
  om x := ByteVerifier.toE (ByteVerifier.om x)
  o1 := ⟨Nat.mul_pos g.2.2.1 (Nat.two_pow_pos _), fun x a y b e => ByteVerifier.om_inj (lt_of_lt_of_le a g.2.2.2) (lt_of_lt_of_le b g.2.2.2) (by
    rw [← ByteVerifier.toE_eq (ByteVerifier.om_mem x), ← ByteVerifier.toE_eq (ByteVerifier.om_mem y)]; exact congrArg _ e)⟩
  hr := by unfold Sh.nr Sh.nh; split_ifs <;> omega
end CommitFirst
#print axioms CommitFirst.T1.named
#print axioms CommitFirst.fc1_seal
#print axioms CommitFirst.ByteVerifier.env1
