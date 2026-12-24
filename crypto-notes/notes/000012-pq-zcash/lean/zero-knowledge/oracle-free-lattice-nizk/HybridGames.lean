import Mathlib
/-! The hybrid games as distributions, with explicit LWE distinguishers (typed without the secret) and an explicit SIS solver. -/
open scoped ENNReal NNReal Classical
open Matrix
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace SoundnessGames
noncomputable section
def Ex {α} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
def U (α) [Fintype α] [Nonempty α] : PMF α := PMF.uniformOfFintype α
def ext {α β} (p : PMF α) (q : α → PMF β) : PMF (α × β) := p.bind fun x => (q x).map fun y => (x, y)
section
variable {α β : Type} (p : PMF α) (f g : α → ℝ≥0∞)
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> simp
theorem Ex_mono {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
theorem Ex_add : Ex p (fun a => f a + g a) = Ex p f + Ex p g := by simp [Ex, mul_add, ENNReal.tsum_add]
theorem Ex_mul (c : ℝ≥0∞) : Ex p (fun a => c * f a) = c * Ex p f := by
  simp only [Ex, ← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by ring
theorem Ex_const (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by simp [Ex, ENNReal.tsum_mul_right, p.tsum_coe]
theorem Ex_le {p : PMF α} {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : Ex p f ≤ 1 := (Ex_mono h).trans (Ex_const _ _).le
theorem Ex_comm (q : PMF β) (h : α → β → ℝ≥0∞) :
    Ex p (fun a => Ex q (h a)) = Ex q fun b => Ex p fun a => h a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring
theorem Ex_bind (q : α → PMF β) (h : β → ℝ≥0∞) : Ex (p.bind q) h = Ex p fun a => Ex (q a) h := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]; rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring
theorem Ex_map (m : α → β) (h : β → ℝ≥0∞) : Ex (p.map m) h = Ex p fun a => h (m a) := by
  rw [PMF.map, Ex_bind]; congr 1; funext a
  simp [Ex, PMF.pure_apply]
theorem Ex_ext (q : α → PMF β) (h : α × β → ℝ≥0∞) : Ex (ext p q) h = Ex p fun a => Ex (q a) fun b => h (a, b) := by
  simp [ext, Ex_bind, Ex_map]
theorem U_equiv [Fintype α] [Nonempty α] (e : α ≃ α) : Ex (U α) (fun a => f (e a)) = Ex (U α) f := by
  simp only [Ex, U, PMF.uniformOfFintype_apply]
  exact e.tsum_eq fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * f a
theorem U_one [Fintype α] [Nonempty α] (a : α) : f a ≤ Fintype.card α * Ex (U α) f := by
  have : (Fintype.card α : ℝ≥0∞)⁻¹ * f a ≤ Ex (U α) f := by
    simpa only [Ex, U, PMF.uniformOfFintype_apply] using ENNReal.le_tsum (f := fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * f a) a
  calc f a = Fintype.card α * ((Fintype.card α : ℝ≥0∞)⁻¹ * f a) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := by gcongr
end
/-- the distinguisher of one hop: it gets only the challenge key k, draws its context x, adds the payload. -/
def Dist {X K : Type} [Add K] (c : PMF X) (m : X → K) (t : X → K → ℝ≥0∞) (k : K) : ℝ≥0∞ := Ex c fun x => t x (k + m x)
/-- advantage of the test D against the law l of (secret, key) versus uniform is at most e. -/
def Adv {S K : Type} [Fintype K] [Nonempty K] (l : PMF (S × K)) (D : K → ℝ≥0∞) (e : ℝ≥0∞) : Prop :=
  Ex (U K) D ≤ Ex l (fun z => D z.2) + e ∧ Ex l (fun z => D z.2) ≤ Ex (U K) D + e
theorem hop {X S K : Type} [Fintype K] [AddCommGroup K] {l : PMF (S × K)} {c : PMF X} {m : X → K} {t : X → K → ℝ≥0∞}
    {e : ℝ≥0∞} (h : Adv l (Dist c m t) e) :
    Ex c (fun x => Ex (U K) (t x)) ≤ Ex (ext c fun _ => l) (fun y => t y.1 (y.2.2 + m y.1)) + e ∧
    Ex (ext c fun _ => l) (fun y => t y.1 (y.2.2 + m y.1)) ≤ Ex c (fun x => Ex (U K) (t x)) + e := by
  have a : Ex c (fun x => Ex (U K) (t x)) = Ex (U K) (Dist c m t) := by
    unfold Dist; rw [Ex_comm (U K)]; congr 1; funext x; exact (U_equiv (t x) (Equiv.addRight (m x))).symm
  have b : Ex (ext c fun _ => l) (fun y => t y.1 (y.2.2 + m y.1)) = Ex l (fun z => Dist c m t z.2) := by
    rw [Ex_ext, Ex_comm]; rfl
  rw [a, b]; exact h

variable (C : ℕ) (G n T Fr B2 B1 W2 W1 S2 S1 Sa Sb Sc KK2 KK1 Ka Kb Kc Out : Type)
abbrev SisKey := Matrix G n (ZMod C) × (G → ZMod C)
/-- KK2, KK1, Ka, Kb, Kc are the key spaces of the five LWE hops and SisKey is the SIS instance; T = trapdoor and the rest of the crs. -/
structure Sch where
  tr : PMF T
  fr : PMF Fr
  l2 : PMF (S2 × KK2)
  l1 : PMF (S1 × KK1)
  la : PMF (Sa × Ka)
  lb : PMF (Sb × Kb)
  lc : PMF (Sc × Kc)
  A : T → KK2 × KK1 × Ka × Kb × Kc × SisKey C G n → PMF Out
  bad : T → (KK2 × KK1 × Ka × Kb × Kc × SisKey C G n) × Out → Prop
  dv : T → (KK2 × KK1 × Ka × Kb × Kc × SisKey C G n) × Out → n → ℤ
  D2 : T × Fr → (KK2 × KK1 × Ka × Kb × Kc × SisKey C G n) × Out → PMF B2
  D1 : T × Fr → (KK2 × KK1 × Ka × Kb × Kc × SisKey C G n) × Out → B2 → PMF B1
  Good : T × Fr → (KK2 × KK1 × Ka × Kb × Kc × SisKey C G n) × Out → B2 → B1 → Prop
  m2 : T × Fr → KK2
  w2 : (T × Fr) × S2 × KK2 → PMF W2
  der2 : ((T × Fr) × S2 × KK2) × W2 → (KK2 × KK1 × Ka × Kb × Kc × SisKey C G n) × Out → B2
  m1 : ((T × Fr) × S2 × KK2) × W2 → KK1
  w1 : (((T × Fr) × S2 × KK2) × W2) × S1 × KK1 → PMF W1
  der1 : ((((T × Fr) × S2 × KK2) × W2) × S1 × KK1) × W1 → (KK2 × KK1 × Ka × Kb × Kc × SisKey C G n) × Out → B1
  ma : ((((T × Fr) × S2 × KK2) × W2) × S1 × KK1) × W1 → Ka
  mb : Sa → Kb
  mc : Sb → Kc
  F : Sc → Matrix G n (ZMod C)
variable {C G n T Fr B2 B1 W2 W1 S2 S1 Sa Sb Sc KK2 KK1 Ka Kb Kc Out}
variable [NeZero C] [Fintype G] [Fintype n] [Fintype KK2] [Fintype KK1] [Fintype Ka] [Fintype Kb] [Fintype Kc]
  [AddCommGroup KK2] [AddCommGroup KK1] [AddCommGroup Ka] [AddCommGroup Kb] [AddCommGroup Kc]
  (s : Sch C G n T Fr B2 B1 W2 W1 S2 S1 Sa Sb Sc KK2 KK1 Ka Kb Kc Out)
namespace Sch
def Vc t k2 k1 ka kb kc := (U (SisKey C G n)).bind fun k4 => (s.A t (k2, k1, ka, kb, kc, k4)).map fun o => ((k2, k1, ka, kb, kc, k4), o)
def Vb t k2 k1 ka kb := (U Kc).bind (s.Vc t k2 k1 ka kb)
def Va t k2 k1 ka := (U Kb).bind (s.Vb t k2 k1 ka)
def V1 t k2 k1 := (U Ka).bind (s.Va t k2 k1)
def V2 t k2 := (U KK1).bind (s.V1 t k2)
def V0 t := (U KK2).bind (s.V2 t)
/-- Pr[accept, Ext fails], all keys uniform. -/
def pi := Ex s.tr fun t => Ex (s.V0 t) fun v => ind (s.bad t v)
def c0 := ext s.tr fun _ => s.fr
def c1 := ext s.c0 fun _ => s.l2
def c2 := ext s.c1 s.w2
def c3 := ext s.c2 fun _ => s.l1
def c4 := ext s.c3 s.w1
def c5 := ext s.c4 fun _ => s.la
def c6 := ext s.c5 fun _ => s.lb
def c7 := ext s.c6 fun _ => s.lc
def k2 (x : (T × Fr) × S2 × KK2) := x.2.2 + s.m2 x.1
def k1 (x : (((T × Fr) × S2 × KK2) × W2) × S1 × KK1) := x.2.2 + s.m1 x.1
def E x v b2 b1 := ind (s.bad x.1 v ∧ s.Good x v b2 b1)
def E4 (x : ((((T × Fr) × S2 × KK2) × W2) × S1 × KK1) × W1) v := s.E x.1.1.1.1 v (s.der2 x.1.1 v) (s.der1 x v)
def t0 (x : T × Fr) k := Ex (s.V2 x.1 k) fun v => Ex (s.D2 x v) fun b2 => Ex (s.D1 x v b2) (s.E x v b2)
def f0 (x : T × Fr) k := Ex (s.V2 x.1 k) fun v => ind (s.bad x.1 v)
def t2 (x : ((T × Fr) × S2 × KK2) × W2) k := Ex (s.V1 x.1.1.1 (s.k2 x.1) k) fun v =>
  Ex (s.D1 x.1.1 v (s.der2 x v)) (s.E x.1.1 v (s.der2 x v))
def f2 (x : ((T × Fr) × S2 × KK2) × W2) k := Ex (s.V1 x.1.1.1 (s.k2 x.1) k) fun v => ind (s.bad x.1.1.1 v)
def t4 (x : ((((T × Fr) × S2 × KK2) × W2) × S1 × KK1) × W1) k := Ex (s.Va x.1.1.1.1.1 (s.k2 x.1.1.1) (s.k1 x.1) k) (s.E4 x)
def t5 (x : (((((T × Fr) × S2 × KK2) × W2) × S1 × KK1) × W1) × Sa × Ka) k :=
  Ex (s.Vb x.1.1.1.1.1.1 (s.k2 x.1.1.1.1) (s.k1 x.1.1) (x.2.2 + s.ma x.1) k) (s.E4 x.1)
def t6 (x : ((((((T × Fr) × S2 × KK2) × W2) × S1 × KK1) × W1) × Sa × Ka) × Sb × Kb) k :=
  Ex (s.Vc x.1.1.1.1.1.1.1 (s.k2 x.1.1.1.1.1) (s.k1 x.1.1.1) (x.1.2.2 + s.ma x.1.1) (x.2.2 + s.mb x.1.2.1) k) (s.E4 x.1.1)
def crs (x : (((((((T × Fr) × S2 × KK2) × W2) × S1 × KK1) × W1) × Sa × Ka) × Sb × Kb) × Sc × Kc) (k4 : SisKey C G n) :=
  (s.k2 x.1.1.1.1.1.1, s.k1 x.1.1.1.1, x.1.1.2.2 + s.ma x.1.1.1, x.1.2.2 + s.mb x.1.1.2.1, x.2.2 + s.mc x.1.2.1, k4)
end Sch
/-- (err, dv, 1) is a solution of [I | A' | a0] mod C of squared norm at most r2. -/
def Sol (r2 : ℝ) (I : SisKey C G n) (dv : n → ℤ) : Prop := ∃ err : G → ℤ,
  ((∑ j, err j ^ 2 + ∑ i, dv i ^ 2 + 1 : ℤ) : ℝ) ≤ r2 ∧
  (fun j => (err j : ZMod C)) + I.1 *ᵥ (fun i => (dv i : ZMod C)) + I.2 = 0
def key (u : (ZMod C)ˣ) (F : Matrix G n (ZMod C)) : SisKey C G n ≃ SisKey C G n :=
  Equiv.prodCongr ((Equiv.addRight F).trans (MulAction.toPerm u⁻¹)) (MulAction.toPerm u⁻¹)
omit [NeZero C] [Fintype G] [Fintype n] in
theorem key_apply (u : (ZMod C)ˣ) (F : Matrix G n (ZMod C)) (I : SisKey C G n) : key u F I = (u⁻¹ • (I.1 + F), u⁻¹ • I.2) := rfl
/-- success of the SIS solver on a uniform instance -/
def Sch.sis (r2 : ℝ) := Ex (U (SisKey C G n)) fun I => Ex s.c7 fun x => Ex (U (ZMod C)ˣ) fun u =>
  Ex (s.A x.1.1.1.1.1.1.1.1 (s.crs x (key u (s.F x.2.1) I))) fun o =>
    ind (Sol r2 I (s.dv x.1.1.1.1.1.1.1.1 (s.crs x (key u (s.F x.2.1) I), o)))
/-- F dv = u c + err with c = k.1 dv + k.2, for some unit u and short err -/
def Pred (r2 : ℝ) (F : Matrix G n (ZMod C)) (k : SisKey C G n) (dv : n → ℤ) : Prop := ∃ (u : (ZMod C)ˣ) (err : G → ℤ),
  ((∑ j, err j ^ 2 + ∑ i, dv i ^ 2 + 1 : ℤ) : ℝ) ≤ r2 ∧
  F *ᵥ (fun i => (dv i : ZMod C)) = u • (k.1 *ᵥ (fun i => (dv i : ZMod C)) + k.2) + fun j => (err j : ZMod C)
theorem guess (r2 : ℝ) (F : Matrix G n (ZMod C)) (k : SisKey C G n) (dv : n → ℤ) :
    ind (Pred r2 F k dv) ≤ Fintype.card (ZMod C)ˣ * Ex (U (ZMod C)ˣ) fun u => ind (Sol r2 ((key u F).symm k) dv) := by
  by_cases h : Pred r2 F k dv
  · obtain ⟨u, err, h1, h2⟩ := h
    refine (ind_le _).trans (le_trans ?_ (U_one _ u))
    obtain ⟨I, rfl⟩ := (key u F).surjective k
    rw [Equiv.symm_apply_apply, ind, if_pos]
    refine ⟨err, h1, ?_⟩
    rw [key_apply, smul_mulVec, smul_add, smul_inv_smul, smul_inv_smul, add_mulVec] at h2
    linear_combination -h2
  · simp [ind, h]
theorem last (r2 : ℝ) (ok : _ → Prop)
    (det : ∀ x k o, ok x → s.bad x.1.1.1.1.1.1.1.1 (s.crs x k, o) →
      s.Good x.1.1.1.1.1.1.1 (s.crs x k, o) (s.der2 x.1.1.1.1.1 (s.crs x k, o)) (s.der1 x.1.1.1 (s.crs x k, o)) →
      Pred r2 (s.F x.2.1) k (s.dv x.1.1.1.1.1.1.1.1 (s.crs x k, o))) :
    Ex s.c7 (fun y => s.t6 y.1 (y.2.2 + s.mc y.1.2.1)) ≤ Fintype.card (ZMod C)ˣ * s.sis r2 + Ex s.c7 fun x => ind (¬ ok x) := by
  unfold Sch.sis
  rw [Ex_comm, ← Ex_mul, ← Ex_add]; refine Ex_mono fun x => ?_
  by_cases h : ok x
  · refine le_add_right ?_
    rw [Ex_comm]
    have : ∀ u : (ZMod C)ˣ, (Ex (U (SisKey C G n)) fun I => Ex (s.A x.1.1.1.1.1.1.1.1 (s.crs x (key u (s.F x.2.1) I))) fun o =>
        ind (Sol r2 I (s.dv x.1.1.1.1.1.1.1.1 (s.crs x (key u (s.F x.2.1) I), o)))) =
        Ex (U (SisKey C G n)) fun k => Ex (s.A x.1.1.1.1.1.1.1.1 (s.crs x k)) fun o =>
        ind (Sol r2 ((key u (s.F x.2.1)).symm k) (s.dv x.1.1.1.1.1.1.1.1 (s.crs x k, o))) := fun u => by
      rw [← U_equiv _ (key u (s.F x.2.1)).symm]; simp only [Equiv.apply_symm_apply]
    simp only [this]
    rw [Ex_comm, ← Ex_mul, Sch.t6, Sch.Vc, Ex_bind]; refine Ex_mono fun k => ?_
    rw [Ex_comm, ← Ex_mul, Ex_map]; refine Ex_mono fun o => le_trans ?_ (guess _ _ _ _)
    unfold Sch.E4 Sch.E ind
    split_ifs with a b
    · rfl
    · exact absurd (det x k o h a.1 a.2) b
    all_goals simp
  · refine le_add_left ?_
    rw [ind, if_pos h]; exact Ex_le fun _ => ind_le _
theorem V1_mono {t k2 k1 f g} (h : ∀ r o, f ((k2, k1, r), o) ≤ g ((k2, k1, r), o)) : Ex (s.V1 t k2 k1) f ≤ Ex (s.V1 t k2 k1) g := by
  simp only [Sch.V1, Sch.Va, Sch.Vb, Sch.Vc, Ex_bind, Ex_map]
  exact Ex_mono fun _ => Ex_mono fun _ => Ex_mono fun _ => Ex_mono fun _ => Ex_mono fun _ => h _ _
theorem V2_mono {t k2 f g} (h : ∀ r o, f ((k2, r), o) ≤ g ((k2, r), o)) : Ex (s.V2 t k2) f ≤ Ex (s.V2 t k2) g := by
  simp only [Sch.V2, Ex_bind]
  exact Ex_mono fun _ => V1_mono s fun _ _ => h _ _
/-- law D is dominated by the derived law: ratio at most ρ off mass τ -/
def Dom {B W : Type} (D : PMF B) (w : PMF W) (der : W → B) (ρ τ : ℝ≥0∞) : Prop :=
  ∀ φ : B → ℝ≥0∞, (∀ b, φ b ≤ 1) → Ex D φ ≤ ρ * Ex w (fun y => φ (der y)) + τ
theorem E_zero {x v} (h : ¬ s.bad x.1 v) (b2 b1) : s.E x v b2 b1 = 0 := by simp [Sch.E, ind, h]
theorem games (r2 : ℝ) (p0 ρ τ e2 e1 ea eb ec : ℝ≥0∞) (ok2 : _ → Prop) (ok1 : _ → Prop) (ok : _ → Prop)
    (hP : ∀ t v, s.bad t v → p0 ≤ Ex s.fr fun f => Ex (s.D2 (t, f) v) fun b2 => Ex (s.D1 (t, f) v b2) fun b1 =>
      ind (s.Good (t, f) v b2 b1))
    (h2 : ∀ x r o, ok2 x → s.bad x.1.1 ((s.k2 x, r), o) →
      Dom (s.D2 x.1 ((s.k2 x, r), o)) (s.w2 x) (fun w => s.der2 (x, w) ((s.k2 x, r), o)) ρ τ)
    (h1 : ∀ x r o, ok1 x → s.bad x.1.1.1.1 ((s.k2 x.1.1, s.k1 x, r), o) →
      Dom (s.D1 x.1.1.1 ((s.k2 x.1.1, s.k1 x, r), o) (s.der2 x.1 ((s.k2 x.1.1, s.k1 x, r), o))) (s.w1 x)
        (fun w => s.der1 (x, w) ((s.k2 x.1.1, s.k1 x, r), o)) ρ τ)
    (det : ∀ x k o, ok x → s.bad x.1.1.1.1.1.1.1.1 (s.crs x k, o) →
      s.Good x.1.1.1.1.1.1.1 (s.crs x k, o) (s.der2 x.1.1.1.1.1 (s.crs x k, o)) (s.der1 x.1.1.1 (s.crs x k, o)) →
      Pred r2 (s.F x.2.1) k (s.dv x.1.1.1.1.1.1.1.1 (s.crs x k, o)))
    (a2 : Adv s.l2 (Dist s.c0 s.m2 s.t0) e2) (a2' : Adv s.l2 (Dist s.c0 s.m2 s.f0) e2)
    (a1 : Adv s.l1 (Dist s.c2 s.m1 s.t2) e1) (a1' : Adv s.l1 (Dist s.c2 s.m1 s.f2) e1)
    (aa : Adv s.la (Dist s.c4 s.ma s.t4) ea) (ab : Adv s.lb (Dist s.c5 (fun x => s.mb x.2.1) s.t5) eb)
    (ac : Adv s.lc (Dist s.c6 (fun x => s.mc x.2.1) s.t6) ec) :
    p0 * s.pi ≤ ρ * (ρ * (Fintype.card (ZMod C)ˣ * s.sis r2 + (Ex s.c7 fun x => ind (¬ ok x)) + ec + eb + ea)
      + τ * (s.pi + e2 + e1) + (Ex s.c3 fun x => ind (¬ ok1 x)) + e1) + τ * (s.pi + e2) + (Ex s.c1 fun x => ind (¬ ok2 x)) + e2 := by
  have g0 : p0 * s.pi ≤ Ex s.c0 fun x => Ex (U KK2) (s.t0 x) := by
    rw [Sch.pi, Sch.c0, Ex_ext, ← Ex_mul]; refine Ex_mono fun t => ?_
    rw [Ex_comm, Sch.V0, Ex_bind, ← Ex_mul]; refine Ex_mono fun k => ?_
    unfold Sch.t0; dsimp only
    rw [Ex_comm, ← Ex_mul]; refine Ex_mono fun v => ?_
    by_cases h : s.bad t v
    · unfold Sch.E; simpa [ind, h] using hP t v h
    · simp [ind, h]
  have F0 : (Ex s.c0 fun x => Ex (U KK2) (s.f0 x)) = s.pi := by
    rw [Sch.pi, Sch.c0, Ex_ext]; congr 1; funext t
    rw [Sch.V0, Ex_bind]; exact Ex_const _ (Ex (U KK2) fun a => Ex (s.V2 t a) fun v => ind (s.bad t v))
  have F1 := (hop a2').2
  rw [F0] at F1
  have F2 : (Ex s.c2 fun x => Ex (U KK1) (s.f2 x)) = Ex s.c1 fun y => s.f0 y.1 (y.2.2 + s.m2 y.1) := by
    rw [Sch.c2, Ex_ext]; congr 1; funext x
    rw [Sch.f0, Sch.V2, Ex_bind]
    exact Ex_const _ (Ex (U KK1) fun a => Ex (s.V1 x.1.1 (x.2.2 + s.m2 x.1) a) fun v => ind (s.bad x.1.1 v))
  have F3 : (Ex s.c3 fun y => s.f2 y.1 (y.2.2 + s.m1 y.1)) ≤ s.pi + e2 + e1 :=
    (hop a1').2.trans (by rw [F2]; gcongr; exact F1)
  have g2 : (Ex s.c1 fun y => s.t0 y.1 (y.2.2 + s.m2 y.1)) ≤ ρ * (Ex s.c2 fun x => Ex (U KK1) (s.t2 x)) +
      τ * (Ex s.c1 fun y => s.f0 y.1 (y.2.2 + s.m2 y.1)) + Ex s.c1 fun x => ind (¬ ok2 x) := by
    rw [Sch.c2, Ex_ext, ← Ex_mul, ← Ex_mul, ← Ex_add, ← Ex_add]; refine Ex_mono fun x => ?_
    by_cases h : ok2 x
    · refine le_add_right ?_
      have : ∀ w, Ex (U KK1) (s.t2 (x, w)) = Ex (s.V2 x.1.1 (s.k2 x)) fun v =>
          Ex (s.D1 x.1 v (s.der2 (x, w) v)) (s.E x.1 v (s.der2 (x, w) v)) := fun w => by rw [Sch.V2, Ex_bind]; rfl
      simp only [this]
      rw [Ex_comm, Sch.f0, ← Ex_mul, ← Ex_mul]
      refine le_trans (V2_mono s fun r o => ?_) (Ex_add _ _ _).le
      by_cases b : s.bad x.1.1 ((s.k2 x, r), o)
      · refine (h2 x r o h b _ fun _ => Ex_le fun _ => ind_le _).trans ?_
        exact add_le_add le_rfl (le_mul_of_one_le_right' (if_pos b).ge)
      · refine le_trans (Ex_mono fun _ => (Ex_mono fun _ => (E_zero s b _ _).le).trans (Ex_const _ _).le) ?_
        rw [Ex_const]; exact bot_le
    · refine le_add_left ?_
      rw [ind, if_pos h]; exact Ex_le fun _ => Ex_le fun _ => Ex_le fun _ => ind_le _
  have g4 : (Ex s.c3 fun y => s.t2 y.1 (y.2.2 + s.m1 y.1)) ≤ ρ * (Ex s.c4 fun x => Ex (U Ka) (s.t4 x)) +
      τ * (Ex s.c3 fun y => s.f2 y.1 (y.2.2 + s.m1 y.1)) + Ex s.c3 fun x => ind (¬ ok1 x) := by
    rw [Sch.c4, Ex_ext, ← Ex_mul, ← Ex_mul, ← Ex_add, ← Ex_add]; refine Ex_mono fun x => ?_
    by_cases h : ok1 x
    · refine le_add_right ?_
      have : ∀ w, Ex (U Ka) (s.t4 (x, w)) = Ex (s.V1 x.1.1.1.1 (s.k2 x.1.1) (s.k1 x)) (s.E4 (x, w)) :=
        fun w => by rw [Sch.V1, Ex_bind]; rfl
      simp only [this]
      rw [Ex_comm, Sch.f2, ← Ex_mul, ← Ex_mul]
      refine le_trans (V1_mono s fun r o => ?_) (Ex_add _ _ _).le
      by_cases b : s.bad x.1.1.1.1 ((s.k2 x.1.1, s.k1 x, r), o)
      · refine (h1 x r o h b _ fun _ => ind_le _).trans ?_
        exact add_le_add le_rfl (le_mul_of_one_le_right' (if_pos b).ge)
      · refine le_trans (Ex_mono fun _ => (E_zero s b _ _).le) ?_
        rw [Ex_const]; exact bot_le
    · refine le_add_left ?_
      rw [ind, if_pos h]; exact Ex_le fun _ => Ex_le fun _ => ind_le _
  have g5 : (Ex s.c5 fun y => s.t4 y.1 (y.2.2 + s.ma y.1)) = Ex s.c5 fun x => Ex (U Kb) (s.t5 x) := by
    congr 1; funext x; rw [Sch.t4, Sch.Va, Ex_bind]; rfl
  have g6 : (Ex s.c6 fun y => s.t5 y.1 (y.2.2 + s.mb y.1.2.1)) = Ex s.c6 fun x => Ex (U Kc) (s.t6 x) := by
    congr 1; funext x; rw [Sch.t5, Sch.Vb, Ex_bind]; rfl
  have z7 := last s r2 ok det
  have z6 := (hop ac).1.trans (add_le_add z7 le_rfl)
  have z5 := (hop ab).1.trans (add_le_add (g6.le.trans z6) le_rfl)
  have z4 := (hop aa).1.trans (add_le_add (g5.le.trans z5) le_rfl)
  have z2 := (hop a1).1.trans (add_le_add (g4.trans (add_le_add (add_le_add (mul_le_mul_right z4 ρ) (mul_le_mul_right F3 τ)) le_rfl)) le_rfl)
  exact g0.trans ((hop a2).1.trans (add_le_add (g2.trans (add_le_add (add_le_add (mul_le_mul_right z2 ρ) (mul_le_mul_right F1 τ)) le_rfl)) le_rfl))
/-- constants: p0 = .289a, ρ = 2.012, τ = a/100 give the bound 16. -/
theorem sixteen (a pi x n7 n1 n2 e2 e1 ea eb ec : ℝ≥0) (a1 : a ≤ 1)
    (h : ((0.289 * a : ℝ≥0) : ℝ≥0∞) * pi ≤ (2.012 : ℝ≥0) * ((2.012 : ℝ≥0) * (x + n7 + ec + eb + ea)
      + (a / 100 : ℝ≥0) * (pi + e2 + e1) + n1 + e1) + (a / 100 : ℝ≥0) * (pi + e2) + n2 + e2) :
    a * pi ≤ 16 * (x + (e2 + e1 + ea + eb + ec) + (n2 + n1 + n7)) := by
  norm_cast at h
  have h' : (0.289 * a : ℝ) * pi ≤ 2.012 * (2.012 * (x + n7 + ec + eb + ea)
      + (a / 100) * (pi + e2 + e1) + n1 + e1) + (a / 100) * (pi + e2) + n2 + e2 := by exact_mod_cast h
  have a1' : (a:ℝ) ≤ 1 := a1
  have := mul_le_of_le_one_left e1.2 a1'; have := mul_le_of_le_one_left e2.2 a1'
  have : (a * pi : ℝ) ≤ 16 * (x + (e2 + e1 + ea + eb + ec) + (n2 + n1 + n7)) := by
    have := x.coe_nonneg; have := n7.coe_nonneg; have := n1.coe_nonneg; have := n2.coe_nonneg; have := e2.coe_nonneg
    have := e1.coe_nonneg; have := ea.coe_nonneg; have := eb.coe_nonneg; have := ec.coe_nonneg
    simp only [NNReal.val_eq_coe] at *
    nlinarith
  exact_mod_cast this
end
end SoundnessGames
#print axioms SoundnessGames.games
#print axioms SoundnessGames.sixteen
