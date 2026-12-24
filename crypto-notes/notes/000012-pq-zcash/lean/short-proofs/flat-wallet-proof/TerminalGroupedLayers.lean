import TerminalBackEnd

/-! Soundness of the sumcheck over grouped layers (`FG.layers_sound`). The index of a unit is folded in digits of any arity,
and the layers' inputs are virtual, given by a dense affine system. -/
open Polynomial Finset Module
namespace SampledLists.TerminalLayers
open Pt BuiltInstances
open UniformProbability (Pr Pr_mono Pr_false)
variable {K Kp P U V G E I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Field Kp] [Fintype Kp] [Algebra Z2 Kp] [Fintype P]
  [DecidableEq P] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype G] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  {ua : List ℕ}
local notation "q" => (Fintype.card K : ℚ)
lemma up_dot (a b : G → Z2) : upb K a ⬝ᵥ upb K b = algebraMap Z2 K (a ⬝ᵥ b) := by simp [upb, dotProduct]
lemma up_add (a b : G → Z2) : upb K (a + b) = upb K a + upb K b := funext fun _ => map_add ..
lemma Dg.dot {W : Type} [AddCommGroup W] [Module K W] (a : G → K) (L : W →ₗ[K] G → K) : Dg (fun w => a ⬝ᵥ L w) 1 :=
  .sum _ fun g => (Dg.lin (LinearMap.proj g ∘ₗ L)).smul _

/-- One AND layer on the wires G of a unit (all its calls): left bits packed |U| to a symbol n < ns, right operands R,
linear part Ln; constants k above and k' below, by unit (0 on absent calls). -/
structure Ly (U G : Type) (ua : List ℕ) where
  (ns tail : ℕ)
  ps : List (ℕ × ℕ)
  steps : Steps tail ns ps
  Y : Fin ns → U → G → Z2
  R : Fin ns → U → G → G → Z2
  Ln : G → G → Z2
  (k k' : Grid ua → G → Z2)
def Ly.ev (L : Ly U G ua) (i : Grid ua) (x : G → Z2) : G → Z2 :=
  (fun g => ∑ n, ∑ b, (L.Y n b ⬝ᵥ (x + L.k' i)) * (L.R n b g ⬝ᵥ (x + L.k' i)) + L.Ln g ⬝ᵥ (x + L.k' i)) + L.k i
/-- (w, u, v) -/
abbrev Sg (K G : Type) (ua : List ℕ) := (Grid ua → K) × (G → K) × K
def tv (w : Grid ua → K) (u : G → K) (x : Grid ua → G → Z2) : K := ∑ i, w i * u ⬝ᵥ upb K (x i)
def Cl (x : Grid ua → G → Z2) (s : Sg K G ua) : Prop := s.2.2 = tv s.1 s.2.1 x
lemma tv_add (w : Grid ua → K) (u) (x y : Grid ua → G → Z2) : tv w u (fun i => x i + y i) = tv w u x + tv w u y := by
  simp [tv, up_add, mul_add, sum_add_distrib]
lemma tv_eq (w : Grid ua → K) (u) (x : Grid ua → G → Z2) : tv w u x = u ⬝ᵥ ∑ i, w i • upb K (x i) := by
  simp [tv, dotProduct_sum]
variable (B : FB K U) (pt : ℕ → K)
open Classical in
noncomputable def Ly.run (L : Ly U G ua) (s : Sg K G ua) : Pt (Option (Sg K G ua)) :=
  (desc B.fr B.hs (s.2.2 - tv s.1 s.2.1 L.k)).bind fun o1 =>
  (digits pt 3 Unit ua (fun _ _ => 1) (0 : ℕ → ℕ → K) (o1.2, 0) ()).bind fun o2 =>
  let e := ∑ i, o2.1 i * s.1 i
  if e = 0 then ret none else (prods L.tail L.ps (o2.2.1.1 / e)).bind fun o3 =>
  let u := ∑ n : Fin L.ns, ((o3.1 n / o3.2.2.1) • ∑ b, B.e b • upb K (L.Y n b) + (o3.2.1 n / o3.2.2.1) • ∑ b, B.es b •
    ∑ g, ((∑ i, o2.1 i * B.ph o1.1 (s.1 i * s.2.1 g)) / e) • upb K (L.R n b g)) + ∑ g, s.2.1 g • upb K (L.Ln g)
  ret (if o3.2.2.1 = 0 then none else some (o2.1, u, o3.2.2.2 / o3.2.2.1 - tv o2.1 u L.k'))
abbrev RdO {O : Type} (t : Pt (Option O)) (A : Prop) (C : O → Prop) := Red t A (∀ s ∈ ·, ¬ C s) (∀ s ∈ ·, C s)
theorem RdO.bind {O O' : Type} {t : Pt (Option O)} {A C} {f : O → Pt O'} {z : O'} {S C' : O' → Prop} (h : RdO t A C) (a : S z) (b : C' z)
    (k : ∀ o, Red (f o) (C o) S C') : Red (t.bind fun o => o.elim (ret z) f) A S C' :=
  ⟨fun n => (h.1 n).bind fun | none, _ => .ret a | some o, y => (k o).1 (y o rfl),
   fun n => (h.2 n).bind fun | none, _ => .ret b | some o, y => (k o).2 (y o rfl)⟩
variable {pt} {N : ℕ} (hp : Set.InjOn pt (Set.Iic N)) (hN : ∀ a ∈ ua, 1 ≤ a ∧ 3 * a ≤ N)
include hp hN in
theorem Ly.rd (L : Ly U G ua) (x : Grid ua → G → Z2) (s : Sg K G ua) : RdO (L.run B pt s) (Cl (fun i => L.ev i (x i)) s) (Cl x) := by
  obtain ⟨w, u, v⟩ := s
  let y := fun i => upb K (x i + L.k' i)
  let Yv := fun n => ∑ b, B.e b • upb K (L.Y n b)
  let Lv := ∑ g, u g • upb K (L.Ln g)
  have bt : ∀ i n b, B.bit (Yv n ⬝ᵥ y i) b = algebraMap Z2 K (L.Y n b ⬝ᵥ (x i + L.k' i)) := fun i n b => by
    simp only [Yv, y, sum_dotProduct, smul_dotProduct, up_dot, smul_eq_mul, mul_comm (B.e _), ← Algebra.smul_def, FB.bit,
      B.e.repr_sum_self]
  have d1 : ∀ a : G → K, Dg (fun t : (G → K) × (G → K) × K => a ⬝ᵥ t.1) 1 := fun a => .dot a (.fst K _ ((G → K) × K))
  have d2 : ∀ g, Dg (fun t : (G → K) × (G → K) × K => t.2.1 g) 1 := fun g =>
    ((Dg.lin (LinearMap.proj (φ := fun _ => K) g)).comp (.fst K _ K)).comp (.snd K (G → K) _)
  have d3 : Dg (fun t : (G → K) × (G → K) × K => t.2.2) 1 := (Dg.lin (.snd K (G → K) K)).comp (.snd K (G → K) _)
  have dg := (Dg.sum univ fun n => (d1 (Yv n)).mul (.sum univ fun b => .smul (B.es b) (.sum univ fun g =>
    (d2 g).mul (d1 (upb K (L.R n b g)))))).add ((d3.mul (d1 Lv)).mono (by omega))
  refine Red.bind (.iff (B.ring 0 (fun (p : Grid ua × Fin L.ns) b => ∑ g, w p.1 * u g * algebraMap Z2 K (L.R p.2 b g ⬝ᵥ (x p.1 + L.k' p.1)))
    (fun p => Yv p.2 ⬝ᵥ y p.1) _ (∑ i, w i * Lv ⬝ᵥ y i)) ?_) fun o1 => .bind (.iff (digits_rd (e := 3) hp dg (by omega) 0 _ _ _ _ _
      (fun i => (y i, fun g => B.ph o1.1 (w i * u g), w i)) (fun a e => (hN a e).2) fun _ => rfl) ?_) fun o2 => ?_
  · simp only [Cl, Ly.ev, tv_add, ← sub_eq_iff_eq_add, bt, FB.del, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [sub_eq_iff_eq_add (c := ∑ _, _), Fintype.sum_prod_type, ← sum_add_distrib]
    refine iff_of_eq (congrArg _ (sum_congr rfl fun i _ => ?_))
    simp only [Lv, y, sum_dotProduct, smul_dotProduct, up_dot, smul_eq_mul]
    simp only [dotProduct.eq_1 u, upb, map_add, map_sum, map_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1
    iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => by ring
  · simp only [FB.sw, FB.ph_lin]
    simp [wt_one, Fintype.sum_prod_type, sum_add_distrib, y, up_dot, mul_comm]
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, add_zero]
  split_ifs with e
  · exact ⟨fun _ => .ret (by simp), fun _ => .ret (by simp)⟩
  generalize ∑ i, o2.1 i * w i = c at e
  generalize hy : ∑ i, o2.1 i • y i = yb
  refine .bind (.iff (prods_rd _ _ _ _ (Lv ⬝ᵥ yb) (ext fun n => Yv n ⬝ᵥ yb) (ext fun n => ∑ b, B.es b * ∑ g,
    (∑ i, o2.1 i * B.ph o1.1 (w i * u g)) / c * upb K (L.R n b g) ⬝ᵥ yb) L.steps
    fun o h => ⟨dite_eq_right (by omega), dite_eq_right (by omega)⟩) ?_) fun o3 => ?_
  · simp only [Finset.sum_range, ext_val, div_mul_eq_mul_div, ← sum_div, ← mul_div_assoc]
    rw [div_eq_iff e, add_mul, div_mul_cancel₀ _ e, mul_comm c]
  split_ifs with z
  · exact ⟨fun _ => .ret (by simp), fun _ => .ret (by simp)⟩
  refine Red.iff (A := Cl x _) ⟨fun h => .ret (by simpa using h), fun h => .ret (by simpa using h)⟩ ?_
  simp only [Cl, sub_eq_iff_eq_add, ← tv_add, Finset.sum_range, ext_val]
  rw [tv_eq, hy, div_eq_iff z]
  simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, Yv, Lv,
    smul_eq_mul, div_mul_eq_mul_div _ o3.2.2.1, ← add_div, ← sum_div]
  rw [add_mul, div_mul_cancel₀ _ z, mul_comm o3.2.2.1]

variable (pt) (Ls : ℕ → Ly U G ua)
noncomputable def runs : ℕ → Sg K G ua → Pt (Option (Sg K G ua))
  | 0, s => ret (some s)
  | d + 1, s => ((Ls d).run B pt s).bind fun o => o.elim (ret none) (runs d)
/-- wires at depth d -/
def wires (x : Grid ua → G → Z2) : ℕ → Grid ua → G → Z2
  | 0 => x
  | d + 1 => fun i => (Ls d).ev i (wires x d i)
variable {pt}
include hp hN in
theorem runs_rd (x) : ∀ d s, RdO (runs B pt Ls d s) (Cl (wires Ls x d) s) (Cl x)
  | 0, _ => ⟨fun h => .ret (by simpa [wires] using h), fun h => .ret (by simpa [wires] using h)⟩
  | d + 1, s => ((Ls d).rd B hp hN _ s).bind (by simp) (by simp) (runs_rd x d)
lemma lab_runs {S} (h1 : 1 / q ∈ S) (h3 : ∀ a ∈ ua, ((3 * a : ℕ) : ℚ) / q ∈ S) : ∀ d s,
    (∀ i < d, ∀ s ∈ (Ls i).ps, ((2 * s.1 : ℕ) : ℚ) / q ∈ S) → LabS S (runs B pt Ls d s)
  | 0, _, _ => .ret
  | d + 1, _, h => LabS.bind ((lab_desc _ h1 _ _).bind fun _ => (lab_digits _ _ _ _ _ h3).bind fun _ => by
      dsimp only; split_ifs; exacts [.ret, (lab_prods h1 _ _ (h d (by omega))).bind fun _ => .ret])
    fun | none => .ret | some _ => lab_runs h1 h3 d _ fun i e => h i (by omega)

/-- A batch: J layers; packed equations Σ_i A e i · x_i = c e and packed junctions Jn j · x_i = 0 on the top wires;
cell = where a bottom wire is committed. -/
structure FG (K P U V G E I : Type) (ua : List ℕ) where
  J : ℕ
  Ls : ℕ → Ly U G ua
  A : E → Grid ua → G → K
  c : E → K
  Jn : I → G → K
  cell : Grid ua → G → Option (P × V)
variable (Γ : FG K P U V G E I ua) (Bp : FB Kp V) (pt) {Cm : Type} [Fintype Cm] (εm : ℚ) (Θ : Cm → K →ₗ[Z2] Kp)
def FG.top (W : P → V → Z2) := wires Γ.Ls (fun i g => (Γ.cell i g).elim 0 fun a => W a.1 a.2) Γ.J
def FG.Rel (W : P → V → Z2) : Prop := (∀ e, ∑ i, Γ.A e i ⬝ᵥ upb K (Γ.top W i) = Γ.c e) ∧ ∀ i j, Γ.Jn j ⬝ᵥ upb K (Γ.top W i) = 0
/-- the field map Θ: a uniform F2-linear map, or the identity (K = Kp, no coin) -/
noncomputable def FG.fin (s : Sg K G ua) : Pt (Out P Kp) :=
  round εm Unit Cm inferInstance fun _ c => (desc Bp.fr Bp.hs (Θ c s.2.2)).bind fun o =>
  ret (True, Bp.sw 0 (fun p u => Θ c (∑ i, ∑ g with Γ.cell i g = some (p, u), s.1 i * s.2.1 g)) o.1, o.2)
noncomputable def FG.front : Pt (Out P Kp) :=
  round (1 / q) Unit (E → K) inferInstance fun _ τ =>
  (digits pt 2 (I → K) ua (fun _ _ => 1) (0 : ℕ → ℕ → K) (∑ e, τ e * Γ.c e, 0) 0).bind fun o =>
  (runs B pt Γ.Ls Γ.J (o.1, ∑ i, o.1 i • ∑ e, τ e • Γ.A e i + ∑ j, o.2.2 j • Γ.Jn j, o.2.1.1)).bind fun o =>
  o.elim (ret (False, 0, 0)) (Γ.fin Bp εm Θ)
lemma FG.lab {S} (h1 : ∀ ε ∈ [1 / q, εm, 1 / Fintype.card Kp], ε ∈ S) (h3 : ∀ a ∈ ua, ∀ n ∈ [2 * a, 3 * a], (n : ℚ) / q ∈ S)
    (h : ∀ i < Γ.J, ∀ s ∈ (Γ.Ls i).ps, ((2 * s.1 : ℕ) : ℚ) / q ∈ S) : LabS S (Γ.front B pt Bp εm Θ) :=
  .round (h1 _ (by simp)) fun _ _ => (lab_digits _ _ _ _ _ fun a e => h3 a e _ (by simp)).bind fun _ =>
    (lab_runs _ _ (h1 _ (by simp)) (fun a e => h3 a e _ (by simp)) _ _ h).bind fun
      | none => .ret | some _ => .round (h1 _ (by simp)) fun _ _ => (lab_desc _ (h1 _ (by simp)) _ _).bind fun _ => .ret
variable {pt εm Θ}
lemma FG.fin_rd (hΘ : ∀ e ≠ 0, Pr (fun c => Θ c e = 0) ≤ εm) (Om : P → Kp) (s) : Red (Γ.fin Bp εm Θ s)
    (Cl (fun i g => (Γ.cell i g).elim 0 fun a => Bp.e.repr (Om a.1) a.2) s) (Out.no Om) (Out.yes Om) := by
  refine .round (fun _ c => Θ c (s.2.2 - tv s.1 s.2.1 fun i g => (Γ.cell i g).elim 0 fun a => Bp.e.repr (Om a.1) a.2) = 0)
    (fun k _ => hΘ _ (sub_ne_zero.2 k)) (fun k => ⟨(), fun c => by rw [sub_eq_zero.2 k, map_zero]⟩) fun _ c =>
    .bind (.iff (Bp.ring 0 (fun p u => Θ c (∑ i, ∑ g with Γ.cell i g = some (p, u), s.1 i * s.2.1 g)) Om (Θ c s.2.2) 0) ?_)
      fun o => ⟨fun y => .ret fun _ => by simpa using y, fun y => .ret fun _ => by simpa using y⟩
  simp only [FB.del, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, FB.bit, ← Algebra.smul_def, ← map_smul, ← map_sum,
    map_sub, sub_eq_zero]
  refine iff_of_eq (congrArg (Θ c s.2.2 = Θ c ·) ?_)
  rw [← Fintype.sum_prod_type']
  simp only [tv, dotProduct, mul_sum, smul_sum, sum_filter]
  symm
  iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rename_i i _ g _
  rcases h : Γ.cell i g with _ | b <;> simp [upb, h, Algebra.smul_def, mul_comm (algebraMap Z2 K _), mul_assoc]
include hp hN in
/-- errors 1, 2(a-1), then a layer: 1, 3(a-1), 2A-2, 1; map, descent.
ua = [] is the dense case (junctions among the equations). -/
theorem FG.layers_sound (hu : ua = [] → IsEmpty I) (hΘ : ∀ e ≠ 0, Pr (fun c => Θ c e = 0) ≤ εm) (Om : P → Kp) :
    Red (Γ.front B pt Bp εm Θ) (Γ.Rel fun p => Bp.e.repr (Om p)) (Out.no Om) (Out.yes Om) := by
  set W : P → V → Z2 := fun p => Bp.e.repr (Om p)
  have rest := fun s => (runs_rd B hp hN Γ.Ls _ Γ.J s).bind (z := (False, 0, 0)) False.elim False.elim (Γ.fin_rd Bp hΘ Om)
  by_cases r : ∀ i j, Γ.Jn j ⬝ᵥ upb K (Γ.top W i) = 0
  · have dg : Dg (fun t : (G → K) × (G → K) => t.1 ⬝ᵥ t.2) 2 := .sum _ fun g =>
      have l := Dg.lin (LinearMap.proj (R := K) (φ := fun _ => K) g); (l.comp (.fst K _ (G → K))).mul (l.comp (.snd K _ _))
    refine .round (fun _ τ => ∑ e, τ e * (Γ.c e - ∑ i, Γ.A e i ⬝ᵥ upb K (Γ.top W i)) = 0)
      (fun k _ => Pr_aff (.inl fun z => k ⟨fun e => (sub_eq_zero.1 (congrFun z e)).symm, r⟩))
      (fun k => ⟨(), fun τ => by simp [k.1]⟩) fun _ τ => .bind (.iff (digits_rd hp dg one_le_two 0 _ _ _ _ _
        (fun i => (∑ e, τ e • Γ.A e i, upb K (Γ.top W i))) (fun a e => by have := hN a e; omega) fun _ => rfl) ?_)
        fun o => (rest _).iff ?_
    · simp only [mul_sub, sum_sub_distrib, sub_eq_zero, wt_one, one_mul, sum_dotProduct, smul_dotProduct, mul_sum, smul_eq_mul,
        LinearMap.zero_apply, add_zero]
      rw [sum_comm]
    · change _ ↔ Cl (Γ.top W) _
      simp [Cl, tv, Prod.fst_sum, Prod.snd_sum, dotProduct_sum, sum_dotProduct univ fun j => o.2.2 j • Γ.Jn j, r]
  refine ⟨fun _ => .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ τ _ =>
    (digits_alive hp le_rfl (fun w z : I → K => ∑ j, z j * w j) (fun w h y => Pr_aff (d := w) (c := y) (.inl h)) _ _ _ _ _
      (fun i j => Γ.Jn j ⬝ᵥ upb K (Γ.top W i)) (fun w s => s.1 - tv w (∑ i, w i • ∑ e, τ e • Γ.A e i) (Γ.top W))
      (fun a e => by have := hN a e; omega) (fun z => r fun i j => congrFun (congrFun z i) j) fun e => absurd (fun _ j => (hu e).elim j) r).bind
      fun o y => (rest _).1 fun k => y ?_, fun k => absurd k.2 r⟩
  rw [show o.2.1.1 = tv _ _ (Γ.top W) from k]
  simp [tv_eq, sum_dotProduct univ fun j => o.2.2 j • Γ.Jn j, dotProduct_sum (Γ.Jn _)]
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.FG.layers_sound
