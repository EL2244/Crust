import AlgebraicRounds

/-! The front end (layered_front), for any layered gate circuit with a gate identity checked on truth tables
and any program of views, sums and products.  Signs are those of characteristic 0; read
- as + in characteristic 2. -/
open Finset
namespace SampledLists.MaskedFront
open Pt Module
open UniformProbability (Pr Pr_mono Pr_false)
variable {K W Wr Tm : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] {l : ℕ}
local notation "q" => (Fintype.card K : ℚ)
abbrev Cube (l : ℕ) := Fin l → Bool
def ten (w : K → Bool → K) {l : ℕ} (x : Fin l → K) (c : Cube l) : K := ∏ b, w (x b) (c b)
lemma sum_eq : ∀ {l : ℕ} (x : Fin l → K), ∑ c, ten eqw x c = 1
  | 0, _ => by simp [ten]
  | l + 1, x => by
    rw [sum_cube, ← sum_eq (Fin.tail x)]
    exact sum_congr rfl fun c _ => by simp [ten, Fin.prod_univ_succ, eqw, Fin.tail]; ring

/-- the public program: a sum wire w is k w + Σ co w w' · w' + Σ ct w t · (lf t)(rt t) -/
structure Prog (K Wr Tm : Type) where
  (lf rt : Tm → Wr) (k : Wr → K) (co : Wr → Wr → K) (ct : Wr → Tm → K)

/-- V's state.  U c = weights on the gates of call c; coin-free supports (the load test) are `Sup` and `Supp` below -/
structure St (K W Wr Tm : Type) [Field K] [AddCommGroup W] [Module K W] (l : ℕ) where
  v : K
  τ : Fin l → K
  U : Cube l → Dual K W
  om : Wr → K
  ot : Tm → K
  ok : Prop

variable (p : Prog K Wr Tm) (val : Wr → K)
/-- the true value of the claim on the wires x -/
def TV (x : Cube l → W) (s : St K W Wr Tm l) : K :=
  ∑ c, ten eqw s.τ c * s.U c (x c) + (s.om ⬝ᵥ val + ∑ t, s.ot t * (val (p.lf t) * val (p.rt t)))
def IsSum (w : Wr) : Prop :=
  val w = p.k w + p.co w ⬝ᵥ val + ∑ t, p.ct w t * (val (p.lf t) * val (p.rt t))

def pull (s : St K W Wr Tm l) (w : Wr) : St K W Wr Tm l :=
  { s with v := s.v - s.om w * p.k w, om := s.om - Pi.single w (s.om w) + s.om w • p.co w,
           ot := s.ot + s.om w • p.ct w }
lemma pull_err (x : Cube l → W) : ∀ (L : List Wr) (s : St K W Wr Tm l), (∀ w ∈ L, IsSum p val w) →
    (L.foldl (pull p) s).v - TV p val x (L.foldl (pull p) s) = s.v - TV p val x s
  | [], _, _ => rfl
  | w :: L, s, h => by
    rw [List.foldl_cons, pull_err x L _ fun w e => h w (by simp [e])]
    have := h w (by simp)
    simp only [TV, pull, add_dotProduct, sub_dotProduct, single_dotProduct, smul_dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, IsSum] at this ⊢
    linear_combination s.om w * this
lemma pull_fix : ∀ (L : List Wr) (s : St K W Wr Tm l), (L.foldl (pull p) s).τ = s.τ ∧
    (L.foldl (pull p) s).U = s.U ∧ (L.foldl (pull p) s).ok = s.ok
  | [], _ => ⟨rfl, rfl, rfl⟩
  | w :: L, s => pull_fix L (pull p s w)

/-- weights of the views Vw on call c, divided by eq(τ,c) -/
noncomputable def vw (Vw : Finset Wr) (M : Wr → Cube l → Dual K W) (s : St K W Wr Tm l) (c : Cube l) :
    Dual K W := (ten eqw s.τ c)⁻¹ • ∑ w ∈ Vw, s.om w • M w c
def cut {A : Type} [DecidableEq A] (S : Finset A) (f : A → K) : A → K := fun a => if a ∈ S then 0 else f a
lemma vw_eq {Vw : Finset Wr} {M : Wr → Cube l → Dual K W} {x : Cube l → W} {s : St K W Wr Tm l}
    (h : ∀ w ∈ Vw, val w = ∑ c, M w c (x c)) (hτ : ∀ c, ten eqw s.τ c ≠ 0) :
    ∑ c, ten eqw s.τ c * vw Vw M s c (x c) + cut Vw s.om ⬝ᵥ val = s.om ⬝ᵥ val := by
  simp only [vw, LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hτ _), LinearMap.sum_apply]
  rw [sum_comm, sum_congr rfl fun w e => by rw [← mul_sum, ← h w e], ← Fintype.sum_ite_mem, dotProduct,
    dotProduct, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by unfold cut; split_ifs <;> simp

/-- public data of one layer; positions of the halving are Cube h × Fin n -/
structure Lay (K W Wr Tm : Type) [Field K] [AddCommGroup W] [Module K W] (l : ℕ) where
  (e h n : ℕ)
  pulls : List Wr
  Y : Cube h → Fin n → Dual K W
  R : Cube h → Fin n → Dual K W →ₗ[K] Dual K W
  lin : Dual K W →ₗ[K] Dual K W
  /-- round constants of call c -/
  cst : Cube l → W
  /-- terms of this stage, their places, the vertex cover -/
  S : Finset Tm
  pl : Tm → Cube l × Cube h × Fin n
  uc : Cube l → Cube h → Fin n → Option Wr
  cover : ∀ c a i, uc c a i ≠ none → Y a i = 0
  free : ∀ c a i, uc c a i ≠ none → R a i = 0
  /-- views read at this layer -/
  Vw : Finset Wr
  M : Wr → Cube l → Dual K W

/-- the hidden wires x (above), y (below) and values meet the layer -/
structure Lay.True (L : Lay K W Wr Tm l) (x y : Cube l → W) : Prop where
  gate : ∀ U c, U (x c) = ∑ a, ∑ i, L.Y a i (y c) * L.R a i U (y c) + L.lin U (y c) + U (L.cst c)
  sums : ∀ w ∈ L.pulls, IsSum p val w
  views : ∀ w ∈ L.Vw, val w = ∑ c, L.M w c (y c)
  place : ∀ t ∈ L.S, L.uc (L.pl t).1 (L.pl t).2.1 (L.pl t).2.2 = some (p.lf t)

variable (L : Lay K W Wr Tm l)
noncomputable def Lay.next (s : St K W Wr Tm l) (r : Fin l → K) (x : Fin L.h → K) (m ro : Fin L.n → K)
    (v : K) : St K W Wr Tm l :=
  let cy := fun a i => ro i * ten tw x a / ∏ b, x b
  let cu := fun a i => m i * ten tws x a / ∏ b, x b
  let Uh := tfold eqw r s.U
  { v := v / ∏ b, x b
    τ := r
    U := fun _ => ∑ a, ∑ i, (cy a i • L.Y a i + cu a i • L.R a i Uh) + L.lin Uh + tfold eqw r (vw L.Vw L.M s)
    om := cut L.Vw s.om +
      ∑ c, ∑ a, ∑ i, (L.uc c a i).elim 0 (fun w => Pi.single w (cy a i * ten eqw r c)) +
      ∑ t ∈ L.S, Pi.single (p.rt t)
        (cu (L.pl t).2.1 (L.pl t).2.2 * (ten eqw r (L.pl t).1 / ten eqw s.τ (L.pl t).1) * s.ot t)
    ot := cut L.S s.ot
    ok := s.ok ∧ (∀ c, ten eqw s.τ c ≠ 0) ∧ ∏ b, x b ≠ 0 }

/-- the two rounds and the tail -/
noncomputable def Lay.rounds (τ : Fin l → K) (v : K) :=
  (iter (L.e / q) (Fin L.e → K) l (fun b x m v => v + wP (fun _ => τ b) x m) v).bind fun o =>
  ((iter (2 / q) (K × K) L.h (fun _ x m v => x * v + (1 * m.1 + x ^ 2 * m.2)) o.2).bind fun o' =>
    (tail (I := Fin L.n) (1 / q) o'.2).bind fun o'' => ret ((o'.1, o''.1), o''.2)).bind fun o' =>
  ret ((o.1, o'.1), o'.2)

noncomputable def Lay.run (s0 : St K W Wr Tm l) : Pt (St K W Wr Tm l) :=
  let s := L.pulls.foldl (pull p) s0
  (L.rounds s.τ (s.v - ∑ c, ten eqw s.τ c * s.U c (L.cst c))).bind fun o =>
    ret (L.next p s o.1.1 o.1.2.1 o.1.2.2.1 o.1.2.2.2 o.2)

lemma tail_triv {n : ℕ} (v : K) : Holds (fun _ => True) (tail (I := Fin n) (1 / q) v) ∧
    Wins (fun _ => True) (tail (I := Fin n) (1 / q) v) :=
  ⟨.round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ _ _ => .ret trivial,
   .round 0 fun _ => .ret trivial⟩

lemma rounds_rd {V : Type} [AddCommGroup V] [Module K V] (A B : V → Cube L.h → Fin L.n → K) (C : V → K)
    (hd : Deg (fun z => ∑ a, ∑ i, A z a i * B z a i + C z) L.e) (τ : Fin l → K) (T : Cube l → V) (ρ : K) :
    Rd (L.rounds τ) (fun _ => True)
      (∑ c, ten eqw τ c * (∑ a, ∑ i, A (T c) a i * B (T c) a i + C (T c)) + ρ) fun o =>
      ∑ a, ∑ i, (o.2.2.2 i * ten tw o.2.1 a * A (tfold eqw o.1 T) a i +
        o.2.2.1 i * ten tws o.2.1 a * B (tfold eqw o.1 T) a i) + (∏ b, o.2.1 b) * (C (tfold eqw o.1 T) + ρ) := by
  have := Rd.seq (eq_rounds hd le_rfl l τ T ρ 0) (fun r => by
    have := Rd.seq (Hs_rounds (dotProductBilin K K) le_rfl (A (tfold eqw r T)) (B (tfold eqw r T))
      (C (tfold eqw r T) + ρ)) (fun x => tail_round le_rfl _ _ _) (fun _ v => (tail_triv v).1)
      fun _ v => (tail_triv v).2
    convert this using 1
    simp [wP, dotProduct, add_assoc])
    (fun _ _ => (iter_triv (by positivity) _ _ _).bind fun _ _ => (tail_triv _).1.bind fun _ _ => .ret trivial)
    fun _ _ => (iter_triv' _ _ _).bind fun _ _ => (tail_triv _).2.bind fun _ _ => .ret trivial
  convert this using 1
  · rfl
  · funext o; simp
  · rfl
  · funext o
    congr 1
    rw [sum_comm, add_comm, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize tfold eqw o.1 T = z
    simp only [tfold, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib, ten, mul_assoc]

lemma Deg.bil {V A B : Type} [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] (β : A →ₗ[K] B →ₗ[K] K) (f : V →ₗ[K] A) (g : V →ₗ[K] B) :
    Deg (fun z => β (f z) (g z)) 2 := fun a b =>
  ⟨Polynomial.C (β (f (b - a)) (g (b - a))) * Polynomial.X ^ 2 + Polynomial.C (β (f a) (g (b - a)) +
    β (f (b - a)) (g a)) * Polynomial.X + Polynomial.C (β (f a) (g a)), Polynomial.natDegree_quadratic_le,
    fun x => by simp; ring⟩

variable {p val L}
theorem layer {x y : Cube l → W} (H : L.True p val x y) (s0 : St K W Wr Tm l)
    (he : 3 ≤ L.e ∨ 2 ≤ L.e ∧ ∃ U, s0.U = fun _ => U) :
    ((s0.ok → s0.v ≠ TV p val x s0) → Holds (fun s => s.ok → s.v ≠ TV p val y s) (L.run p s0)) ∧
    ((s0.ok → s0.v = TV p val x s0) → Wins (fun s => s.ok → s.v = TV p val y s) (L.run p s0)) := by
  classical
  have e0 := pull_err p val x L.pulls s0 H.sums
  obtain ⟨-, f2, f3⟩ := pull_fix p L.pulls s0
  unfold Lay.run
  dsimp only
  rw [← f2] at he
  rw [← f3]
  generalize L.pulls.foldl (pull p) s0 = s at *
  let Sl := Cube L.h → Fin L.n → K
  let T : Cube l → (W × Dual K W × Dual K W) × Sl × Sl := fun c => ((y c, s.U c, vw L.Vw L.M s c),
    fun a i => (L.uc c a i).elim 0 val,
    fun a i => ∑ t ∈ L.S, if L.pl t = (c, a, i) then (ten eqw s.τ c)⁻¹ * s.ot t * val (p.rt t) else 0)
  let pw : (W × Dual K W × Dual K W) × Sl × Sl →ₗ[K] W := .fst _ _ _ ∘ₗ .fst _ _ _
  let pU : (W × Dual K W × Dual K W) × Sl × Sl →ₗ[K] Dual K W := .fst _ _ _ ∘ₗ .snd _ _ _ ∘ₗ .fst _ _ _
  let pA : (W × Dual K W × Dual K W) × Sl × Sl →ₗ[K] Dual K W := .snd _ _ _ ∘ₗ .snd _ _ _ ∘ₗ .fst _ _ _
  let pu : ∀ a i, (W × Dual K W × Dual K W) × Sl × Sl →ₗ[K] K := fun a i =>
    .proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .fst _ _ _ ∘ₗ .snd _ _ _
  let pb : ∀ a i, (W × Dual K W × Dual K W) × Sl × Sl →ₗ[K] K := fun a i =>
    .proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .snd _ _ _ ∘ₗ .snd _ _ _
  obtain ⟨Uf, u1, u2, u3⟩ : ∃ Uf : _ → Dual K W, (∀ c, Uf (T c) = s.U c) ∧
      (∀ r, Uf (tfold eqw r T) = tfold eqw r s.U) ∧ ∃ d, 1 ≤ d ∧ 1 + d ≤ L.e ∧
      ∀ G : Dual K W →ₗ[K] Dual K W, Deg (fun z => G (Uf z) (pw z)) d := by
    rcases he with h | ⟨h, U, e⟩
    · exact ⟨pU, fun _ => rfl, fun r => tfold_map pU _ _ _, 2, by omega, h, fun G => Deg.bil G pU pw⟩
    · refine ⟨fun _ => U, fun c => by rw [e], fun r => ?_, 1, le_rfl, h, fun G => Deg.lin (G U ∘ₗ pw)⟩
      show U = _
      rw [e, tfold, ← sum_smul]
      exact ((congrArg (· • U) (sum_eq r)).trans (one_smul _ _)).symm
  obtain ⟨d, d1, d2, d3⟩ := u3
  have rd := rounds_rd L (fun z a i => L.Y a i (pw z) + pu a i z)
    (fun z a i => L.R a i (Uf z) (pw z) + pb a i z) (fun z => L.lin (Uf z) (pw z) + pA z (pw z))
    (((Deg.sum _ fun a => Deg.sum _ fun i => ((Deg.lin (L.Y a i ∘ₗ pw)).add (Deg.lin _)).mul
      ((d3 _).add ((Deg.lin _).mono d1))).mono d2).add (((d3 _).mono (by omega)).add
      ((Deg.bil LinearMap.id pA pw).mono (by omega)))) s.τ T
    (cut L.Vw s.om ⬝ᵥ val + ∑ t, cut L.S s.ot t * (val (p.lf t) * val (p.rt t)))
  generalize h1 : ∑ c, ten eqw s.τ c * _ + _ = tv at rd
  have pre : (∀ c, ten eqw s.τ c ≠ 0) → tv = TV p val x s - ∑ c, ten eqw s.τ c * s.U c (L.cst c) := by
    intro hτ
    have k : ∀ c a i, ten eqw s.τ c * ((L.Y a i (pw (T c)) + pu a i (T c)) *
        (L.R a i (Uf (T c)) (pw (T c)) + pb a i (T c))) =
        ten eqw s.τ c * (L.Y a i (y c) * L.R a i (s.U c) (y c)) +
        ∑ t ∈ L.S, if L.pl t = (c, a, i) then s.ot t * (val (p.lf t) * val (p.rt t)) else 0 := by
      intro c a i
      rw [u1]
      show _ * ((L.Y a i (y c) + (L.uc c a i).elim 0 val) * (L.R a i (s.U c) (y c) + ∑ t ∈ L.S, _)) = _
      rcases e : L.uc c a i with _ | w
      · have z : ∀ t ∈ L.S, L.pl t ≠ (c, a, i) := fun t ht n => by
          have := H.place t ht
          simp [n, e] at this
        rw [sum_eq_zero fun t ht => ite_eq_right (z t ht), sum_eq_zero fun t ht => ite_eq_right (z t ht)]
        simp
      · rw [L.cover c a i (by simp [e]), L.free c a i (by simp [e])]
        simp only [LinearMap.zero_apply, zero_add, mul_zero, Option.elim_some, mul_sum]
        refine sum_congr rfl fun t ht => ?_
        split_ifs with n
        · have := H.place t ht
          simp only [n, e, Option.some.injEq] at this
          have := hτ c
          subst w; field_simp
        · simp
    have k2 : ∑ c, ∑ a, ∑ i, ∑ t ∈ L.S, (if L.pl t = (c, a, i) then
        s.ot t * (val (p.lf t) * val (p.rt t)) else 0) + ∑ t, cut L.S s.ot t * (val (p.lf t) * val (p.rt t)) =
        ∑ t, s.ot t * (val (p.lf t) * val (p.rt t)) := by
      simp only [← Fintype.sum_prod_type']
      rw [sum_comm]
      simp only [Prod.mk.eta, sum_ite_eq, mem_univ, ite_true]
      rw [← Fintype.sum_ite_mem, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by unfold cut; split_ifs <;> simp
    rw [← h1, TV, ← vw_eq val H.views hτ, ← k2]
    simp only [mul_add (ten eqw s.τ _), mul_sum, k, H.gate, sum_add_distrib]
    simp only [u1]
    show _ + (∑ c, _ * L.lin (s.U c) (y c) + ∑ c, _ * vw L.Vw L.M s c (y c)) + _ = _
    ring
  have post : ∀ (r x m ro) (v : K), ∏ b, x b ≠ 0 → (∑ a, ∑ i, (ro i * ten tw x a *
        (L.Y a i (pw (tfold eqw r T)) + pu a i (tfold eqw r T)) + m i * ten tws x a *
        (L.R a i (Uf (tfold eqw r T)) (pw (tfold eqw r T)) + pb a i (tfold eqw r T))) + (∏ b, x b) *
        (L.lin (Uf (tfold eqw r T)) (pw (tfold eqw r T)) + pA (tfold eqw r T) (pw (tfold eqw r T)) +
          (cut L.Vw s.om ⬝ᵥ val + ∑ t, cut L.S s.ot t * (val (p.lf t) * val (p.rt t))))) / ∏ b, x b =
      TV p val y (L.next p s r x m ro v) := by
    intro r x m ro v hx
    have a0 : ∀ U : Dual K W, ∑ c, ten eqw r c * U (y c) = U (pw (tfold eqw r T)) := fun U => by
      rw [tfold_map, tfold_map]; rfl
    have a1 : ∀ cy : Cube L.h → Fin L.n → K, (∑ c, ∑ a, ∑ i, (L.uc c a i).elim 0
        (fun w => Pi.single w (cy a i * ten eqw r c))) ⬝ᵥ val =
        ∑ a, ∑ i, cy a i * pu a i (tfold eqw r T) := fun cy => by
      simp only [sum_dotProduct, tfold_map]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [tfold, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      show _ = _ * (ten eqw r c * (L.uc c a i).elim 0 val)
      cases L.uc c a i <;> simp [mul_assoc]
    have a2 : ∀ cu : Cube L.h → Fin L.n → K, (∑ t ∈ L.S, Pi.single (p.rt t) (cu (L.pl t).2.1 (L.pl t).2.2 *
        (ten eqw r (L.pl t).1 / ten eqw s.τ (L.pl t).1) * s.ot t)) ⬝ᵥ val =
        ∑ a, ∑ i, cu a i * pb a i (tfold eqw r T) := fun cu => by
      have : ∀ a i, cu a i * pb a i (tfold eqw r T) = ∑ c, ∑ t ∈ L.S, if L.pl t = (c, a, i) then
          cu a i * (ten eqw r c / ten eqw s.τ c) * s.ot t * val (p.rt t) else 0 := fun a i => by
        rw [tfold_map, tfold, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        show _ * (ten eqw r c * ∑ t ∈ L.S, _) = _
        simp only [mul_sum]
        exact sum_congr rfl fun t _ => by split_ifs <;> ring
      simp only [sum_dotProduct, single_dotProduct, this]
      rw [← Fintype.sum_prod_type', sum_comm, ← Fintype.sum_prod_type', sum_comm]
      simp only [Prod.mk.eta, sum_ite_eq, mem_univ, ite_true]
    simp only [TV, Lay.next, a0, add_dotProduct]
    rw [a1 fun a i => ro i * ten tw x a / ∏ b, x b, a2 fun a i => m i * ten tws x a / ∏ b, x b, u2,
      show pA (tfold eqw r T) = tfold eqw r (vw L.Vw L.M s) from tfold_map pA _ _ _,
      add_div, mul_div_cancel_left₀ _ hx]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_div,
      mul_add, add_div, sum_add_distrib, div_mul_eq_mul_div]
    ring
  constructor <;> intro h <;> by_cases k : s.ok ∧ ∀ c, ten eqw s.τ c ≠ 0
  · refine (rd.sound _ fun e => h k.1 ?_).bind fun o ho => .ret fun z e => ho trivial ?_
    · linear_combination e - e0 + pre k.2
    · exact (div_left_inj' z.2.2).1 (e.trans (post _ _ _ _ _ z.2.2).symm)
  · refine Holds.bind (P := fun _ => True) ?_ fun o _ => .ret fun z => absurd ⟨z.1, z.2.1⟩ k
    exact (iter_triv (by positivity) _ _ _).bind fun _ _ => Holds.bind (P := fun _ => True)
      ((iter_triv (by positivity) _ _ _).bind fun _ _ => (tail_triv _).1.bind fun _ _ => .ret trivial)
      fun _ _ => .ret trivial
  · rw [show s.v - _ = tv by linear_combination h k.1 + e0 - pre k.2]
    exact rd.compl.bind fun o ho => .ret fun z => (congrArg (· / _) (ho trivial)).trans (post _ _ _ _ _ z.2.2)
  · refine Wins.bind (P := fun _ => True) ?_ fun o _ => .ret fun z => absurd ⟨z.1, z.2.1⟩ k
    exact (iter_triv' _ _ _).bind fun _ _ => Wins.bind (P := fun _ => True)
      ((iter_triv' _ _ _).bind fun _ _ => (tail_triv _).2.bind fun _ _ => .ret trivial)
      fun _ _ => .ret trivial

/-! coin-free supports of om, ot: the load test -/
abbrev Sup (Wr Tm : Type) := Set Wr × Set Tm
def Supp (a : Sup Wr Tm) (s : St K W Wr Tm l) : Prop := (∀ w ∉ a.1, s.om w = 0) ∧ ∀ t ∉ a.2, s.ot t = 0
variable (p)
def pullS (a : Sup Wr Tm) (w : Wr) : Sup Wr Tm :=
  ({u | (u ∈ a.1 ∧ u ≠ w) ∨ p.co w u ≠ 0}, {t | t ∈ a.2 ∨ p.ct w t ≠ 0})
def Lay.sup (L : Lay K W Wr Tm l) (a0 : Sup Wr Tm) : Sup Wr Tm :=
  let a := L.pulls.foldl (pullS p) a0
  ({u | (u ∈ a.1 ∧ u ∉ L.Vw) ∨ (∃ c b i, L.uc c b i = some u) ∨ ∃ t ∈ L.S, p.rt t = u}, {t | t ∈ a.2 ∧ t ∉ L.S})
lemma pull_sup : ∀ (L : List Wr) (a) (s : St K W Wr Tm l), Supp a s →
    Supp (L.foldl (pullS p) a) (L.foldl (pull p) s)
  | [], _, _, h => h
  | w :: L, a, s, h => pull_sup L _ _ ⟨fun u e => by
      simp only [pullS, Set.mem_ofPred_eq, not_or, not_not, not_and] at e
      by_cases c : u = w
      · subst c; simp [pull, e.2]
      · simp [pull, e.2, c, h.1 u fun z => c (e.1 z)], fun t e => by
      simp only [pullS, Set.mem_ofPred_eq, not_or, not_not] at e
      simp [pull, e.2, h.2 t e.1]⟩
lemma next_sup (L : Lay K W Wr Tm l) {a} {s : St K W Wr Tm l} (h : Supp a s) (r x m ro v) :
    Supp (L.sup p a) (L.next p (L.pulls.foldl (pull p) s) r x m ro v) := by
  have h := pull_sup p L.pulls a s h
  refine ⟨fun u e => ?_, fun t e => ?_⟩ <;>
    simp only [Lay.sup, Set.mem_ofPred_eq, not_or, not_not, not_and, not_exists] at e
  · simp only [Lay.next, Pi.add_apply, Finset.sum_apply]
    rw [sum_eq_zero fun c _ => sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_,
      sum_eq_zero fun t ht => Pi.single_eq_of_ne' (e.2.2 t ht) _, add_zero, add_zero]
    · unfold cut; split_ifs with c; exacts [rfl, h.1 u fun z => c (e.1 z)]
    · rcases z : L.uc c b i with _ | w
      · rfl
      · exact Pi.single_eq_of_ne' (fun n : w = u => e.2.1 c b i (n ▸ z)) _
  · show cut _ _ _ = 0
    unfold cut; split_ifs with c; exacts [rfl, h.2 t fun z => c (e z)]

lemma Holds.post {α β : Type} {P Q : β → Prop} {f : α → β} (hQ : ∀ a, Q (f a)) : ∀ {t : Pt α},
    Holds P (t.bind fun a => ret (f a)) → Holds (fun b => P b ∧ Q b) (t.bind fun a => ret (f a)) := by
  intro t
  induction t with
  | ret a => rintro ⟨h⟩; exact .ret ⟨h, hQ a⟩
  | round ε M C fin k ih => rintro (_ | ⟨bad, a, b⟩); exact .round bad a fun m c e => ih m c (b m c e)
lemma Wins.post {α β : Type} {P Q : β → Prop} {f : α → β} (hQ : ∀ a, Q (f a)) : ∀ {t : Pt α},
    Wins P (t.bind fun a => ret (f a)) → Wins (fun b => P b ∧ Q b) (t.bind fun a => ret (f a)) := by
  intro t
  induction t with
  | ret a => rintro ⟨h⟩; exact .ret ⟨h, hQ a⟩
  | round ε M C fin k ih => rintro (_ | ⟨m, b⟩); exact .round m fun c => ih m c (b c)

/-- layers d, d-1, .., 1; Ls i maps wires i to wires i+1 -/
noncomputable def runs (Ls : ℕ → Lay K W Wr Tm l) : ℕ → St K W Wr Tm l → Pt (St K W Wr Tm l)
  | 0, s => ret s
  | d + 1, s => ((Ls d).run p s).bind (runs Ls d)
def sups (Ls : ℕ → Lay K W Wr Tm l) : ℕ → Sup Wr Tm → Sup Wr Tm
  | 0, a => a
  | d + 1, a => sups Ls d ((Ls d).sup p a)

variable {p}
theorem layers {Ls : ℕ → Lay K W Wr Tm l} {x : ℕ → Cube l → W} : ∀ (d : ℕ) (s0 : St K W Wr Tm l) (a),
    (∀ i < d, (Ls i).True p val (x (i + 1)) (x i) ∧ 2 ≤ (Ls i).e) → Supp a s0 →
    ((∃ i, d = i + 1 ∧ 3 ≤ (Ls i).e) ∨ ∃ U, s0.U = fun _ => U) →
    ((s0.ok → s0.v ≠ TV p val (x d) s0) → Holds (fun s => (s.ok → s.v ≠ TV p val (x 0) s) ∧
      Supp (sups p Ls d a) s ∧ ∃ U, s.U = fun _ => U) (runs p Ls d s0)) ∧
    ((s0.ok → s0.v = TV p val (x d) s0) → Wins (fun s => (s.ok → s.v = TV p val (x 0) s) ∧
      Supp (sups p Ls d a) s ∧ ∃ U, s.U = fun _ => U) (runs p Ls d s0))
  | 0, _, _, _, h, e => ⟨fun k => .ret ⟨k, h, e.resolve_left (by simp)⟩,
      fun k => .ret ⟨k, h, e.resolve_left (by simp)⟩⟩
  | d + 1, s0, a, H, h, e => by
    have := layer (H d (by omega)).1 s0 (e.imp (by rintro ⟨i, ⟨⟩, k⟩; exact k) fun k => ⟨(H d (by omega)).2, k⟩)
    have ih := fun s h e => layers d s ((Ls d).sup p a) (fun i c => H i (by omega)) h (.inr e)
    exact ⟨fun k => (Holds.post (Q := fun s => Supp ((Ls d).sup p a) s ∧ ∃ U, s.U = fun _ => U)
        (fun _ => ⟨next_sup p _ h .., _, rfl⟩) (this.1 k)).bind fun s z => (ih s z.2.1 z.2.2).1 z.1,
      fun k => (Wins.post (Q := fun s => Supp ((Ls d).sup p a) s ∧ ∃ U, s.U = fun _ => U)
        (fun _ => ⟨next_sup p _ h .., _, rfl⟩) (this.2 k)).bind fun s z => (ih s z.2.1 z.2.2).2 z.1⟩

/-- public data of the first step: rows, junction forms Jn j = Σ_i X^i (bit 128 j + i), views of Out -/
structure Top (K W Wr : Type) [Field K] [AddCommGroup W] [Module K W] (l : ℕ) where
  (g f : ℕ)
  row : Cube g → Option Wr
  Jn : Cube f → Dual K W
  pulls : List Wr
  Vo : Finset Wr
  Mo : Wr → Cube l → Dual K W

variable (p) (A : Top K W Wr l)
/-- coins (((τ, la), a), ka) -/
abbrev Top.Co := (((Fin l → K) × (Fin A.f → K)) × (Fin A.g → K)) × K
noncomputable def Top.s0 (c : A.Co) : St K W Wr Tm l := ⟨0, c.1.1.1, fun _ => c.2 • tfold tw c.1.1.2 A.Jn,
    ∑ i, (A.row i).elim 0 fun w => Pi.single w (ten tw c.1.2 i), 0, ∀ b, ten eqw c.1.1.1 b ≠ 0⟩
noncomputable def Top.init (c : A.Co) : St K W Wr Tm l :=
  let s := A.pulls.foldl (pull p) (A.s0 c)
  { s with U := fun b => s.U b + vw A.Vo A.Mo s b, om := cut A.Vo s.om }
def Top.sup : Sup Wr Tm :=
  let a := A.pulls.foldl (pullS p) ({w | ∃ i, A.row i = some w}, ∅)
  ({u | u ∈ a.1 ∧ u ∉ A.Vo}, a.2)
/-- the front end; the output is (ok, v, r, U) -/
noncomputable def front (Ls : ℕ → Lay K W Wr Tm l) (J : ℕ) : Pt (St K W Wr Tm l) :=
  .round ((max A.g (l + A.f + 1) : ℕ) / q) Unit A.Co inferInstance fun _ c => runs p Ls J (A.init p c)

lemma step0 {g f : ℕ} (E : Cube l → Cube f → K) (r : Cube g → K) (n : ¬ (r = 0 ∧ E = 0)) :
    Pr (fun c : (((Fin l → K) × (Fin f → K)) × (Fin g → K)) × K =>
      c.2 * tfold tw c.1.1.2 (tfold eqw c.1.1.1 E) + tfold tw c.1.2 r = 0) ≤ (max g (l + f + 1) : ℕ) / q := by
  by_cases hE : E = 0
  · have a : Pr (fun c : ((Fin l → K) × (Fin f → K)) × (Fin g → K) => tfold tw c.2 r = 0) ≤ _ :=
      Pr_step (fun _ => False) _ (c := g / q) (by positivity) fun _ _ =>
        Pr_tfold oneRoot_tw _ r fun z => n ⟨z, hE⟩
    rw [Pr_false (p := fun _ => False) (by simp), zero_add] at a
    refine (Pr_step _ _ (c := 0) le_rfl fun c hc =>
      (Pr_false fun k e => hc ?_).le).trans ((add_le_add a le_rfl).trans ?_)
    · simpa [hE, tfold] using e
    · rw [add_zero]; gcongr; exact le_max_left _ _
  · have a : Pr (fun c : (Fin l → K) × (Fin f → K) => tfold tw c.2 (tfold eqw c.1 E) = 0) ≤ _ :=
      (Pr_step (fun c => tfold eqw c E = 0) _ (c := f / q) (by positivity) fun c hc =>
        by
        exact Pr_tfold oneRoot_tw f (tfold eqw c E) hc).trans (add_le_add (Pr_tfold oneRoot_eqw l E hE) le_rfl)
    have b : Pr (fun c : ((Fin l → K) × (Fin f → K)) × (Fin g → K) =>
        tfold tw c.1.2 (tfold eqw c.1.1 E) = 0) ≤ _ :=
      (Pr_step (fun c : (Fin l → K) × (Fin f → K) => tfold tw c.2 (tfold eqw c.1 E) = 0) _ (c := 0) le_rfl
        fun c hc => le_of_eq (Pr_false fun _ => by exact hc)).trans (add_le_add a le_rfl)
    refine (Pr_step _ _ (c := 1 / q) (by positivity) fun c hc =>
      Pr_one fun a b ha hb => ?_).trans ((add_le_add b le_rfl).trans ?_)
    · exact mul_right_cancel₀ hc (add_right_cancel (ha.trans hb.symm))
    · rw [add_zero, ← add_div, ← add_div]
      gcongr; exact_mod_cast le_max_right _ _

variable {p A}
/-- **Front end.**  x d = gate wires of layer d, val = program wires, both fixed before the first step. -/
theorem layered_front {Ls : ℕ → Lay K W Wr Tm l} {x : ℕ → Cube l → W} {J : ℕ}
    (H : ∀ i < J + 1, (Ls i).True p val (x (i + 1)) (x i) ∧ 2 ≤ (Ls i).e) (h3 : 3 ≤ (Ls J).e)
    (hs : ∀ w ∈ A.pulls, IsSum p val w) (hv : ∀ w ∈ A.Vo, val w = ∑ c, A.Mo w c (x (J + 1) c))
    (sched : sups p Ls (J + 1) (A.sup p) = (∅, ∅)) :
    let Rel := (∀ i w, A.row i = some w → val w = 0) ∧ ∀ c j, A.Jn j (x (J + 1) c) = 0
    (¬ Rel → Holds (fun s => ∃ U, s.U = (fun _ => U) ∧ (s.ok → s.v ≠ ∑ c, ten eqw s.τ c * U (x 0 c)))
      (front p A Ls (J + 1))) ∧
    (Rel → Wins (fun s => ∃ U, s.U = (fun _ => U) ∧ (s.ok → s.v = ∑ c, ten eqw s.τ c * U (x 0 c)))
      (front p A Ls (J + 1))) := by
  intro Rel
  let E : Cube l → Cube A.f → K := fun c j => A.Jn j (x (J + 1) c)
  let rw0 : Cube A.g → K := fun i => (A.row i).elim 0 val
  have err : ∀ c, (A.init p c).ok → TV p val (x (J + 1)) (A.init p c) - (A.init p c).v =
      c.2 * tfold tw c.1.1.2 (tfold eqw c.1.1.1 E) + tfold tw c.1.2 rw0 := fun c => by
    unfold Top.init
    generalize h0 : A.s0 c = s0
    unfold Top.s0 at h0
    have e0 := pull_err p val (x (J + 1)) A.pulls s0 hs
    obtain ⟨f1, -, f3⟩ := pull_fix p A.pulls s0
    generalize A.pulls.foldl (pull p) s0 = s at *
    intro ok
    have ok : s.ok := ok
    rw [f3, ← h0] at ok
    have k := vw_eq val (s := s) hv (by rw [f1, ← h0]; exact ok)
    have t0 : TV p val (x (J + 1)) s0 - s0.v =
        c.2 * tfold tw c.1.1.2 (tfold eqw c.1.1.1 E) + tfold tw c.1.2 rw0 := by
      subst h0
      simp only [TV, tfold, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, Finset.sum_apply,
        Pi.smul_apply, sum_dotProduct, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sub_zero, mul_sum]
      rw [sum_comm]
      congr 1
      · exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by simp only [E, ten]; ring
      · exact sum_congr rfl fun i _ => by simp only [rw0]; cases A.row i <;> simp [ten]
    simp only [TV, LinearMap.add_apply, mul_add, sum_add_distrib] at e0 t0 ⊢
    linear_combination k - e0 + t0
  have sp : ∀ c, Supp (A.sup p) (A.init p c : St K W Wr Tm l) := fun c => by
    unfold Top.init Top.sup
    generalize h0 : A.s0 c = s0
    unfold Top.s0 at h0
    have := pull_sup p A.pulls ({w | ∃ i, A.row i = some w}, ∅) s0 (by
      subst h0
      refine ⟨fun u e => ?_, fun _ _ => rfl⟩
      simp only [Finset.sum_apply]
      refine sum_eq_zero fun i _ => ?_
      rcases z : A.row i with _ | w
      · rfl
      · exact Pi.single_eq_of_ne' (fun n : w = u => e ⟨i, n ▸ z⟩) _)
    refine ⟨fun u e => ?_, this.2⟩
    show cut _ _ _ = 0
    unfold cut; split_ifs with c; exacts [rfl, this.1 u fun z => e ⟨z, c⟩]
  have L := fun c => layers (J + 1) (A.init p c) _ H (sp c) (.inl ⟨J, rfl, h3⟩)
  have fin : ∀ (s : St K W Wr Tm l) U, Supp (sups p Ls (J + 1) (A.sup p)) s → s.U = (fun _ => U) →
      TV p val (x 0) s = ∑ c, ten eqw s.τ c * U (x 0 c) := fun s U a b => by
    rw [sched] at a
    simp [TV, b, dotProduct, a.1, a.2]
  have rel : Rel ↔ rw0 = 0 ∧ E = 0 := and_congr ⟨fun h => funext fun i => by
      simp only [rw0]; cases z : A.row i; exacts [rfl, h i _ z], fun h i w z => by
      simpa [rw0, z] using congrFun h i⟩ (by simp [E, funext_iff])
  rw [rel]
  refine ⟨fun n => .round (fun _ c => c.2 * tfold tw c.1.1.2 (tfold eqw c.1.1.1 E) + tfold tw c.1.2 rw0 = 0)
    (fun _ => ?_) fun _ c hc => ((L c).1 fun o e => hc (by rw [← err c o, e, sub_self])).mono
      fun s ⟨a, b, U, e⟩ => ⟨U, e, fin s U b e ▸ a⟩,
    fun ⟨n1, n2⟩ => .round () fun c => ((L c).2 fun o => (sub_eq_zero.1 (by
      rw [err c o, n1, n2]; simp [tfold])).symm).mono fun s ⟨a, b, U, e⟩ => ⟨U, e, fin s U b e ▸ a⟩⟩
  exact step0 E rw0 n

/-! Gate identities: truth tables -/
def chi (a : Fin 5 → ZMod 2) (i : Fin 5) : ZMod 2 := a i + (a (i + 1) + 1) * a (i + 2)
def chiInv (b : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  let s := b 1 + b 0 * b 1 + b 3 + b 2 * b 3 + b 4
  ![s * (b 1 + b 3 + b 1 * b 3) + (s + b 0 + b 2 + b 1 * b 2),
    s * (b 0 * b 2) + (b 0 + b 1 + b 3 + b 0 * b 2 + b 0 * b 4 + b 2 * b 3),
    s * b 3 + (s + b 2),
    s * (b 2 + b 1 * b 2) + (b 0 + b 2 + b 3 + b 0 * b 4 + b 1 * b 2),
    s * b 0 + (s + b 0 * b 4)]
theorem chi_inv_bij : (∀ a, chiInv (chi a) = a) ∧ ∀ b, chi (chiInv b) = b := by decide +kernel
end SampledLists.MaskedFront
#print axioms SampledLists.MaskedFront.layered_front
#print axioms SampledLists.MaskedFront.chi_inv_bij
