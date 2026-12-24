import LayeredFrontEnd
import TwoBitRoundsIterated

/-! The front-end theorem for any system of layer rounds with the reduction property, and the rounds used here (Q, Hh, one-coin tail). -/
open Finset
namespace SampledLists.MaskedFront
open Pt Module
open UniformProbability (Pr Pr_mono Pr_false)
variable {K W Wr Tm : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] {l : ℕ}
local notation "q" => (Fintype.card K : ℚ)

/-- rounds of one layer: output ((r, x, tail values, tail weights), v) -/
structure RS (L : Lay K W Wr Tm l) where
  rs : (Fin l → K) → K → Pt (((Fin l → K) × (Fin L.h → K) × (Fin L.n → K) × (Fin L.n → K)) × K)
  triv : ∀ τ v, Holds (fun _ => True) (rs τ v) ∧ Wins (fun _ => True) (rs τ v)
  rd : ∀ (V : Type) [AddCommGroup V] [Module K V] (A B : V → Cube L.h → Fin L.n → K) (C : V → K)
    (_ : Deg (fun z => ∑ a, ∑ i, A z a i * B z a i + C z) L.e) (τ : Fin l → K) (T : Cube l → V) (ρ : K),
    Rd (rs τ) (fun _ => True)
      (∑ c, ten eqw τ c * (∑ a, ∑ i, A (T c) a i * B (T c) a i + C (T c)) + ρ) fun o =>
      ∑ a, ∑ i, (o.2.2.2 i * ten tw o.2.1 a * A (tfold eqw o.1 T) a i +
        o.2.2.1 i * ten tws o.2.1 a * B (tfold eqw o.1 T) a i) + (∏ b, o.2.1 b) * (C (tfold eqw o.1 T) + ρ)

variable (p : Prog K Wr Tm) {val : Wr → K} {L : Lay K W Wr Tm l}
noncomputable def RS.run (Q : RS L) (s0 : St K W Wr Tm l) : Pt (St K W Wr Tm l) :=
  let s := L.pulls.foldl (pull p) s0
  (Q.rs s.τ (s.v - ∑ c, ten eqw s.τ c * s.U c (L.cst c))).bind fun o =>
    ret (L.next p s o.1.1 o.1.2.1 o.1.2.2.1 o.1.2.2.2 o.2)
noncomputable def runsR {Ls : ℕ → Lay K W Wr Tm l} (Q : ∀ i, RS (Ls i)) : ℕ → St K W Wr Tm l → Pt (St K W Wr Tm l)
  | 0, s => ret s
  | d + 1, s => ((Q d).run p s).bind (runsR Q d)
noncomputable def frontR (A : Top K W Wr l) {Ls : ℕ → Lay K W Wr Tm l} (Q : ∀ i, RS (Ls i)) (J : ℕ) :
    Pt (St K W Wr Tm l) :=
  .round ((max A.g (l + A.f + 1) : ℕ) / q) Unit A.Co inferInstance fun _ c => runsR p Q J (A.init p c)
lemma runsR_triv {Ls : ℕ → Lay K W Wr Tm l} (Q : ∀ i, RS (Ls i)) : ∀ d s, Holds (fun _ => True) (runsR p Q d s)
  | 0, _ => .ret trivial
  | d + 1, _ => Holds.bind (P := fun _ => True) (((Q d).triv _ _).1.bind fun _ _ => .ret trivial)
      fun s _ => runsR_triv Q d s
lemma frontR_triv (A : Top K W Wr l) {Ls : ℕ → Lay K W Wr Tm l} (Q : ∀ i, RS (Ls i)) (J) :
    Holds (fun _ => True) (frontR p A Q J) :=
  .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ _ _ => runsR_triv p Q _ _
variable {p}
theorem layerR (Q : RS L) {x y : Cube l → W} (H : L.True p val x y) (s0 : St K W Wr Tm l)
    (he : 3 ≤ L.e ∨ 2 ≤ L.e ∧ ∃ U, s0.U = fun _ => U) :
    ((s0.ok → s0.v ≠ TV p val x s0) → Holds (fun s => s.ok → s.v ≠ TV p val y s) (Q.run p s0)) ∧
    ((s0.ok → s0.v = TV p val x s0) → Wins (fun s => s.ok → s.v = TV p val y s) (Q.run p s0)) := by
  classical
  have e0 := pull_err p val x L.pulls s0 H.sums
  obtain ⟨-, f2, f3⟩ := pull_fix p L.pulls s0
  unfold RS.run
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
  have rd := Q.rd _ (fun z a i => L.Y a i (pw z) + pu a i z)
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
    exact (Q.triv _ _).1
  · rw [show s.v - _ = tv by linear_combination h k.1 + e0 - pre k.2]
    exact rd.compl.bind fun o ho => .ret fun z => (congrArg (· / _) (ho trivial)).trans (post _ _ _ _ _ z.2.2)
  · refine Wins.bind (P := fun _ => True) ?_ fun o _ => .ret fun z => absurd ⟨z.1, z.2.1⟩ k
    exact (Q.triv _ _).2

theorem layersR {Ls : ℕ → Lay K W Wr Tm l} (Q : ∀ i, RS (Ls i)) {x : ℕ → Cube l → W} : ∀ (d : ℕ) (s0 : St K W Wr Tm l) (a),
    (∀ i < d, (Ls i).True p val (x (i + 1)) (x i) ∧ 2 ≤ (Ls i).e) → Supp a s0 →
    ((∃ i, d = i + 1 ∧ 3 ≤ (Ls i).e) ∨ ∃ U, s0.U = fun _ => U) →
    ((s0.ok → s0.v ≠ TV p val (x d) s0) → Holds (fun s => (s.ok → s.v ≠ TV p val (x 0) s) ∧
      Supp (sups p Ls d a) s ∧ ∃ U, s.U = fun _ => U) (runsR p Q d s0)) ∧
    ((s0.ok → s0.v = TV p val (x d) s0) → Wins (fun s => (s.ok → s.v = TV p val (x 0) s) ∧
      Supp (sups p Ls d a) s ∧ ∃ U, s.U = fun _ => U) (runsR p Q d s0))
  | 0, _, _, _, h, e => ⟨fun k => .ret ⟨k, h, e.resolve_left (by simp)⟩,
      fun k => .ret ⟨k, h, e.resolve_left (by simp)⟩⟩
  | d + 1, s0, a, H, h, e => by
    have := layerR (Q d) (H d (by omega)).1 s0 (e.imp (by rintro ⟨i, ⟨⟩, k⟩; exact k) fun k => ⟨(H d (by omega)).2, k⟩)
    have ih := fun s h e => layersR Q d s ((Ls d).sup p a) (fun i c => H i (by omega)) h (.inr e)
    exact ⟨fun k => (Holds.post (Q := fun s => Supp ((Ls d).sup p a) s ∧ ∃ U, s.U = fun _ => U)
        (fun _ => ⟨next_sup p _ h .., _, rfl⟩) (this.1 k)).bind fun s z => (ih s z.2.1 z.2.2).1 z.1,
      fun k => (Wins.post (Q := fun s => Supp ((Ls d).sup p a) s ∧ ∃ U, s.U = fun _ => U)
        (fun _ => ⟨next_sup p _ h .., _, rfl⟩) (this.2 k)).bind fun s z => (ih s z.2.1 z.2.2).2 z.1⟩

theorem layered_front_rbr {A : Top K W Wr l} {Ls : ℕ → Lay K W Wr Tm l} (Q : ∀ i, RS (Ls i)) {x : ℕ → Cube l → W} {J : ℕ}
    (H : ∀ i < J + 1, (Ls i).True p val (x (i + 1)) (x i) ∧ 2 ≤ (Ls i).e) (h3 : 3 ≤ (Ls J).e)
    (hs : ∀ w ∈ A.pulls, IsSum p val w) (hv : ∀ w ∈ A.Vo, val w = ∑ c, A.Mo w c (x (J + 1) c))
    (sched : sups p Ls (J + 1) (A.sup p) = (∅, ∅)) :
    let Rel := (∀ i w, A.row i = some w → val w = 0) ∧ ∀ c j, A.Jn j (x (J + 1) c) = 0
    (¬ Rel → Holds (fun s => ∃ U, s.U = (fun _ => U) ∧ (s.ok → s.v ≠ ∑ c, ten eqw s.τ c * U (x 0 c)))
      (frontR p A Q (J + 1))) ∧
    (Rel → Wins (fun s => ∃ U, s.U = (fun _ => U) ∧ (s.ok → s.v = ∑ c, ten eqw s.τ c * U (x 0 c)))
      (frontR p A Q (J + 1))) := by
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
  have L := fun c => layersR Q (J + 1) (A.init p c) _ H (sp c) (.inl ⟨J, rfl, h3⟩)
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

variable (Z : Coin2 K) (L)
/-- index rounds: Q at degree 2, single rounds else -/
noncomputable def idx (τ : Fin l → K) : K → Pt ((Fin l → K) × K) :=
  if L.e = 2 then iter2 0 Z l fun b => ![1, τ b, τ b]
  else iter (L.e / q) (Fin L.e → K) l fun b x m v => v + wP (fun _ => τ b) x m
lemma tail1_triv {n : ℕ} (v : K) : Holds (fun _ => True) (tail1 n v) ∧ Wins (fun _ => True) (tail1 n v) :=
  ⟨.round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ _ _ => .ret trivial,
   .round 0 fun _ => .ret trivial⟩
/-- the layer: labels Z.ε (10/q), 2/q or e/q at single rounds, 2^(n-1)/q at the tail -/
noncomputable def innerRS (h3 : 2 < Fintype.card K) : RS L where
  rs τ v := (idx L Z τ v).bind fun o =>
    ((iter2 1 Z L.h (fun _ => ![0, 1, 0]) o.2).bind fun o' =>
      (tail1 L.n o'.2).bind fun o'' => ret ((o'.1, o''.1), o''.2)).bind fun o' => ret ((o.1, o'.1), o'.2)
  triv τ v := by
    have a : Holds (fun _ => True) (idx L Z τ v) ∧ Wins (fun _ => True) (idx L Z τ v) := by
      unfold idx; split_ifs
      exacts [iter2_triv _ _ _ _ _, ⟨iter_triv (by positivity) _ _ _, iter_triv' _ _ _⟩]
    exact ⟨a.1.bind fun _ _ => Holds.bind (P := fun _ => True) ((iter2_triv _ _ _ _ _).1.bind fun _ _ =>
      (tail1_triv _).1.bind fun _ _ => .ret trivial) fun _ _ => .ret trivial,
      a.2.bind fun _ _ => Wins.bind (P := fun _ => True) ((iter2_triv _ _ _ _ _).2.bind fun _ _ =>
      (tail1_triv _).2.bind fun _ _ => .ret trivial) fun _ _ => .ret trivial⟩
  rd V _ _ A B C hd τ T ρ := by
    have a : Rd (idx L Z τ) (fun _ => True) (∑ c, ten eqw τ c * (∑ a, ∑ i, A (T c) a i * B (T c) a i + C (T c)) + ρ)
        fun r => ∑ a, dotProductBilin K K (A (tfold eqw r T) a) (B (tfold eqw r T) a) + (C (tfold eqw r T) + ρ) := by
      unfold idx; split_ifs with e
      · simpa [rid2_zero, dotProduct, ← add_assoc, ten] using Q_rd Z h3 0 (e ▸ hd) τ T ρ
      · convert eq_rounds hd le_rfl l τ T ρ 0 using 1
        · simp
        · rfl
        · simp [wP, dotProduct, add_assoc]
    have := Rd.seq a (fun r => Rd.seq (Hh_rd Z h3 0 (dotProductBilin K K) (A (tfold eqw r T)) (B (tfold eqw r T))
      (C (tfold eqw r T) + ρ)) (fun x => tail1_rd _ _ _) (fun _ v => (tail1_triv v).1) fun _ v => (tail1_triv v).2)
      (fun _ _ => (iter2_triv _ _ _ _ _).1.bind fun _ _ => (tail1_triv _).1.bind fun _ _ => .ret trivial)
      fun _ _ => (iter2_triv _ _ _ _ _).2.bind fun _ _ => (tail1_triv _).2.bind fun _ _ => .ret trivial
    convert this using 1
    · funext o; simp
    · funext o
      simp only [rid2_zero, Fin.val_one, pow_one]
      congr 1
      rw [sum_comm, add_comm, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      generalize tfold eqw o.1 T = z
      simp only [tfold, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib, ten, mul_assoc]
end SampledLists.MaskedFront
#print axioms SampledLists.MaskedFront.layered_front_rbr
#print axioms SampledLists.MaskedFront.innerRS
