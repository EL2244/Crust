import PairwiseRankThreeLemma
import BlockFoldMonic

/-! Two planes. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K]

def EvB (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι) (n : ℕ) (T' : Finset ι) (n' ρ ρ' : ℕ)
    (ξ : J → K) (φ : J → R → K) : Prop :=
  ∃ y, ∃ N0 ≤ KK ⊤ ξ φ y, Clean x v κ T (n + 1) ⊤ N0 ∧ Clean x v κ T' (n' + 1) ⊤ N0 ∧
    lr x v κ T N0 n = 2 ∧ n + 1 ≤ dl x v κ T N0 (n + 1) + ρ ∧ n' + 1 ≤ dl x v κ T' N0 (n' + 1) + ρ' ∧
    ∃ c ∈ Lv x v κ T' N0 (min n' ((n' + 1 + ρ') / 2) + 1), ∀ f : F[X], f ≠ 0 →
      f • c ∉ Submodule.span F[X] (Lv x v κ T N0 (n + 1) : Set (PG F R))

/-- saturation -/
def satu (P : Submodule F[X] (PG F R)) : Submodule F (PG F R) where
  carrier := {c | ∃ f : F[X], f ≠ 0 ∧ f • c ∈ P}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨f * g, mul_ne_zero a c, by
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact P.smul_mem _ b) (by rw [mul_smul]; exact P.smul_mem _ d)⟩
  smul_mem' := fun s _ ⟨f, a, b⟩ => ⟨f, a, by rw [smul_comm]; exact P.smul_of_tower_mem s b⟩

noncomputable def det3 (a b c : PG F R) (i k : R) : F[X] :=
  c.1 * (a.2 i * b.2 k - a.2 k * b.2 i) - c.2 k * cross a b i + c.2 i * cross a b k

variable {x : ι → F} {v : ι → R → F} {κ n n' : ℕ} {T T' : Finset ι}
lemma minor (hT : Tr x T) (hc : T.card = κ + (n + 1)) {a b c : PG F R} (ha : a ∈ Vs x v κ T (n + 1))
    (hb : b ∈ Vs x v κ T (n + 1)) (hc' : c ∈ Vs x v κ T' (n' + 1)) (a0 : a ≠ 0) (ab : cross a b ≠ 0)
    (h : c ∉ satu (Submodule.span F[X] {a, b})) : ∃ g : F[X], g ≠ 0 ∧ g.natDegree ≤ κ + n + n' ∧
    ∀ ξ : K, aeval ξ (Z x T) ≠ 0 → aeval ξ g ≠ 0 → LinearIndependent K fun t => evx F R ξ (![c, b, a] t) := by
  have p0 : a.1 ≠ 0 := fun e => a0 (Vs_det hT hc.ge ha e)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ab
  obtain ⟨k, hk⟩ : ∃ k, det3 a b c i k ≠ 0 := by
    by_contra! z
    refine h ⟨a.1 * cross a b i, mul_ne_zero p0 hi, Submodule.mem_span_pair.2
      ⟨cross a b i * c.1 - cross a c i * b.1, a.1 * cross a c i, Prod.ext ?_ (funext fun k => ?_)⟩⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · have := z k
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross, det3] at this ⊢
      linear_combination a.1 * this
  obtain ⟨g, hg⟩ : Z x T ∣ det3 a b c i k := Z_dvd hT fun u hu => by
    simp only [det3, cross, eval_sub, eval_add, eval_mul, ← ha.2.2 u hu, ← hb.2.2 u hu]; ring
  have g0 : g ≠ 0 := fun e => hk (by rw [hg, e, mul_zero])
  refine ⟨g, g0, ?_, fun ξ z1 z2 => Fintype.linearIndependent_iff.2 fun s e => ?_⟩
  · obtain ⟨a1, a2⟩ := nrm_le.1 (Vs_nrm ha)
    obtain ⟨b1, b2⟩ := nrm_le.1 (Vs_nrm hb)
    obtain ⟨c1, c2⟩ := nrm_le.1 (Vs_nrm hc')
    have cr := cross_deg (Vs_nrm ha) (Vs_nrm hb)
    have : (det3 a b c i k).natDegree ≤ 2 * κ + 2 * n + n' := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_))
      · have := (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add (a2 i) (b2 k)))
          (natDegree_mul_le.trans (add_le_add (a2 k) (b2 i))))
        omega
      · have := c2 k; have := cr i; omega
      · have := c2 i; have := cr k; omega
    rw [hg, natDegree_mul Z_monic.ne_zero g0, Z_deg] at this
    omega
  · have d : aeval ξ (det3 a b c i k) ≠ 0 := by rw [hg, map_mul]; exact mul_ne_zero z1 z2
    have e1 := congrArg Prod.fst e
    have e2 := congrFun (congrArg Prod.snd e) i
    have e3 := congrFun (congrArg Prod.snd e) k
    simp [Fin.sum_univ_three, evx] at e1 e2 e3
    simp only [det3, cross, map_add, map_sub, map_mul] at d
    intro t
    refine (mul_eq_zero.1 ?_).resolve_right d
    fin_cases t
    · show s 0 * _ = 0
      linear_combination (aeval ξ (a.2 i) * aeval ξ (b.2 k) - aeval ξ (a.2 k) * aeval ξ (b.2 i)) * e1 +
        (aeval ξ (a.2 k) * aeval ξ b.1 - aeval ξ (b.2 k) * aeval ξ a.1) * e2 -
        (aeval ξ (a.2 i) * aeval ξ b.1 - aeval ξ (b.2 i) * aeval ξ a.1) * e3
    · show s 1 * _ = 0
      linear_combination (aeval ξ (c.2 i) * aeval ξ (a.2 k) - aeval ξ (c.2 k) * aeval ξ (a.2 i)) * e1 +
        (aeval ξ (c.2 k) * aeval ξ a.1 - aeval ξ (a.2 k) * aeval ξ c.1) * e2 -
        (aeval ξ (c.2 i) * aeval ξ a.1 - aeval ξ (a.2 i) * aeval ξ c.1) * e3
    · show s 2 * _ = 0
      linear_combination (aeval ξ (b.2 i) * aeval ξ (c.2 k) - aeval ξ (b.2 k) * aeval ξ (c.2 i)) * e1 +
        (aeval ξ (b.2 k) * aeval ξ c.1 - aeval ξ (c.2 k) * aeval ξ b.1) * e2 -
        (aeval ξ (b.2 i) * aeval ξ c.1 - aeval ξ (c.2 i) * aeval ξ b.1) * e3

lemma cross_ne (hT : Tr x T) (hc : T.card = κ + (n + 1)) {a b : PG F R} (ha : a ∈ Vs x v κ T (n + 1))
    {ξ : K} (h : LinearIndependent K fun t => evx F R ξ (![b, a] t)) : a ≠ 0 ∧ cross a b ≠ 0 := by
  have a0 : a ≠ 0 := fun e => h.ne_zero 1 (by simp [e])
  refine ⟨a0, fun e => ?_⟩
  obtain ⟨d, π, r, e1, e2⟩ := reduce a fun e => a0 (Vs_det hT hc.ge ha e)
  have d0 : d ≠ 0 := fun z => a0 (Vs_det hT hc.ge ha (by rw [e1, z, zero_mul]))
  have c : cross π b = 0 := funext fun i => mul_left_cancel₀ d0 (by
    have := congrFun e i
    simp only [cross, e1, e2, Pi.zero_apply] at this ⊢
    linear_combination this)
  obtain ⟨d', e3⟩ := red_dvd r c
  have ea : a = d • π := Prod.ext e1 (funext e2)
  have eb : b = d' • π := Prod.ext (e3.trans (mul_comm _ _)) (funext fun i => mul_left_cancel₀ r.1.ne_zero (by
    have := congrFun c i
    simp only [cross, e3, Pi.zero_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination -this))
  have := Fintype.linearIndependent_iff.1 h ![aeval ξ d, -aeval ξ d'] (by
    rw [ea, eb]; simp [evx_smul, smul_smul, mul_comm]) 0
  refine h.ne_zero 1 ?_
  have z : aeval ξ d = 0 := this
  rw [ea]; simp [evx_smul, z]

theorem two_planes_bound [DecidableEq J] {C : Type} [Fintype C] {φ : C → R → K} {c0 : ℚ} (W : TwoWise φ c0) (c1 : 0 ≤ c0)
    {D : ℕ} (hK : finrank F K = D) (hD : 2 ≤ D) (hT : Tr x T) (hc : T.card = κ + (n + 1))
    (hT' : Tr x T') (hc' : T'.card = κ + (n' + 1)) (hp : 0 < Fintype.card J) (A : J → Finset K)
    (hA : Pairwise fun j j' => Disjoint (A j) (A j')) (hN : ∀ j, 0 < (A j).card)
    (hG : ∀ j, ∀ ξ ∈ A j, D ≤ (minpoly F ξ).natDegree) {f : ℚ} (f0 : 0 < f)
    (hf : f ≤ 1 - Fintype.card J / Fintype.card F) (ρ ρ' : ℕ) :
    Pr (fun ω : ∀ j, A j × C => EvB x v κ T n T' n' ρ ρ' (fun j => (ω j).1.1) fun j => φ (ω j).2) ≤
      (n + 1) / f ^ 3 * Fintype.card F ^ max ρ (3 * ρ + 2 - (n + 1)) *
        Fintype.card F ^ (ρ' - (n' - min n' ((n' + 1 + ρ') / 2))) * c0 ^ Fintype.card J *
        Ecal (fun j => (A j).card) (κ + n + n') c0 := by
  classical
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨j0⟩ := Fintype.card_pos_iff.1 hp
  generalize hs : min n' ((n' + 1 + ρ') / 2) = s
  let g : PG F R → PG F R → PG F R → (∀ j, A j × C) → Prop := fun a b c ω =>
    c ∉ satu (Submodule.span F[X] {a, b}) ∧ ∀ j,
    (LinearIndependent K fun t => evx F R (ω j).1.1 (![b, a] t)) ∧
      ∃ y, ∀ t, Fit (ω j).1.1 (φ (ω j).2) y (![c, b, a] t)
  have E0 := Ecal_nonneg (fun j => (A j).card) (κ + n + n') c1
  have pg : ∀ a ∈ Vs x v κ T (n + 1), ∀ b ∈ Vs x v κ T (n + 1), ∀ c ∈ Vs x v κ T' (n' + 1),
      Pr (g a b c) ≤ c0 ^ Fintype.card J * Ecal (fun j => (A j).card) (κ + n + n') c0 := by
    intro a ha b hb c hc2
    by_cases z : ∃ ω, g a b c ω
    swap
    · rw [Pr_false fun ω h => z ⟨ω, h⟩]; positivity
    obtain ⟨ω0, z1, z2⟩ := z
    obtain ⟨a0, ab⟩ := cross_ne hT hc ha (z2 j0).1
    obtain ⟨m, m0, m1, m2⟩ := minor (K := K) hT hc ha hb hc2 a0 ab z1
    have M0 : m.map (algebraMap F K) ≠ 0 := by simpa
    refine (Pr_mono fun ω h => h.2).trans ((Pr_pi_le (O := fun j => A j × C) (fun j o =>
      (LinearIndependent K fun t => evx F R o.1.1 (![b, a] t)) ∧ ∃ y, ∀ t, Fit o.1.1 (φ o.2) y (![c, b, a] t))
      (fun j => c0 * ((((A j).filter fun u => (m.map (algebraMap F K)).eval u = 0).card : ℚ) / (A j).card + c0))
      fun j => ?_).trans ?_)
    · rw [← Pr_sub (A j) fun u => (m.map (algebraMap F K)).eval u = 0, mul_add, ← sq, Pr_eq_Ex, Ex_prod,
        Pr_eq_Ex, ← Ex_mul]
      refine le_trans (Ex_mono fun ξ => (Pr_eq_Ex _).ge.trans ?_) ((Ex_add _ _).le.trans
        (add_le_add le_rfl (Ex_const_le (by positivity))))
      by_cases r : (m.map (algebraMap F K)).eval ξ.1 = 0
      · rw [ite_eq_left r, mul_one]
        by_cases h : LinearIndependent K fun t => evx F R ξ.1 (![b, a] t)
        · obtain ⟨w, w1, w2⟩ := plane h
          exact ((Pr_mono fun o ⟨_, y, k⟩ => w2 _ y (fun t => k t.succ) 0).trans (W.one _ (w1.ne_zero 0))).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [Pr_false fun _ k => h k.1]; positivity
      · rw [ite_eq_right r, mul_zero, zero_add]
        obtain ⟨w, w1, w2⟩ := plane (m2 ξ.1 (Z_unit ((Fold.gen_of_minpoly (hG j _ ξ.2)).unit hD)).ne_zero
          (by rwa [eval_map_algebraMap] at r))
        exact (Pr_mono fun o ⟨_, y, k⟩ => ⟨w2 _ y k 0, w2 _ y k 1⟩).trans
          (W.two (w 0) (w 1) (by convert w1 using 1; ext1 t; fin_cases t <;> rfl))
    · rw [prod_mul_distrib, prod_const, card_univ]
      exact mul_le_mul_of_nonneg_left (prod_Ecal _ _ hN hp ((roots_sum A hA M0).trans
        (natDegree_map_le.trans m1)) c1) (by positivity)
  have := union (range (n + 1)) _ _
    (fun i hi => tri (fs (Lv x v κ T ⊤ (i + 1))) (fs (Lv x v κ T ⊤ (min n (n + 1 + ρ - i) + 1)))
      (fs (Lv x v κ T' ⊤ (s + 1))) g
      (c1 := f ^ 3 / Fintype.card F ^ (max ρ (3 * ρ + 2 - (n + 1)) + (ρ' - (n' - s))) *
        Fintype.card F ^ dl x v κ T ⊤ (i + 1))
      (c2 := Fintype.card F ^ dl x v κ T ⊤ (min n (n + 1 + ρ - i) + 1))
      (c3 := Fintype.card F ^ dl x v κ T' ⊤ (s + 1))
      (by positivity) (by positivity) (by positivity) fun a ha b hb c hc =>
        pg a (Vs_mono (mem_range.1 hi) (mem_fs.1 ha).1) b (Vs_mono (by omega) (mem_fs.1 hb).1) c
          (Vs_mono (by omega) (mem_fs.1 hc).1)) _ fun _ h => h
  refine le_trans (Pr_mono ?_) (this.trans (le_of_eq ?_))
  · rintro ω ⟨y, N0, h0, cl, cl', l2, d1, d2, c0, k1, k2⟩
    rw [hs] at k1
    have exi : ∀ k ≤ 2, ∃ i ≤ n, k ≤ lr x v κ T N0 i ∧ ∀ j < i, lr x v κ T N0 j < k := fun k hk =>
      have e : ∃ i, k ≤ lr x v κ T N0 i := ⟨n, hk.trans l2.ge⟩
      ⟨Nat.find e, Nat.find_min' e (hk.trans l2.ge), Nat.find_spec e, fun j c => not_le.1 (Nat.find_min e c)⟩
    obtain ⟨i1, a1, a2, a3⟩ := exi 1 (by omega)
    obtain ⟨i2, b1, b2, b3⟩ := exi 2 (by omega)
    have o1 : i1 ≤ i2 := by have := a3 i2; omega
    have o2 := dl_two_le hT hc.ge a3 b3 o1 (n + 1) fun i c => (lr_mono (by omega) le_rfl).trans l2.le
    have r1 := cl.drop le_top ((dl_le hT hc.ge).trans d1)
    have r2 := r1 (n - i1) (i1 + 1) (by omega)
    have r3 := r1 (n - min n (n + 1 + ρ - i1)) (min n (n + 1 + ρ - i1) + 1) (by omega)
    have r4 := cl'.drop le_top ((dl_le hT' hc'.ge).trans d2) (n' - s) (s + 1) (by omega)
    have ex := fun i k => ext_count hK hD cl le_top (fun j => ⟨hG j _ (ω j).1.2, fun _ _ => trivial⟩)
      (i := i) (k := k)
    have f1 := f0.le.trans hf
    obtain ⟨S1, s1, s2, s3⟩ := ex i1 0 a1 a2 ![] fun _ => linearIndependent_empty_type
    refine ⟨i1, mem_range.2 (by omega), _,
      (1 - Fintype.card J / Fintype.card F : ℚ) * Fintype.card F ^ dl x v κ T N0 (min n (n + 1 + ρ - i1) + 1),
      (1 - Fintype.card J / Fintype.card F : ℚ) * Fintype.card F ^ dl x v κ T' N0 (s + 1),
      by positivity, by positivity, ?_, S1, s1, s2, fun a ha => ?_⟩
    · have := mul_le_mul (pow_le_pow_left₀ f0.le hf 3) (pow_le_pow_right₀ q1.le (show
        dl x v κ T ⊤ (i1 + 1) + dl x v κ T ⊤ (min n (n + 1 + ρ - i1) + 1) + dl x v κ T' ⊤ (s + 1) ≤
        dl x v κ T N0 (i1 + 1) + dl x v κ T N0 (min n (n + 1 + ρ - i1) + 1) + dl x v κ T' N0 (s + 1) +
          (max ρ (3 * ρ + 2 - (n + 1)) + (ρ' - (n' - s))) by omega)) (by positivity) (by positivity)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      convert this using 1 <;> ring
    obtain ⟨S2, t1, t2, t3⟩ := ex (min n (n + 1 + ρ - i1)) 1 (by omega)
      (b2.trans (lr_mono (by omega) le_rfl)) ![a] (s3 a ha).2
    refine ⟨S2, t1, t2, fun b hb => ⟨_, fun c h => mem_fs.2 (Lv_mono le_rfl le_top (mem_fs.1 (mem_filter.1 h).1)),
      avoid (Lv x v κ T' N0 (s + 1)) (fun _ : J => satu (Submodule.span F[X] {a, b})) fun _ =>
        ⟨c0, k1, fun ⟨u, u0, u1⟩ => k2 u u0 (Submodule.span_mono ?_ u1)⟩, fun c h =>
        ⟨(mem_filter.1 h).2 j0, fun j => ⟨(t3 b hb).2 j, y j, fun t => ?_⟩⟩⟩⟩
    · rintro _ (rfl | rfl)
      exacts [Lv_mono (by omega) le_rfl (s3 _ ha).1, Lv_mono (by omega) le_rfl (t3 _ hb).1]
    · fin_cases t
      exacts [(mem_KK.1 (h0 (mem_fs.1 (mem_filter.1 h).1).2)).2 j, (mem_KK.1 (h0 (t3 b hb).1.2)).2 j,
        (mem_KK.1 (h0 (s3 a ha).1.2)).2 j]
  · rw [sum_congr rfl (g := fun _ => 1 / f ^ 3 * Fintype.card F ^ (max ρ (3 * ρ + 2 - (n + 1)) + (ρ' - (n' - s))) *
        (c0 ^ Fintype.card J * Ecal (fun j => (A j).card) (κ + n + n') c0)) fun j _ => by
      simp only [card_fs, dl]; push_cast; field_simp, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
end SampledLists
#print axioms SampledLists.two_planes_bound
