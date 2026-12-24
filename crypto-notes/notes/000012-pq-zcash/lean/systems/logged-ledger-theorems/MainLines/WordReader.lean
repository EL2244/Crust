import Extraction.ReaderStage
/-! The three-stage reader of a word from the symbol y = a^T W b. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
namespace FiniteLaws
open _root_.FiniteLaws.Comp
variable {K : Type} [Field K] [Fintype K]
def pev {J Z : Type} [Fintype J] (e : J → ℕ) (p : Z → K) (W : J → K) (z : Z) : K := ∑ j, W j * p z ^ e j
lemma pev_dist {J : Type} [Fintype J] {e : J → ℕ} (he : Function.Injective e) {k N} (hk : ∀ j, e j < k)
    {p : Fin N → K} (hp : Function.Injective p) (W W') (n : W ≠ W') :
    N + 1 - k ≤ #{z | pev e p W z ≠ pev e p W' z} := by
  by_contra c
  have := card_filter_add_card_filter_not (s := univ) fun z => pev e p W z ≠ pev e p W' z
  rw [card_univ, Fintype.card_fin] at this
  have z : (∑ j, monomial (e j) (W j - W' j) : K[X]) = 0 :=
    eq_zero_of_degree_lt_of_eval_index_eq_zero {z | ¬ pev e p W z ≠ pev e p W' z} hp.injOn
      ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ =>
        (degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 (by have := hk j; omega)))) fun z hz => by
      simpa [eval_finsetSum, sub_mul, pev, sub_eq_zero] using hz
  refine n (funext fun j => ?_)
  simpa [coeff_monomial, he.eq_iff, sub_eq_zero] using congrArg (coeff · (e j)) z
lemma roots_le {n : ℕ} {δ : ℝ} (n0 : 0 < n) (h : (n:ℝ) ≤ δ ∨ (n = 2 ∧ (2:K) = 0 ∧ 1 ≤ δ)) {e e' a b : K}
    (he : e ≠ 0) (hab : b ≠ a) : (#{x | e' * (a - x) ^ n = e * (b - x) ^ n} : ℝ) ≤ δ := by
  rcases h with h | ⟨rfl, h2, h⟩
  · refine le_trans ?_ h
    let P : K[X] := C e' * (C a - X) ^ n - C e * (C b - X) ^ n
    have P0 : P ≠ 0 := fun z => by
      simpa [P, n0.ne', he, sub_eq_zero, hab] using congrArg (eval a) z
    have : P.natDegree ≤ n := by simp only [P]; compute_degree!
    exact_mod_cast (card_le_degree_of_subset_roots (p := P) fun x hx => by
      simpa [mem_roots P0, P, sub_eq_zero] using hx).trans this
  · refine le_trans ?_ h
    exact_mod_cast card_le_one.2 fun x hx y hy => by
      simp only [mem_filter, mem_univ, true_and] at hx hy
      have : e' - e ≠ 0 := fun z => hab (by
        have : e * (b - a) ^ 2 = 0 := by
          linear_combination (a - x) ^ 2 * z - hx + (e * (a ^ 2 - a * b + b * x - a * x)) * h2
        simpa [he, sub_eq_zero] using this)
      have t : (e' - e) * (x - y) ^ 2 = 0 := by
        linear_combination hx - hy + ((e' - e) * (y ^ 2 - x * y) + (e' * a - e * b) * (x - y)) * h2
      simpa [this, sub_eq_zero] using t
section
variable {Ω Cn Rs : Type} [Finite Ω] [Finite Cn] [Finite Rs] [AddCommGroup Cn] [Module K Cn] (D : Comp Ω) (t : ℝ) (Lv : Ω → Prop)
  (ab : Ω → Cn) (rs : Ω → Rs)
/-- the line of direction d through the coin, named by its point with coordinate 0 and by the rest of the coin, which stays -/
def cls {Z : Type} (lam : Cn →ₗ[K] K) (d : Z → Cn) (z : Z) (ω : Ω) : Cn × Rs := (ab ω - lam (ab ω) • d z, rs ω)
theorem stage_pow {J : Type} [Fintype J] {e : J → ℕ} (he : Function.Injective e) {k N m n : ℕ} (hk : ∀ j, e j < k)
    {p : Fin N → K} (hp : Function.Injective p) (hN : k ≤ N) (hm : 6 ≤ m) {δ : ℝ} (n0 : 0 < n)
    (hδ : (n:ℝ) ≤ δ ∨ (n = 2 ∧ (2:K) = 0 ∧ 1 ≤ δ))
    (un : ∀ c c' r, (D.Pr fun ω => ab ω = c ∧ rs ω = r) = D.Pr fun ω => ab ω = c' ∧ rs ω = r)
    (lam : Cn →ₗ[K] K) (d : Fin N → Cn) (hd : ∀ z, lam (d z) = 1) (er : Ω → K) (vt : Ω → Fin N → Ω → K)
    (Ws : Ω → J → K) (hv : ∀ z o ω x, er o = 0 → x ≠ 0 → ab ω = ab o + x • d z → lam (ab ω) - lam (ab o) = x → rs ω = rs o →
      vt o z ω = pev e p (Ws o) z + er ω / x ^ n) :
    (D.E fun o => ind (Lv o ∧ er o = 0) * (stage D t Lv (cls ab rs lam d) (fun ω => lam (ab ω)) m (pev e p)
      (N + 1 - k) o (vt o)).Pr (· ≠ Ws o)) ≤ N / (N + 1 - k : ℕ) *
      (0.84 / (m - 2) * (D.Pr fun ω => Lv ω ∧ ¬ er ω = 0) + δ * (m ^ 2 / 2) * (1 / Fintype.card K)) := by
  have δ1 : 1 ≤ δ := hδ.elim (le_trans (by exact_mod_cast n0)) fun h => h.2.2
  have hv' : ∀ z o ω, cls ab rs lam d z ω = cls ab rs lam d z o → er o = 0 → lam (ab ω) ≠ lam (ab o) →
      vt o z ω = pev e p (Ws o) z + er ω / (lam (ab ω) - lam (ab o)) ^ n := fun z o ω c a b =>
    hv z o ω _ a (sub_ne_zero.2 b) (by rw [sub_smul]; exact (sub_eq_iff_eq_add.1 (Prod.mk.inj c).1).trans (by abel)) rfl
      (Prod.mk.inj c).2
  have := stage_le D t Lv (fun ω => er ω = 0) (cls ab rs lam d) (fun ω => lam (ab ω)) m (pev e p) (N + 1 - k) vt Ws
    (fun ω ω' => if er ω ≠ 0 ∧ lam (ab ω') ≠ lam (ab ω) then
      univ.filter fun x => er ω' * (lam (ab ω) - x) ^ n = er ω * (lam (ab ω') - x) ^ n else ∅)
    (κ := 1 / Fintype.card K) hm (by positivity) δ1 (by omega) (pev_dist he hk hp)
    (fun a b => by
      split_ifs with h
      · exact roots_le n0 hδ h.1 h.2
      · simp; linarith) (fun z l x => ?_)
    (fun z o ω c a b => by simp [hv' z o ω c a b, sub_eq_zero, b]) fun z o ω ω' c c' a f f' b b' g v => by
      rw [hv' z o ω c a b, hv' z o ω' c' a b', add_right_inj,
        div_eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 b')) (pow_ne_zero _ (sub_ne_zero.2 b))] at v
      simp [f, g, v]
  · simpa only [Fintype.card_fin] using this
  obtain ⟨l, r⟩ := l
  by_cases l0 : lam l = 0
  swap
  · refine (D.E_le fun ω => (ind_neg fun a : _ ∧ _ => l0 (by simp [← (Prod.mk.inj a.1).1, hd])).le).trans
      (mul_nonneg (D.Pr0 _) (by positivity))
  rw [mul_one_div, le_div_iff₀' (by exact_mod_cast Fintype.card_pos)]
  have e : ∀ x, (D.Pr fun ω => cls ab rs lam d z ω = (l, r) ∧ lam (ab ω) = x) = D.Pr fun ω => ab ω = l ∧ rs ω = r := fun x => by
    rw [un l (l + x • d z)]
    congr 1; funext ω
    refine propext ⟨fun a => ⟨by simp [← (Prod.mk.inj a.1).1, ← a.2], (Prod.mk.inj a.1).2⟩, fun a => by simp [cls, a, l0, hd]⟩
  rw [e, ← nsmul_eq_mul, ← card_univ, ← sum_const, sum_congr rfl fun x _ => (e x).symm]
  simp only [Pr, ← E_sum]
  exact D.E_mono fun ω => by simp [ind_and, ← mul_sum]; simp [ind]
end
/-- dimensions k1+1, k2+1; N_i lines at the points p_i; m_i trials a line -/
structure Par (K : Type) where
  (k1 k2 N1 N2 N3 m1 m2 m3 : ℕ)
  p1 : Fin N1 → K
  p2 : Fin N2 → K
  p3 : Fin N3 → K
  δ : ℝ
namespace Par
variable (P : Par K)
abbrev Cn := (Fin (P.k1 + 1) → K) × (Fin (P.k2 + 1) → K)
abbrev Mat := Fin (P.k1 + 1) × Fin (P.k2 + 1) → K
def k3 := (P.k1 + 1) * (P.k2 + 1)
structure OK : Prop where
  (i1 : Function.Injective P.p1) (i2 : Function.Injective P.p2) (i3 : Function.Injective P.p3)
  (n1 : P.k1 + 1 ≤ P.N1) (n2 : P.k2 + 1 ≤ P.N2) (n3 : P.k3 ≤ P.N3) (m1 : 6 ≤ P.m1) (m2 : 6 ≤ P.m2) (m3 : 6 ≤ P.m3)
  δ : 2 ≤ P.δ ∨ ((2:K) = 0 ∧ 1 ≤ P.δ)
noncomputable def be (N k : ℕ) : ℝ := N / (N + 1 - k : ℕ)
noncomputable def al : ℝ := be P.N1 (P.k1 + 1) * (0.84 / (P.m1 - 2)) + be P.N2 (P.k2 + 1) * (0.84 / (P.m2 - 2)) +
  be P.N3 P.k3 * (0.84 / (P.m3 - 2))
noncomputable def ze : ℝ := (be P.N1 (P.k1 + 1) * (P.m1 ^ 2 / 2) + be P.N2 (P.k2 + 1) * (P.m2 ^ 2 / 2)
  + P.δ * be P.N3 P.k3 * (P.m3 ^ 2 / 2)) / Fintype.card K
def n : ℝ := 1 + P.N1 * P.m1 + P.N2 * P.m2 + P.N3 * P.m3
variable {P}
def bil (W : P.Mat) (c : P.Cn) : K := ∑ i, ∑ j, c.1 i * W (i, j) * c.2 j
lemma bil_add (W : P.Mat) (c d x) :
    bil W (c + x • d) = bil W c + x * (bil W (d.1, c.2) + bil W (c.1, d.2)) + x ^ 2 * bil W d := by
  simp only [bil, mul_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp; ring
/-- the evaluation on the block W, plus a form in the row vector -/
def tv (W : P.Mat) (c : P.Cn) (u : Fin (P.k1 + 1) → K) : K := bil W c + ∑ i, c.1 i * u i
lemma tv_add (W : P.Mat) (c d x u) :
    tv W (c + x • d) u = tv W c u + x * (tv W (d.1, c.2) u + bil W (c.1, d.2)) + x ^ 2 * bil W d := by
  simp only [tv, bil_add, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]
  ring
def l1 : P.Cn →ₗ[K] K := LinearMap.proj 0 ∘ₗ LinearMap.fst ..
def l2 : P.Cn →ₗ[K] K := LinearMap.proj 0 ∘ₗ LinearMap.snd ..
def d1 (z : Fin P.N1) : P.Cn := (fun i => P.p1 z ^ (i:ℕ), 0)
def d2 (z : Fin P.N2) : P.Cn := (0, fun j => P.p2 z ^ (j:ℕ))
def d3 (z : Fin P.N3) : P.Cn := (fun i => P.p3 z ^ ((P.k2 + 1) * i), fun j => P.p3 z ^ (j:ℕ))
def e3 (a : Fin (P.k1 + 1) × Fin (P.k2 + 1)) : ℕ := finProdFinEquiv a
variable {Ω Rs : Type} [Finite Ω] [Finite Rs] (D : Comp Ω) (t : ℝ) (Lv : Ω → Prop) (ab : Ω → P.Cn) (rs : Ω → Rs) (y : Ω → K)
noncomputable def s1 (o : Ω) := stage D t Lv (cls ab rs l1 d1) (fun ω => l1 (ab ω)) P.m1
  (pev (fun i : Fin (P.k1 + 1) => i) P.p1) (P.N1 + 1 - (P.k1 + 1)) o fun _ ω => (y ω - y o) / (l1 (ab ω) - l1 (ab o))
noncomputable def s2 (o : Ω) := stage D t Lv (cls ab rs l2 d2) (fun ω => l2 (ab ω)) P.m2
  (pev (fun i : Fin (P.k2 + 1) => i) P.p2) (P.N2 + 1 - (P.k2 + 1)) o fun _ ω => (y ω - y o) / (l2 (ab ω) - l2 (ab o))
noncomputable def s3 (o : Ω) (g : Fin (P.k1 + 1) → K) (g' : Fin (P.k2 + 1) → K) : Comp P.Mat :=
  stage D t Lv (cls ab rs l1 d3) (fun ω => l1 (ab ω)) P.m3 (pev e3 P.p3) (P.N3 + 1 - P.k3) o fun z ω =>
    (y ω - y o - (l1 (ab ω) - l1 (ab o)) * (∑ i, (d3 z).1 i * g i + ∑ j, g' j * (d3 z).2 j)) /
      (l1 (ab ω) - l1 (ab o)) ^ 2
/-- Get from the anchor o -/
noncomputable def Get (o : Ω) : Comp P.Mat := (s1 D t Lv ab rs y o).bind fun g => (s2 D t Lv ab rs y o).bind fun g' =>
  (s3 D t Lv ab rs y o g g').bind fun W => (Comp.pure W).time t
/-- **The reader's time.** -/
theorem get_time (t0 : 0 ≤ t) : (D.E fun o => ind (Lv o) * (Get D t Lv ab rs y o).cost) ≤ P.n * t := by
  have a := scost_le D t Lv t0 (cls ab rs l1 d1) P.m1
  have b := scost_le D t Lv t0 (cls ab rs l2 d2) P.m2
  have c := scost_le D t Lv t0 (cls ab rs l1 d3) P.m3
  have d := mul_le_mul_of_nonneg_right (D.Pr1 Lv) t0
  simp only [Get, s1, s2, s3, cost_bind, stage_cost, cost_time _ t0, E_const, mul_add, E_add, E_mul', n, Pr,
    Fintype.card_fin] at *
  linarith
/-- **The reader's error.** -/
theorem get_err (h : P.OK)
    (un : ∀ c c' r, (D.Pr fun ω => ab ω = c ∧ rs ω = r) = D.Pr fun ω => ab ω = c' ∧ rs ω = r) (W : P.Mat)
    (U : Rs → Fin (P.k1 + 1) → K) :
    (D.E fun o => ind (Lv o ∧ y o = tv W (ab o) (U (rs o))) * (Get D t Lv ab rs y o).Pr (· ≠ W)) ≤
      P.al * (D.Pr fun ω => Lv ω ∧ ¬ y ω = tv W (ab ω) (U (rs ω))) + P.ze := by
  let g : Ω → Fin (P.k1 + 1) → K := fun o i => ∑ j, W (i, j) * (ab o).2 j + U (rs o) i
  let g' : Ω → Fin (P.k2 + 1) → K := fun o j => ∑ i, (ab o).1 i * W (i, j)
  have q : ∀ o u, tv W (u, (ab o).2) (U (rs o)) = ∑ i, u i * g o i := fun o u => by
    simp [tv, bil, g, mul_sum, mul_assoc, mul_add, sum_add_distrib]
  have q' : ∀ o u, bil W ((ab o).1, u) = ∑ j, g' o j * u j := fun o u => by
    simp only [bil, g', sum_mul]; exact sum_comm
  have a := stage_pow D t Lv ab rs (δ := 1) Fin.val_injective Fin.is_lt h.i1 h.n1 h.m1 one_pos (.inl (by simp)) un l1 d1
    (by simp [l1, d1]) (fun ω => y ω - tv W (ab ω) (U (rs ω))) (fun o _ ω => (y ω - y o) / (l1 (ab ω) - l1 (ab o))) g
    fun z o ω x e x0 s l r => by
      simp only [l]
      rw [s, r, tv_add, q o (d1 z).1, q' o (d1 z).2, sub_eq_zero.1 e, show bil W (d1 z) = 0 by simp [bil, d1]]
      simp [d1, pev, mul_comm]; field_simp; ring
  have b := stage_pow D t Lv ab rs (δ := 1) Fin.val_injective Fin.is_lt h.i2 h.n2 h.m2 one_pos (.inl (by simp)) un l2 d2
    (by simp [l2, d2]) (fun ω => y ω - tv W (ab ω) (U (rs ω))) (fun o _ ω => (y ω - y o) / (l2 (ab ω) - l2 (ab o))) g'
    fun z o ω x e x0 s l r => by
      simp only [l]
      rw [s, r, tv_add, q o (d2 z).1, q' o (d2 z).2, sub_eq_zero.1 e, show bil W (d2 z) = 0 by simp [bil, d2]]
      simp [d2, pev]; generalize ∑ j, g' o j * _ = S; field_simp; ring
  have c := stage_pow D t Lv ab rs (δ := P.δ) (e := e3) (k := P.k3)
    (Fin.val_injective.comp finProdFinEquiv.injective) (fun a => Fin.is_lt _) h.i3 h.n3 h.m3 two_pos
    (h.δ.imp (by simp) fun a => ⟨rfl, a⟩) un l1 d3
    (by simp [l1, d3]) (fun ω => y ω - tv W (ab ω) (U (rs ω))) (fun o z ω => (y ω - y o - (l1 (ab ω) - l1 (ab o)) *
      (∑ i, (d3 z).1 i * g o i + ∑ j, g' o j * (d3 z).2 j)) / (l1 (ab ω) - l1 (ab o)) ^ 2) (fun _ => W)
    fun z o ω x e x0 s l r => by
      simp only [l]
      rw [s, r, tv_add, q o (d3 z).1, q' o (d3 z).2, sub_eq_zero.1 e, show bil W (d3 z) = pev e3 P.p3 W z by
        simp only [bil, pev, Fintype.sum_prod_type, d3, e3, finProdFinEquiv_apply_val, pow_add]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring]
      field_simp; ring
  simp only [sub_eq_zero] at a b c
  refine (D.E_mono (g := fun o => ind (Lv o ∧ y o = tv W (ab o) (U (rs o))) * ((s1 D t Lv ab rs y o).Pr (· ≠ g o) +
    ((s2 D t Lv ab rs y o).Pr (· ≠ g' o) + (s3 D t Lv ab rs y o (g o) (g' o)).Pr (· ≠ W)))) fun o =>
    mul_le_mul_of_nonneg_left ?_ (ind0 _)).trans ?_
  · have p2 := (s2 D t Lv ab rs y o).Pr0 (· ≠ g' o)
    have p3 := (s3 D t Lv ab rs y o (g o) (g' o)).Pr0 (· ≠ W)
    rw [add_comm (Pr (s1 ..) _), Pr.eq_1 (s1 ..), ← E_cadd, Pr, Get, E_bind]
    refine E_mono _ fun u => ?_
    by_cases e : u = g o
    swap; · rw [ind_pos e]; exact (Pr1 _ (· ≠ W)).trans (by linarith)
    rw [e, ind_neg (by simp), add_zero, add_comm (Pr (s2 ..) _), Pr.eq_1 (s2 ..), ← E_cadd, E_bind]
    refine E_mono _ fun u' => ?_
    by_cases e' : u' = g' o
    swap; · rw [ind_pos e']; exact (Pr1 _ (· ≠ W)).trans (by linarith)
    simp [e', Pr]
  · simp only [mul_add, E_add]
    refine (add_le_add a (add_le_add b c)).trans (le_of_eq ?_)
    unfold al ze be; ring
end Par
end FiniteLaws
