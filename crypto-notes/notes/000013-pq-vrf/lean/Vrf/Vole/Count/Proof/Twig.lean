import Vrf.Vole.Count.Proof.Salt
import Vrf.Vole.Count.Proof.Clash
import Vrf.Qrom.Proof.Plant.Joins
/-! # Ambiguous twigs, by new answers at two seeds -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom Function Gadget Shape
open scoped ENNReal
variable {Ω α : Type} {G : Gadget} {Head Tail Pad Com : Type} [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com]
  [Inhabited Com] {dm ln : ℕ} {z : Sizes} {R : Rel G.K (Head ⊕ Tail) Pad}

abbrev twigPt (σ : z.Salt) (v : Twig G) (s : Bits Head) : Pt R (leanSpace G Head Tail Pad Com dm ln z) :=
  .node σ ⟨v.1, ⟨v.2.1, by have := v.2.1.2; omega⟩, v.2.2⟩ s
theorem twigPt_inj {σ σ' : z.Salt} {v v' : Twig G} {s s' : Bits Head}
    (e : (twigPt σ v s : Pt R (leanSpace G Head Tail Pad Com dm ln z)) = twigPt σ' v' s') : σ = σ' ∧ v = v' ∧ s = s' := by
  obtain ⟨i, ⟨t, h⟩, p⟩ := v
  obtain ⟨i', ⟨t', h'⟩, p'⟩ := v'
  cases e; exact ⟨rfl, rfl, rfl⟩
theorem f2_all {P : F2 → Prop} : (∀ b, P b) ↔ P 0 ∧ P 1 := ⟨fun h => ⟨h 0, h 1⟩, fun h b => by fin_cases b; exacts [h.1, h.2]⟩
theorem twig_sum (c : ℝ≥0∞) : ∑' _ : Twig G, c ≤ (∑ i, 2 ^ G.n i) * c := by
  rw [ENNReal.tsum_sigma', tsum_fintype, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.tsum_sigma']
  have : Subsingleton {t // t + 1 = G.n i} := ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩
  refine le_trans (ENNReal.tsum_le_tsum fun t => ?_) (tsum_sub_le _)
  simp [tsum_fintype, t.2]

abbrev TwigIdx (G : Gadget) (z : Sizes) (Head : Type) := z.Salt × Twig G × (Bits Head × Bits Head) × Bits Head × Bits Head
variable {τ : PMF Ω} {tab : Ω → Tab R (leanSpace G Head Tail Pad Com dm ln z)} {put o}
theorem twig_serves (f : Fresh τ tab put Pt.law o) (no : ∀ u, isNode u → o u) (k : ℕ) {t : ℝ} (see : α → z.Salt × G.Leaves Com) :
    Serves (twigPlanting tab put k t see) τ tab
      (fun w y => Twinned (tab w) (see y) ∧ ∀ i j, Even k t (leafCom (tab w) (see y).1 i j)) isNode
      (t / 2 ^ Fintype.card Head) ((∑ i, 2 ^ G.n i) * k ^ 4 / (2 * (2 ^ Fintype.card Head) ^ 2)) := by
  let l : TwigIdx G z Head → List (Σ u : Pt R (leanSpace G Head Tail Pad Com dm ln z), u.Ans) :=
    fun i => [⟨twigPt i.1 i.2.1 i.2.2.1.1, i.2.2.1.2⟩, ⟨twigPt i.1 i.2.1 i.2.2.2.1, i.2.2.2.2⟩]
  let h (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) (v : Twig G) (b : F2) :=
    leafCom g σ v.1 (child v.2.1.2 v.2.2 b)
  let ok (g) (i : TwigIdx G z Head) := i.2.2.1.1 ≠ i.2.2.2.1 ∧ ∀ b, Even k t (h g i.1 i.2.1 b) ∧
    h g i.1 i.2.1 b (i.2.2.1.2 + b • i.2.2.1.1) = h g i.1 i.2.1 b (i.2.2.2.2 + b • i.2.2.2.1)
  let out (g) (i : TwigIdx G z Head) (y : α) := (see y).1 = i.1 ∧
    ∀ b, (see y).2 i.2.1.1 (child i.2.1.2.1.2 i.2.1.2.2 b) = h g i.1 i.2.1 b (i.2.2.1.2 + b • i.2.2.1.1)
  show Serves (writes tab put Pt.law 2⁻¹ l ok out) _ _ _ _ _ _
  have mem : ∀ i u, u ∈ keys (l i) ↔ u = twigPt i.1 i.2.1 i.2.2.1.1 ∨ u = twigPt i.1 i.2.1 i.2.2.2.1 := fun i u => by
    simp [keys, l]
  have nd : ∀ i, ∀ u ∈ keys (l i), isNode u := fun i u hu => by rcases (mem i u).1 hu with rfl | rfl <;> rfl
  have c := fun i u hu => no u (nd i u hu)
  set N : ℝ≥0∞ := 2 ^ Fintype.card Head with hN
  have N0 : N ≠ 0 := by positivity
  have Nt : N ≠ ⊤ := by simp [hN]
  have ch : ∀ i, chance Pt.law (l i) = N⁻¹ * N⁻¹ := fun i => by
    have : ∀ σ v s a, Pt.law (twigPt σ v s : Pt R (leanSpace G Head Tail Pad Com dm ln z)) a = N⁻¹ := fun σ v s a =>
      (PMF.uniformOfFintype_apply (α := Bits Head) a).trans (by simp [hN])
    simp [chance, l, this]
  refine ⟨writes_covers f c ?_, fun w u hu => writes_off f c w fun i m => hu (nd i u m), fun w u => (writes_load f c w u).trans ?_,
    fun w y => (writes_heap w y).le.trans ?_⟩
  · rintro u y ⟨⟨i, t, ht, p, s, s', ne, a, a'⟩, ev⟩
    let v : Twig G := ⟨i, ⟨t, ht⟩, p⟩
    have kd : ∀ s b, kid (nodes (tab u) (see y).1 i) p s b = tab u (twigPt (see y).1 v s) + b • s := fun s b => by
      unfold kid nodes; rw [dif_pos (show t < G.n i from ht ▸ Nat.lt_succ_self t)]
    have one : ∀ s s', s ≠ s' → FitsTwig (nodes (tab u) (see y).1 i) (leafCom (tab u) (see y).1 i) ((see y).2 i) ht p s →
        FitsTwig (nodes (tab u) (see y).1 i) (leafCom (tab u) (see y).1 i) ((see y).2 i) ht p s' →
        let j : TwigIdx G z Head := ((see y).1, v, (s, tab u (twigPt (see y).1 v s)), s', tab u (twigPt (see y).1 v s'))
        (keys (l j)).Nodup ∧ (∀ e ∈ l j, tab u e.1 = e.2) ∧
          ∀ g, (∀ x, x ∉ keys (l j) → g x = tab u x) → ok g j ∧ out g j y := by
      intro s s' ne a a' j
      refine ⟨by simpa [keys, l, j] using ne, by simp [l, j], fun g hg => ?_⟩
      have : h g = h (tab u) := by
        funext σ v b s; simp only [h, leafCom]; rw [hg _ fun m => by simpa [isNode] using nd _ _ m]
      simp only [ok, out, this]
      simp only [FitsTwig, kd] at a a'
      exact ⟨⟨ne, fun b => ⟨ev _ _, (a b).trans (a' b).symm⟩⟩, rfl, fun b => (a b).symm⟩
    refine ⟨{((see y).1, v, (s, tab u (twigPt (see y).1 v s)), s', tab u (twigPt (see y).1 v s')),
      ((see y).1, v, (s', tab u (twigPt (see y).1 v s')), s, tab u (twigPt (see y).1 v s))}, ?_, fun j hj => ?_⟩
    · rw [Finset.card_pair fun e => ne (congrArg (·.2.2.1.1) e)]
      simp [ENNReal.mul_inv_cancel]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact one s s' ne a a'
      · obtain rfl := Finset.mem_singleton.1 hj
        exact one s' s ne.symm a' a
  · have first : ∑' i, ind (ok (tab w) i ∧ u = twigPt i.1 i.2.1 i.2.2.1.1) ≤ .ofReal t * N := by
      by_cases e : ∃ i, ok (tab w) i ∧ u = twigPt i.1 i.2.1 i.2.2.1.1
      · obtain ⟨⟨σ, v, ⟨s, a⟩, s', a'⟩, ⟨-, ev⟩, rfl⟩ := e
        have := clash_le (ev 0).1 (ev 1).1 s
        refine (tsum_ind_le (Q := fun x : Bits Head × Bits Head × Bits Head => s ≠ x.2.1 ∧ h (tab w) σ v 0 x.1 = h (tab w) σ v 0 x.2.2 ∧
          h (tab w) σ v 1 (x.1 + s) = h (tab w) σ v 1 (x.2.2 + x.2.1)) (fun i => (i.2.2.1.2, i.2.2.2)) ?_ ?_).trans ?_
        · rintro ⟨σ, v, ⟨s, a⟩, s', a'⟩ ⟨⟨ne, q⟩, e⟩
          obtain ⟨rfl, rfl, rfl⟩ := twigPt_inj e
          exact ⟨ne, by simpa using (q 0).2, by simpa using (q 1).2⟩
        · rintro ⟨σ, v, ⟨s, a⟩, s'⟩ ⟨σ₂, v₂, ⟨s₂, a₂⟩, s₂'⟩ ⟨-, e⟩ ⟨-, e₂⟩ e₃
          obtain ⟨rfl, rfl, rfl⟩ := twigPt_inj (e.symm.trans e₂)
          cases e₃; rfl
        · rw [tsum_ind_card, ← ENNReal.ofReal_natCast, mul_comm, hN, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), mul_comm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [(by simp : (2 : ℝ) ^ Fintype.card Head = (Fintype.card (Bits Head) : ℝ))]
          convert this using 3; ext; simp
      · simp [ind_neg (not_exists.1 e _)]
    let sw : TwigIdx G z Head → TwigIdx G z Head := fun i => (i.1, i.2.1, i.2.2.2, i.2.2.1)
    have second : ∑' i, ind (ok (tab w) i ∧ u = twigPt i.1 i.2.1 i.2.2.2.1) ≤ .ofReal t * N :=
      (tsum_ind_le sw (fun i q => ⟨⟨q.1.1.symm, fun b => ⟨(q.1.2 b).1, (q.1.2 b).2.symm⟩⟩, q.2⟩)
        fun i j _ _ e => congrArg sw e).trans first
    simp only [ch, ENNReal.tsum_mul_left, mem, and_or_left]
    calc _ ≤ 2⁻¹ * (N⁻¹ * N⁻¹) * (.ofReal t * N + .ofReal t * N) :=
          mul_le_mul_right ((ENNReal.tsum_le_tsum fun i => ind_or_le _ _).trans (ENNReal.tsum_add.le.trans (add_le_add first second))) _
      _ = (2⁻¹ * 2) * (N⁻¹ * N) * (.ofReal t * N⁻¹) := by ring
      _ = _ := by
          rw [ENNReal.inv_mul_cancel (by simp) (by simp), ENNReal.inv_mul_cancel N0 Nt, ENNReal.ofReal_div_of_pos (by positivity),
            ENNReal.ofReal_pow (by norm_num)]
          simp [hN, div_eq_mul_inv]
  · simp only [ch, ENNReal.tsum_mul_left]
    let fit (v : Twig G) (x : Bits Head × Bits Head) := (see y).2 v.1 (child v.2.1.2 v.2.2 0) = h (tab w) (see y).1 v 0 x.2 ∧
      (see y).2 v.1 (child v.2.1.2 v.2.2 1) = h (tab w) (see y).1 v 1 (x.2 + x.1)
    have cnt : ∑' i, ind (ok (tab w) i ∧ out (tab w) i y) ≤ (∑ i, 2 ^ G.n i) * k ^ 4 := by
      refine (tsum_ind_le (Q := fun x : Twig G × (Bits Head × Bits Head) × Bits Head × Bits Head =>
        (∀ b, Even k t (h (tab w) (see y).1 x.1 b)) ∧ fit x.1 x.2.1 ∧ fit x.1 x.2.2) Prod.snd ?_ ?_).trans ?_
      · rintro ⟨σ, v, ⟨s, a⟩, s', a'⟩ ⟨⟨-, q⟩, rfl, r⟩
        exact ⟨fun b => (q b).1, ⟨by simpa using r 0, by simpa using r 1⟩,
          by simpa using (r 0).trans (q 0).2, by simpa using (r 1).trans (q 1).2⟩
      · exact fun i j a b e => Prod.ext (a.2.1.symm.trans b.2.1) e
      · rw [ENNReal.tsum_prod']
        refine (ENNReal.tsum_le_tsum fun v => ?_).trans (twig_sum _)
        by_cases ev : ∀ b, Even k t (h (tab w) (see y).1 v b)
        · have : ∑' x, ind (fit v x) ≤ (k : ℝ≥0∞) ^ 2 := by
            rw [tsum_ind_card, ← Nat.cast_pow, Nat.cast_le]
            convert pairs_fit_le (ev 0).1 (ev 1).1 ((see y).2 v.1 (child v.2.1.2 v.2.2 0)) ((see y).2 v.1 (child v.2.1.2 v.2.2 1))
          rw [ENNReal.tsum_prod']
          simp only [ev, implies_true, true_and, ind_and (fit v _), ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          exact (mul_le_mul' this this).trans (by rw [← pow_add])
        · simp [ev]
    refine (mul_le_mul_right cnt _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp)]
    simp [ENNReal.ofReal_pow, hN, sq, ENNReal.mul_inv, mul_comm]

theorem chernoff_nonneg {μ x : ℝ} (h : 0 ≤ μ) (h' : 0 ≤ x) : 0 ≤ chernoff μ x := by unfold chernoff; positivity
theorem share_le (hH : HeavyRare) (hE : EvenMostly) (T : Fin G.τ → Nodes Head) {μ x : Fin G.τ → ℝ} {k : ℕ} {ρ t : ℝ}
    (h1 : 2 ^ Fintype.card Head / Fintype.card Com ≤ ρ) (h2 : ρ < k) (h3 : Real.exp (3 * ρ) ≤ 1 + t)
    (h4 : ∀ i, 2 ^ G.n i * 2 ^ Fintype.card Head / Fintype.card Com ≤ μ i ∧ μ i < x i) :
    0 ≤ saltShare G (2 ^ Fintype.card Head) ρ μ x k t ∧
    mean (unif ((i : Fin G.τ) → Idx (G.n i) → Bits Head → Com)) (fun h => ind (∃ i, Heavy (T i) (x i) (h i) ∨ ∃ j, ¬ Even k t (h i j))) ≤
      .ofReal (saltShare G (2 ^ Fintype.card Head) ρ μ x k t) := by
  have cardB : (Fintype.card (Bits Head) : ℝ) = 2 ^ Fintype.card Head := by simp
  have r0 : 0 ≤ ρ := le_trans (by positivity) h1
  have ch : ∀ i, 0 ≤ chernoff (μ i) (x i) := fun i =>
    have : 0 ≤ μ i := le_trans (by positivity) (h4 i).1
    chernoff_nonneg this (this.trans (h4 i).2.le)
  have un : 0 ≤ uneven (2 ^ Fintype.card Head) ρ k t := by
    have := chernoff_nonneg r0 k.cast_nonneg
    unfold uneven; positivity
  refine ⟨Finset.sum_nonneg fun i _ => by have := ch i; positivity, ?_⟩
  rw [saltShare, ENNReal.ofReal_sum_of_nonneg fun i _ => by have := ch i; positivity]
  refine (mean_ind_mono _ fun h _ b => ?_).trans ((mean_ind_exists_le Finset.univ _
    fun i (h : (i : Fin G.τ) → Idx (G.n i) → Bits Head → Com) => Heavy (T i) (x i) (h i) ∨ ∃ j, ¬ Even k t (h i j)).trans
      (Finset.sum_le_sum fun i _ => ?_))
  · exact b.elim fun i q => ⟨i, Finset.mem_univ _, q⟩
  have e := mean_coord (B := fun i => Idx (G.n i) → Bits Head → Com) i fun h => ind (Heavy (T i) (x i) h ∨ ∃ j, ¬ Even k t (h j))
  refine le_trans (le_of_eq (b := mean (unif (Idx (G.n i) → Bits Head → Com)) fun h =>
    ind (Heavy (T i) (x i) h ∨ ∃ j, ¬ Even k t (h j))) (by convert e)) ((mean_ind_or_le _ _ _).trans ?_)
  rw [mul_add, ENNReal.ofReal_add (by have := ch i; positivity) (by positivity)]
  refine add_le_add ((hH Head Com (T i) _ _ _ (h4 i).1 (h4 i).2).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))) ?_
  refine (mean_ind_mono _ fun h _ b => b.elim fun j q => ⟨j, Finset.mem_univ _, q⟩).trans ((mean_ind_exists_le Finset.univ _
    fun j (h : Idx (G.n i) → Bits Head → Com) => ¬ Even k t (h j)).trans ?_)
  refine (Finset.sum_le_sum fun j _ => le_trans (le_of_eq ?_) (hE (Bits Head) Com k ρ t (cardB ▸ h1) h2 h3)).trans (le_of_eq ?_)
  · convert mean_coord (B := fun _ : Idx (G.n i) => Bits Head → Com) j fun h => ind (¬ Even k t h)
  rw [cardB, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

theorem leaf_not_node {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {u : Pt R X} (h : isLeaf u) : ¬ isNode u := by
  cases u <;> simp_all [isLeaf, isNode]
theorem twigs (hH : HeavyRare) (hE : EvenMostly) : Twigs := by
  intro Ω α G Head Tail Pad Com _ _ _ _ _ dm ln z R τ tab put o see μ x k ρ t f lo N h1 h2 h3 h4
  have A := salt_serves f (fun u h => lo u (.inl h)) (bad := BadSalt x k t) (fun y => (see y).1)
    (ε := saltShare G N ρ μ x k t) (fun g g' σ h e b => by
      have : nodes g σ = nodes g' σ := by funext i n p s; unfold nodes; split; exacts [e _ (by simp [isLeaf]), rfl]
      simpa only [BadSalt, this] using b) fun g σ => by convert (share_le hH hE (nodes g σ) h1 h2 h3 h4).2; rfl
  have B := twig_serves f (fun u h => lo u (.inr h)) k (t := t) see
  obtain ⟨cov, J⟩ := joins _ _ _ _ τ tab (saltPlanting tab put (BadSalt x k t) fun y => (see y).1) (twigPlanting tab put k t see) _ _
  refine ⟨fun w y hw => cov A.1 B.1 w y ?_, fun w u hu => ?_, fun w u => ?_, fun w y => ?_⟩
  · by_cases b : BadSalt x k t (tab w) (see y).1 (leafCom (tab w) (see y).1)
    · exact .inl b
    · exact .inr ⟨hw.resolve_left b, fun i j => by_contra fun n => b ⟨i, .inr ⟨j, n⟩⟩⟩
  · simp only [Bool.or_eq_true, not_or] at hu
    exact ((J w).1 u).trans (by rw [A.2.1 w u hu.1, B.2.1 w u hu.2, add_zero])
  · refine ((J w).1 u).le.trans ?_
    by_cases q : isLeaf u
    · rw [B.2.1 w u (leaf_not_node q), add_zero]
      exact (A.2.2.1 w u).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · rw [A.2.1 w u q, zero_add]
      exact (B.2.2.1 w u).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · refine ((J w).2.1 y).le.trans ((add_le_add (A.2.2.2 w y) (B.2.2.2 w y)).trans (ENNReal.ofReal_add ?_ (by positivity)).ge)
    exact (share_le hH hE (fun _ _ _ => id) h1 h2 h3 h4).1
end Vrf.Vole.Count
