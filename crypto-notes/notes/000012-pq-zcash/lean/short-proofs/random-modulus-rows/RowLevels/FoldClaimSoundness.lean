import RowLevels.ConjugateTraces
import FoldTower.LinedByValues
import FoldTower.SamplesStrataCells
import FoldTower.FoldChain
import PolyMultipliers.Projection
/-! Folds joined to pins. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests

lemma two_coins {α β : Type} [Fintype α] [Fintype β] {bad : α → Prop} {e₁ e₂ : ℝ} (h1 : Pr bad ≤ e₁) (h2 : 0 ≤ e₂)
    {P : α → β → Prop} (h : ∀ a, ¬ bad a → ∃ b : β → Prop, Pr b ≤ e₂ ∧ ∀ c, ¬ b c → P a c) :
    ∃ bad' : α × β → Prop, Pr bad' ≤ e₁ + e₂ ∧ ∀ x, ¬ bad' x → P x.1 x.2 := by
  refine ⟨fun x => ¬ P x.1 x.2, (Pr_prod_le (Bad := bad) zero_le_one h2 (fun _ _ => Pr_le_one _)
    fun a ha => ?_).trans (by linarith), fun x hx => not_not.1 hx⟩
  obtain ⟨b, b1, b2⟩ := h a ha
  exact (Pr_mono fun c hc => by_contra fun hb => hc (b2 c hb)).trans b1

lemma le_of_sq {ℓ k a : ℕ} (h : ℓ * (k - 1) < a ^ 2) (ha : a ≤ ℓ) : k ≤ a := by
  by_contra hn
  have := Nat.mul_le_mul ha (show a ≤ k - 1 by omega)
  rw [sq] at h; omega

lemma JJ_mono {n ℓ k a : ℕ} (hn : n ≤ ℓ) (h : ℓ * (k - 1) < a ^ 2) : JJ n k a ≤ JJ ℓ k a := by
  have := Nat.mul_le_mul_right (k - 1) hn
  exact Nat.div_le_div (Nat.mul_le_mul_right _ hn) (by omega) (by omega)

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma pack_JJ {Dom : Finset B} {ℓ k a : ℕ} (hn : #Dom ≤ ℓ) (h : ℓ * (k - 1) < a ^ 2) (h1 : 0 < k) (hk : k ≤ a) :
    pack Dom a k ≤ JJ ℓ k a := by
  refine le_trans ?_ (JJ_mono hn h)
  have h2 := (Nat.mul_le_mul_right (k - 1) hn).trans_lt h
  have h3 : (0 : ℝ) < a ^ 2 - #Dom * (k - 1) := by
    rw [sub_pos, ← Nat.cast_pred h1]; exact_mod_cast h2
  have := pack_le (Dom := Dom) (j := 0) h1 hk (by simpa using h3)
  simp only [Nat.choose_zero_right, Nat.cast_one, div_one, one_mul, Nat.cast_zero, sub_zero] at this
  rw [le_div_iff₀ h3] at this
  rw [JJ, Nat.le_div_iff_mul_le (by omega)]
  rify [h2.le, hk, h1]
  exact this

variable (l : Lvl B F) {τ : ℕ}
lemma extD_eq (z : Fin l.c.ν → F) (g : l.c.Row) : l.extD z g = l.c.ext z g := by
  simp [Lvl.extD, Code.ext, foldAll_eq, eqw]

lemma cmp_add (p q : B[X]) (u) : l.σ.cmp (p + q) u = l.σ.cmp p u + l.σ.cmp q u := by
  obtain ⟨f, hf⟩ := l.σ.cmp_eq u
  simp only [hf, l.σ.lamOf_add]
lemma cmp_semi (q p : B[X]) (u) : l.σ.cmp (aeval l.σ.sg q * p) u = q * l.σ.cmp p u := by
  obtain ⟨f, hf⟩ := l.σ.cmp_eq u
  simp only [hf, l.σ.lamOf_semi]
lemma cmp_b (u) : l.σ.cmp (l.σ.b u) = Pi.single u 1 := by
  rw [← l.σ.cmp_asm (Pi.single u 1)]
  congr 1
  rw [Split.asm, sum_eq_single u (fun b _ h => by simp [h]) (by simp)]; simp

lemma realises {c : ℕ} (θ : Basis (Fin c) B F) {ζ : F} (h : IsGenerator B ζ) (y : Fin l.ν → F) (d : ℕ) :
    Realises l.σ ζ (fun j : Fin c × (Fin l.ν → Bool) => θ j.1 * eqw y j.2) (finrank B F * l.μ + d)
      (fun G => ∑ u, eqw y u * aeval ζ (l.σ.cmp G u)) fun a => aeval l.σ.sg (trX B (C (θ a) * Lz B ζ)) where
  add p q := by simp only [cmp_add, map_add, mul_add, sum_add_distrib]
  semi q p := by simp only [cmp_semi, map_mul, mul_sum, mul_left_comm]
  deg a := by
    rw [natDegree_aeval, l.σ.deg]
    exact (Nat.mul_le_mul_right _ (natDegree_le_of_degree_le (lx_deg _ (Lz_deg _ _)).le)).trans (by omega)
  weight a u := by
    simp only [cmp_semi, map_mul, Lz_at h, cmp_b]
    rw [sum_eq_single u (fun b _ h => by simp [h]) (by simp)]; simp [mul_comm]

lemma word_deg {c : ℕ} (θ : Fin c → F) (f : Table B (Fin c × (Fin l.ν → Bool)) l.H) :
    l.c.poly (l.co (l.σ.word θ f)) = l.σ.word θ f := by
  obtain ⟨g, hg⟩ := l.c.poly_surj (P := l.σ.word θ f) (deg_sum_lt _ fun a _ => deg_mul_lt (d := 0)
    (natDegree_C _).le (by rw [degree_map]; exact l.σ.asm_deg fun u => mem_degreeLT.1 (f (a, u)).2)
    (by rw [l.hk]; rfl))
  rw [← hg, l.hco]

lemma part_sum {c : ℕ} (θ : Fin c → F) (f : Table B (Fin c × (Fin l.ν → Bool)) l.H) (ω : Dual F l.c.Row) :
    ∑ u, l.part ω u (PolyMultLevels.fold θ fun a => (f (a, u) : B[X])) = ω (l.co (l.σ.word θ f)) := by
  simp only [Lvl.part, LinearMap.comp_apply, ← map_sum]
  congr 2
  simp only [Split.word, Split.asm, PolyMultLevels.fold, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_sum, map_mul,
    aeval_C, algebraMap_eq, Polynomial.map_sum, Polynomial.map_mul, mul_sum, ← comp_eq_aeval, map_comp]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pass_eq {c : ℕ} (θ : Basis (Fin c) B F) (o : l.End) (W : l.c.Dom → F) (G : B[X]) :
    passing univ (fun a x => θ.coord a (W x)) (fun a => trX B (C (θ a) * l.Lam o.ζ o.Z)) G = o.pass W G := by
  refine filter_congr fun x _ => Eq.congr rfl ?_
  conv_rhs => rw [← θ.sum_repr (W x), mul_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm, mul_comm _ (θ a)]
  congr 1
  exact (lx_eval _ _ _).trans (by rw [eval_mul, eval_C]; rfl)

theorem tail_sound {R ℓ nZ As a j j₁ D : ℕ} {ε' ε'' : ℝ≥0} (hn : l.c.n ≤ ℓ) (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z)
    (h' : 0 < ε') (h'' : 0 < ε'')
    (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) ℓ l.c.k l.μ l.e R As a j j₁ D)
    (W : l.c.Dom → F) (z : Fin τ → Fin l.c.ν → F) (vals : Fin τ → F) (claim : Dual F l.c.Row × F) :
    ∃ bad : (Fin l.τ' → l.Z) → Prop,
      Pr bad ≤ errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'' ∧ ∀ χ, ¬ bad χ →
      (l.tail (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') z vals claim χ).RBR fun o =>
        o.Test → ∀ G, o.Eqs G → As ≤ #(o.pass W G) → ∃ g, o.claim.1 g = o.claim.2 ∧
          (∀ t, l.c.ext (z t) g = vals t) ∧ #(o.pass W G \ l.c.fitRow g W) ≤ j₁ := by
  have : Module.Finite B F := Module.Finite.of_finite
  let θ := finBasis B F
  let π : Proto ((Fin l.ν → F) × Dual F F[X] × F) := .coin (1 / Fintype.card F) (Fin τ → F) fun γ =>
    cubeRounds l.ν (l.part (claim.1 + ∑ t, γ t • l.extD (z t))) (claim.2 + ∑ t, γ t * vals t)
  have hc := h.hc
  have k2 := l.c.two
  have hN := h.hN
  have hℓ := h.hℓ
  have he := h.he
  have hA := le_of_sq h.J2 (by omega)
  have hQ : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (j₁ + 1).choose l.e := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos (Nat.choose_pos (by omega))).trans_le h.hJ)
  have hZ' : (nZ : ℝ) ≤ #l.Z := by exact_mod_cast hZ
  have h0' : (0 : ℝ) < nZ := by exact_mod_cast h0
  obtain ⟨wit, bad, b1, b2⟩ := projection_sound l.σ (e := l.e) (τ := l.τ') (H := l.H) (As := As) (J := j₁)
    (εz := ε') (εζ := ε'') (ℒ₅ := JJ ℓ (l.c.k + finrank B F * l.μ + 2 * (finrank B F - 1)) (As - j₁))
    (ε₁ := errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
    (ε₂ := ε'' + (finrank B F * l.τ' + l.H + 2 * finrank B F - 2 : ℕ) / nZ) (ε₃ := ε' + 2 / Fintype.card F)
    (fun a x => θ.coord a (W x)) l.hZ (π := π) (y := fun o j => θ j.1 * eqw o.1 j.2)
    (Adm := fun o => {h | o.2.1 h = o.2.2})
    (Rel := fun f => claim.1 (l.co (l.σ.word θ f)) = claim.2 ∧ ∀ t, l.extD (z t) (l.co (l.σ.word θ f)) = vals t)
    (fun f hf => ⟨_, (merge_uniform (F := F) (I := Fin τ) (claim.1 (l.co (l.σ.word θ f)) - claim.2)
        (fun t => l.extD (z t) (l.co (l.σ.word θ f)) - vals t) (by
          by_contra hn
          rw [not_or, not_not, not_not] at hn
          exact hf ⟨sub_eq_zero.1 hn.1, fun t => sub_eq_zero.1 (congrFun hn.2 t)⟩)).trans_eq (by simp),
      fun γ hγ => (cube_sound _ _ _ (fun u => PolyMultLevels.fold θ fun a => (f (a, u) : B[X])) fun e => hγ (by
        rw [part_sum] at e
        simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
        simp only [id, mul_sub, sum_sub_distrib]
        linear_combination e)).mono fun o ho e => ho (Eq.trans (by
          simp only [PolyMultLevels.fold, Fintype.sum_prod_type_right, C_mul', smul_sum, smul_smul, mul_comm]) e)⟩)
    (fun a ha => Proto.rbr_coin_of_forall fun c => (sumcheck_avoid _ _ _
      (fun u => ∑ i, a (i, u) • θ i) fun h0 => ha (_root_.funext fun j =>
        Fintype.linearIndependent_iff.1 θ.linearIndependent _ (congrFun h0 j.2) j.1)).mono fun o ho e =>
          ho (Eq.trans (by
            simp only [Fintype.sum_prod_type_right, smul_eq_mul, mul_sum, Algebra.smul_def]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) e))
    (N₁ := l.N₁) rfl rfl (by rw [Lvl.N₁, l.hk]) (fun o ζ hζ => realises l θ (l.hZ ζ hζ) o.1 _) hc he
    (by_contra fun hn => hp.ne' (Nat.choose_eq_zero_of_lt (by omega)))
    (by
      rw [one_div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) hq, one_mul, mul_comm]
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hn)).trans h.hJ)
    hN (pack_JJ hn h.J1 (show 0 < l.c.k + finrank B F * l.μ + l.e - 1 by omega) hN) (l.hk ▸ hA)
    (by rw [← l.hk]; exact pack_JJ hn h.J2 (by omega) hA) h' h''
    (by
      have : (#l.Z : ℝ) ≤ Fintype.card F := by exact_mod_cast card_le_univ _
      simp only [errX, Lvl.N₁, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast]
      gcongr)
    (by
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast]
      gcongr; omega) (by simp)
  refine ⟨bad, b1, fun χ hχ p => ?_⟩
  let f : Fin l.τ' → F[X] := fun j => Lagrange.interpolate (range (finrank B F)) (fun i => conj B i (χ j).1) (p j)
  refine (Proto.rbr_bind π _).2 (((Proto.rbr_bind π _).1
    (b2 χ hχ fun a j => aeval (χ j).1 (lx (θ.coord a) (f j)))).mono fun o ho h => ?_)
  obtain ⟨c, c1, c2⟩ := ho h
  refine (two_coins c1 (e₂ := (ε' + 2 / Fintype.card F : ℝ≥0)) (NNReal.coe_nonneg _) (β := Fin l.e → F)
    (P := fun ζ Z => (Proto.done (⟨claim, fun j => χ j, p, o, h, ζ, Z⟩ : l.End)).RBR _) fun ζ hζ => ?_).imp
    fun _ hb => ⟨hb.1.trans_eq (by simp only [errRounds]; push_cast; ring), hb.2⟩
  obtain ⟨d, d1, d2⟩ := c2 ζ hζ
  refine ⟨_, (Pr_equiv (Equiv.ofBijective _ (zmap_bij θ)) d).trans_le ((Pr_inst _ _ _).trans_le d1),
    fun Z hZ t G hG hS => ?_⟩
  have key := d2 _ hZ
  simp only [Proto.RBR, Equiv.ofBijective_apply, psi_eq l θ (l.hZ _ ζ.2)] at key
  have pe := pass_eq l θ ⟨claim, fun j => χ j, p, o, h, ζ, Z⟩ W G
  obtain ⟨⟨r1, r2⟩, r3⟩ := key G ⟨hG.1, fun j => (hG.2.2 j).trans (by
    refine Eq.trans ?_ ((congrArg (aeval (χ j).1) (trX_split θ (l.Lam ζ Z) (f j))).trans (by
      simp only [map_sum, map_mul]))
    rw [trX_at]
    refine sum_congr rfl fun i hi => ?_
    rw [eval_mul (q := f j), Lagrange.eval_interpolate_at_node (v := fun i => conj B i (χ j).1) _ (conj_inj (l.hZ _ (χ j).2)) hi]),
    pe ▸ hS⟩ t hG.2.1
  · refine ⟨_, r1, fun t => (extD_eq l _ _).symm.trans (r2 t), le_trans (card_le_card fun x hx => ?_) r3⟩
    rw [mem_sdiff, l.c.mem_fitRow, word_deg] at hx
    refine mem_filter.2 ⟨pe ▸ hx.1, by_contra fun hn => hx.2 ?_⟩
    simp only [not_exists, not_not] at hn
    rw [Split.word, ev_sum, ← θ.sum_repr (W x)]
    refine sum_congr rfl fun a _ => ?_
    rw [ev_mul, ev_C, ev_map, hn a, Algebra.smul_def, mul_comm]; rfl

lemma fstep (c : Code B F) {h a j D ℓ : ℕ} {U : c.Oracle (h + 1)} {z : c.Pts τ (h + 1)} (hl : c.Lined a 1 D U z)
    (ha : a + j ≤ c.n) (hn : c.n ≤ ℓ) (v s : Fin τ → F) : ∃ bad : F → Prop,
      Pr bad ≤ (D + cc ℓ (a + j) j : ℕ) / Fintype.card F ∧ ∀ y, ¬ bad y → ∀ g, c.Survivor (a + j) U z v s y g →
      ∃ φ, g = FoldTowerTests.fold c.lag y φ ∧ (c.Has z v φ ∧ c.Has (c.rest z) s (slope c.lag φ)) ∧
        #(c.fit g (c.foldO y U) \ c.fit φ U) ≤ j := by
  obtain ⟨L, E, l1, l2, l3⟩ := hl v s
  let bl : Tab (h + 1) c.Row → Finset F := fun l => {y | c.Survivor (a + j) U z v s y (FoldTowerTests.fold c.lag y l) ∧
    ¬ ((c.Has z v l ∧ c.Has (c.rest z) s (slope c.lag l)) ∧
      #(c.fit (FoldTowerTests.fold c.lag y l) (c.foldO y U) \ c.fit l U) ≤ j)}
  have hb : ∀ l, #(bl l) ≤ cc ℓ (a + j) j := by
    intro l
    by_cases hv : c.Has z v l ∧ c.Has (c.rest z) s (slope c.lag l)
    · refine (c.one_line ha l U _ fun y hy => ?_).trans
        (Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right hn _)) _)
      have := (mem_filter.1 hy).2
      exact ⟨this.1.1, not_le.1 fun h' => this.2 ⟨hv, h'⟩⟩
    · refine le_trans (card_le_one.2 fun y hy y' hy' => by_contra fun ne => hv (forall_and.1 fun p => ?_))
        (Nat.le_add_right _ _)
      have e := (mem_filter.1 hy).2.1.2 p
      have e' := (mem_filter.1 hy').2.1.2 p
      rw [c.val_succ, c.val_fold]
      rw [c.val_fold] at e e'
      unfold Code.move at e e'
      have : c.val (c.rest z p) (slope c.lag l) = s p :=
        mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e - e')
      rw [this] at e ⊢
      exact ⟨by linear_combination e, rfl⟩
  refine ⟨(· ∈ E ∪ L.biUnion bl), Pr_le_of_card ?_, fun y hy g hg => ?_⟩
  · have h1 := card_union_le E (L.biUnion bl)
    have h2 := (card_biUnion_le_card_mul L _ _ fun l _ => hb l).trans (Nat.mul_le_mul_right _ l1)
    simp only [filter_mem_eq_inter, univ_inter]
    omega
  obtain ⟨φ, hφ, rfl⟩ := l3 y (fun h' => hy (mem_union_left _ h')) g ⟨le_trans (by omega) hg.1, hg.2⟩
  exact ⟨φ, rfl, by_contra fun hn =>
    hy (mem_union_right _ (mem_biUnion.2 ⟨φ, hφ, mem_filter.2 ⟨mem_univ _, hg, hn⟩⟩))⟩

lemma sdiff_tri {α : Type} [DecidableEq α] (S T U : Finset α) : #(S \ U) ≤ #(S \ T) + #(T \ U) :=
  (card_le_card fun x => by simp only [mem_sdiff, mem_union]; tauto).trans (card_union_le _ _)

lemma small {α : Type} [DecidableEq α] {S T : Finset α} {A n : ℕ} (h : A ≤ #S) (h' : #(S \ T) ≤ n) : A - n ≤ #T := by
  have := le_card_sdiff T S
  omega

lemma folds_sound {ℓ As a j j₁ D : ℕ} {η εf εχ ε₈ : ℝ≥0} (ha : a + j ≤ l.c.n) (hn : l.c.n ≤ ℓ)
    (hf : (D + cc ℓ (a + j) j : ℕ) / Fintype.card F + η ≤ εf)
    (T : ∀ (W : l.c.Dom → F) (z : Fin τ → Fin l.c.ν → F) vals claim, ∃ bad : (Fin l.τ' → l.Z) → Prop,
      Pr bad ≤ εχ ∧ ∀ χ, ¬ bad χ → (l.tail ε₈ z vals claim χ).RBR fun o =>
        o.Test → ∀ G, o.Eqs G → As ≤ #(o.pass W G) → ∃ g, o.claim.1 g = o.claim.2 ∧
          (∀ t, l.c.ext (z t) g = vals t) ∧ #(o.pass W G \ l.c.fitRow g W) ≤ j₁) :
    ∀ (h : ℕ) (U : l.c.Oracle (h + 1)) (z : l.c.Pts τ (h + 1)) (v s : Fin τ → F),
      l.c.AllLined a (fun lam D' => lam = 1 ∧ D' = D) η U z → a + (j₁ + (h + 1) * j) ≤ As →
      (l.folds εf εχ ε₈ z v s).RBR fun o => o.2.Test → ∀ G, o.2.Eqs G →
        As ≤ #(o.2.pass (fun x => foldAll l.c.lag o.1 (U x)) G) →
        ∃ φ, (l.c.Has z v φ ∧ l.c.Has (l.c.rest z) s (slope l.c.lag φ)) ∧
          #(o.2.pass (fun x => foldAll l.c.lag o.1 (U x)) G \ l.c.fit φ U) ≤ j₁ + (h + 1) * j ∧
          o.2.claim.1 (foldAll l.c.lag o.1 φ) = o.2.claim.2
  | 0, U, z, v, s, ⟨⟨_, _, ⟨rfl, rfl⟩, hl⟩, _⟩, hA => fun cl => by
    obtain ⟨bad, b1, b2⟩ := fstep l.c hl ha hn v s
    refine (two_coins b1 εχ.2 (P := fun y χ => ((l.tail ε₈ (fun t => (z t).2) (l.c.move z v s y) (cl y) χ).bind
      fun o => .done (![y], o)).RBR _) fun y hy => ?_).imp fun _ hb => ⟨hb.1.trans ?_, hb.2⟩
    · obtain ⟨d, d1, d2⟩ := T (fun x => foldAll l.c.lag ![y] (U x)) (fun t => (z t).2) (l.c.move z v s y) (cl y)
      refine ⟨d, d1, fun χ hχ => (Proto.rbr_bind _ _).2 ((d2 χ hχ).mono fun o ho t G hG hS => ?_)⟩
      obtain ⟨g, g1, g2, g3⟩ := ho t G hG hS
      have e : l.c.fitRow g (fun x => foldAll l.c.lag ![y] (U x)) = l.c.fit (fun _ => g) (l.c.foldO y U) :=
        filter_congr fun x _ => ⟨fun e => funext fun b => by rw [Subsingleton.elim b ![]]; exact e,
          fun e => congrFun e ![]⟩
      rw [e] at g3
      obtain ⟨φ, p1, p2, p3⟩ := b2 y hy (fun _ => g) ⟨(small hS g3).trans' (by omega), g2⟩
      refine ⟨φ, p2, (sdiff_tri _ _ _).trans (add_le_add g3 (p3.trans (by omega))), Eq.trans (congrArg _ ?_) g1⟩
      exact (congrFun p1 ![]).symm
    · have := NNReal.coe_le_coe.2 hf
      have := η.2
      push_cast at *
      simp only [NNReal.val_eq_coe] at *
      linarith
  | h + 1, U, z, v, s, ⟨⟨_, _, ⟨rfl, rfl⟩, hl⟩, c, c1, c2⟩, hA => by
    obtain ⟨bad, b1, b2⟩ := fstep l.c hl ha hn v s
    rw [add_mul (h + 1), one_mul] at hA ⊢
    refine ⟨fun y => bad y ∨ c y, (Pr_or_le _ _).trans ((add_le_add b1 c1).trans (by exact_mod_cast hf)),
      fun y hy s' => (Proto.rbr_bind _ _).2 ((folds_sound ha hn hf T h (l.c.foldO y U) _ _ s'
        (c2 y fun e => hy (.inr e)) (by omega)).mono fun o ho t G hG => ?_)⟩
    simp only [foldAll_cons]
    intro hS
    obtain ⟨g, g1, g2, g3⟩ := ho t G hG hS
    have := le_card_sdiff (l.c.fit g (l.c.foldO y U)) (o.2.pass (fun x => foldAll l.c.lag o.1 (l.c.foldO y U x)) G)
    have hS' : As ≤ #(o.2.pass (fun x => foldAll l.c.lag o.1 (l.c.foldO y U x)) G) := hS
    obtain ⟨φ, rfl, p2, p3⟩ := b2 y (fun e => hy (.inl e)) g ⟨by omega, g1.1⟩
    exact ⟨φ, p2, (sdiff_tri _ _ _).trans ((add_le_add g2 p3).trans (by omega)), g3⟩

lemma one_table (c : Code B F) {Ξ : Type} [Fintype Ξ] {r a L : ℕ} {κ : ℝ≥0} {z : Ξ → c.Pts τ (r + 1)}
    (hκ : c.Kills z κ) (U : c.Oracle (r + 1)) (hL : #{φ | a ≤ #(c.fit φ U)} ≤ L) :
    Pr (fun ξ => ∃ v s φ φ', φ ≠ φ' ∧
      (a ≤ #(c.fit φ U) ∧ c.Has (z ξ) v φ ∧ c.Has (c.rest (z ξ)) s (slope c.lag φ)) ∧
      a ≤ #(c.fit φ' U) ∧ c.Has (z ξ) v φ' ∧ c.Has (c.rest (z ξ)) s (slope c.lag φ')) ≤ L ^ 2 * κ := by
  set Ls : Finset (Tab (r + 1) c.Row) := {φ | a ≤ #(c.fit φ U)}
  refine le_trans (Pr_mono ?_) ((Pr_union (Ls ×ˢ Ls) (fun x ξ => x.1 ≠ x.2 ∧
    (∀ p, c.valL (c.rest (z ξ) p) (lo x.1 - lo x.2) = 0) ∧
    ∀ p, c.valL (c.rest (z ξ) p) (slope c.lag x.1 - slope c.lag x.2) = 0) (ε := κ) fun x _ => ?_).trans ?_)
  · rintro ξ ⟨v, s, φ, φ', hne, ⟨a1, a2, a3⟩, b1, b2, b3⟩
    refine ⟨(φ, φ'), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, a1⟩, mem_filter.2 ⟨mem_univ _, b1⟩⟩, hne,
      fun p => ?_, fun p => ?_⟩
    · have e := (a2 p).trans (b2 p).symm
      rw [c.val_succ, c.val_succ, c.val_fold, c.val_fold, a3 p, b3 p] at e
      rw [map_sub, sub_eq_zero]; exact add_right_cancel e
    · rw [map_sub, sub_eq_zero]; exact (a3 p).trans (b3 p).symm
  · by_cases h1 : lo x.1 = lo x.2
    · by_cases h2 : slope c.lag x.1 = slope c.lag x.2
      · exact (Pr_false fun _ h => h.1 (tab_ext' h1 h2)).trans_le κ.2
      · exact (Pr_mono fun _ h => h.2.2).trans (hκ.table c (sub_ne_zero.2 h2))
    · exact (Pr_mono fun _ h => h.2.1).trans (hκ.table c (sub_ne_zero.2 h1))
  · rw [card_product, ← sq, Nat.cast_pow]
    gcongr

theorem inner_level_sound (l : Lvl B F) {Ξ : Type} [Fintype Ξ] {τ r ℓ nZ As a j j₁ D : ℕ} {κ ε' ε'' : ℝ≥0}
    (z : Ξ → l.c.Pts τ (r + 1)) (hκ : l.c.Kills z κ) (hn : l.c.n ≤ ℓ) (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z)
    (h' : 0 < ε') (h'' : 0 < ε'')
    (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) ℓ l.c.k l.μ l.e (r + 1) As a j j₁ D)
    (U : l.c.Oracle (r + 1)) :
    ∃ bad : Ξ → Prop, Pr bad ≤ errS (Fintype.card F) ℓ l.c.k (r + 1) a D κ ∧ ∀ ξ, ¬ bad ξ → ∀ v s,
      (l.Lam0 a U (z ξ) v s).Subsingleton ∧
      (l.folds (errF (Fintype.card F) ℓ l.c.k (r + 1) a j D κ)
        (errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
        (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') (z ξ) v s).RBR fun o =>
        o.2.Test → ∀ G, o.2.Eqs G →
        let S := o.2.pass (fun x => foldAll l.c.lag o.1 (U x)) G
        As ≤ #S → ∃ φ ∈ l.Lam0 a U (z ξ) v s, #(S \ l.c.fit φ U) ≤ j₁ + (r + 1) * j ∧
          o.2.claim.1 (foldAll l.c.lag o.1 φ) = o.2.claim.2 ∧
          (∀ W : Submodule B (Tab (r + 1) F), (∀ x, U x ∈ W) → l.c.InFormat W φ) ∧
          ∀ dec, l.c.Decodes dec → ∀ T ⊆ S, l.c.k + 2 * (j₁ + (r + 1) * j) ≤ #T →
            (fun b => dec (fun x => U x b) T) = φ := by
  have ha := h.ha
  have hℓ := h.hℓ
  have hk := le_of_sq h.J0 (by omega)
  have hJ := (Nat.mul_le_mul_right (l.c.k - 1) hn).trans_lt h.J0
  have hm := JJ_mono hn h.J0
  have hη : eta (Fintype.card F) (JJ l.c.n l.c.k a) D (r + 1) κ ≤ eta (Fintype.card F) (JJ ℓ l.c.k a) D (r + 1) κ := by
    unfold FoldTowerTests.eta; gcongr
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add (l.c.samples_line_folds z hκ hJ hk h.hD.1 U) (one_table l.c hκ U
    ((l.c.lists hJ hk U _ fun φ hφ => (mem_filter.1 hφ).2).trans hm))).trans ?_), fun ξ hξ v s => ?_⟩
  · rw [errS, NNReal.coe_add]
    refine add_le_add hη ?_
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ κ.2
    have d0 : (0 : ℝ) < D := by exact_mod_cast h.hD.1
    have d1 : (D : ℝ) ≤ Fintype.card F := by exact_mod_cast h.hD.2
    calc (JJ ℓ l.c.k a : ℝ) ^ 2 ≤ (JJ ℓ l.c.k a : ℝ) ^ 3 := by
          norm_cast
          rcases Nat.eq_zero_or_pos (JJ ℓ l.c.k a) with e | e
          · simp [e]
          · exact Nat.pow_le_pow_right e (by omega)
      _ ≤ _ := by
          gcongr
          rw [le_div_iff₀ d0, mul_comm]; gcongr
  rw [not_or, not_not] at hξ
  refine ⟨fun φ a1 φ' a2 => by_contra fun hne => hξ.2 ⟨v, s, φ, φ', hne, a1, a2⟩, ?_⟩
  by_cases hf : As ≤ l.c.n
  swap
  · exact Proto.rbr_of_forall (fun o _ G _ hS => (hf (hS.trans ((card_le_univ _).trans_eq
      (Fintype.card_coe _)))).elim) _
  refine (folds_sound l (j := j) (by rw [add_mul] at ha; omega) hn (add_le_add le_rfl hη)
    (tail_sound l hn h0 hZ h' h'' h) r U (z ξ) v s hξ.1 ha).mono fun o ho t G hG hS => ?_
  obtain ⟨φ, p1, p2, p3⟩ := ho t G hG hS
  have := le_card_sdiff (l.c.fit φ U) (o.2.pass (fun x => foldAll l.c.lag o.1 (U x)) G)
  refine ⟨φ, ⟨by omega, p1⟩, p2, p3, fun W hW => l.c.format W hW (by omega), fun dec hd T t1 t2 =>
    funext fun b => hd _ _ _ (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (le_trans (card_le_card (sdiff_subset_sdiff t1 fun x hx => ?_)) p2)) _) t2)⟩
  exact l.c.mem_fitRow.2 (congrFun (l.c.mem_fit.1 hx) b)
end BlockRowFolds.BlockRowProofs
