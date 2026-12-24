import ListedLevels
import InnerStageCompleteness
/-! Proofs for Statements.lean. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FlatBlock.Proofs
open PolyMultLevels FoldTowerTests BlockRowFolds StageTowerChecks
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] {O O' : Type}

/-- The same tree with larger labels. -/
inductive Le : Proto O → Proto O → Prop
  | done (o : O) : Le (.done o) (.done o)
  | send {M : Type} {n n' : M → Proto O} : (∀ m, Le (n m) (n' m)) → Le (.send M n) (.send M n')
  | coin {ε ε' : ℝ≥0} {Ch : Type} [Fintype Ch] {n n' : Ch → Proto O} : ε ≤ ε' → (∀ c, Le (n c) (n' c)) →
      Le (.coin ε Ch n) (.coin ε' Ch n')

lemma Le.rfl (π : Proto O) : Le π π := by
  induction π with
  | done o => exact .done o
  | send _ _ ih => exact .send ih
  | coin _ _ _ ih => exact .coin le_rfl ih

lemma Le.bind {π π' : Proto O} (h : Le π π') {f f' : O → Proto O'} (hf : ∀ o, Le (f o) (f' o)) :
    Le (π.bind f) (π'.bind f') := by
  induction h with
  | done o => exact hf o
  | send _ ih => exact .send ih
  | coin h _ ih => exact .coin h ih

lemma Le.rbr {π π' : Proto O} (h : Le π π') {g : O → Prop} : π.RBR g → π'.RBR g := by
  induction h with
  | done o => exact id
  | send _ ih => exact fun s m => ih m (s m)
  | coin h _ ih => exact fun ⟨bad, h1, h2⟩ => ⟨bad, h1.trans (NNReal.coe_le_coe.2 h), fun c hc => ih c (h2 c hc)⟩

lemma le_run (l : Lvl B F) {τ : ℕ} {εf εχ ε₈ εf' ε₈' : ℝ≥0} (h1 : εf + εχ ≤ εf') (h2 : ε₈ ≤ ε₈') {h : ℕ}
    (z : l.c.Pts τ (h + 1)) (v s : Fin τ → F) (w : Dual F (Tab (h + 1) l.c.Row)) (cl : F) :
    Le (l.run εf εχ ε₈ z v s w cl) (l.run εf' 0 ε₈' z v s w cl) := by
  induction h generalizing v s cl with
  | zero =>
    exact .send fun m => .coin (by rw [add_zero]; exact add_le_add h1 le_rfl) fun a => Le.bind
      (.send fun _ => .coin le_rfl fun _ => (Le.rfl _).bind fun _ => .send fun _ => .coin h2 fun _ => .done _)
      fun _ => .done _
  | succ h ih =>
    exact .send fun m => .coin (add_le_add (le_self_add.trans h1) le_rfl) fun y => .send fun s' =>
      (ih _ _ _ _ _).bind fun _ => .done _

def StageLe {X : Type} (s s' : Stage F X) : Prop := ∀ cl cl', Le cl cl' → Le (s cl) (s' cl')

lemma draw_le {N ℓ : ℕ} (hN : 0 < N) (hℓ : 0 < ℓ) {dom : ℕ → B} (inj : Set.InjOn dom (Set.Iio ℓ)) (y : B) :
    Pr (fun o : Fin N => dom (o % ℓ) = y) ≤ 1 / ℓ + 1 / N := by
  have k : #{o : Fin N | dom (o % ℓ) = y} ≤ #(range (N / ℓ + 1)) := by
    refine card_le_card_of_injOn (fun o => o.1 / ℓ) (fun o _ => ?_) fun o ho o' ho' e => ?_
    · exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right o.2.le)))
    · have a := inj (Nat.mod_lt _ hℓ) (Nat.mod_lt _ hℓ) ((mem_filter.1 ho).2.trans (mem_filter.1 ho').2.symm)
      refine Fin.ext ?_
      rw [← Nat.div_add_mod o.1 ℓ, ← Nat.div_add_mod o'.1 ℓ, a, show o.1 / ℓ = o'.1 / ℓ from e]
  rw [card_range] at k
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have c : ((N / ℓ : ℕ) : ℝ) ≤ N / ℓ := Nat.cast_div_le
  rw [Pr, Fintype.card_fin, div_le_iff₀ n0, add_mul, one_div_mul_cancel n0.ne', div_mul_eq_mul_div, one_mul]
  refine le_trans ?_ ((Nat.cast_le.2 k).trans (by rw [Nat.cast_succ]; exact add_le_add c le_rfl))
  exact le_of_eq (by congr)

lemma points_le {ℓ : ℕ} (hℓ : 0 < ℓ) {dom : ℕ → B} (inj : Set.InjOn dom (Set.Iio ℓ)) (t As : ℕ) (T : Finset B)
    (hT : #T < As) : Pr (fun q => ∀ i, points dom ℓ t q i ∈ T) ≤ ((As - 1 : ℕ) * (1 / ℓ + 1 / 2 ^ 64 : ℝ)) ^ t :=
  BlockRowFolds.points_near (fun o : Fin (2 ^ 64) => dom (o % ℓ)) (by positivity)
    (fun y => (draw_le (by positivity) hℓ inj y).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])) t As T hT

lemma card_dom {ℓ : ℕ} {dom : ℕ → B} (inj : Set.InjOn dom (Set.Iio ℓ)) : #((range ℓ).image dom) = ℓ := by
  rw [card_image_of_injOn (by rwa [coe_range]), card_range]

lemma rank4 (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) : finrank B F = 4 :=
  Nat.pow_right_injective Fintype.one_lt_card
    ((Module.card_eq_pow_finrank (K := B) (V := F)).symm.trans (by simp only [hB, hF, ← pow_mul]))

lemma tower (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {lam : ℕ} {X : Type} {s : Stage F X}
    {xs y} (h : Listed B F lam X s xs y) : ∃ s₀, Tower B F X s₀ ∧ StageLe s₀ s := by
  have h4 := rank4 hB hF
  induction h with
  | @last x hx hl L hc hd hH hw hp hZ dom inj =>
    subst hl
    have H := BlockRowFolds.last_levels_hold x hx
    have hn := card_dom inj
    have k := fun D (hD : D ⊆ (range x.ρ.n).image dom) U => BlockRowFolds.last_row H hB L hc hd hw hp (by omega) D
      (hn ▸ card_le_card hD) U
    have p0 : (0 : ℝ) ≤ ProjQuotientTest.dy x.ρ.tγ := by unfold ProjQuotientTest.dy; positivity
    have n0 : 0 < x.ρ.n := (by decide +kernel : ∀ x ∈ lastLevels, 0 < x.ρ.n) x hx
    refine ⟨_, Tower.last L _ (r := x.ρ.r) (εγ := ⟨_, p0⟩) (ε₁ := ground x.lam 10) (εγ' := ground x.lam 10)
      (εq := ground x.lam x.gq) (points dom x.ρ.n x.t) (by omega) (by norm_num) (k _ Subset.rfl 0).1
      (k _ Subset.rfl 0).2.1 (fun D hD U => ProjQuotientTest.Names.mono (k D hD U).2.2 ?_ le_rfl) ?_
      fun T hT => (points_le n0 inj _ _ T hT).trans ?_, fun cl cl' hcl => ?_⟩
    · simpa [ground] using (Rat.cast_le (K := ℝ)).2 H.samples
    · rw [hB, hn]; exact H.gamma.trans_eq (by simp [ground])
    · have := (Rat.cast_le (K := ℝ)).2 H.points
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
        Rat.cast_one] at this
      exact this.trans_eq (by simp [ground])
    · have e : ((L.H - 1 + 3 : ℕ) / #L.Z : ℝ≥0) ≤ ground x.lam x.gz := by
        have := (Rat.cast_le (K := ℝ)).2 H.zeta
        simp only [Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at this
        rw [← NNReal.coe_le_coe]
        refine le_trans ?_ (this.trans_eq (by simp [ground]))
        have h0 : 0 < x.H := (by decide +kernel : ∀ x ∈ lastLevels, 0 < x.H) x hx
        have z : ((2 : ℝ) ^ 128 - 2 ^ 64) ≤ #L.Z := by
          have := (Nat.cast_le (α := ℝ)).2 hZ
          rwa [Nat.cast_sub (by norm_num), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
        rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hH, show x.H - 1 + 3 = x.H + 2 by omega]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) z
      exact .send fun _ => .coin le_rfl fun _ => .send fun _ => hcl.bind fun _ => (Le.rfl _).bind fun _ =>
        (Le.rfl _).bind fun _ => .send fun _ => .coin e fun _ => Le.rfl _
  | @inner x hx hl l hμ hH hν he hτ hZ dom inj hD τ z hz J X _ _ e es hes bas hb up xs y _ ih =>
    subst hl
    obtain ⟨u₀, t₀, l₀⟩ := ih
    have H := BlockRowFolds.levels_hold x hx
    have hn : l.c.n = x.ℓ := by rw [Code.n, hD, card_dom inj]
    have hk : l.c.k = 2 ^ x.ν * x.H := by rw [l.hk, hμ, hH]
    have hκ : l.c.Kills (h := 3) z x.κ := by
      rw [LRow.κ, ← hν, ← hF]
      cases hz with
      | uniform => exact l.c.kills_uniform
      | coded i₁ i₂ y hy => exact l.c.kills_coded i₁ i₂ hy
    have p1 : (0 : ℝ≥0) < x.e1 / 2 ^ 150 := by have := H.fits.2.2.1; positivity
    have p2 : (0 : ℝ≥0) < x.e2 / 2 ^ 150 := by have := H.fits.2.2.2.1; positivity
    have c : Cond (Fintype.card B) (Fintype.card F) (finrank B F) l.c.n l.c.k l.μ l.e (3 + 1) x.As x.a x.j x.j₁ x.D := by
      rw [hB, hF, h4, hn, hk, hμ, he]; exact H.cond
    have q : ((Fintype.card F : ℕ) : ℝ≥0) = 2 ^ 128 := by rw [hF, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨_, Tower.inner l (m := 2) (εq := ground x.lam x.gq - 1 / Fintype.card F) z hκ (by norm_num) hZ p1 p2 c
      (points dom x.ℓ x.t) (fun T hT => (points_le (by have := H.fits.2.2.2.2.2.2; omega) inj _ _ T hT).trans ?_)
      h4 e es hes bas hb t₀, fun cl cl' hcl => ?_⟩
    · have := NNReal.coe_le_coe.2 (le_tsub_of_add_le_right H.points)
      rw [q]
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_ofNat, NNReal.coe_one, ground] using this
    · refine .send fun U => .coin ?_ fun ξ => .send fun v => hcl.bind fun c => Le.bind
        (le_run (l.on U.1) ?_ ?_ _ _ _ _ _) fun o => (l₀ _ _ (Le.rfl _)).bind fun _ => .done _
      · rw [hF, hn, hk]; exact H.samples
      · rw [q, hF, h4, hn, hk, hμ, he, hτ]; exact le_tsub_of_add_le_right H.folds
      · rw [hF, h4, hH, hτ]; exact H.late

theorem listed_sound (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {lam : ℕ} {X : Type}
    {s : Stage F X} {xs y} (h : Listed B F lam X s xs y) : s.Sound := by
  obtain ⟨s₀, t, l⟩ := tower hB hF h
  exact fun cl Good hc => (l _ _ (Le.rfl cl)).rbr (BlockRowFolds.tower_sound t cl Good hc)

lemma onCells_tot {X E J : Type} [Fintype X] [Field E] [Algebra E F] [Fintype E] [Fintype J] {m : ℕ}
    (hm : finrank E F = 2 ^ m) (e : Basis J E F) (es : J → F)
    (hes : ∀ j j', Algebra.trace E F (es j * e j') = if j' = j then 1 else 0) (Ψ : J → X → F) (φ : X → F) :
    onCells e Ψ φ = tot (Fintype.card E) (2 ^ m) fun i => firstW (Fintype.card E) (finrank E F) es Ψ i φ := by
  rw [onCells, BlockRowProofs.switch_identity e es hes Ψ fun j x => e.repr (φ x) j, ← hm]
  simp only [e.sum_repr]

theorem listed_claim (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {lam : ℕ} {X E J : Type}
    [Fintype X] [Field E] [Algebra E F] [Fintype E] [Fintype J] {s : Stage F X} {xs y} (h : Listed B F lam X s xs y)
    {m : ℕ} (hm : finrank E F = 2 ^ m) (e : Basis J E F) (es : J → F)
    (hes : ∀ j j', Algebra.trace E F (es j * e j') = if j' = j then 1 else 0)
    (front : Proto (Prop × (J → X → F) × F)) (Good : (X → F) → Prop)
    (hfront : ∀ φ, ¬ Good φ → front.RBR fun c => c.1 → onCells e c.2.1 φ ≠ c.2.2) :
    (s (switched E m es front)).RBR fun o => o.1 → ∃ φ, o.2 φ ∧ Good φ :=
  listed_sound hB hF h _ _ fun φ hφ => (Proto.rbr_bind _ _).2 ((hfront φ hφ).mono fun c hc =>
    (Proto.rbr_bind _ _).2 (by
      by_cases k : c.1
      · exact (BlockRowProofs.switch_sound hm _ _ φ fun q => hc k ((onCells_tot hm e es hes _ φ).trans q.symm)).mono
          fun _ h _ => h
      · exact Proto.rbr_of_forall (fun _ h => absurd h k) _))

/-! Labels. -/
lemma lab_bind {e} {π : Proto O} (h : Labels e π) {f : O → Proto O'} (hf : ∀ o, Labels e (f o)) :
    Labels e (π.bind f) := by
  induction π with
  | done o => exact hf o
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact ⟨h.1, h.2.1, fun c => ih c (h.2.2 c)⟩

lemma lab_cube {V : Type} [AddCommGroup V] [Module F V] {e : ℝ≥0} (he : 2 / Fintype.card F ≤ e) (n : ℕ)
    (w : (Fin n → Bool) → Dual F V) (v : F) : Labels e (cubeRounds n w v) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih => exact fun _ => ⟨he, inferInstance, fun _ => lab_bind (ih _ _) fun _ => trivial⟩

lemma lab_switch {V : Type} [AddCommGroup V] [Module F V] {e : ℝ≥0} (he : 1 / Fintype.card F ≤ e) (m q : ℕ)
    (s : ℕ → Dual F V) (v : F) : Labels e (switch m q s v) := by
  induction m generalizing q s v with
  | zero => trivial
  | succ n ih => exact fun _ => ⟨he, inferInstance, fun _ => ih _ _ _⟩

lemma lab_run (l : Lvl B F) [Nonempty l.Z] {τ : ℕ} {εf ε₈ e : ℝ≥0} (h1 : εf + 2 / Fintype.card F ≤ e) (h2 : ε₈ ≤ e)
    {h : ℕ} (z : l.c.Pts τ (h + 1)) (v s : Fin τ → F) (w : Dual F (Tab (h + 1) l.c.Row)) (cl : F) :
    Labels e (l.run εf 0 ε₈ z v s w cl) := by
  have a : 2 / Fintype.card F ≤ e := le_add_self.trans h1
  induction h generalizing v s cl with
  | zero =>
    exact fun m => ⟨by rwa [add_zero], inferInstance, fun a' => lab_bind (fun _ => ⟨le_trans (by gcongr; norm_num) a,
      inferInstance, fun _ => lab_bind (lab_cube a _ _ _) fun _ _ => ⟨h2, inferInstance, fun _ => trivial⟩⟩)
      fun _ => trivial⟩
  | succ h ih => exact fun m => ⟨h1, inferInstance, fun y s' => lab_bind (ih _ _ _ _ _) fun _ => trivial⟩

lemma ground_mono (lam : ℕ) {g g' : ℕ} (h : g ≤ g') : ground lam g ≤ ground lam g' := by
  unfold ground; gcongr; norm_num

lemma small (hF : Fintype.card F = 2 ^ 128) {lam g : ℕ} (h : lam ≤ g + 127) :
    2 / Fintype.card F ≤ ground lam g := by
  rw [hF, ground, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity), ← pow_succ',
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem listed_labels (hF : Fintype.card F = 2 ^ 128) {lam : ℕ} {X : Type} {s : Stage F X} {xs y}
    (h : Listed B F lam X s xs y) : ∀ cl, Labels (ground lam 24) cl → Labels (ground lam 24) (s cl) := by
  induction h with
  | @last x hx hl L hc hd hH hw hp hZ dom inj =>
    obtain ⟨a, b, c⟩ := (by decide +kernel : ∀ x ∈ lastLevels, x.gz ≤ 24 ∧ x.gq ≤ 24 ∧ x.lam ≤ 134) x hx
    have s := small (lam := lam) (g := 24) hF (by omega)
    have : Nonempty L.Z := L.ne.to_subtype
    have : Nonempty L.short.Coins := ⟨fun _ => (Classical.arbitrary L.Z, 0)⟩
    exact fun cl hcl _ => ⟨ground_mono _ (by norm_num), inferInstance, fun _ _ => lab_bind hcl fun _ =>
      lab_bind (lab_cube s _ _ _) fun _ => lab_bind (lab_cube s _ _ _) fun _ _ => ⟨ground_mono _ a, inferInstance,
        fun _ _ => ⟨ground_mono _ (by norm_num), inferInstance, fun _ _ => ⟨ground_mono _ b, inferInstance,
          fun _ => trivial⟩⟩⟩⟩
  | @inner x hx hl l hμ hH hν he hτ hZ dom inj hD τ z hz J X _ _ e es hes bas hb up xs y _ ih =>
    obtain ⟨a, b, c, d, d', d''⟩ := (by decide +kernel :
      ∀ x ∈ levels, x.gz ≤ 24 ∧ x.gq ≤ 24 ∧ x.gf ≤ 24 ∧ x.lam ≤ 134 ∧ 7 ≤ x.gf ∧ 7 ≤ x.gq) x hx
    have s := small (lam := lam) (g := 24) hF (by omega)
    have o : (1 / Fintype.card F : ℝ≥0) ≤ 2 / Fintype.card F := by gcongr; norm_num
    have n : Nonempty l.Z := (card_pos.1 (by omega)).to_subtype
    refine fun cl hcl U => ⟨ground_mono _ c, inferInstance, fun _ _ => lab_bind hcl fun _ => lab_bind
      (@lab_run _ _ _ _ _ _ _ (l.on U.1) n _ _ _ _ ?_ (ground_mono _ a) _ _ _ _ _ _) fun _ => lab_bind (ih _ ?_)
        fun _ => trivial⟩
    · rw [tsub_add_cancel_of_le (small hF (by omega))]; exact ground_mono _ c
    · refine ⟨?_, inferInstance, fun _ => lab_bind (lab_bind (lab_switch (o.trans s) _ _ _ _) fun _ => by trivial)
        fun _ => by trivial⟩
      rw [tsub_add_cancel_of_le (o.trans (small hF (by omega)))]; exact ground_mono _ b

theorem not_rbr {e : ℝ≥0} (he : e < 1) {π : Proto O} (h : Labels e π) {good : O → Prop}
    (hc : π.Complete fun o => ¬ good o) : ¬ π.RBR good := by
  induction π with
  | done o => exact hc
  | send _ _ ih => exact fun s => hc.elim fun m k => ih m (h m) k (s m)
  | coin ε Ch _ ih =>
    rintro ⟨bad, h1, h2⟩
    have := h.2.1
    have a : ∀ c, bad c := fun c => by_contra fun n => ih c (h.2.2 c) (hc c) (h2 c n)
    rw [Pr, filter_true_of_mem fun c _ => a c, card_univ, div_self (by positivity)] at h1
    exact absurd (h1.trans (NNReal.coe_le_coe.2 h.1)) (not_le.2 (by exact_mod_cast he))

/-! Existence and completeness. -/
lemma dom_exists {ℓ : ℕ} (h : ℓ ≤ Fintype.card B) : ∃ dom : ℕ → B, Set.InjOn dom (Set.Iio ℓ) := by
  refine ⟨fun i => if k : i < Fintype.card B then (Fintype.equivFin B).symm ⟨i, k⟩ else 0, fun i hi j hj e => ?_⟩
  simp only [dif_pos (lt_of_lt_of_le hi h), dif_pos (lt_of_lt_of_le hj h)] at e
  exact congrArg Fin.val ((Fintype.equivFin B).symm.injective e)

lemma points_mem {ℓ : ℕ} (h : 0 < ℓ) (dom : ℕ → B) (t q i) : points dom ℓ t q i ∈ (range ℓ).image dom :=
  mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ h))

/-- A stack that accepts after a true claim every table supported on at least n words. -/
def Built (B F : Type) [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] (lam : ℕ) (xs : List LRow)
    (y : TRow) (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (s : Stage F X) (P : X → Prop), Listed B F lam X s xs y ∧
    (Comp s fun φ => ∀ u, ¬ P u → φ u = 0) ∧ n ≤ Nat.card {u // P u} ∧ (xs ≠ [] → ∀ u, P u)

lemma built_last (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {x : TRow} (hx : x ∈ lastLevels) :
    Built B F x.lam [] x (x.w * (2 ^ x.ν * x.H)) := by
  obtain ⟨-, -, -, -, -, s6, -, -, s9, -, s11⟩ := (BlockRowFolds.last_levels_hold x hx).shape
  obtain ⟨h1, hk⟩ := (by decide +kernel : ∀ x ∈ lastLevels, 1 ≤ x.ρ.d ∧ x.ρ.d + 1 < x.ρ.n) x hx
  have h4 := rank4 hB hF
  obtain ⟨dom, inj⟩ := dom_exists (B := B) (ℓ := x.ρ.n) (by omega)
  have hn := card_dom inj
  obtain ⟨l, a1, a2, a3, a4, -, -, -, a8⟩ := BlockRowFolds.level_exists (F := F) ((range x.ρ.n).image dom)
    (ν := x.ν) (H := x.H) (lc := 2 ^ x.ν * x.H) 0 0 (by omega) (by omega) Nat.lt_two_pow_self.le h4
  rw [hB, hF, ← pow_mul] at a8
  obtain ⟨L, -, b2, b3, b4, b5, b6, b7, b8, b9⟩ := BlockRowFolds.last_exists l (card_pos.1 (by omega)) s9 x.p
  have hd : L.d = x.ρ.d := by have := l.hk; rw [a3, a4] at this; omega
  refine ⟨L.Words, inferInstance, _, fun u => u.1.1 ∈ Set.range L.idx,
    .last hx rfl L (b7.trans h4) hd (b3.trans a4) b5 b6 (b8 ▸ a8) dom inj,
    last_comp L (by omega) b9 _ _ _ _ _ _ _ _ (points_mem (by omega) dom _), ?_, fun k => (k rfl).elim⟩
  refine le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective (fun p : Fin L.w × (Fin L.ν → Bool) × Fin L.H =>
    (⟨((L.idx p.1, p.2.1), p.2.2), p.1, rfl⟩ : {y : L.Words // y.1.1 ∈ Set.range L.idx})) fun p q h => ?_)
  · simp [b5, b2, a2, b3, a4]
  · exact Prod.ext (L.idx.injective (congrArg (·.1.1.1) h)) (Prod.ext (congrArg (·.1.1.2) h) (congrArg (·.1.2) h))

lemma built_inner (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {x : LRow} (hx : x ∈ levels)
    {xs y n} (h : Built B F x.lam xs y n) (cap : 2 ^ x.ν * x.H + 4 * 2 ^ x.ν + 8 ≤ 4 * n) :
    Built B F x.lam (x :: xs) y (16 * (2 ^ x.ν * x.H)) := by
  obtain ⟨X, _, up, P, hup, hc, hP, -⟩ := h
  have H := BlockRowFolds.levels_hold x hx
  have h2 := H.fits.2.2.2.2.2
  have h4 := rank4 hB hF
  obtain ⟨dom, inj⟩ := dom_exists (B := B) (ℓ := x.ℓ) (hB ▸ H.fits.2.1)
  obtain ⟨l, a1, a2, a3, a4, a5, a6, a7, a8⟩ := BlockRowFolds.level_exists (F := F) ((range x.ℓ).image dom) 9 x.τ'
    h2.1 (by rw [card_dom inj]; exact h2.2) H.fits.1 h4
  rw [hB, hF, ← pow_mul] at a8
  have hk : l.c.k = 2 ^ x.ν * x.H := by rw [l.hk, a3, a4]
  have : Module.Finite B F := Module.Finite.of_finite
  let e := finBasis B F
  have hN : l.N₁ ≤ Fintype.card (Fin (finrank B F) × {y // P y}) := by
    rw [Lvl.N₁, Fintype.card_prod, Fintype.card_fin, hk, a3, a5, h4, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin l.N₁) ((Fintype.card_fin _).trans_le hN)
  obtain ⟨bas, b1, b2⟩ := bas_exists e P (ι.trans ((Function.Embedding.refl _).prodMap (.subtype _))) fun i => (ι i).2.2
  have hes : ∀ j j', Algebra.trace B F (e.traceDual j * e j') = @ite _ (j' = j) (Classical.propDecidable _) 1 0 :=
    fun j j' => by rw [e.trace_traceDual_mul]; try simp [eq_comm]
  refine ⟨_, inferInstance, _, fun _ => True, .inner hx rfl l a3 a4 a7 a5 a6 a8 dom inj a1 id .uniform e _ hes bas b1 hup,
    fun cl φ _ => inner_complete l (by omega) _ _ _ _ _ _ _ (a1 ▸ points_mem (by omega) dom _) h4 e _ hes bas hc b2 cl φ
      trivial, ?_, fun _ _ => trivial⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fin, hk, Fintype.card_fun, Fintype.card_bool]
  exact le_rfl

/-- The number of words of the lowest level, if each level's G fits in the level above it. -/
def fit : List LRow → TRow → Option ℕ
  | [], y => some (y.w * (2 ^ y.ν * y.H))
  | x :: xs, y => (fit xs y).bind fun n =>
      if x.lam = y.lam ∧ 2 ^ x.ν * x.H + 4 * 2 ^ x.ν + 8 ≤ 4 * n then some (16 * (2 ^ x.ν * x.H)) else none

lemma built (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {y : TRow} (hy : y ∈ lastLevels) :
    ∀ xs : List LRow, (∀ x ∈ xs, x ∈ levels) → ∀ n, fit xs y = some n → Built B F y.lam xs y n
  | [], _, _, h => Option.some.inj h ▸ built_last hB hF hy
  | x :: xs, hx, n, h => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h2 with c
    have := built hB hF hy xs (fun u hu => hx u (List.mem_cons_of_mem _ hu)) m h1
    rw [← c.1] at this ⊢
    exact Option.some.inj h2 ▸ built_inner hB hF (hx x List.mem_cons_self) this c.2

theorem entries_count : entries.length = 45 ∧ (entries.map (·.1)).flatten = levels ∧ entries.map (·.2) = lastLevels :=
  ⟨by decide +kernel, rfl, rfl⟩

theorem entry_exists (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {e} (he : e ∈ entries) :
    ∃ (X : Type) (s : Stage F X), Listed B F e.2.lam X s e.1 e.2 ∧ ∀ cl φ,
      Proto.Complete (fun c => c.1 ∧ c.2.1 φ = c.2.2) cl → (s cl).Complete fun o => o.1 := by
  obtain ⟨k, k'⟩ := (by decide +kernel : ∀ e ∈ entries, (fit e.1 e.2).isSome ∧ e.1.length ≠ 0) e he
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 k
  obtain ⟨X, _, s, P, a, b, -, c⟩ := built hB hF (entries_count.2.2 ▸ List.mem_map_of_mem he) e.1
    (fun x hx => entries_count.2.1 ▸ List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, hx⟩) n hn
  exact ⟨X, s, a, fun cl φ => b cl φ fun u hu => (hu (c (fun z => k' (by rw [z]; rfl)) u)).elim⟩

lemma onCells_merge {X E J : Type} [Fintype X] [Field E] [Algebra E F] [Fintype J] (e : Basis J E F)
    (Ψ₁ Ψ₂ : J → X → F) (γ : F) (φ : X → F) : onCells e (Ψ₁ + γ • Ψ₂) φ = onCells e Ψ₁ φ + γ * onCells e Ψ₂ φ := by
  simp only [onCells, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem entry_front (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {e} (he : e ∈ entries) :
    ∃ (X : Type) (_ : Fintype X) (s : Stage F X) (_ : Algebra (ZMod 2) F) (b : Basis (Fin 128) (ZMod 2) F)
      (es : Fin 128 → F), Listed B F e.2.lam X s e.1 e.2 ∧ finrank (ZMod 2) F = 2 ^ 7 ∧
      (∀ j j', Algebra.trace (ZMod 2) F (es j * b j') = if j' = j then 1 else 0) ∧
      ∀ (Ψ₁ Ψ₂ : Fin 128 → X → F) (c : F),
      let π := s (switched (ZMod 2) 7 es (productFront Ψ₁ Ψ₂ c))
      (∀ φ, ¬ onCells b Ψ₁ φ * onCells b Ψ₂ φ = c →
        (productFront Ψ₁ Ψ₂ c).RBR fun o => o.1 → onCells b o.2.1 φ ≠ o.2.2) ∧
      Labels (ground e.2.lam 24) π ∧
      π.RBR (fun o => o.1 → ∃ φ, o.2 φ ∧ onCells b Ψ₁ φ * onCells b Ψ₂ φ = c) ∧
      ∀ φ, onCells b Ψ₁ φ * onCells b Ψ₂ φ = c → π.Complete fun o => o.1 := by
  obtain ⟨k, k', k''⟩ := (by decide +kernel :
    ∀ e ∈ entries, (fit e.1 e.2).isSome ∧ e.1.length ≠ 0 ∧ e.2.lam ≤ 24 + 127) e he
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 k
  obtain ⟨X, _, s, P, a, acc, -, all⟩ := built hB hF (entries_count.2.2 ▸ List.mem_map_of_mem he) e.1
    (fun x hx => entries_count.2.1 ▸ List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, hx⟩) n hn
  have : CharP F 2 := charP_of_card_eq_prime_pow hF
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have hm : finrank (ZMod 2) F = 2 ^ 7 := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hF, ZMod.card] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  let b := finBasisOfFinrankEq (ZMod 2) F (n := 128) hm
  have hes : ∀ j j', Algebra.trace (ZMod 2) F (b.traceDual j * b j') =
      @ite _ (j' = j) (Classical.propDecidable _) 1 0 :=
    fun j j' => by rw [b.trace_traceDual_mul]; try simp [eq_comm]
  have q : 1 / Fintype.card F ≤ ground e.2.lam 24 := le_trans (by gcongr; norm_num) (small hF k'')
  have front : ∀ (Ψ₁ Ψ₂ : Fin 128 → X → F) (c : F) φ, ¬ onCells b Ψ₁ φ * onCells b Ψ₂ φ = c →
      (productFront Ψ₁ Ψ₂ c).RBR fun o => o.1 → onCells b o.2.1 φ ≠ o.2.2 := fun Ψ₁ Ψ₂ c φ hφ v => by
    refine ⟨fun γ => v.1 * v.2 = c ∧ onCells b Ψ₁ φ + γ * onCells b Ψ₂ φ = v.1 + γ * v.2,
      le_of_le_of_eq (Pr_once fun y y' h h' => by_contra fun ne => hφ ?_) (by simp),
      fun γ hγ h h' => hγ ⟨h, (onCells_merge ..).symm.trans h'⟩⟩
    have h2 : onCells b Ψ₂ φ = v.2 := mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination h.2 - h'.2)
    have h1 : onCells b Ψ₁ φ = v.1 := by linear_combination h.2 - y * h2
    rw [h1, h2, h.1]
  refine ⟨X, inferInstance, s, inferInstance, b, b.traceDual, a, hm, fun j j' => by convert hes j j',
    fun Ψ₁ Ψ₂ c => ⟨front Ψ₁ Ψ₂ c, listed_labels hF a _ ?_, listed_claim hB hF a hm b _ hes _ _ (front Ψ₁ Ψ₂ c),
    fun φ hφ => acc _ φ (fun u hu => (hu (all (fun z => k' (by rw [z]; rfl)) u)).elim) ?_⟩⟩
  · exact fun _ => ⟨q, inferInstance, fun _ => lab_bind (lab_switch q _ _ _ _) fun _ => by trivial⟩
  · refine (Proto.complete_bind _ _).2 ⟨(onCells b Ψ₁ φ, onCells b Ψ₂ φ), fun γ => (Proto.complete_bind _ _).2 ?_⟩
    have := BlockRowProofs.switch_complete hm
      (firstW (Fintype.card (ZMod 2)) (finrank (ZMod 2) F) b.traceDual (Ψ₁ + γ • Ψ₂)) φ
    rw [← onCells_tot hm b _ hes, onCells_merge] at this
    exact this.mono fun _ h => ⟨hφ, h⟩

theorem entry_separates (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {e} (he : e ∈ entries) :
    ∃ (X : Type) (s : Stage F X), Listed B F e.2.lam X s e.1 e.2 ∧
      (s (.done (True, 0, 1))).RBR (fun o => ¬ o.1) ∧ ¬ (s (.done (True, 0, 0))).RBR fun o => ¬ o.1 := by
  obtain ⟨X, s, a, b⟩ := entry_exists hB hF he
  refine ⟨X, s, a, (listed_sound hB hF a (.done (True, 0, 1)) (fun _ => False) fun φ _ _ => zero_ne_one).mono
    fun o h k => (h k).elim fun _ z => z.2, not_rbr (e := ground e.2.lam 24) ?_ 
      (listed_labels hF a (.done (True, 0, 0)) trivial)
      ((b (.done (True, 0, 0)) 0 ⟨trivial, rfl⟩).mono fun _ => not_not.2)⟩
  have := (by decide +kernel : ∀ e ∈ entries, 24 < e.2.lam) e he
  rw [ground, div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) this
end FlatBlock.Proofs
