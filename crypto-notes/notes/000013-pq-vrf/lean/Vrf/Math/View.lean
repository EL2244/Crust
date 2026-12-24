import Common.OracleGames.Proof.HidePlainTop
import Common.Laws
/-! # Tables drawn whole: redrawing one part, and what a run shows

A lens redraws one part of a uniform draw. A view is all that a host shows of its draw up to a state. An event that is
rare on each fibre of the view is rare at the end of each run. -/
noncomputable section
namespace Vrf.View
open Classical Common Common.Ahead
open scoped ENNReal
variable {Ω W Q α β σ τ T : Type} {R : Q → Type}

/-- One part of a draw, which may be replaced. -/
structure Lens (Ω W : Type) where
  (get : Ω → W) (put : Ω → W → Ω)
  get_put : ∀ ω w, get (put ω w) = w
  back : ∀ ω w, put (put ω w) (get ω) = ω
variable [Fintype Ω] [Nonempty Ω] [Fintype W] [Nonempty W]
theorem Lens.redraw (L : Lens Ω W) (ψ : Ω → ℝ≥0∞) :
    mean (unif Ω) ψ = mean (unif Ω) fun ω => mean (unif W) fun w => ψ (L.put ω w) := by
  have inv : Function.Involutive fun u : Ω × W => (L.put u.1 u.2, L.get u.1) := fun u => by
    simp only [L.get_put, L.back]
  have := mean_unif_equiv inv.toPerm fun u => ψ u.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa using this.symm
/-- Within F, the event E has a share μ at most. -/
def Seldom (F E : Ω → Prop) (μ : ℝ≥0∞) : Prop :=
  mean (unif Ω) (fun ω => ind (F ω ∧ E ω)) ≤ μ * mean (unif Ω) fun ω => ind (F ω)
variable {F E E' : Ω → Prop} {μ μ' : ℝ≥0∞}
theorem Lens.rare (L : Lens Ω W) (hF : ∀ ω w, F ω → F (L.put ω w))
    (hE : ∀ ω, F ω → mean (unif W) (fun w => ind (E (L.put ω w))) ≤ μ) : Seldom F E μ := by
  rw [Seldom, L.redraw, ← mean_mul]
  refine mean_mono _ fun ω _ => ?_
  by_cases h : F ω
  · simpa only [ind_pos h, mul_one, hF ω _ h, true_and] using hE ω h
  · have this (w : W) : ¬ F (L.put ω w) := fun k => h (L.back ω w ▸ hF _ (L.get ω) k)
    simp [this]
/-- The part lies in a set that the rest of the draw fixes. -/
theorem Lens.rare_of (L : Lens Ω W) (hF : ∀ ω w, F ω → F (L.put ω w)) (S : Ω → W → Prop)
    (hS : ∀ ω w, F ω → E (L.put ω w) → S ω w) (hμ : ∀ ω, F ω → mean (unif W) (fun w => ind (S ω w)) ≤ μ) : Seldom F E μ :=
  L.rare hF fun ω h => (mean_mono _ fun w _ => ind_mono (hS ω w h)).trans (hμ ω h)
theorem Seldom.mono (h : Seldom F E μ) (i : ∀ ω, F ω → E' ω → E ω) (l : μ ≤ μ') : Seldom F E' μ' :=
  (mean_mono _ fun ω _ => ind_mono fun k => ⟨k.1, i ω k.1 k.2⟩).trans (h.trans (by gcongr))
theorem Seldom.or (h : Seldom F E μ) (h' : Seldom F E' μ') : Seldom F (fun ω => E ω ∨ E' ω) (μ + μ') := by
  refine (mean_mono _ fun ω _ => (ind_mono and_or_left.1).trans (ind_or_le _ _)).trans ?_
  rw [mean_add, add_mul]; exact add_le_add h h'
theorem Seldom.never (h : ∀ ω, F ω → ¬ E ω) : Seldom F E μ :=
  (mean_le _ (c := 0) fun ω _ => (ind_neg fun k => h ω k.1 k.2).le).trans zero_le
theorem Seldom.union {ι : Type} (S : Finset ι) {E : ι → Ω → Prop} (h : ∀ i ∈ S, Seldom F (E i) μ) :
    Seldom F (fun ω => ∃ i ∈ S, E i ω) (S.card * μ) := by
  induction S using Finset.induction_on with
  | empty => exact .never (by simp)
  | insert a S ha ih =>
    refine ((h a (by simp)).or (ih fun i hi => h i (by simp [hi]))).mono (fun ω _ k => by simpa using k) ?_
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, add_comm]
/-- At most one index can occur within F. -/
theorem Seldom.one {ι : Type} {E : ι → Ω → Prop} (h : ∀ i, Seldom F (E i) μ)
    (u : ∀ i j ω ω', F ω → F ω' → E i ω → E j ω' → i = j) : Seldom F (fun ω => ∃ i, E i ω) μ := by
  by_cases k : ∃ i ω, F ω ∧ E i ω
  · obtain ⟨i, ω, a, b⟩ := k
    exact (h i).mono (fun ω' a' ⟨j, b'⟩ => u j i ω' ω a' a b' b ▸ b') le_rfl
  · exact .never fun ω a ⟨i, b⟩ => k ⟨i, ω, a, b⟩
theorem Seldom.all (h : Seldom (fun _ => True) E μ) : mean (unif Ω) (fun ω => ind (E ω)) ≤ μ := by simpa [Seldom] using h

/-- The entries of a table at points that the rest of the draw names. -/
def Lens.table {X Y J Z : Type} (pt : (X → Y) × Z → J → X) (inj : ∀ ω, Function.Injective (pt ω))
    (same : ∀ ω w, pt (Function.extend (pt ω) w ω.1, ω.2) = pt ω) : Lens ((X → Y) × Z) (J → Y) where
  get ω j := ω.1 (pt ω j)
  put ω w := (Function.extend (pt ω) w ω.1, ω.2)
  get_put ω w := funext fun j => by rw [same]; exact (inj ω).extend_apply ..
  back ω w := Prod.ext (funext fun x => by
    dsimp only; rw [same]
    by_cases h : ∃ j, pt ω j = x
    · obtain ⟨j, rfl⟩ := h; exact (inj ω).extend_apply ..
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]) rfl
theorem Seldom.within {C : Ω → Prop} (h : Seldom (fun ω => F ω ∧ C ω) E μ) : Seldom F (fun ω => C ω ∧ E ω) μ := by
  simp only [Seldom, and_assoc] at *
  exact h.trans (mul_le_mul_right (mean_mono _ fun _ _ => ind_mono And.left) _)
theorem mean_point (a : W) : mean (unif W) (fun w => ind (w = a)) = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  rw [mean_ind_eq, PMF.uniformOfFintype_apply]
/-- The birthday bound. -/
theorem birthday {ι : Type} [Fintype ι] [DecidableEq ι] :
    mean (unif (ι → W)) (fun v => ind (¬ Function.Injective v)) ≤ (Fintype.card ι : ℝ≥0∞) ^ 2 / 2 * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  let k := Fintype.equivFin ι
  let P := Finset.univ.filter fun u : ι × ι => k u.1 < k u.2
  have one (u) (hu : u ∈ P) : Seldom (fun _ => True) (fun v : ι → W => v u.1 = v u.2) (Fintype.card W : ℝ≥0∞)⁻¹ := by
    have ne : u.2 ≠ u.1 := fun h => by simp [P, h] at hu
    exact Lens.rare_of ⟨fun v => v u.1, fun v w => Function.update v u.1 w, by simp, by simp⟩ (fun _ _ _ => trivial)
      (fun v w => w = v u.2) (fun v w _ h => by simpa [ne] using h) fun _ _ => (mean_point _).le
  have two : 2 * P.card ≤ Fintype.card ι ^ 2 := by
    have d : Disjoint P (P.map (Equiv.prodComm ι ι).toEmbedding) := Finset.disjoint_left.2 fun u a b => by
      simp only [P, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and] at a b; exact a.asymm b
    have := Finset.card_le_univ (P.disjUnion _ d)
    rwa [Finset.card_disjUnion, Finset.card_map, Fintype.card_prod, ← two_mul, ← sq] at this
  refine ((Seldom.union P one).mono (fun v _ h => ?_) ?_).all
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 h
    rcases lt_or_gt_of_ne (k.injective.ne ne) with l | l
    exacts [⟨(i, j), by simp [P, l], e⟩, ⟨(j, i), by simp [P, l], e.symm⟩]
  · gcongr
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]; exact_mod_cast two
/-- An injection of the good draws into as many draws. -/
theorem mean_inj (f : Ω → Ω) (G : Ω → Prop) (inj : ∀ ω ω', G ω → G ω' → f ω = f ω' → ω = ω') (ψ : Ω → ℝ≥0∞) :
    mean (unif Ω) (fun ω => ind (G ω) * ψ (f ω)) ≤ mean (unif Ω) ψ := by
  simp only [mean, tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum, ind, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_image (s := Finset.univ.filter G) (g := f) (f := ψ) fun a ha b hb =>
    inj a b (by simpa using ha) (by simpa using hb)]
  gcongr; exact Finset.subset_univ _

/-- A bound on each fibre of key within C is a bound on C. -/
theorem fibres (C : Ω → Prop) (key : Ω → T) (f : Ω → ℝ≥0∞)
    (h : ∀ ω₁, C ω₁ → mean (unif Ω) (fun ω => ind (C ω ∧ key ω = key ω₁) * f ω) ≤
      μ * mean (unif Ω) fun ω => ind (C ω ∧ key ω = key ω₁)) :
    mean (unif Ω) (fun ω => ind (C ω) * f ω) ≤ μ * mean (unif Ω) fun ω => ind (C ω) := by
  have split (ω) : ind (C ω) = ∑ t ∈ Finset.univ.image key, ind (C ω ∧ key ω = t) := by
    rw [Finset.sum_eq_single (key ω) (fun t _ ht => ind_neg fun k => ht k.2.symm) (by simp)]; simp
  simp only [split, Finset.sum_mul, mean_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases k : ∃ ω₁, C ω₁ ∧ key ω₁ = t
  · obtain ⟨ω₁, a, rfl⟩ := k; exact h ω₁ a
  · exact (mean_le _ (c := 0) fun ω _ => by rw [ind_neg fun e => k ⟨ω, e⟩, zero_mul]).trans zero_le

/-- The host h shows no more of its draw than view, on the states that meet Inv. -/
structure Views (h : Ω → (x : Q) → σ → R x × σ) (view : σ → Ω → T) (Inv : σ → Ω → Prop) : Prop where
  keeps : ∀ ω x s, Inv s ω → Inv (h ω x s).2 ω
  same : ∀ s ω ω', Inv s ω → view s ω' = view s ω → Inv s ω'
  step : ∀ ω ω' x s, Inv s ω → view (h ω x s).2 ω' = view (h ω x s).2 ω → h ω' x s = h ω x s ∧ view s ω' = view s ω
theorem val_draw (g : (x : Q) → σ → R x × σ) (y : α → σ → ℝ≥0∞) (p : PMF β) (k : β → Prog Q R α) (s : σ) :
    val g y (.draw p k) s = mean p fun b => val g y (k b) s := rfl
variable {h : Ω → (x : Q) → σ → R x × σ} {view : σ → Ω → T} {Inv : σ → Ω → Prop}
theorem Views.bound (V : Views h view Inv) {E : α → σ → Ω → Prop}
    (hE : ∀ a s ω₀, Inv s ω₀ → Seldom (view s · = view s ω₀) (E a s) μ) (p : Prog Q R α) (s : σ) (ω₀ : Ω) (i : Inv s ω₀) :
    mean (unif Ω) (fun ω => ind (view s ω = view s ω₀) * val (h ω) (fun a t => ind (E a t ω)) p s) ≤
      μ * mean (unif Ω) fun ω => ind (view s ω = view s ω₀) := by
  induction p generalizing s ω₀ with
  | ret a => have := hE a s ω₀ i; simp only [Seldom, ind_and] at this; exact this
  | draw p k ih =>
    refine le_of_eq_of_le ?_ (mean_le p fun b _ => ih b s ω₀ i)
    rw [mean_comm]; simp only [val_draw, mean_mul]
  | ask x k ih =>
    refine fibres _ (fun ω => ((h ω x s).2, view (h ω x s).2 ω)) _ fun ω₁ c => ?_
    have i₁ := V.same _ _ _ i c
    have e (ω) : (view s ω = view s ω₀ ∧ ((h ω x s).2, view (h ω x s).2 ω) = ((h ω₁ x s).2, view (h ω₁ x s).2 ω₁)) ↔
        view (h ω₁ x s).2 ω = view (h ω₁ x s).2 ω₁ := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · obtain ⟨a, b⟩ := Prod.ext_iff.1 k.2; dsimp only at a b; rwa [a] at b
      · obtain ⟨a, b⟩ := V.step _ _ _ _ i₁ k; exact ⟨b.trans c, by rw [a, k]⟩
    simp only [e]
    refine le_of_eq_of_le (mean_congr _ fun ω _ => ?_) (ih (h ω₁ x s).1 _ ω₁ (V.keeps _ _ _ i₁))
    by_cases k : view (h ω₁ x s).2 ω = view (h ω₁ x s).2 ω₁
    · rw [val_ask, (V.step _ _ _ _ i₁ k).1]
    · simp only [ind_neg k, zero_mul]
/-- The same from the start, for a program whose input the view fixes. -/
theorem Views.run {I : Type} (V : Views h view Inv) {E : α → σ → Ω → Prop} (pub : Ω → I) (s : σ) (i : ∀ ω, Inv s ω)
    (hp : ∀ ω ω', view s ω' = view s ω → pub ω' = pub ω)
    (hE : ∀ a s ω₀, Inv s ω₀ → Seldom (view s · = view s ω₀) (E a s) μ) (A : I → Prog Q R α) :
    mean (unif Ω) (fun ω => val (h ω) (fun a t => ind (E a t ω)) (A (pub ω)) s) ≤ μ := by
  have := fibres (μ := μ) (fun _ => True) (view s) (fun ω => val (h ω) (fun a t => ind (E a t ω)) (A (pub ω)) s) fun ω₁ _ => by
    simp only [true_and]
    refine le_of_eq_of_le (mean_congr _ fun ω _ => ?_) (V.bound hE (A (pub ω₁)) s ω₁ (i _))
    by_cases k : view s ω = view s ω₁
    · rw [hp _ _ k]
    · simp only [ind_neg k, zero_mul]
  simpa using this

omit [Fintype Ω] [Nonempty Ω] [Fintype W] [Nonempty W]
/-- Two hosts in step, until the first pay is at its top. -/
theorem val_le {g : (x : Q) → σ → R x × σ} {g' : (x : Q) → τ → R x × τ} {y : α → σ → ℝ≥0∞} {y' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (fin : ∀ a s t, Rel s t → y a s ≤ y' a t)
    (step : ∀ x s t, Rel s t → (g x s).1 = (g' x t).1 ∧ Rel (g x s).2 (g' x t).2) (p : Prog Q R α) (s t) (r : Rel s t) :
    val g y p s ≤ val g' y' p t := by
  induction p generalizing s t with
  | ret a => exact fin a s t r
  | draw p k ih => exact mean_mono _ fun b _ => ih b s t r
  | ask x k ih => rw [val_ask, val_ask, (step x s t r).1]; exact ih _ _ _ (step x s t r).2
theorem val_eq {g : (x : Q) → σ → R x × σ} {g' : (x : Q) → τ → R x × τ} {y : α → σ → ℝ≥0∞} {y' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (fin : ∀ a s t, Rel s t → y a s = y' a t)
    (step : ∀ x s t, Rel s t → (g x s).1 = (g' x t).1 ∧ Rel (g x s).2 (g' x t).2) (p : Prog Q R α) (s t) (r : Rel s t) :
    val g y p s = val g' y' p t :=
  (val_le Rel (fun a s t r => (fin a s t r).le) step p s t r).antisymm (val_le (fun t s => Rel s t)
    (fun a t s r => (fin a s t r).ge) (fun x t s r => ⟨(step x s t r).1.symm, (step x s t r).2⟩) p t s r)
theorem val_add (g : (x : Q) → σ → R x × σ) (y y' : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val g (fun a t => y a t + y' a t) p s = val g y p s + val g y' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [val_draw, ih, mean_add]
  | ask x k ih => simp only [val_ask, ih]
theorem val_const (g : (x : Q) → σ → R x × σ) (c : ℝ≥0∞) (p : Prog Q R α) (s : σ) : val g (fun _ _ => c) p s = c := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [val_draw, ih, mean_const]
  | ask x k ih => simp only [val_ask, ih]
theorem val_le_one (g : (x : Q) → σ → R x × σ) {y : α → σ → ℝ≥0∞} (hy : ∀ a s, y a s ≤ 1) (p : Prog Q R α) (s : σ) :
    val g y p s ≤ 1 :=
  (val_le (· = ·) (fun a s _ _ => hy a s) (fun _ _ _ e => e ▸ ⟨rfl, rfl⟩) p s s rfl).trans (val_const g 1 p s).le
theorem val_most (g : (x : Q) → σ → R x × σ) {y : α → σ → ℝ≥0∞} {c : ℝ≥0∞} (hy : ∀ a s, y a s ≤ c) (p : Prog Q R α) (s : σ) :
    val g y p s ≤ c :=
  (val_le (· = ·) (fun a s _ _ => hy a s) (fun _ _ _ e => e ▸ ⟨rfl, rfl⟩) p s s rfl).trans (val_const g c p s).le
/-- Two hosts that agree until the first one's state is bad. -/
theorem val_until {g : (x : Q) → σ → R x × σ} {g' : (x : Q) → τ → R x × τ} {y : α → σ → ℝ≥0∞} {y' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (Bad : σ → Prop) (stays : ∀ x s, Bad s → Bad (g x s).2) (hy : ∀ a s, y a s ≤ 1) (hy' : ∀ a s, y' a s ≤ 1)
    (step : ∀ x s t, Rel s t → Bad (g x s).2 ∨ (g x s).1 = (g' x t).1 ∧ Rel (g x s).2 (g' x t).2) (p : Prog Q R α) (s t) (r : Rel s t) :
    ((∀ a s t, Rel s t → y a s ≤ y' a t) → val g y p s ≤ val g' y' p t + val g (fun _ s => ind (Bad s)) p s) ∧
    ((∀ a s t, Rel s t → y' a t ≤ y a s + ind (Bad s)) → val g' y' p t ≤ val g (fun a s => y a s + ind (Bad s)) p s) := by
  have sure (p : Prog Q R α) (s) (b : Bad s) : 1 ≤ val g (fun _ s => ind (Bad s)) p s :=
    (val_const g 1 p s).ge.trans (val_le (fun s t => s = t ∧ Bad s) (fun _ _ _ e => (ind_pos (e.1 ▸ e.2)).ge)
      (fun x s _ e => e.1 ▸ ⟨rfl, rfl, stays x s e.2⟩) p s s ⟨rfl, b⟩)
  induction p generalizing s t with
  | ret a => exact ⟨fun f => (f a s t r).trans le_self_add, fun f => f a s t r⟩
  | draw p k ih =>
    simp only [val_draw, ← mean_add]
    exact ⟨fun f => mean_mono _ fun b _ => (ih b s t r).1 f, fun f => mean_mono _ fun b _ => (ih b s t r).2 f⟩
  | ask x k ih =>
    simp only [val_ask]
    rcases step x s t r with b | ⟨e, r'⟩
    · exact ⟨fun _ => (val_le_one _ hy ..).trans ((sure _ _ b).trans le_add_self),
        fun _ => (val_le_one _ hy' ..).trans ((sure _ _ b).trans (val_add .. ▸ le_add_self))⟩
    · rw [← e]; exact ih _ _ _ r'
/-- A count in the state that rises by one at marked calls alone. -/
theorem val_count {g : (x : Q) → σ → R x × σ} (y : α → σ → ℝ≥0∞) {o : Q → Bool} (len : σ → ℕ)
    (hl : ∀ x s, len (g x s).2 ≤ len s + (o x).toNat) {p : Prog Q R α} {n N : ℕ} (hp : Law.Calls o p n) (s : σ) (hs : len s + n ≤ N) :
    val g y p s = val g (fun a t => ind (len t ≤ N) * y a t) p s := by
  induction p generalizing s n with
  | ret a => show y a s = ind _ * y a s; rw [ind_pos (by omega), one_mul]
  | draw p k ih => exact mean_congr _ fun b hb => ih b (hp b hb) s hs
  | ask x k ih =>
    rw [val_ask, val_ask]
    exact ih _ (hp.2 _) _ (by have := hl x s; have := hp.1; omega)
theorem val_law (g : (x : Q) → σ → R x × σ) (y : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val g y p s = mean (lawWith (fun x s => PMF.pure (g x s)) p s) fun r => y r.1 r.2 := by
  induction p generalizing s with
  | ret a => exact (mean_pure (a, s) fun r => y r.1 r.2).symm
  | draw p k ih => simp only [val_draw, lawWith, mean_bind, ih]
  | ask x k ih => simp only [val_ask, lawWith, mean_bind, mean_pure, ih]
/-- A game's code at a fixed table. -/
theorem fixed_serve {Z : Type} {V : Z → Type} (u : (z : Z) → V z) {c : (x : Q) → σ → Prog Z V (R x × σ)}
    {g : (x : Q) → σ → R x × σ} (hc : ∀ x s, fixed u (c x s) = .pure (g x s)) (K : α × σ → Prog Z V β) (φ : β → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) : mean (fixed u ((p.serve c s).bind K)) φ = val g (fun a t => mean (fixed u (K (a, t))) φ) p s := by
  have bind {γ δ : Type} (p : Prog Z V γ) (f : γ → Prog Z V δ) : fixed u (p.bind f) = (fixed u p).bind fun a => fixed u (f a) := by
    induction p with
    | ret a => simp [Prog.bind, fixed]
    | draw p k ih => simp [Prog.bind, fixed, ih, PMF.bind_bind]
    | ask x k ih => simp [Prog.bind, fixed, ih]
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, Prog.bind, fixed, mean_bind, ih, val_draw]
  | ask x k ih => rw [Prog.serve, Law.bind_assoc, bind, hc, PMF.pure_bind, ih, val_ask]
end Vrf.View
