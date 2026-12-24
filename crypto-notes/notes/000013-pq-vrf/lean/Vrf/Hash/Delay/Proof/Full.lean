import Vrf.Hash.Delay.Proof.Values
/-! # The real game is the game in which all points are programmed, unless values coincide -/
noncomputable section
namespace Vrf.Hash.Delay.Family
open Classical Common Quantum.Textbook Function
open scoped ENNReal
variable {X ι κ Y α : Type} (F : Family X ι κ Y)

/-- Where the answer at a point comes from. -/
def route (w : ι → Y) (x : X) : Y ⊕ X ⊕ κ :=
  if h : ∃ n, F.Live n ∧ F.point n w = x then h.choose.elim (fun i => .inl (w i)) fun k => .inr (.inr k) else .inr (.inl x)
def readAll (w : ι → Y) (x : X) : Program (X ⊕ κ) Y Y := (F.route w x).elim pure call
/-- All points are programmed where the values meet c. -/
def full (c : (ι → Y) → Prop) (w : ι → Y) : Call X ι κ → Set ι → Program (X ⊕ κ) Y (Y × Set ι)
  | .ask x, S => (·, S) <$> if c w then F.readAll w x else F.read w S x
  | .show i, S => pure (w i, insert i S)
  | .tip k, S => (·, S) <$> call (.inr k)
theorem route_inj (w : ι → Y) (x x' z) (h : F.route w x = .inr z) (h' : F.route w x' = .inr z) : x = x' := by
  have one (x) (h : F.route w x = .inr z) : x = z.elim id fun k => F.point (.inr k) w := by
    unfold route at h
    split_ifs at h with c
    · have sp := c.choose_spec
      generalize c.choose = n at sp h
      cases n <;> cases h; exact sp.2.symm
    · cases h; rfl
  exact (one x h).trans (one x' h').symm
theorem readAll_eq (w : ι → Y) (S x) (h : ¬ ∃ n, F.Live n ∧ ¬ F.Open S n ∧ F.point n w = x) : F.readAll w x = F.read w S x := by
  have e : (fun n => F.Live n ∧ F.point n w = x) = fun n => F.Live n ∧ F.Open S n ∧ F.point n w = x :=
    funext fun n => propext ⟨fun a => ⟨a.1, not_not.1 fun b => h ⟨n, a.1, b, a.2⟩, a.2⟩, fun a => ⟨a.1, a.2.2⟩⟩
  unfold readAll route read
  by_cases c : ∃ n, F.Live n ∧ F.point n w = x
  · have c' : ∃ n, F.Live n ∧ F.Open S n ∧ F.point n w = x := e ▸ c
    have : c.choose = c'.choose := by congr 1
    rw [dif_pos c, dif_pos c', ← this]; cases c.choose <;> rfl
  · rw [dif_neg c, dif_neg (e ▸ c)]; rfl
variable [Fintype ι] [Fintype Y] [Nonempty Y]
/-- The game with these answers. -/
def mixed (c : (ι → Y) → Prop) (p : Program (Call X ι κ) Y α) : PMF (End ι Y α) := random do
  let w ← sample (unif (ι → Y)); (fun r => (r.1, r.2, w)) <$> p.serve (F.full c w) ∅
theorem mean_mixed (c) (p : Program (Call X ι κ) Y α) (φ : End ι Y α → ℝ≥0∞) : mean (F.mixed c p) φ =
    mean (unif (ι → Y)) fun w => mean (lazy (fun _ => unif Y) (p.serve (F.full c w) ∅) fun _ => none) fun r => φ (r.1, r.2, w) := by
  show mean ((unif (ι → Y)).bind fun w => lazy _ (_ <$> _) _) φ = _
  simp only [mean_bind, lazy_map, mean_map]
variable {F} {ε δ : ℝ}
theorem route_at (ok : F.Ok ε δ) {w} (g : F.good w) {n} (l : F.Live n) :
    F.route w (F.point n w) = n.elim (fun i => .inl (w i)) fun k => .inr (.inr k) := by
  have c : ∃ m, F.Live m ∧ F.point m w = F.point n w := ⟨n, l, rfl⟩
  rw [route, dif_pos c, ok.apart w _ n g c.choose_spec.1 l c.choose_spec.2]
theorem lazy_good (ok : F.Ok ε δ) {c : (ι → Y) → Prop} {w} (g : F.good w) (hc : c w) (p : Program (Call X ι κ) Y α) :
    lazy (fun _ => unif Y) (p.serve (F.answer w) ∅) (F.put w F.order fun _ => none) =
      lazy (fun _ => unif Y) (p.serve (F.full c w) ∅) fun _ => none := by
  have inj : ∀ i ∈ F.order, ∀ j ∈ F.order, F.point (.inl i) w = F.point (.inl j) w → i = j := fun i hi j hj e =>
    Sum.inl.inj (ok.apart w _ _ g (F.mem_order.1 hi) (F.mem_order.1 hj) e)
  rw [lazy_route (F.route w) (F.route_inj w) _ _ (fun _ => none) fun x => ?_, Hop.via_serve]
  · congr 2; funext a S
    cases a with
    | ask x => rw [full, if_pos hc]; exact Hop.via_map ..  |>.trans (congrArg _ (bind_ret _))
    | «show» i => rfl
    | tip k =>
      refine (Hop.via_map ..).trans (congrArg _ ((bind_ret _).trans ?_))
      beta_reduce; rw [route_at ok g (n := .inr k) trivial]; rfl
  · by_cases a : ∃ i ∈ F.order, F.point (.inl i) w = x
    · obtain ⟨i, hi, rfl⟩ := a
      rw [F.put_on w inj hi, route_at ok g (n := .inl i) (F.mem_order.1 hi)]; rfl
    · rw [F.put_off w fun i hi e => a ⟨i, hi, e⟩, route]
      split_ifs with b
      · have sp := b.choose_spec
        generalize b.choose = n at sp
        cases n
        exacts [(a ⟨_, F.mem_order.2 sp.1, sp.2⟩).elim, rfl]
      · rfl
theorem le_real (ok : F.Ok ε δ) (p : Program (Call X ι κ) Y α) (E : End ι Y α → Prop) :
    mean (F.mixed F.good p) (fun r => Common.ind (E r ∧ F.good r.2.2)) ≤ mean (F.real p) fun r => Common.ind (E r) := by
  have := F.le_fold (topo ok) (fun y => mean (lazy (fun _ => unif Y) (p.serve (F.answer y.1) ∅) y.2) fun r => Common.ind (E (r.1, r.2, y.1)))
    (fun _ _ => none) (fun _ => True) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  refine le_trans ?_ (this.trans (le_of_eq ?_))
  · rw [mean_mixed]
    refine mean_mono _ fun w _ => ?_
    by_cases g : F.good w
    · rw [ind_pos ⟨trivial, F.new_of w (topo ok) (fun i hi j hj e =>
        Sum.inl.inj (ok.apart w _ _ g (F.mem_order.1 hi) (F.mem_order.1 hj) e)) fun _ _ => rfl⟩, one_mul, lazy_good ok g g]
      exact mean_ind_mono _ fun _ _ a => a.1
    · exact (mean_le _ fun _ _ => (ind_neg fun a => g a.2).le).trans zero_le
  · show _ = mean ((unif (ι → Y)).bind fun s => lazy _ (F.fold F.order s >>= _) _) _
    simp only [ind_pos trivial, one_mul, mean_bind, lazy_bind, lazy_map, mean_map]
theorem bad_mixed (ok : F.Ok ε δ) (c) (p : Program (Call X ι κ) Y α) :
    mean (F.mixed c p) (fun r => Common.ind (¬ F.good r.2.2)) ≤ .ofReal ε := by
  rw [mean_mixed]; simp only [mean_const]; exact mean_le_of_pr ok.rare
theorem near_half (ok : F.Ok ε δ) (p : Program (Call X ι κ) Y α) (E : End ι Y α → Prop) :
    pr (F.mixed F.good p) E ≤ pr (F.real p) E + ε := by
  rw [pr_mean, pr_mean]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) (ENNReal.toReal_nonneg.trans ok.rare) (le_trans ?_
    (add_le_add (le_real ok p E) (bad_mixed ok F.good p)))
  rw [← mean_add]
  exact mean_mono _ fun r _ => (ind_mono fun a => (Classical.em _).imp_left (⟨a, ·⟩)).trans (ind_or_le ..)
theorem pr_not (p : PMF α) (E : α → Prop) : pr p (¬ E ·) = 1 - pr p E := by
  have := congrArg ENNReal.toReal (mean_ind_add_not p E)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← pr_mean, ← pr_mean, ENNReal.toReal_one] at this
  linarith
theorem near (ok : F.Ok ε δ) (p : Program (Call X ι κ) Y α) (E : End ι Y α → Prop) :
    |pr (F.real p) E - pr (F.mixed F.good p) E| ≤ ε := by
  have a := near_half ok p E; have b := near_half ok p (¬ E ·)
  rw [pr_not, pr_not] at b
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
/-- The game matters only where the event can hold. -/
theorem mixed_on {c c' : (ι → Y) → Prop} (p : Program (Call X ι κ) Y α) {E : End ι Y α → Prop} (h : ∀ r, E r → (c r.2.2 ↔ c' r.2.2)) :
    pr (F.mixed c p) E = pr (F.mixed c' p) E := by
  rw [pr_mean, pr_mean, mean_mixed, mean_mixed]
  refine congrArg _ (mean_congr _ fun w _ => ?_)
  by_cases a : c w ↔ c' w
  · rw [show F.full c w = F.full c' w from funext fun x => funext fun S => by cases x <;> simp only [full, a]]
  · simp only [fun (r : α × Set ι) => ind_neg fun e : E (r.1, r.2, w) => a (h _ e), mean_const]
end Vrf.Hash.Delay.Family
