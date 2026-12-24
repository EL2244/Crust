import Vrf.Hash.Bias.Main
import Vrf.Math.Runs
import Vrf.Hash.Lottery.Statement.Turns
/-! Labels that are placed in turn. The weight of a run is the chance that fresh values complete a wanted list. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias Function
open scoped ENNReal
variable {X Y Key In Lab K B Show α : Type} [Fintype Y] [Nonempty Y] [Fintype Lab] (S : Paths X Y Key In) [IsEmpty S.Dg]
  (β : History K B → K → PMF B) (place : History K B → Lab → Option (Key × In)) (epoch : Lab → ℕ) (age : Key × In → ℕ)
/-- A label gets its place in its epoch and may lose it later. -/
structure Timed (a : ℕ) (μ : ℝ) : Prop where
  past : ∀ h l, ∀ u ∈ place h l, epoch l < h.length ∧ age u = epoch l
  kept : ∀ c h l, ∀ u ∈ place (c :: h) l, epoch l < h.length → u ∈ place h l
  inj : ∀ h l l' u, u ∈ place h l → u ∈ place h l' → l = l'
  keys : ∀ h, ∃ keys : Finset Key, keys.card ≤ a ∧ ∀ l, ∀ u ∈ place h l, u.1 ∈ keys
  hid : ∀ h k u, pr (β h k) (fun b => ∃ l, epoch l = h.length ∧ u ∈ place ((k, b) :: h) l) ≤ μ
variable (W : List (Lab × Y) → Prop)
def has (T : X → Option Y) (x : X) (y : Y) : Prop := T x = some y
def Good (h : History K B) (T : X → Option Y) (G : Lab → Y) : Prop := ∃ w, W w ∧ ∀ z ∈ w, (h.length ≤ epoch z.1 ∧ G z.1 = z.2) ∨
  ∃ a ∈ place h z.1, ∃ s, S.Opened (has T) isEmptyElim a s ∧ (T (S.keyed (a, .inr s))).getD (G z.1) = z.2
def weight (h : History K B) (T : X → Option Y) : ℝ≥0∞ :=
  if S.Clash (has T) then 1 else mean (unif (Lab → Y)) fun G => ind (Good S place epoch W h T G)
def born (x : X) : ℕ := if h : ∃ u, x = S.keyed u then age h.choose.1 else 0
def pot (δ m : ℝ≥0∞) (r : ℕ) (h : History K B) (T : X → Option Y) (D : Finset X) : ℝ≥0∞ :=
  weight S place epoch W h T + r * (δ + m) + ∑ x ∈ D, if h.length ≤ born S age x then m else 0
variable {S β place epoch age W} {γ μ : ℝ} {a N : ℕ} {h : History K B} {T : X → Option Y} {D : Finset X} {x : X}
theorem weight_le : weight S place epoch W h T ≤ 1 := by
  unfold weight; split
  · rfl
  · exact mean_le _ fun _ _ => ind_le_one _
omit [Fintype Y] [Nonempty Y] in
theorem has_update {y u v} (k : has (update T x (some y)) u v) : has T u v ∨ (u = x ∧ v = y) := by
  unfold has at *
  by_cases e : u = x
  · subst e; rw [update_self] at k; exact .inr ⟨rfl, (Option.some.inj k).symm⟩
  · rw [update_of_ne e] at k; exact .inl k
omit [IsEmpty S.Dg] in
theorem opened_new (ok : S.Ok γ) {E E' : X → Y → Prop} {δ u s y} (i : ∀ a b, E' a b → E a b ∨ (a = x ∧ b = y)) (o : S.Opened E' δ u s) :
    S.Opened E δ u s ∨ (∃ x', (x' = x ∨ ∃ y', E x' y') ∧ S.feeds x y (.inl x')) ∨ S.feeds x y (.inr u.1) := by
  by_contra c
  obtain ⟨H, U, o, p, d⟩ := o
  refine c (.inl ⟨H, U, o, fun v hv k => (i _ _ (p v hv k)).resolve_right ?_, d⟩)
  rintro ⟨rfl, rfl⟩
  rcases ok.linked _ _ _ _ o v hv k with f | ⟨x', hx', k', f⟩
  · exact c (.inr (.inr f))
  · exact c (.inr (.inl ⟨x', (i _ _ (p x' hx' k')).elim (fun e => .inr ⟨_, e⟩) fun e => .inl e.1, f⟩))
omit [IsEmpty S.Dg] in
/-- A new answer equals an earlier one, or feeds a point or a key. -/
theorem bad_rare (ok : S.Ok γ) {ι : Type} {D : Finset ι} (v : ι → Y) (p : ι → X) {ks : Finset Key} (hD : D.card + 1 ≤ N)
    (hk : ks.card ≤ a) : pr (unif Y) (fun y => (S.feeds x y (.inl x) ∨ ∃ d ∈ D, y = v d ∨ S.feeds x y (.inl (p d))) ∨
      ∃ pk ∈ ks, S.feeds x y (.inr pk)) ≤ (N + a) * (1 / Fintype.card Y + γ) := by
  have hγ := ok.rare.1
  have hy : (0 : ℝ) ≤ 1 / Fintype.card Y := by positivity
  have h1 := ok.meets D v (fun d => .inl (p d)) x
  have h2 := pr_exists ks (unif Y) (fun pk y => S.feeds x y (.inr pk)) fun _ _ => ok.rare.2 ..
  have h3 : (D.card + 1 : ℝ) ≤ N := by exact_mod_cast hD
  have h4 : (ks.card : ℝ) ≤ a := by exact_mod_cast hk
  have h5 : (0 : ℝ) ≤ a := a.cast_nonneg
  exact (pr_or ..).trans (by nlinarith)
theorem weight_plain (ok : S.Ok γ) (t : Timed β place epoch age a μ) (dom : ∀ x, T x ≠ none → x ∈ D) (hD : D.card + 1 ≤ N)
    (p : S.Plain x) : mean (unif Y) (fun y => weight S place epoch W h (update T x (some y))) ≤
      weight S place epoch W h T + .ofReal ((N + a) * (1 / Fintype.card Y + γ)) := by
  obtain ⟨ks, hk, sub⟩ := t.keys h
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let bad y := (S.feeds x y (.inl x) ∨ ∃ d ∈ D, y = (T d).getD y₀ ∨ S.feeds x y (.inl d)) ∨ ∃ pk ∈ ks, S.feeds x y (.inr pk)
  have hγ := ok.rare.1
  have rare : pr (unif Y) bad ≤ _ := bad_rare ok (fun d => (T d).getD y₀) id hD hk
  refine le_trans (mean_mono _ (g' := fun y => ind (bad y) + weight S place epoch W h T) fun y _ => ?_) ?_
  swap
  · rw [mean_add_const, add_comm]; exact add_le_add le_rfl ((pr_le_iff (by positivity)).1 rare)
  by_cases b : bad y
  · rw [ind_pos b]; exact weight_le.trans le_self_add
  by_cases c : S.Clash (has T)
  · exact weight_le.trans (by rw [weight, if_pos c]; exact le_add_self)
  have inD {d y'} (k : has T d y') : d ∈ D := dom d (by rw [k]; simp)
  have c' : ¬ S.Clash (has (update T x (some y))) := fun w => by
    obtain ⟨x', -, e⟩ := (w.mono fun _ _ _ k => has_update k).new c
    exact b (.inl (.inr ⟨x', inD e, .inl (by rw [e]; rfl)⟩))
  rw [weight, weight, if_neg c, if_neg c']
  refine le_add_left (mean_ind_mono _ fun G _ ⟨w, hw, g⟩ => ⟨w, hw, fun z hz => (g z hz).imp_right fun ⟨u, hu, s, o, v⟩ => ?_⟩)
  refine ⟨u, hu, s, ?_, by rwa [update_of_ne fun k => p ⟨_, k⟩] at v⟩
  rcases opened_new ok (fun _ _ => has_update) o with o | ⟨_, rfl | ⟨_, e⟩, f⟩ | f
  · exact o
  · exact absurd (.inl (.inl f)) b
  · exact absurd (.inl (.inr ⟨_, inD e, .inr f⟩)) b
  · exact absurd (.inr ⟨_, sub _ _ hu, f⟩) b
theorem weight_keyed (ok : S.Ok γ) (t : Timed β place epoch age a μ) {u₀} (new : T (S.keyed u₀) = none) :
    mean (unif Y) (fun y => weight S place epoch W h (update T (S.keyed u₀) (some y))) ≤ weight S place epoch W h T := by
  by_cases c : S.Clash (has T)
  · rw [weight, if_pos c]; exact mean_le _ fun _ _ => weight_le
  have back y u v (p : S.Plain u) (k : has (update T (S.keyed u₀) (some y)) u v) : has T u v :=
    (has_update k).resolve_right fun e => p ⟨_, e.1.symm⟩
  have op {y u s} (o : S.Opened (has (update T (S.keyed u₀) (some y))) isEmptyElim u s) : S.Opened (has T) isEmptyElim u s :=
    let ⟨H, U, o, p, d⟩ := o; ⟨H, U, o, fun v hv k => back y _ _ k (p v hv k), d⟩
  have c' y : ¬ S.Clash (has (update T (S.keyed u₀) (some y))) := fun w => c (w.mono (back y))
  simp only [weight, if_neg c, if_neg (c' _)]
  by_cases k : ∃ l s, u₀.1 ∈ place h l ∧ u₀.2 = .inr s ∧ S.Opened (has T) isEmptyElim u₀.1 s
  · obtain ⟨l, s₀, hl, e, o₀⟩ := k
    rw [← Vrf.Math.mean_unif_update l, mean_comm]
    refine mean_mono _ fun G _ => mean_ind_mono _ fun y _ ⟨w, hw, g⟩ => ⟨w, hw, fun z hz => ?_⟩
    by_cases e' : z.1 = l
    · rcases g z hz with ⟨f, -⟩ | ⟨u, hu, s, o, v⟩
      · have := (t.past h l _ hl).1; rw [e'] at f; omega
      obtain rfl : u = u₀.1 := Option.some.inj (hu.symm.trans (e' ▸ hl))
      obtain rfl := ok.unique (fun _ _ _ i j => Option.some.inj (i.symm.trans j)) c (op o) o₀
      have : (u₀.1, Sum.inr s) = u₀ := Prod.ext rfl e.symm
      rw [this, update_self] at v
      exact .inr ⟨_, hu, s, o₀, by rw [this, new, e', update_self]; exact v⟩
    · rw [update_of_ne e']
      refine (g z hz).imp_right fun ⟨u, hu, s, o, v⟩ => ⟨u, hu, s, op o, ?_⟩
      rwa [update_of_ne fun i => e' (t.inj h _ _ u hu (by rw [show u = u₀.1 from congrArg Prod.fst (S.keyed.injective i)]; exact hl))] at v
  · refine mean_le _ fun y _ => mean_ind_mono _ fun G _ ⟨w, hw, g⟩ => ⟨w, hw, fun z hz => (g z hz).imp_right fun ⟨u, hu, s, o, v⟩ => ?_⟩
    refine ⟨u, hu, s, op o, ?_⟩
    rwa [update_of_ne fun i => k (by cases S.keyed.injective i; exact ⟨_, s, hu, rfl, op o⟩)] at v
variable {δ m : ℝ≥0∞} {r : ℕ}
/-- A beacon moves the weight only if it places a label at a point that was hashed before. -/
theorem pot_step (t : Timed β place epoch age a μ) (hμ : 0 ≤ μ) (dom : ∀ x, T x ≠ none → x ∈ D) (k : K) :
    mean (β h k) (fun b => pot S place epoch age W δ (.ofReal μ) r ((k, b) :: h) T D) ≤ pot S place epoch age W δ (.ofReal μ) r h T D := by
  let hit x b := ∃ u, x = S.keyed u ∧ ∃ l, epoch l = h.length ∧ u.1 ∈ place ((k, b) :: h) l
  have one b : weight S place epoch W ((k, b) :: h) T ≤ ind (∃ x ∈ D, hit x b) + weight S place epoch W h T := by
    by_cases c : ∃ x ∈ D, hit x b
    · rw [ind_pos c]; exact weight_le.trans le_self_add
    unfold weight; split
    · exact le_add_self
    refine le_add_left (mean_ind_mono _ fun G _ ⟨w, hw, g⟩ => ⟨w, hw, fun z hz => ?_⟩)
    rcases g z hz with ⟨f, v⟩ | ⟨u, hu, s, o, v⟩
    · exact .inl ⟨Nat.le_of_succ_le f, v⟩
    by_cases f : epoch z.1 < h.length
    · exact .inr ⟨u, t.kept _ _ _ _ hu f, s, o, v⟩
    have := (t.past _ _ _ hu).1
    rw [List.length_cons] at this
    have n : T (S.keyed (u, .inr s)) = none := by_contra fun n => c ⟨_, dom _ n, _, rfl, z.1, by omega, hu⟩
    exact .inl ⟨by omega, by rwa [n] at v⟩
  have two x : mean (β h k) (fun b => ind (hit x b)) + (if h.length + 1 ≤ born S age x then .ofReal μ else 0) ≤
      if h.length ≤ born S age x then .ofReal μ else 0 := by
    by_cases c : ∃ b, hit x b
    · obtain ⟨b, u, rfl, l, e, hl⟩ := c
      have : born S age (S.keyed u) = h.length := by
        have w : ∃ v, S.keyed u = S.keyed v := ⟨u, rfl⟩
        rw [born, dif_pos w, ← S.keyed.injective w.choose_spec, (t.past _ _ _ hl).2, e]
      rw [this, if_neg (by omega), if_pos le_rfl, add_zero]
      exact le_trans (mean_ind_mono _ fun b _ ⟨_, i, j⟩ => by cases S.keyed.injective i; exact j) ((pr_le_iff hμ).1 (t.hid h k u.1))
    · rw [le_antisymm (mean_le _ fun b _ => (ind_neg fun i => c ⟨b, i⟩).le) zero_le, zero_add]
      split_ifs <;> first | rfl | exact zero_le | omega
  show mean _ (fun b => weight S place epoch W ((k, b) :: h) T + r * (δ + .ofReal μ) +
    ∑ x ∈ D, if h.length + 1 ≤ born S age x then .ofReal μ else 0) ≤ _ + _ + _
  rw [mean_add_const, mean_add_const]
  have := (mean_mono (β h k) fun b _ => one b).trans_eq (mean_add_const ..) |>.trans (add_le_add (mean_ind_exists_le D _ hit) le_rfl)
  refine (add_le_add (add_le_add this le_rfl) le_rfl).trans (le_trans (le_of_eq ?_)
    (add_le_add le_rfl (Finset.sum_le_sum fun x _ => two x)))
  rw [Finset.sum_add_distrib]; ring
theorem pot_ask (ok : S.Ok γ) (t : Timed β place epoch age a μ) (dom : ∀ x, T x ≠ none → x ∈ D) (hD : D.card + (r + 1) ≤ N)
    {k : Y → Program X Y Prop} (ih : ∀ y T' D', (∀ x, T' x ≠ none → x ∈ D') → D'.card + r ≤ N → T' x = some y →
      (∀ u v, T u = some v → T' u = some v) → mean (lazy (fun _ => unif Y) (k y) T') ind ≤
        pot S place epoch age W (.ofReal ((N + a) * (1 / Fintype.card Y + γ))) m r h T' D') :
    mean (lazy (fun _ => unif Y) (.ask x k) T) ind ≤
      pot S place epoch age W (.ofReal ((N + a) * (1 / Fintype.card Y + γ))) m (r + 1) h T D := by
  cases e : T x with
  | some y =>
    rw [ask_some _ e]
    refine (ih y T D dom (by omega) e fun _ _ => id).trans ?_
    unfold pot; gcongr; omega
  | none =>
    rw [ask_none _ e, Common.mean_bind]
    refine le_trans (mean_mono _ fun y _ => ih y _ (insert x D) (fun u hu => ?_)
      (by have := Finset.card_insert_le x D; omega) (update_self ..) fun u v i => ?_) ?_
    · by_cases i : u = x
      · simp [i]
      · rw [update_of_ne i] at hu; exact Finset.mem_insert_of_mem (dom u hu)
    · rwa [update_of_ne (by rintro rfl; simp [e] at i)]
    have w : mean (unif Y) (fun y => weight S place epoch W h (update T x (some y))) ≤
        weight S place epoch W h T + .ofReal ((N + a) * (1 / Fintype.card Y + γ)) := by
      by_cases p : S.Plain x
      · exact weight_plain ok t dom (by omega) p
      · obtain ⟨u, rfl⟩ := not_not.1 p
        exact (weight_keyed ok t e).trans le_self_add
    have s : (∑ z ∈ insert x D, if h.length ≤ born S age z then m else 0) ≤ m + ∑ z ∈ D, if h.length ≤ born S age z then m else 0 := by
      by_cases i : x ∈ D
      · rw [Finset.insert_eq_of_mem i]; exact le_add_self
      · rw [Finset.sum_insert i]; gcongr; split <;> simp
    simp only [pot]
    rw [mean_add_const, mean_add_const]
    exact (add_le_add (add_le_add w le_rfl) s).trans_eq (by push_cast; ring)
theorem pot_last (ok : S.Ok γ) (t : Timed β place epoch age a μ) (p : Program X Y α) (E : α → Prop) (pl : Law.Plain (fun _ => true) p r)
    (dom : ∀ x, T x ≠ none → x ∈ D) (hD : D.card + r ≤ N) (win : ∀ H v (T' : X → Option Y), (∀ u y, T u = some y → T' u = some y) →
      run H p = some v → (∀ x ∈ v.2, T' x = some (H x)) → E v.1 → ∀ G, Good S place epoch W h T' G) :
    mean (lazy (fun _ => unif Y) (E <$> p) T) ind ≤
      pot S place epoch age W (.ofReal ((N + a) * (1 / Fintype.card Y + γ))) m r h T D := by
  induction p generalizing r T D with
  | ret v =>
    show mean (.pure (E v)) ind ≤ _
    rw [mean_pure]
    by_cases e : E v
    · refine le_add_right (le_add_right ((ind_le_one _).trans ?_))
      unfold weight; split
      · rfl
      · simp [ind_pos (win (fun _ => Classical.arbitrary Y) (v, []) T (fun _ _ => id) rfl (by simp) e _)]
    · rw [ind_neg e]; exact zero_le
  | draw => cases pl
  | ask x k ih =>
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := pl.2.1; omega⟩
    refine pot_ask ok t dom hD fun y T₁ D₁ d n e up => ih y (pl.2.2 y) d n fun H v T' up' hr ag ev => ?_
    have same : ∀ z ∈ v.2, update H x y z = H z := fun z hz => by
      by_cases i : z = x
      · subst i; rw [update_self]; exact Option.some.inj ((up' _ _ e).symm.trans (ag z hz))
      · exact update_of_ne i ..
    refine win (update H x y) (v.1, x :: v.2) T' (fun u z i => up' _ _ (up _ _ i)) ?_ ?_ ev
    · rw [run, update_self, run_congr hr same]; rfl
    · exact List.forall_mem_cons.2 ⟨by rw [update_self]; exact up' _ _ e, fun z hz => by rw [same z hz]; exact ag z hz⟩
/-- The classical bound on labels that are placed in turn. -/
theorem turns_le (ok : S.Ok γ) (t : Timed β place epoch age a μ) (hμ : 0 ≤ μ) {n q : ℕ}
    {V : History K B → Show → Program X Y (List (Lab × Y))}
    (hV : ∀ h σ, S.Checks n (place h) (V h σ)) (A : Owner X Y K B Show) (hA : Law.Calls Sum.isLeft A q) :
    inTurn β (fun h σ => Holds W <$> V h σ) A ≤
      pr (unif (Lab → Y)) (Meets W) + (q + n) * ((q + n + a) * (1 / Fintype.card Y + γ) + μ) := by
  choose V' same plain backs using hV
  have all (h T D q') (hA : Law.Calls Sum.isLeft A q') (dom : ∀ x, T x ≠ none → x ∈ D) (hD : D.card + (q' + n) ≤ q + n) :
      mean (lazy (fun _ => unif Y) (A.serve (turns β) h >>= fun r => Holds W <$> V' r.2 r.1) T) ind ≤ pot S place epoch age W
        (.ofReal (((q + n : ℕ) + a) * (1 / Fintype.card Y + γ))) (.ofReal μ) (q' + n) h T D := by
    clear * - ok t hμ plain backs hA dom hD
    induction A generalizing h T D q' with
    | ret σ =>
      refine pot_last ok t (V' h σ) _ ((plain h σ).mono (by omega)) dom hD fun H v T' _ hr ag ⟨w, hw, i⟩ G => ⟨w, hw, fun z hz => ?_⟩
      obtain ⟨u, hu, s, U, m, e, o, c⟩ := backs h σ H v.1 v.2 hr z (i hz)
      exact .inr ⟨u, hu, s, ⟨H, U, o, fun x hx p => ag x (c x hx p), fun d => isEmptyElim d⟩, by rw [ag _ m]; exact e⟩
    | draw p k ih =>
      show mean (p.bind _) _ ≤ _
      rw [Common.mean_bind]; exact mean_le _ fun b hb => ih b h T D q' (hA b hb) dom hD
    | ask c k ih =>
      cases c with
      | inl x =>
        obtain ⟨q', rfl⟩ : ∃ r', q' = r' + 1 := ⟨q' - 1, by have : 1 ≤ q' := hA.1; omega⟩
        rw [Nat.add_right_comm] at hD ⊢
        exact pot_ask ok t dom hD fun y T₁ D₁ d l _ _ => ih y h T₁ D₁ q' (hA.2 y) d l
      | inr c =>
        show mean ((β h c).bind fun b => lazy _ ((k b).serve _ ((c, b) :: h) >>= _) T) _ ≤ _
        rw [Common.mean_bind]
        exact (mean_mono _ fun b _ => ih b _ T D q' (hA.2 b) dom hD).trans (pot_step t hμ dom c)
  have hc : 0 ≤ ((q + n : ℕ) + a : ℝ) * (1 / Fintype.card Y + γ) := mul_nonneg (by positivity) (add_nonneg (by positivity) ok.rare.1)
  have := all [] (fun _ => none) ∅ q hA (by simp) (by simp)
  rw [pot, Finset.sum_empty, add_zero, weight, if_neg (by simp [Paths.Clash, has]), ← ENNReal.ofReal_add hc hμ,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at this
  have le : mean (unif (Lab → Y)) (fun G => ind (Good S place epoch W [] (fun _ => none) G)) ≤
      .ofReal (pr (unif (Lab → Y)) (Meets W)) := by
    rw [ofReal_pr]
    exact mean_ind_mono _ fun G _ ⟨w, hw, g⟩ => ⟨w, hw, fun z hz => (g z hz).elim (·.2) fun ⟨u, hu, _⟩ => nomatch (t.past _ _ _ hu).1⟩
  have := this.trans (add_le_add le le_rfl)
  rw [← ENNReal.ofReal_add (pr_pos ..) (by positivity)] at this
  push_cast at this hc
  refine (pr_le_iff (add_nonneg (pr_pos ..) (by positivity))).2 (le_trans (random_le fun g => le_of_eq ?_) this)
  simp only [fixed_seq, Common.mean_bind, fixed_map, same]; rfl
end Vrf.Hash.Lottery
