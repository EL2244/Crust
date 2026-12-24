import Vrf.Transparency.Statement.Hidden
import Vrf.Transparency.Proof.Random
/-! # The steps over the hidden entries

The points are a random oracle beside any host, and a late label that is asked for once is a fresh uniform value. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}

abbrev BQ (X S F Sh C P Sd Z : Type) [Field F] (N : ℕ) := Transparency.Back (All X S F C P Sd Z) (Arg X S F Sd) (Says S F Sh) N
abbrev BR (X Key S F Sh C P Sd : Type) [Field F] (V : Z → Type) (N : ℕ) : BQ X S F Sh C P Sd Z N → Type :=
  Transparency.Back.Reply (All.Ans X S F C P Sd V) F Key (Pub S F) P
abbrev Pts (S F : Type) := Tab fun _ : Pk S F × F => Fin 4 → F
/-- A query to the points of a label. -/
@[match_pattern] abbrev pt (z : Pk S F × F) : BQ X S F Sh C P Sd Z N := .pass (.inl (.inl (.inr (.inl z))))
/-- The arguments whose late labels are asked for once. -/
def once (hidden : X → Prop) : Arg X S F Sd → Prop | .name x => hidden x | _ => True
def Other (q : BQ X S F Sh C P Sd Z N) : Prop := (∀ z, q ≠ pt z) ∧ ∀ j a, q ≠ .label j true a
theorem cases_back {M : BQ X S F Sh C P Sd Z N → Prop} (q : BQ X S F Sh C P Sd Z N) (h₁ : ∀ z, M (pt z)) (h₂ : ∀ j a, M (.label j true a)) (h₃ : ∀ q, Other q → M q) :
    M q := by
  by_cases e : Other q
  · exact h₃ q e
  · simp only [Other, not_and_or, not_forall, not_not] at e
    rcases e with ⟨z, rfl⟩ | ⟨j, a, rfl⟩; exacts [h₁ z, h₂ j a]
variable (hidden : X → Prop) (h : Host (BR X Key S F Sh C P Sd V N) ρ) (c : Cipher Key F Sh)
abbrev νp (F : Type) [Fintype F] [Zero F] {S : Type} : (z : Pk S F × F) → PMF ((fun _ => Fin 4 → F) z) := fun _ => unif (Fin 4 → F)
def W : (q : BQ X S F Sh C P Sd Z N) → ρ × Pts S F → PMF (BR X Key S F Sh C P Sd V N q × ρ × Pts S F)
  | pt z, u => (ro (νp F) z u.2).map fun r => (r.1, u.1, r.2)
  | .label j true a, u =>
    if once hidden a then (unif F).map (·, u) else (h (.label j true a) u.1).map fun r => (r.1, r.2, u.2)
  | q, u => (h q u.1).map fun r => (r.1, r.2, u.2)
theorem W_other {q : BQ X S F Sh C P Sd Z N} (o : Other q) (u) : W hidden h q u = (h q u.1).map fun r => (r.1, r.2, u.2) := by
  rcases q with ((((_ | z | _) | _) | _) | _ | ⟨j, _ | _, a⟩ | _ | _) <;> first | rfl | exact (o.1 _ rfl).elim | exact (o.2 _ _ rfl).elim
theorem W_pt (z u) : W hidden h (pt z) u = (ro (νp F) z u.2).map fun r => (r.1, u.1, r.2) := rfl
theorem W_once (j) {a} (o : once hidden a) (u) : W hidden h (.label j true a) u = (unif F).map (·, u) := if_pos o
/-- A call that leaves the points alone. -/
theorem W_free {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) : ∃ g : ρ → PMF (BR X Key S F Sh C P Sd V N q × ρ), ∀ u, W hidden h q u = (g u.1).map fun r => (r.1, r.2, u.2) := by
  induction q using cases_back with
  | h₁ z => exact (o z rfl).elim
  | h₂ j a =>
    by_cases e : once hidden a
    · exact ⟨fun s => (unif F).map (·, s), fun u => by rw [W_once _ _ _ e, PMF.map_comp]; rfl⟩
    · exact ⟨_, fun u => if_neg e⟩
  | h₃ q o' => exact ⟨_, W_other hidden h o'⟩
theorem mean_points (p y u) (ψ : _ → ℝ≥0∞) : mean (lawWith (W hidden h) (points p y : Below X Key S F Sh C P Sd V N _) u) ψ =
    mean (ro (νp F) (p, y) u.2) fun r => ψ (r.1, u.1, r.2) := by
  rw [points, lawWith_call]; exact mean_map ..
theorem mean_first (p y u) (ψ : _ → ℝ≥0∞) : mean (lawWith (W hidden h) (firstPoint p y : Below X Key S F Sh C P Sd V N _) u) ψ =
    mean (h (.pass (.inl (.inr (.entry p y)))) u.1) fun r => ψ (r.1.elim id id, r.2, u.2) := by
  rw [firstPoint, mean_lawWith_map, lawWith_call, W_other _ _ (by simp [Other]), mean_map]
/-- The sealing does not read the table of points. -/
theorem sealAt_free (j late p y v) : ∃ g : ρ → PMF (_ × ρ), ∀ u (ψ : _ → ℝ≥0∞),
    mean (lawWith (W hidden h) (sealAt c j late p y v : Below X Key S F Sh C P Sd V N _) u) ψ = mean (g u.1) fun r => ψ (r.1, r.2, u.2) := by
  obtain ⟨g, e⟩ := W_free hidden h (q := .label j late (.entry p y)) (by simp)
  refine ⟨fun s => (h (.pass (.inl (.inr (.entry p y)))) s).bind fun r => (g r.2).map fun z =>
    ((c.cut z.1, Fin.cons (r.1.elim id id) v, fun i => c.E (c.cut z.1) (v i)), z.2), fun u ψ => ?_⟩
  simp only [sealAt, mean_lawWith_seq, mean_first, lawWith_call, e, mean_map, mean_bind, mean_lawWith_pure]

/-- The key of a late hidden entry is left out. -/
def blind (late hid : Bool) (r : Key × β) : Key × β := (if late ∧ hid then c.cut 0 else r.1, r.2)
def wipe : (x : Mid X S F Sh C P Sd Z N) → Server X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x)
  | .inl q => call (Sum.inl q)
  | .inr x => blind c x.2.1 x.2.2.1 <$> call (Sum.inr x)
/-- The values under a fresh key. -/
def keyed (v : Fin 4 → F) : PMF (Fin 4 → F) := (unif F).map fun z i => c.E (c.cut z) (v i)
def rand (κ : (Fin 4 → F) → PMF (Fin 4 → F)) (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Key × (Fin 5 → F) × (Fin 4 → F)) := do
  let h ← points p y; let h₀ ← firstPoint p y; let v ← sample (κ h); pure (c.cut 0, Fin.cons h₀ h, v)
def New (late hid : Bool) (z : Pk S F × F) (l : List (Pk S F × F)) : Prop := late ∧ hid ∧ z ∉ l
/-- The values of the counted entry number `n` are drawn from `κ n`. -/
def gen (κ : ℕ → (Fin 4 → F) → PMF (Fin 4 → F)) : (x : Mid X S F Sh C P Sd Z N) → ℕ × List (Pk S F × F) → Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x × ℕ × List (Pk S F × F))
  | .inl (pt z), s => (·, s.1, z :: s.2) <$> points z.1 z.2
  | .inl q, s => (·, s) <$> call q
  | .inr (j, late, hid, p, y), s => (·, if New late hid (p, y) s.2 then s.1 + 1 else s.1, (p, y) :: s.2) <$>
    if New late hid (p, y) s.2 then rand c (κ s.1) p y else blind c late hid <$> (points p y >>= sealAt c j late p y)
theorem gen_other (κ) {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) (s) : gen (Key := Key) (V := V) c κ (.inl q) s = (·, s) <$> call q := by
  rcases q with ((((_ | z | _) | _) | _) | _ | _ | _ | _) <;> first | rfl | exact (o _ rfl).elim
theorem cases_mid {M : Mid X S F Sh C P Sd Z N → Prop} (x : Mid X S F Sh C P Sd Z N) (h₁ : ∀ z, M (.inl (pt z))) (h₂ : ∀ q, (∀ z, q ≠ pt z) → M (.inl q))
    (h₃ : ∀ j late hid p y, M (.inr (j, late, hid, p, y))) : M x := by
  rcases x with q | ⟨j, late, hid, p, y⟩
  · by_cases e : ∀ z, q ≠ pt z
    · exact h₂ q e
    · simp only [not_forall, not_not] at e; obtain ⟨z, rfl⟩ := e; exact h₁ z
  · exact h₃ ..
theorem mean_late (j p y v u) (ψ : _ → ℝ≥0∞) :
    mean (lawWith (W hidden h) (blind c true true <$> sealAt c j true p y v : Below X Key S F Sh C P Sd V N _) u) ψ =
    mean (h (.pass (.inl (.inr (.entry p y)))) u.1) fun r => mean (keyed c v) fun w =>
      ψ ((c.cut 0, Fin.cons (r.1.elim id id) v, w), r.2, u.2) := by
  simp only [sealAt, mean_lawWith_map, mean_lawWith_seq, mean_first, lawWith_call, W_once hidden h j (a := .entry p y) trivial,
    mean_map, mean_lawWith_pure, keyed, blind]; rfl
theorem mean_rand (κ p y u) (ψ : _ → ℝ≥0∞) : mean (lawWith (W hidden h) (rand c κ p y : Below X Key S F Sh C P Sd V N _) u) ψ =
    mean (ro (νp F) (p, y) u.2) fun t => mean (h (.pass (.inl (.inr (.entry p y)))) u.1) fun r =>
      mean (κ t.1) fun w => ψ ((c.cut 0, Fin.cons (r.1.elim id id) t.1, w), r.2, t.2) := by
  simp only [rand, mean_lawWith_seq, mean_points, mean_first, mean_lawWith_sample, mean_lawWith_pure]

variable (T : Server X Key S F Sh C P Sd V N α) (φ : α → ℝ≥0∞)
/-- With all values under fresh keys, this is the real sealing. -/
theorem sealed_gen (u) : out (W hidden h) (sealed c (T.via (wipe c))) u φ =
    out (W hidden h) (Prod.fst <$> T.serve (gen c fun _ => keyed c) (0, [])) u φ := by
  rw [sealed, via_via, out_via, out_serve]
  refine abs Prod.snd (fun _ => True) (by simp) (fun x ⟨s, u⟩ _ ψ => ?_) T φ ((0, []), u) trivial
  rw [mean_under]
  induction x using cases_mid with
  | h₁ z => simp only [wipe, gen, via_call, mean_lawWith_map, points]
  | h₂ q o => simp only [wipe, gen_other c _ o, via_call, mean_lawWith_map]
  | h₃ j late hid p y =>
    simp only [wipe, gen, via_map, via_call]
    split_ifs with e
    · obtain ⟨rfl, rfl, -⟩ := e
      simp only [map_bind, mean_lawWith_seq, mean_points, mean_late]
      rw [mean_lawWith_map, mean_rand]
    · simp only [mean_lawWith_map]

/-! ## One entry -/
def pts (w : Fin 4 → F × F) (s : Option (Pk S F × F)) (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) :=
  if s = some (p, y) then pure fun k => (w k).1 else points p y
/-- The host of the reduction, with hidden keys left out. -/
def sow (i : ℕ) (w : Fin 4 → F × F) : (x : Mid X S F Sh C P Sd Z N) → ℕ × List (Pk S F × F) × Option (Pk S F × F) →
    Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x × ℕ × List (Pk S F × F) × Option (Pk S F × F))
  | .inl (pt z), s => (·, s.1, z :: s.2.1, s.2.2) <$> pts w s.2.2 z.1 z.2
  | .inl q, s => (·, s) <$> call q
  | .inr (j, late, hid, p, y), s =>
    (·, if New late hid (p, y) s.2.1 then s.1 + 1 else s.1, (p, y) :: s.2.1,
      if New late hid (p, y) s.2.1 ∧ s.1 = i then some (p, y) else s.2.2) <$>
    if New late hid (p, y) s.2.1 ∧ s.1 < i then rand c (fun _ => unif _) p y
    else if New late hid (p, y) s.2.1 ∧ s.1 = i then
      (fun h₀ => (c.cut 0, Fin.cons h₀ fun k => (w k).1, fun k => (w k).2)) <$> firstPoint p y
    else blind c late hid <$> (pts w s.2.2 p y >>= sealAt c j late p y)
theorem plant_other (i w) {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) (s) : sow (Key := Key) (V := V) c i w (.inl q) s = (·, s) <$> call q := by
  rcases q with ((((_ | z | _) | _) | _) | _ | _ | _ | _) <;> first | rfl | exact (o _ rfl).elim
theorem planted_wipe (i w) : planted c i w (T.via (wipe c)) = Prod.fst <$> T.serve (sow c i w) (0, [], none) := by
  rw [planted, serve_via]
  congr 2; funext x s
  rcases x with (((((_ | z | _) | _) | _) | _ | _ | _ | _) | ⟨j, late, hid, p, y⟩)
  iterate 9 exact serve_call ..
  simp only [wipe, serve_map, serve_call, sow, Functor.map_map, rand, pts]
  have nw : (late ∧ hid ∧ (p, y) ∉ s.2.1) = New late hid (p, y) s.2.1 := rfl
  simp only [nw]
  by_cases e : New late hid (p, y) s.2.1
  · obtain ⟨rfl, rfl, -⟩ := id e
    simp only [e, true_and, if_true]
    split_ifs <;> simp [blind]
  · simp only [e, false_and, if_false, Functor.map_map]
def mix (i : ℕ) (κ : (Fin 4 → F) → PMF (Fin 4 → F)) (n : ℕ) : (Fin 4 → F) → PMF (Fin 4 → F) :=
  if n < i then fun _ => unif _ else if n = i then κ else keyed c
theorem ro_set {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (T : Tab V) {x z : Z} (v : V x) (e : z ≠ x) (ψ : V z → Tab V → ℝ≥0∞) :
    mean (ro ν z (Random.set T x v)) (fun r => ψ r.1 r.2) = mean (ro ν z T) fun r => ψ r.1 (Random.set r.2 x v) := by
  have e' : Random.set T x v z = T z := update_of_ne e ..
  rcases hc : T z with _ | v
  · rw [ro_none _ hc, ro_none _ (e'.trans hc)]; simp only [mean_map, Random.set, update_comm e]
  · simp only [ro_some _ hc, ro_some _ (e'.trans hc), mean_pure]
theorem mean_pts (w : Fin 4 → F × F) (z p y) (u : ρ × Pts S F) (ψ : _ → ℝ≥0∞) :
    mean (lawWith (W hidden h) (points p y : Below X Key S F Sh C P Sd V N _) (u.1, Random.set u.2 z fun k => (w k).1)) ψ =
    mean (lawWith (W hidden h) (pts w (some z) p y : Below X Key S F Sh C P Sd V N _) u) fun r => ψ (r.1, r.2.1, Random.set r.2.2 z fun k => (w k).1) := by
  unfold pts; split_ifs with e
  · cases e; rw [mean_points, ro_some (νp F) (Random.set_self ..)]; simp
  · simp only [mean_points]
    exact ro_set (νp F) u.2 _ (fun e' => e (by rw [e'])) fun a t => ψ (a, u.1, t)
/-- After the pairs are placed. -/
theorem plant_after (i κ w z n l u) (hn : i < n) :
    out (under (W hidden h) (gen c (mix c i κ))) T ((n, l), u.1, Random.set u.2 z fun k => (w k).1) φ =
    out (under (W hidden h) (sow c i w)) T ((n, l, some z), u) φ := by
  refine abs (fun s : (ℕ × List (Pk S F × F) × Option (Pk S F × F)) × ρ × Pts S F =>
    ((s.1.1, s.1.2.1), s.2.1, Random.set s.2.2 z fun k => (w k).1)) (fun s => i < s.1.1 ∧ s.1.2.2 = some z) ?_ ?_ T φ
    ((n, l, some z), u) ⟨hn, rfl⟩
  · rintro x ⟨⟨n, l, _⟩, u⟩ ⟨hn, rfl⟩ r hr
    replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
    induction x using cases_mid with
    | h₁ z => obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨hn, rfl⟩
    | h₂ q o => rw [plant_other c _ _ o] at hr; obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨hn, rfl⟩
    | h₃ j late hid p y =>
      obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr
      exact ⟨by dsimp only at hn ⊢; split <;> omega, if_neg fun e => hn.ne' e.2⟩
  · rintro x ⟨⟨n, l, _⟩, u⟩ ⟨hn, rfl⟩ ψ
    dsimp only at hn
    simp only [mean_under]
    induction x using cases_mid with
    | h₁ z => simp only [gen, sow, mean_lawWith_map, mean_pts]
    | h₂ q o =>
      obtain ⟨g, e⟩ := W_free hidden h o
      simp only [gen_other c _ o, plant_other c _ _ o, mean_lawWith_map, lawWith_call, e, mean_map]
    | h₃ j late hid p y =>
      simp only [gen, sow, hn.not_gt, hn.ne', and_false, if_false, mix]
      rw [mean_lawWith_map, mean_lawWith_map]
      have : ∀ ψ, mean (lawWith (W hidden h) (if New late hid (p, y) l then rand c (keyed c) p y else
          blind c late hid <$> (points p y >>= sealAt c j late p y) : Below X Key S F Sh C P Sd V N _) (u.1, Random.set u.2 z fun k => (w k).1)) ψ =
          mean (lawWith (W hidden h) (blind c late hid <$> (points p y >>= sealAt c j late p y) : Below X Key S F Sh C P Sd V N _)
            (u.1, Random.set u.2 z fun k => (w k).1)) ψ := fun ψ => by
        split_ifs with e
        · obtain ⟨rfl, rfl, -⟩ := e
          simp only [map_bind, mean_lawWith_seq, mean_points, mean_late, mean_rand]
        · rfl
      rw [this]
      simp only [mean_lawWith_map, mean_lawWith_seq, mean_pts]
      refine mean_congr _ fun r _ => ?_
      obtain ⟨g, e⟩ := sealAt_free hidden h c j late p y r.1
      simp only [e]
/-- Pairs with uniform first halves. -/
def fours (κ : (Fin 4 → F) → PMF (Fin 4 → F)) : PMF (Fin 4 → F × F) := (unif _).bind fun a => (κ a).map fun v k => (a k, v k)
theorem seen_step (κ x n l u) (hl : ∀ z ∉ l, u.2 z = none) :
    ∀ r ∈ (under (W hidden h) (gen c κ) x ((n, l), u)).support, ∀ z ∉ r.2.1.2, r.2.2.2 z = none := by
  have at₀ (p y) (u : ρ × Pts S F) : ∀ r ∈ (lawWith (W hidden h) (points p y : Below X Key S F Sh C P Sd V N _) u).support, ∀ z ≠ (p, y), r.2.2 z = u.2 z := by
    intro r hr z e
    rw [points, lawWith_call] at hr
    replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
    exact ((congrFun (mem_ro _ hr).1 z).trans (Random.set_ne _ _ e))
  have free {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) (u : ρ × Pts S F) : ∀ r ∈ (lawWith (W hidden h) (call q) u).support, r.2.2 = u.2 := by
    intro r hr
    obtain ⟨g, e⟩ := W_free hidden h o
    rw [lawWith_call, e] at hr
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  intro r hr
  replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
  induction x using cases_mid with
  | h₁ z =>
    replace hr := mem_lawWith_map.1 hr; obtain ⟨r, hr, rfl⟩ := hr
    intro z' e; simp only [List.mem_cons, not_or] at e
    exact (at₀ _ _ _ r hr z' e.1).trans (hl _ e.2)
  | h₂ q o =>
    rw [gen_other c _ o] at hr; replace hr := mem_lawWith_map.1 hr; obtain ⟨r, hr, rfl⟩ := hr
    intro z e; exact (congrFun (free o _ r hr) z).trans (hl z e)
  | h₃ j late hid p y =>
    replace hr := mem_lawWith_map.1 hr; obtain ⟨r, hr, rfl⟩ := hr
    intro z' e; simp only [List.mem_cons, not_or] at e
    split_ifs at hr
    · simp only [rand, firstPoint, mem_lawWith_seq, mem_lawWith_map, mem_lawWith_sample, mem_lawWith_pure] at hr
      obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, d, ⟨-, hd⟩, rfl⟩ := hr
      have e1 := free (q := .pass (.inl (.inr (.entry p y)))) (by simp) _ b hb
      simp only [hd]; exact (congrFun e1 z').trans ((at₀ _ _ _ a ha z' e.1).trans (hl _ e.2))
    · simp only [sealAt, firstPoint, mem_lawWith_seq, mem_lawWith_map, mem_lawWith_pure] at hr
      obtain ⟨_, ⟨a, ha, _, ⟨b, hb, rfl⟩, d, hd, rfl⟩, rfl⟩ := hr
      have e1 := free (q := .pass (.inl (.inr (.entry p y)))) (by simp) _ b hb
      have e2 := free (q := .label j late (.entry p y)) (by simp) _ d hd
      exact (congrFun (e2.trans e1) z').trans ((at₀ _ _ _ a ha z' e.1).trans (hl _ e.2))
/-- The pairs may be drawn when they are placed. -/
theorem plant_gen (i κ) : ∀ n l u, n ≤ i → (∀ z ∉ l, u.2 z = none) →
    mean (fours κ) (fun w => out (under (W hidden h) (sow c i w)) T ((n, l, none), u) φ) =
    out (under (W hidden h) (gen c (mix c i κ))) T ((n, l), u) φ := by
  induction T with
  | ret a => intros; simp
  | draw d k ih => intro n l u hn hl; simp only [out_draw]; rw [mean_comm]; simp only [ih _ n l u hn hl]
  | ask x k ih =>
    intro n l u hn hl
    have key (e : ∀ w (ψ : _ → ℝ≥0∞), mean (under (W hidden h) (sow c i w) x ((n, l, none), u)) ψ =
        mean (under (W hidden h) (gen c (mix c i κ)) x ((n, l), u)) fun r => ψ (r.1, (r.2.1.1, r.2.1.2, none), r.2.2))
        (e' : ∀ r ∈ (under (W hidden h) (gen c (mix c i κ)) x ((n, l), u)).support, r.2.1.1 ≤ i) :
        mean (fours κ) (fun w => out (under (W hidden h) (sow c i w)) (.ask x k) ((n, l, none), u) φ) =
        out (under (W hidden h) (gen c (mix c i κ))) (.ask x k) ((n, l), u) φ := by
      simp only [out_ask, e]; rw [mean_comm]
      exact mean_congr _ fun r hr => ih r.1 _ _ _ (e' r hr) (seen_step hidden h c _ x n l u hl r hr)
    induction x using cases_mid with
    | h₁ z =>
      refine key (fun w ψ => by simp [mean_under, gen, sow, pts, mean_lawWith_map]) fun r hr => ?_
      replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
      obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr; exact hn
    | h₂ q o =>
      refine key (fun w ψ => by simp [mean_under, gen_other c _ o, plant_other c _ _ o, mean_lawWith_map]) fun r hr => ?_
      replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
      rw [gen_other c _ o] at hr; obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr; exact hn
    | h₃ j late hid p y =>
      by_cases e : New late hid (p, y) l ∧ n = i
      · obtain ⟨e, rfl⟩ := e
        simp only [out_ask, mean_under, gen, sow, e, mix, lt_irrefl, and_self, and_false, if_true, if_false, mean_lawWith_map,
          mean_first, mean_rand, fours, mean_bind, mean_map, ro_none _ (hl _ e.2.2), ← plant_after hidden h c _ φ n κ _ _ _ _ _ n.lt_succ_self]
        refine mean_congr _ fun a _ => ?_
        exact mean_comm ..
      · refine key (fun w ψ => ?_) fun r hr => ?_
        · simp only [mean_under, gen, sow, e, if_false, mean_lawWith_map, pts, reduceCtorEq]
          by_cases e' : New late hid (p, y) l
          · by_cases e'' : n < i
            · simp only [e', e'', mix, and_self, if_true]
            · exact (e ⟨e', by omega⟩).elim
          · simp only [e', false_and, if_false]
        · replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
          obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr
          dsimp only; split
          · have : n ≠ i := fun e' => e ⟨‹_›, e'⟩
            omega
          · exact hn

/-! ## After the last entry -/
def hyb (i n : ℕ) : (Fin 4 → F) → PMF (Fin 4 → F) := if n < i then fun _ => unif _ else keyed c
theorem mix_keyed (i) : mix c i (keyed c) = hyb c i := by funext n; simp [mix, hyb]
theorem mix_unif (i) : mix c i (fun _ => unif _) = hyb c (i + 1) := by
  funext n; unfold mix hyb; split_ifs <;> first | rfl | omega
/-- All counted entries are random. -/
def loose : (x : Mid X S F Sh C P Sd Z N) → List (Pk S F × F) → Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x × List (Pk S F × F))
  | .inl (pt z), s => (·, z :: s) <$> points z.1 z.2
  | .inl q, s => (·, s) <$> call q
  | .inr (j, late, hid, p, y), s => (·, (p, y) :: s) <$>
    if New late hid (p, y) s then rand c (fun _ => unif _) p y else blind c late hid <$> (points p y >>= sealAt c j late p y)
theorem loose_other {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) (s) : loose (Key := Key) (V := V) c (.inl q) s = (·, s) <$> call q := by
  rcases q with ((((_ | z | _) | _) | _) | _ | _ | _ | _) <;> first | rfl | exact (o _ rfl).elim
theorem gen_loose {σ} (g : Host (BR X Key S F Sh C P Sd V N) σ) (m) : ∀ k n l u, Law.Calls (· matches .inr (_, true, true, _)) T k → n + k ≤ m →
    out (under g (gen c (hyb c m))) T ((n, l), u) φ = out (under g (loose c)) T (l, u) φ := by
  induction T with
  | ret a => intros; simp
  | draw d k ih => intro k n l u hT e; simp only [out_draw]; exact mean_congr _ fun b hb => ih b k n l u (hT b hb) e
  | ask x f ih =>
    intro k n l u hT e
    simp only [out_ask, mean_under]
    induction x using cases_mid with
    | h₁ z => simp only [gen, loose, mean_lawWith_map]; exact mean_congr _ fun r _ => ih _ _ _ _ _ (hT.2 _) (by omega)
    | h₂ q o =>
      simp only [gen_other c _ o, loose_other c o, mean_lawWith_map]; exact mean_congr _ fun r _ => ih _ _ _ _ _ (hT.2 _) (by omega)
    | h₃ j late hid p y =>
      simp only [gen, loose, mean_lawWith_map]
      by_cases e' : New late hid (p, y) l
      · obtain ⟨rfl, rfl, -⟩ := id e'
        have : 1 ≤ k := hT.1
        simp only [e', if_true, hyb, show n < m by omega]
        exact mean_congr _ fun r _ => ih _ (k - 1) _ _ _ (hT.2 _) (by omega)
      · simp only [e', if_false]; exact mean_congr _ fun r _ => ih _ _ _ _ _ (hT.2 _) (by omega)
end Vrf.Transparency.Anchored
