import Vrf.Vole.Proof.Quantum.Trees
import Vrf.Vole.Proof.Quantum.MeetMain
/-! # The steps put together, for any trees -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable {κ : Kit R X ζ} [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε) {side : Table RG} {wit : Wit0 R}
  {p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop} {j q d h n : ℕ}
omit [Fintype (Pt R X)] in
theorem mine_salt {σ} {z : Pt R X} (n : κ.Mine σ z) : ¬ Pt.isSalt z := by
  rcases n with n | n | n
  · cases z <;> first | exact id | exact n.elim
  · cases z <;> first | exact id | exact n.elim
  · have := κ.chain.sub _ _ n; cases z <;> first | exact id | exact this.elim
include ok
theorem lost_sim (af : κ.H.After κ.F κ.A ε) (hp : Vole.Plays j q d h n p) (hj : κ.sa matches .hashed → j ≤ 1) :
    lost (play side κ.co.once (pi Pt.law) (κ.simulated wit) p) ≤ n * κ.F.stuck + meet κ.sa κ.co n (Core.work q d (h + n + 1)) := by
  refine meets S R X κ G Prop RG side wit _ p j q d h n _ ENNReal.toReal_nonneg hp hj (fun g g' e => ?_) fun g s σ r => ⟨fun y hy => ?_, ?_⟩
  · funext s σ r
    simp only [keepLaw, mk_congr ok fun z n => e z (mine_salt n)]
  · obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    refine ⟨rfl, fun z hz => ?_⟩
    rcases m with _ | m
    · rfl
    · refine by_contra fun c => ?_
      rcases writes_ne af c with ⟨i, rfl | rfl⟩ | c
      exacts [hz, hz, mine_salt (κ := κ) (c.imp_right .inl) hz]
  · rw [← stuck_eq, mean_drawn, mean_map, keepLaw_eq, mean_bind]
    refine mean_mono _ fun P _ => ?_
    cases κ.found P <;> simp [outOf, mean_map]
variable (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (af : κ.H.After κ.F κ.A ε) (h0 : 0 ≤ ε)
include hS hR af h0
/-- Hash trees in one step. -/
theorem direct_gap {slot cm} (ru : κ.Runs slot cm) (lb : κ.H.Labels ε) (und : κ.co.Underived) {e} (he : κ.sa = .direct e) :
    ζ.QHides κ.F κ.A false fun _ W n W' => √(W * (max ε (1 / card S.Com ^ S.τ) + κ.F.stuck)) +
      2 * (n * κ.F.stuck + meet κ.sa κ.co n W') + √(W * κ.co.load) := by
  refine qhides_of ok keyed af und false _ fun G RG side wit p j q d h n hv hp _ => ?_
  let who (σ : X.Salt) : Option (R.St × Note R X) := (partialInv e σ).bind fun x => (wit x.1).map fun y => (x.1, x.2, y)
  have a := plants _ _ _ _ _ _ _ side κ.co.once _ _ _ p j q d h (max ε (1 / card S.Com ^ S.τ) + κ.F.stuck) (add_nonneg (le_max_of_le_left h0) ENNReal.toReal_nonneg)
    (direct_ok (who := who) ok hS hR af lb ru hv h0 (fun g s σ r hr => by
      obtain ⟨a, rfl⟩ := picked hr
      have : κ.salt g s r.1 = e (s, r.1) := by unfold salt O hashed; rw [he]; rfl
      simp only [who, this, partialInv_left e.injective, Option.bind_some, a, Option.map_some]) fun σ s r e => by
      obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e
      cases e; exact hy) (plays hp).1
  have b := lost_sim ok (side := side) (wit := wit) af hp (by rw [he]; nofun)
  rw [direct_left, direct_right ok] at a
  simp only [not_true, ind_false, mean_const, ENNReal.toReal_zero] at a
  intro μ; linarith
/-- Step 2, and the simulator's own event. -/
theorem tree_gap {slot} (pl : κ.Placed slot) (hv : Valid wit) (hp : Vole.Plays j q d h n p) (hj : κ.sa matches .hashed → j ≤ 1) :
    let μ := play side κ.co.once (pi Pt.law) (κ.simulated wit) p
    |won (play side κ.co.once (pi Pt.law) (κ.mid wit) p) - won μ| + lost μ ≤
      √(Core.work (j * q) d h * ε) + 2 * (n * κ.F.stuck + meet κ.sa κ.co n (Core.work q d (h + n + 1))) := by
  have a := plants _ _ _ _ _ _ _ side κ.co.once _ _ _ p j q d h _ h0 (paths_ok (hS := hS) ok hR af pl hv) (plays hp).1
  have b := lost_sim ok (side := side) (wit := wit) af hp hj
  rw [paths_left, paths_right ok] at a
  simp only [not_true, ind_false, mean_const, ENNReal.toReal_zero] at a
  intro μ; linarith
/-- Both steps, given a bound for the first. -/
theorem both_gap {slot} (pl : κ.Placed slot) (und : κ.co.Underived) (b : (W n W' : ℝ) → ℝ)
    (first : ∀ (G : Type) (RG : G → Type) (side : Table RG) (wit : Wit0 R) (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) (j q d h n : ℕ),
      Vole.Plays j q d h n p → j ≤ 1 → |won (play side κ.co.once (pi Pt.law) (κ.fresh wit) p) -
        won (play side κ.co.once (pi Pt.law) (κ.mid wit) p)| ≤ b (Core.work (j * q) d h) n (Core.work q d (h + n + 1))) :
    ζ.QHides κ.F κ.A true fun _ W n W' => √(W * ε) + b W n W' + 2 * (n * κ.F.stuck + meet κ.sa κ.co n W') + √(W * κ.co.load) := by
  refine qhides_of ok keyed af und true _ fun G RG side wit p j q d h n hv hp hj => ?_
  have a := tree_gap ok (side := side) hS hR af h0 pl hv hp fun _ => hj rfl
  have c := first G RG side wit p j q d h n hp (hj rfl)
  have := abs_sub_le (won (play side κ.co.once (pi Pt.law) (κ.fresh wit) p)) (won (play side κ.co.once (pi Pt.law) (κ.mid wit) p))
    (won (play side κ.co.once (pi Pt.law) (κ.simulated wit) p))
  intro μ; simp only at a; linarith
omit hS hR af h0 in
/-- A desk that sets no flag. -/
theorem lost_topped (hp : Vole.Plays j q d h n p) (hj : j ≤ 1) {f} (near : ∀ g g', (∀ z, ¬ Pt.isSalt z → g z = g' z) → ∀ σ r s a, f σ r s a g = f σ r s a g')
    (own : ∀ σ r s a g, ∀ y ∈ (f σ r s a g).support, ∀ z, Pt.isSalt z → y.2 z = none) :
    lost (play side κ.co.once (pi Pt.law) (κ.topped wit f) p) ≤ meet κ.sa κ.co n (Core.work q d (h + n + 1)) := by
  have := meets S R X κ G Prop RG side wit (fun g s σ r => (unif κ.T.Tops).bind fun a => (f σ r s a g).map fun y => ⟨y.1, some σ, y.2, False⟩)
    p j q d h n 0 le_rfl hp (fun _ => hj) (fun g g' e => by simp only [near g g' e]) fun g s σ r => ⟨fun y hy => by
      obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ⟨rfl, own _ _ _ _ _ b hb⟩, by simp [mean_map]⟩
  rw [mul_zero, zero_add] at this
  exact this
omit hS hR af h0 in
theorem lost_anew {Γ : Slices (Pt.Ans (R := R) (X := X)) R.St X.Salt} {good η} (o : Γ.Ok good η) (sl : ∀ z, Pt.isSalt z → Γ.slot z = none)
    (tr : ∀ σ a g g', (∀ z, ¬ Pt.isSalt z → g z = g' z) → Γ.slice σ a g = Γ.slice σ a g') (eN : Γ.N → Note R X) (eX : Γ.X → κ.T.Tops) (σ r s a) :
    (∀ g g', (∀ z, ¬ Pt.isSalt z → g z = g' z) → Γ.anew Pt.law (fun σ r s a => κ.plainK σ (eN r) s (eX a)) σ r s a g =
      Γ.anew Pt.law (fun σ r s a => κ.plainK σ (eN r) s (eX a)) σ r s a g') ∧
    ∀ g, ∀ y ∈ (Γ.anew Pt.law (fun σ r s a => κ.plainK σ (eN r) s (eX a)) σ r s a g).support, ∀ z, Pt.isSalt z → y.2 z = none := by
  refine ⟨fun g g' e => ?_, fun g y hy z hz => ?_⟩
  · simp only [Slices.anew, ← tr σ a g g' e]
    refine congrArg _ (funext fun B => congrArg _ (congrArg (PMF.map · _) (funext fun k => congrArg (·, _) ?_)))
    exact rest_congr ok (fun z n => by rw [patch, patch, e z (mine_salt n)])
      (fun i => ⟨by rw [patch, patch, e _ id], by rw [patch, patch, e _ id]⟩) _
  · obtain ⟨B, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    exact if_neg fun c => nomatch (sl z hz).symm.trans (o.inside _ _ _ _ c).1
/-- Any salt, on a running transcript. -/
theorem salted_gap {slot cm} (ru : κ.Runs slot cm) (inj : Injective X.tag) (und : κ.co.Underived) {η β} (M : Marks κ.T η β)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) : ζ.QHides κ.F κ.A true fun _ W n W' => √(W * ε) + 2 * (√(W * η) + β + meet κ.sa κ.co n W') +
      2 * (n * κ.F.stuck + meet κ.sa κ.co n W') + √(W * κ.co.load) := by
  refine both_gap ok hS hR af h0 (slot := slot) ⟨fun σ z n => ru.own σ z (n.imp_right .inl), fun σ z n => .inl (ru.own σ z (.inr (.inr n))),
    fun σ h i z I e => .inl (by rcases e with rfl | rfl; exacts [(ru.last σ h i I).1, (ru.last σ h i I).2]), ru.salt⟩ und _
    fun G RG side wit p j q d h n hp hj => ?_
  have a := slice_step (K := M.keys) (wit := wit) ok ru inj (ν := Pt.law) (fun _ _ => rfl) side κ.co.once hη (plays hp).1
  have l := fun σ r s a => lost_anew ok (slices_ok (K := M.keys) (wit := wit) ru inj) ru.salt (fun σ a g g' e => by
    have := M.near σ a g g' fun z n => e z (mine_salt (κ := κ) (.inl n))
    simp only [Marks.keys, this]) id id σ r s a
  have b := lost_topped ok (side := side) (wit := wit) hp hj (fun g g' e σ r s a => (l σ r s a).1 g g' e) fun σ r s a g => (l σ r s a).2 g
  have c := ENNReal.toReal_le_of_le_ofReal hβ M.rare
  refine a.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl c) b) (by norm_num))
end Kit

/-! ## The two chains -/
section Chains
variable (e : Script R X.Salt ↪ X.D)
def runsI (σ : X.Salt) (h : Script R X.Salt) : Prop := h.1.2.1 = σ
def runsJ (σ : X.Salt) (z : Pt R X) : Prop := ∃ h, runsI σ h ∧ (z = .one (e h) ∨ (∃ k, z = .ask k (e h)) ∨ z = .chi (e h))
def runsSlot : Pt R X → Option X.Salt
  | .node σ .. | .leaf σ .. | .label σ .. => some σ
  | .one D | .ask _ D | .chi D | .grind D _ | .delta D _ => (partialInv e D).map (·.1.2.1)
  | _ => none
theorem within_ret {Z α : Type} {V : Z → Type} {I : Z → Prop} (a : α) : Within I (pure a : Prog Z V α) := ⟨trivial, fun _ _ _ => rfl⟩
theorem within_at {I : Pt R X → Prop} {z : Pt R X} (h : I z) : Within I (at' z) := ⟨noDraw_call _, fun _ _ e => e z h⟩
variable (ζ)
theorem running_ok : ChainOk (ζ.running R e) e rfl runsI (runsJ e) ζ :=
  ⟨fun σ z ⟨_, _, h⟩ => by rcases h with rfl | ⟨_, rfl⟩ | rfl <;> trivial, fun _ _ _ _ => ⟨within_ret _, fun _ => rfl⟩,
    fun _ h I => within_at ⟨h, I, .inl rfl⟩, fun _ _ _ _ _ I => ⟨within_ret _, fun _ => I⟩, fun _ _ h I => within_at ⟨h, I, .inr (.inl ⟨_, rfl⟩)⟩,
    fun _ _ _ _ I => ⟨within_ret _, fun _ => I⟩,
    fun _ h I => by cases ζ <;> first | exact within_at ⟨h, I, .inr (.inr rfl)⟩ | exact within_ret _,
    fun _ _ _ _ I => by cases ζ <;> exact ⟨within_ret _, fun _ => I⟩, fun _ _ => rfl⟩
theorem running_plain : (ζ.running R e).Plain :=
  ⟨fun _ _ _ _ => trivial, fun _ => noDraw_call _, fun _ _ _ _ => trivial, fun _ _ => noDraw_call _,
    fun _ _ _ => trivial, fun _ => ζ.noDraw_chi _, fun _ _ _ => by cases ζ <;> trivial, fun _ _ => ζ.noDraw_last _ _⟩
variable {ζ} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt}
/-- The kit of a form on a running transcript. -/
@[reducible] def runKitAt (ok : ζ.Ok R) (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path)
    (A : (hashed T t (ζ.running R e) sa co).Tells (ζ.fakerOn e rfl H.short H.opening path)) : Kit R X ζ :=
  ⟨T, t, ζ.running R e, sa, co, e, rfl, H, path, A, runsI, runsJ e, running_ok ζ e, running_plain ζ e, ζ.wide ok⟩
@[reducible] def runKit (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path)
    (A : (hashed T t (running R X e) sa co).Tells (hashedFaker e rfl H.short H.opening path)) : Kit R X :=
  ⟨T, t, running R X e, sa, co, e, rfl, H, path, A, runsI, runsJ e, running_ok .plain e, running_plain .plain e, fun i _ => .of_ne i⟩
theorem runKitAt_runs (ok : ζ.Ok R) (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path A) :
    (runKitAt e ok t sa co H path A).Runs (runsSlot e) (·.1.2.2.1.1) := by
  have at' {σ h} (I : runsI σ h) : (partialInv e (e h)).map (·.1.2.1) = some σ := by rw [partialInv_left e.injective, ← I]; rfl
  refine ⟨fun σ z n => ?_, fun σ h i I => ⟨at' I, at' I⟩, fun z n => by cases z <;> first | rfl | exact n.elim, e.injective,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => by cases ζ <;> rfl⟩
  rcases n with n | n | ⟨h, I, rfl | ⟨_, rfl⟩ | rfl⟩
  · cases z <;> first | exact congrArg some n | exact n.elim
  · cases z <;> first | exact congrArg some n | exact n.elim
  all_goals exact at' I
theorem runKit_runs (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path A) :
    (runKit e t sa co H path A).Runs (runsSlot e) (·.1.2.2.1.1) := runKitAt_runs (ζ := .plain) e trivial t sa co H path A
def digestJ (σ : X.Salt) : Pt R X → Prop | .first _ σ' .. => σ' = σ | z => z.isChain
def digestSlot : Pt R X → Option X.Salt | .node σ .. | .leaf σ .. | .label σ .. | .first _ σ .. => some σ | _ => none
theorem digests_ok (ζ : Ending X) : ChainOk (ζ.chain R) id rfl (fun _ _ => True) digestJ ζ :=
  ⟨fun σ z h => by cases z <;> first | trivial | exact h, fun _ _ _ _ => ⟨within_at rfl, fun _ => trivial⟩, fun _ _ _ => within_at trivial,
    fun _ _ _ _ _ _ => ⟨within_at trivial, fun _ => trivial⟩, fun _ _ _ _ => within_at trivial, fun _ _ _ _ _ => ⟨within_at trivial, fun _ => trivial⟩,
    fun _ _ _ => by cases ζ <;> first | exact within_at trivial | exact within_ret _,
    fun _ _ _ _ _ => ⟨by cases ζ <;> first | exact within_at trivial | exact within_ret _, fun _ => trivial⟩, fun _ _ => rfl⟩
/-- The kit of a form with digests. -/
@[reducible] def digestKitAt (ok : ζ.Ok R) (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path)
    (A : (hashed T t (ζ.chain R) sa co).Tells (ζ.fakerOn id rfl H.short H.opening path)) : Kit R X ζ :=
  ⟨T, t, ζ.chain R, sa, co, id, rfl, H, path, A, fun _ _ => True, digestJ, digests_ok ζ, ζ.plain_chain, ζ.wide ok⟩
@[reducible] def digestKit (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path)
    (A : (hashed T t (digests R X) sa co).Tells (hashedFaker id rfl H.short H.opening path)) : Kit R X :=
  ⟨T, t, digests R X, sa, co, id, rfl, H, path, A, fun _ _ => True, digestJ, digests_ok .plain, Ending.plain.plain_chain, fun i _ => .of_ne i⟩
theorem digestKitAt_placed (ok : ζ.Ok R) (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path A) :
    (digestKitAt ok t sa co H path A).Placed digestSlot :=
  ⟨fun σ z n => by rcases n with n | n <;> cases z <;> first | exact congrArg some n | exact n.elim,
    fun σ z n => by cases z <;> first | exact .inr rfl | exact .inl (congrArg some n) | exact n.elim,
    fun σ h i z _ e => .inr (by rcases e with rfl | rfl <;> rfl), fun z n => by cases z <;> first | rfl | exact n.elim⟩
theorem digestKit_placed (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path A) :
    (digestKit t sa co H path A).Placed digestSlot := digestKitAt_placed (ζ := .plain) trivial t sa co H path A
/-- Step 1 with digests. -/
def DigestStep : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) [Fintype (Pt R X)] (ζ : Ending X) (fine : ζ.Ok R)
  (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (t : X.Tops ≃ T.Tops) sa co (H : Paths T) path A (ε η β : ℝ) (_ : Marks T η β)
  (G : Type) (RG : G → Type) (side : Table RG) (wit : Kit.Wit0 R) p (j q d h n : ℕ), H.Ok ε → Injective X.tag → 0 ≤ η → 0 ≤ β →
  let κ := digestKitAt fine t sa co H path A; Vole.Plays j q d h n p → j ≤ 1 → let W := Core.work (j * q) d h
  |won (play side co.once (pi Pt.law) (κ.fresh wit) p) - won (play side co.once (pi Pt.law) (κ.mid wit) p)| ≤
    2 * (√(W * η) + β + meet sa co n (Core.work q d (h + n + 1))) + chained (R.more + 3) (card X.D) W n
end Chains
end Vrf.Vole
