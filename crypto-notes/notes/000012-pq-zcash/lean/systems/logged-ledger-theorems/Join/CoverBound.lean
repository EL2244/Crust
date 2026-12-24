import Join.JointBinding
/-! Covers: every selected leaf stands below live slots of an accepted object, or is a top. The bound on a
witnessed event, with one work factor a digest width, groups, heads and inner ports. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space
variable {S : Sys} (B : Heads S) (M : Main S)

/-- The record r is a fresh leaf that stands in an accepted object, below live slots only, and η, if any, opens its first digest. -/
structure Covered (H : M.Run) (r : S.Rec) (η : Option B.Head) : Prop where
  leaf : S.leaf r.id
  fresh : S.Fresh (M.L H) r
  placed : ∃ o p, Placed (M.tops H) o p ∧ o.rc = r
  opens : ∀ x ∈ η, B.Opens r.id (grp r) x (r.st 0).d
/-- First query and group. -/
noncomputable def key (r : S.Rec) : S.Qry × Option S.Sl := (r.q 0, grp r)
/-- An explanation: ports y for leaves, and witnesses ws for the selected ones. The ports are those of heads, of tops, of
openings held for programmed records, and of the slices of a word that meets φ at each live slot. -/
structure Expl (H : M.Run) (sel : List (S.Rec × Option B.Head)) (held : List (S.Rec × S.Body)) (y : S.Qry × Option S.Sl → S.Port)
    (ws : List S.Wit) : Prop where
  wit : List.Forall₂ (fun z w => S.Rel z.1.id z.1.hd (y (key z.1)) w ∧ (∀ x ∈ z.2, B.port x = B.out (y (key z.1))) ∧
    ∃ t, B.fit z.1.id (grp z.1) (.first (y (key z.1)) t)) sel ws
  top : ∀ z ∈ M.tops H, S.leaf z.1.rc.id → z.2.y = y (key z.1.rc)
  sim : ∀ z ∈ held, S.leaf z.1.id → z.2.y = y (key z.1)
  slot : ∀ o p c R, Placed (M.tops H) o p → ¬ S.leaf o.rc.id → o.content c = some R → ∃ q Ω, S.φ o.rc.id o.rc.hd c R q Ω ∧
    ∀ j r, R[j]? = some r → S.leaf r.id → (S.slice o.rc.id o.rc.hd c R j Ω).y = y (key r)

/-- An event Win that is witnessed outside Short: ANY explanation gives a collision of g. -/
structure Use where
  Cut : Type
  g : S.Str → Cut
  (Win Short : M.Run → Prop)
  sel : M.Run → List (S.Rec × Option B.Head)
  /-- openings of first digests (only y and rt are read) -/
  held : M.Run → List (S.Rec × S.Body)
  held_ok : ∀ H, ∀ z ∈ held H, B.fit z.1.id (grp z.1) (z.2.τ 0) ∧ (z.1.st 0).d = S.D z.1.id 0 (z.2.τ 0)
  brk : M.Run → List S.Wit → List S.Str
  cover : ∀ H, M.Open H → Win H → ∀ z ∈ sel H, Covered B M H z.1 z.2
  witnessed : ∀ H, M.Open H → Win H → ¬ Short H → ∀ y ws, Expl B M H (sel H) (held H) y ws → ¬ NoColl g (brk H ws)

/-- The needed item with the first query and group of r. -/
noncomputable def item (H : M.Run) (r : S.Rec) : Option S.Item :=
  if h : ∃ a ∈ M.Need H, key a.rc = key r then some h.choose else none
/-- The slot holds a leaf of width class k. -/
def Holds (k : B.Kd) (id : S.Ty) (hd : S.Hd) (c : S.Sl) : Prop := ∃ j ∈ S.types id hd c, S.leaf j ∧ B.cls j = k
noncomputable def xi (Wd : B.Kd → ℝ) (i : S.Ty) : ℝ :=
  (S.last i + 2) / Wd (B.cls i) + (S.t i + 2) * (if S.leaf i then 1 + (S.v i : ℝ) / (S.e i + 1) else 1) / S.W
noncomputable def Xi (Wd : B.Kd → ℝ) (ψ : ℝ) (l : List S.Ty) : ℝ :=
  (l.map fun i => S.cnt i * xi B Wd i).sum + ψ * (l.map (xi B Wd)).foldr max 0
/-- The charge of a slot in round i. -/
noncomputable def charge (Ψ : S.Ty → S.Hd → S.Sl → ℝ) (T Ws : ℝ) (Wd : B.Kd → ℝ) : Wt S := fun id hd c i =>
  S.w id hd c * (S.ε id i + T / Wd (B.cls id)) + ind (i = 0) * (S.wh id hd c * S.ℓ id * T / S.W) +
  ind (¬ S.leaf id ∧ i = S.io id) * ((1 + Ψ id hd c) * (S.rp id hd c).ζ + (S.rp id hd c).n * T *
    (∑ k, ind (Holds B k id hd c) / Wd k + Xi B Wd (Ψ id hd c) (S.types id hd c) + ind (∃ k, Holds B k id hd c) / Ws)) +
  T / Ws * (S.ΛL id hd c i + ind (i = S.last id) * ind (S.leaf id))
/-- The terms outside the maximum, less κ. -/
noncomputable def flat (Q T N Ws : ℝ) (Wd : B.Kd → ℝ) : ℝ :=
  1.5 * Q * T / Fintype.card S.Link + (1 + N * S.wb) * ∑ k, T / Wd k + N * S.wb * (T / S.W) + 2 * (T / Ws)

/-- v distinct columns, all but e clean for some oracle: what a decoder needs to be determined. -/
def Sure (r : S.Rec) (τ : S.T) (ps : List (ℕ × S.Sym)) : Prop := (ps.map (·.1)).Nodup ∧ ps.length = S.v r.id ∧
  ∃ f, ps.countP (fun x => ¬ S.Clean (r.pre τ f (S.last r.id)) x) ≤ S.e r.id
def Wins (ω : M.X) (tp : M.Tapes) : Prop := M.Open ω.1 ∧ ∀ a ∈ M.Need ω.1, ∃ b, M.opn ω a = some b ∧
  (S.leaf a.rc.id → (∃ w, M.fill ω tp a = some w ∧ S.Rel a.rc.id a.rc.hd b.y w) ∧ ∀ x ∈ M.site ω.1 a (S.last a.rc.id),
    Sure a.rc (b.τ (S.last a.rc.id)) ((held (M.val x) 1 (M.posAt x) (b.τ (S.last a.rc.id)) (S.v a.rc.id) (S.rpos a.rc) (tp x)).map (M.pair x))) ∧
  (¬ S.leaf a.rc.id → S.Valid a.rc.id a.rc.hd a.c a.R b.y (M.word ω a))

namespace Use
variable {B M} (U : Use B M)
noncomputable def wits (ω : M.X) (tp : M.Tapes) : List S.Wit :=
  (U.sel ω.1).filterMap fun z => (item M ω.1 z.1).bind (M.fill ω tp)
def Has (ω : M.X) (r : S.Rec) (b : S.Body) : Prop := M.Held ω r b ∨ (r, b) ∈ U.held ω.1
/-- Finder for ports, class k: two openings of one first digest at one group, among bodies held and heads. -/
def HeadWin (k : B.Kd) (ω : M.X) : Prop := ∃ r b, U.Has ω r b ∧ S.leaf r.id ∧ B.cls r.id = k ∧
  ((∃ r' b', U.Has ω r' b' ∧ key r' = key r ∧ Found (B.g k) (B.calls r.id (b.τ 0) ++ B.calls r.id (b'.τ 0))) ∨
   ∃ z ∈ U.sel ω.1, ∃ x ∈ z.2, key z.1 = key r ∧ Found (B.g k) (B.hcalls r.id x ++ B.calls r.id (b.τ 0)))
/-- Finder on witnesses: extract, list, search; counted only where the event holds and every decoder is determined. -/
def Solved (ω : M.X) (tp : M.Tapes) : Prop := (Wins M ω tp ∧ U.Win ω.1) ∧ Found U.g (U.brk ω.1 (U.wits ω tp))

/-- What is assumed of the main line: budgets and the work factors of the finders; time is counted in draws. -/
structure Hyp (Q T : ℕ) (N Ws : ℝ) (Wd : B.Kd → ℝ) : Prop where
  hQ : ∀ H, M.t.nq H ≤ Q
  QT : Q ≤ T
  hT : ∀ s, #(M.flds s) ≤ T
  hN : ∀ H, #(M.Need H) ≤ N
  Z0 : 0 < N * S.wb
  Ws0 : 0 < Ws
  Wd0 : ∀ k, 0 < Wd k
  dev : ∀ k, M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, ind (B.cls a.rc.id = k) * a.w / (N * S.wb) * ind (B.DevWin M ω tp a)) ≤
    .ofReal (T / Wd k) * M.space.MeanU fun ω tp =>
      1 + ∑ a ∈ M.Need ω.1, ind (B.cls a.rc.id = k) * a.w / (N * S.wb) * M.devTime ω tp a
  col : M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, a.wh / (N * S.wb) * ind (M.ColWin ω tp a)) ≤
    .ofReal (T / S.W) * M.space.MeanU fun ω tp => 1 + ∑ a ∈ M.Need ω.1, a.wh / (N * S.wb) * M.colTime ω tp a
  head : ∀ k, M.space.μ.P (U.HeadWin k) ≤ T / Wd k * (1 + M.space.μ.E fun ω =>
    ∑ a ∈ M.Need ω.1, ind (¬ S.leaf a.rc.id) * ind (Holds B k a.rc.id a.rc.hd a.c) * M.rc ω.1 a)
  wide : M.space.PP (Ev U.Solved) ≤ .ofReal (T / Ws) * M.space.MeanU fun ω tp =>
    2 + ∑ a ∈ M.Need ω.1, ind (¬ S.leaf a.rc.id) * ind (∃ k, Holds B k a.rc.id a.rc.hd a.c) * M.rc ω.1 a +
      ∑ a ∈ M.Need ω.1, (M.fillTime ω tp a + ind (S.leaf a.rc.id))
end Use

def Filled' (ω : M.X) (tp : M.Tapes) (a : S.Item) (b : S.Body) : Prop := M.Filled ω tp a b ∧ ∀ x ∈ M.site ω.1 a (S.last a.rc.id),
  Sure a.rc (b.τ (S.last a.rc.id)) (((grow (M.val x) (M.posAt x) (b.τ (S.last a.rc.id)) ∅ (tp x)).take (S.v a.rc.id)).map (M.pair x))
variable {M} in
theorem Filled'.wit {ω : M.X} {tp tp' : M.Tapes} {a b} (h : Filled' M ω tp a b) (hb : M.opn ω a = some b) (pre : ∀ x, tp x <+: tp' x) :
    (∃ w, M.fill ω tp' a = some w ∧ S.Rel a.rc.id a.rc.hd b.y w) ∧ ∀ x ∈ M.site ω.1 a (S.last a.rc.id),
    Sure a.rc (b.τ (S.last a.rc.id)) ((held (M.val x) 1 (M.posAt x) (b.τ (S.last a.rc.id)) (S.v a.rc.id) (S.rpos a.rc) (tp' x)).map (M.pair x)) := by
  refine ⟨h.1.wit hb pre, fun y hy => ?_⟩
  obtain ⟨⟨x, hs, l, h1, h2, -⟩, s⟩ := h
  obtain rfl := Option.some.inj (hs.symm.trans hy)
  have p := grow_prefix (M.val x) (M.posAt x) (b.τ (S.last a.rc.id)) (pre x) ∅
  rw [held_eq _ _ _ _ (l.mono (pre x)) (by rwa [take_prefix_eq p (by omega)]), take_prefix_eq p h2]
  exact s x hs
def Good (ω : M.X) (tp : M.Tapes) : Prop := M.Open ω.1 ∧ ∀ a ∈ M.Need ω.1, ∃ b, M.opn ω a = some b ∧
  (S.leaf a.rc.id → Filled' M ω tp a b) ∧ (¬ S.leaf a.rc.id → S.Valid a.rc.id a.rc.hd a.c a.R b.y (M.word ω a))
variable (ok : S.OK)
include ok
variable {M} in
theorem all_open {ω : M.X} {tp} (nc : ∀ a ∈ M.Need ω.1, ¬ M.Caught ω tp a)
    (nm : ∀ a ∈ M.Need ω.1, ¬ S.leaf a.rc.id → M.mis ω tp a < 1) : ∀ a ∈ M.Need ω.1, ∃ b, M.opn ω a = some b ∧
    (¬ S.leaf a.rc.id → S.Valid a.rc.id a.rc.hd a.c a.R b.y (M.word ω a)) := by
  have va : ∀ a ∈ M.Need ω.1, ∀ b, M.opn ω a = some b → ¬ S.leaf a.rc.id →
      S.Valid a.rc.id a.rc.hd a.c a.R b.y (M.word ω a) := fun a ha b hb nl => by
    obtain ⟨x, W, hs, t, v⟩ := true_of ok ha nl hb (nc a ha)
    have := nm a ha nl
    simp only [mis, word, hs, Option.elim_some, gMiss] at this ⊢
    rwa [not_not.mp fun ne => this.ne (ind_pos ⟨W, t, ne⟩)]
  suffices h : ∀ a ∈ M.Need ω.1, ∃ b, M.opn ω a = some b from fun a ha => (h a ha).imp fun b hb => ⟨hb, va a ha b hb⟩
  by_contra no
  push Not at no
  obtain ⟨a, ha, mx⟩ := exists_max_image {a ∈ M.Need ω.1 | ¬ ∃ b, M.opn ω a = some b} (M.rk ω.1)
    (no.imp fun a h => mem_filter.mpr ⟨h.1, not_exists.mpr h.2⟩)
  refine (mem_filter.mp ha).2 (opened_of (mem_filter.mp ha).1 fun a' j _ h3 h4 lt => ?_)
  obtain ⟨b, hb⟩ := not_not.mp fun n => absurd (mx a' (mem_filter.mpr ⟨h3, n⟩)) (not_le.mpr lt)
  exact ⟨_, va a' h3 b hb h4⟩
variable {M} in
/-- fill_or on one run, from the given premise. -/
theorem fill_or' {ω : M.X} {tp : M.Tapes} {a b} {n : ℕ} (len : ∀ x, (tp x).length = n) (ha : a ∈ M.Need ω.1) (lf : S.leaf a.rc.id) (hb : M.opn ω a = some b)
    (nc : ¬ M.Caught ω tp a) : Filled' M ω tp a b ∨ n ≤ M.fillTime ω tp a ∨ (S.e a.rc.id + 1 : ℝ) ≤
      (M.site ω.1 a (S.last a.rc.id)).elim 0 fun x => M.fillPay x (fun b => M.colInd x b tp) ω (tp x) := by
  obtain ⟨x0, f, hs0, hf, l0, acc, h⟩ := uncaught ok ha hb nc
  obtain ⟨x, h1, h2, l, -, nb⟩ := h _ le_rfl
  have hs := site_eq.mpr ⟨h1, h2⟩
  rw [bd, if_pos ⟨lf, Rec.past_length _⟩] at nb
  split_ifs at nb with big
  · exact absurd ⟨_, acc⟩ nb
  simp only [fillTime, ind_pos lf, one_mul, hs, Option.elim_some, fillPay, prf_eq.mpr ⟨h1, hb⟩, h2]
  by_cases stop : gReads (M.val x) 1 (M.posAt x) (b.τ (S.last a.rc.id)) (S.v a.rc.id) (S.rpos a.rc) (tp x) = (tp x).length
  · rw [stop, ← len x]; exact Or.inr (Or.inl (le_pay (pc_nonneg x) _))
  have hl := held_length _ _ _ _ l stop nb
  have he := held_eq _ _ _ _ l nb
  have spec := grow_spec (M.val x) (M.posAt x) (b.τ (S.last a.rc.id)) (tp x) ∅
  refine or_iff_not_imp_right.mpr fun no => (fun nb' nd ln ct => ⟨⟨x, hs, l, nb, (he ▸ hl).ge.trans (List.length_take_le' _ _), ok.L a.rc b f a.c lf (slot_mem ha)
    nb' (not_le.mp big) _ nd ln ct⟩, fun y hy => Option.some.inj (hs.symm.trans hy) ▸ ⟨nd, ln, f, ct⟩⟩) (fun i hi hB => ?_) ?_ ((List.length_map _).trans ((congrArg _ he).symm.trans hl)) (Nat.lt_succ_iff.mp ?_)
  · obtain ⟨x', k1, -, -, -, k5⟩ := h i hi.le
    exact k5 ((if_neg fun c => hi.ne ((Rec.past_length _).symm.trans c.2)).mpr (k1.2.2.1 ▸ leaf_R ha lf ▸ hB))
  · rw [List.map_map]; exact spec.2.1.sublist ((List.take_sublist _ _).map _)
  have c0 : ∀ b, 0 ≤ M.colInd x b tp := fun b => elim_nonneg _ fun _ => ind_nonneg _
  rw [← Nat.cast_lt (α := ℝ), List.countP_map, Nat.cast_succ]
  refine lt_of_le_of_lt ((count_le _ (fun e => M.colInd x e.1 tp) (fun e => c0 _) _ fun e hm un => ?_).trans ?_)
    (not_le.mp fun c => no (Or.inr c))
  · obtain ⟨v1, v2, -⟩ := spec.1 e (List.mem_of_mem_take hm)
    obtain ⟨a', b', p', e'⟩ := val_eq.mp v1
    obtain ⟨k1, k2⟩ := prf_eq.mp p'
    obtain ⟨e1, e2, e3, e4, -, e5⟩ := cands k1 h1 rfl
    rw [h2] at e' e3 e4
    rw [colInd, occ_eq.mpr k1]
    refine (ind_pos (not_not.mp fun nc' => of_decide_eq_true un ?_)).ge
    obtain ⟨t1, t2⟩ := accepts_tab ok ((e5 rfl).2.trans hs0) k2 (Body.τ_zero e' ▸ l0) nc'
    rw [k1.pos] at v2
    simp only [Accepts, rpos, Rec.pre, e1, e2, e3, e', (Rec.of_q e4).2.2.2, Body.τ_zero e', ← hf] at t1 t2 v2
    exact ⟨by simpa [pair, p', Rec.pre] using t2 _ v2, _, _, t1, v2⟩
  · rw [pay_range]
    refine le_trans (le_of_eq ?_) (((((List.take_sublist (S.v a.rc.id) _).map _).trans (grow_sublist (M.val x) (M.posAt x)
      (b.τ (S.last a.rc.id)) _ ∅)).map fun b => M.colInd x b tp).sum_le_sum fun r hr => ?_)
    · rw [List.map_map]; exact congrArg (fun g => (List.map _ g).sum) he.symm
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; exact c0 _
theorem fail_le (n : ℕ) (n0 : (0 : ℝ) < n) : M.space.Mean n (fun ω tp => ind (¬ Good M ω tp)) ≤ M.law.P (¬ M.Open ·) +
    M.SI n fun ω tp a => ind (M.Caught ω tp a) + ind (¬ S.leaf a.rc.id) * M.mis ω tp a +
      M.fillTime ω tp a / n + M.dirty ω tp a := by
  rw [show M.law.P (¬ M.Open ·) = M.space.μ.E fun ω => ind (¬ M.Open ω.1) by simp only [space, Law.E_ext, Law.E_const]; rfl,
    ← Mean_run _ n, SI, ← Mean_add]
  refine M.space.Mean_mono n fun ω tp len => ?_
  have t1 := fun a => ind_nonneg (M.Caught ω tp a)
  have t2 := fun a : S.Item => mul_nonneg (ind_nonneg (¬ S.leaf a.rc.id)) (mis_nonneg (ω := ω) (tp := tp) (a := a))
  have t3 := fun a => div_nonneg (fillTime_nonneg ω tp a) n0.le
  have t4 : ∀ a, 0 ≤ M.dirty ω tp a := fun a => mul_nonneg (div_nonneg (ind_nonneg _) (by positivity))
    (elim_nonneg _ fun _ => fillPay_nonneg (fun _ => elim_nonneg _ fun _ => ind_nonneg _) _)
  have nn := fun a (_ : a ∈ M.Need ω.1) => add_nonneg (add_nonneg (add_nonneg (t1 a) (t2 a)) (t3 a)) (t4 a)
  refine (ind_mono (q := _ ∨ 1 ≤ _) fun no => ?_).trans ((ind_or _ _).trans (add_le_add le_rfl (ind_le (sum_nonneg nn) id)))
  by_contra hc
  push Not at hc
  have lt := fun a ha => (single_le_sum nn (a := a) ha).trans_lt hc.2
  have nc : ∀ a ∈ M.Need ω.1, ¬ M.Caught ω tp a := fun a ha c => by linarith [lt a ha, ind_pos c, t2 a, t3 a, t4 a]
  refine no ⟨hc.1, fun a ha => (all_open ok nc (fun a ha l => ?_) a ha).imp fun b hb =>
    ⟨hb.1, fun l => (fill_or' ok len ha l hb.1 (nc a ha)).resolve_right ?_, hb.2⟩⟩
  · have := lt a ha
    rw [ind_pos l] at this; linarith [t1 a, t3 a, t4 a]
  · rintro (c | c)
    · linarith [lt a ha, (one_le_div n0).mpr c, t1 a, t2 a, t4 a]
    · have : 1 ≤ M.dirty ω tp a := by rwa [dirty, ind_pos l, one_div_mul_eq_div, one_le_div (by positivity)]
      linarith [lt a ha, t1 a, t2 a, t3 a]
omit ok
theorem dev_cost (n : ℕ) (f : S.Ty → S.Hd → S.Sl → ℝ) (f0 : ∀ id hd c, 0 ≤ f id hd c) :
    M.SI n (fun ω tp a => f a.rc.id a.rc.hd a.c * M.devTime ω tp a) ≤
    M.NN (fun id hd c _ => f id hd c) + M.CC fun id hd c => (S.last id + 2) * f id hd c := by
  have h1 := M.SS_le n (fun id hd c _ => f id hd c) 1 1 _ _ (fun _ _ _ _ => f0 _ _ _) fun _ _ _ _ _ => loc_dev n
  have h2 : M.SS n (fun id hd c _ => f id hd c) (fun x ω _ => M.pc x ω) ≤ M.CC fun id hd c => (S.last id + 1) * f id hd c := by
    rw [← M.SI_C n]
    refine M.SI_mono n fun ω _ _ a ha => le_of_eq ?_
    rw [← sum_At ha, mul_assoc, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : M.At x ω.1 a
    exacts [by simp [pc, occ_eq.mpr h], by simp [ind, h]]
  have h3 := M.CC_lin f (fun id hd c => (S.last id + 1) * f id hd c) 1 1
  simp only [devTime, mul_add, SI_add, M.SI_C n f, mul_sum, mul_left_comm (f _ _ _), Pi.one_apply, mul_one, one_mul] at *
  rw [show (fun id hd c => (S.last id + 2) * f id hd c) = fun id hd c => f id hd c + (S.last id + 1) * f id hd c by
    funext id hd c; ring, h3]
  exact (add_le_add le_rfl (h1.trans (add_le_add le_rfl h2))).trans_eq (add_left_comm _ _ _)
theorem NN_sum {ι : Type} [Fintype ι] (u : ι → ℝ) (f : ι → Wt S) :
    ∑ k, u k * M.NN (f k) = M.NN fun id hd c i => ∑ k, u k * f k id hd c i := by
  simp only [NN, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold kw; split_ifs <;> simp [mul_sum, mul_left_comm]
theorem CC_sum {ι : Type} [Fintype ι] (u : ι → ℝ) (f : ι → S.Ty → S.Hd → S.Sl → ℝ) :
    ∑ k, u k * M.CC (f k) = M.CC fun id hd c => ∑ k, u k * f k id hd c := by
  simp only [CC, ← Law.E_mul, ← Law.E_sum, mul_sum, sum_mul, mul_assoc]
  exact Law.E_congr _ fun _ => sum_comm
theorem SI_sum {ι : Type} [Fintype ι] (n) (f : ι → M.X → M.Tapes → S.Item → ℝ) :
    ∑ k, M.SI n (f k) = M.SI n fun ω tp a => ∑ k, f k ω tp a := by
  simp only [SI, Mean, ← Law.E_sum]
  exact Law.E_congr _ fun _ => Law.E_congr _ fun _ => sum_comm
/-- The budget bound with the mean number of queries. -/
theorem budget_mean {Λ : Wt S} (Λ0 : ∀ id hd c i, 0 ≤ Λ id hd c i) {m : ℝ} (hm : S.Max Λ m) :
    M.NN Λ ≤ m * M.law.E fun H => M.t.nq H := by
  simp only [NN, Fintype.sum_prod_type, ← mul_sum]
  refine M.t.budget' S.oracle m _ fun s => ?_
  by_cases ex : ∃ c a H, M.At (s, c) H a
  · obtain ⟨c0, a0, H0, h0⟩ := ex
    rw [h0.oracle.1]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hm.2 _ _ (loc' h0.2.1).2.1 _ h0.2.2.2.1)
    rw [← univ_inter (S.slots _), ← sum_ite_mem]
    refine sum_le_sum fun c _ => ?_
    by_cases e : ∃ a H, M.At (s, c) H a
    · obtain ⟨a, H, h⟩ := e
      obtain rfl : a.c = c := h.2.2.1
      rw [h.kw, ← (cands h h0 rfl).1, ← (cands h h0 rfl).2.1, if_pos (slot_mem h.2.1)]
    · rw [kw, dif_neg e]; split_ifs; exacts [Λ0 _ _ _ _, le_rfl]
  · rw [sum_eq_zero fun c _ => dif_neg fun h => ex ⟨c, h⟩, mul_zero]; exact hm.1
include ok
theorem Xi0 {Wd : B.Kd → ℝ} (Wd0 : ∀ k, 0 < Wd k) {ψ : ℝ} (ψ0 : 0 ≤ ψ) (l) : 0 ≤ Xi B Wd ψ l :=
  add_nonneg (List.sum_nonneg (List.forall_mem_map.mpr fun i _ => by
    have := ok.W0; have := Wd0 (B.cls i); unfold xi Sys.cnt; split_ifs <;> positivity)) (mul_nonneg ψ0 (le_fold _).1)
theorem C_terms {Ψ} (wt : S.Weights Ψ) (T : ℝ) (T0 : 0 ≤ T) {Wd : B.Kd → ℝ} (Wd0 : ∀ k, 0 < Wd k) :
    M.CC (fun id hd c => T / Wd (B.cls id) * ((S.last id + 2) * S.w id hd c)) +
    T / S.W * M.CC (fun id hd c => (S.t id + 2) * S.wh id hd c) ≤ M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) *
      ((S.rp id hd c).n * (T * Xi B Wd (Ψ id hd c) (S.types id hd c))) := by
  have W0 := ok.W0
  rw [← one_mul (M.CC _), ← CC_lin]
  refine M.C_le _ _ (fun id hd c => by have := w0 ok id hd c; have := wh0 ok id hd c; have := Wd0 (B.cls id); positivity)
    (fun id hd c => mul_nonneg T0 (Xi0 B ok Wd0 (wt.Ψ0 _ _ _) _)) fun H a ha nl => ?_
  obtain ⟨ad, -, -, ru⟩ := ((loc' ha).2.2.2 _ _ (content ha)).2 nl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (wt.W _ _ _ _ ru) (le_fold _).1)) T0)
  generalize hx : List.foldr max (0 : ℝ) _ = x
  rw [← ad, List.map_map, ← List.sum_map_mul_right, ← List.sum_map_add, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun r hr => ?_
  have le : xi B Wd r.id ≤ x := hx ▸ (le_fold _).2 _ (List.mem_map_of_mem (ad ▸ List.mem_map_of_mem hr : r.id ∈ _))
  rw [← live_w, Function.comp, ← live_card, ← nsmul_eq_mul, ← sum_const, sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun c _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (one_le_w ok _ _ _)))) T0)
  unfold xi Sys.wh Sys.w; split_ifs <;> ring
theorem wide_time (n : ℕ) : M.space.Mean n (fun ω tp => 2 + ∑ a ∈ M.Need ω.1, ind (¬ S.leaf a.rc.id) *
    ind (∃ k, Holds B k a.rc.id a.rc.hd a.c) * M.rc ω.1 a + ∑ a ∈ M.Need ω.1, (M.fillTime ω tp a + ind (S.leaf a.rc.id))) ≤
    2 + M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * ind (∃ k, Holds B k id hd c))) +
      M.NN fun id hd c i => S.ΛL id hd c i + ind (i = S.last id) * ind (S.leaf id) := by
  have one := (M.SI_site n (fun id _ _ => ind (S.leaf id)) S.last fun _ _ _ => 1).trans_le (M.SS_le' n _ 1 _
    (fun _ _ _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun _ _ _ _ => Law.E_le _ fun _ => Law.E_le _ fun _ =>
      (mul_one _).trans_le (ind_le_one _))
  simp only [Pi.one_apply, mul_one] at one
  have two := (M.SI_add n _ _).trans_le ((add_le_add (M.fill_cost ok n) ((M.SI_mono n (f := fun _ _ a => ind (S.leaf a.rc.id))
    fun ω _ _ a ha => by obtain ⟨x, h1, h2, -⟩ := ex_site ha le_rfl; simp [site_eq.mpr ⟨h1, h2⟩]).trans one)).trans_eq
    (M.NN_add _ _).symm)
  rw [Mean_add, Mean_run, Law.E_add, Law.E_const]
  exact add_le_add (add_le_add le_rfl ((M.space.Mean_run 0 _).ge.trans
    (M.rc_le (fun id hd c => ind (∃ k, Holds B k id hd c)) fun _ _ _ => ind_nonneg _))) two

namespace Use
variable {B M} (U : Use B M)
omit ok in
theorem solved {ω : M.X} {tp} (w : Wins M ω tp) (h : U.Win ω.1) (ns : ¬ U.Short ω.1) (nh : ¬ ∃ k ∈ univ, U.HeadWin k ω) :
    U.Solved ω tp := by
  have chk : ∀ r b, M.Held ω r b → S.Check r b := by
    rintro r b (⟨o, ho, rfl⟩ | hs | ⟨a, ha, j, hj, rfl⟩)
    · exact M.top_ok _ w.1.2 _ ho
    · exact M.sim_ok _ _ hs
    · obtain ⟨b, -, -, v⟩ := w.2 a ha
      exact (v fun l => by simp [leaf_R ha l] at hj).1 j r hj
  have ft := fun r b (hb : U.Has ω r b) => hb.elim (fun hb => B.fit_of r b (chk r b hb) 0 (Nat.zero_le _)) fun m => (U.held_ok _ _ m).1
  have d0 := fun r b (hb : U.Has ω r b) => hb.elim (fun hb => (chk r b hb).1 0 (Nat.zero_le _)) fun m => (U.held_ok _ _ m).2
  let y : S.Qry × Option S.Sl → S.Port := fun q => if e : ∃ b r, U.Has ω r b ∧ key r = q then e.choose.y else default
  have ky : ∀ r b, U.Has ω r b → S.leaf r.id → b.y = y (key r) := fun r b hb l => by
    have e : ∃ b r', U.Has ω r' b ∧ key r' = key r := ⟨b, r, hb, rfl⟩
    obtain ⟨r', h1, h2⟩ := e.choose_spec
    obtain ⟨q, g⟩ := Prod.mk.inj h2
    have := B.bind r.id (grp r) (b.τ 0) (e.choose.τ 0) (ft r b hb) (g ▸ (Rec.of_q q).1 ▸ ft r' _ h1) rfl
      ((d0 r b hb).symm.trans ((Rec.of_q q).2.2.1.symm.trans ((Rec.of_q q).1 ▸ d0 r' _ h1)))
      (not_not.mp fun n => nh ⟨_, mem_univ _, r, b, hb, l, rfl, .inl ⟨r', _, h1, h2, found_iff.mpr n⟩⟩)
    exact (Prod.mk.inj (Sum.inl.inj this)).1.trans (show y (key r) = e.choose.y from dif_pos e).symm
  refine ⟨⟨w, h⟩, found_iff.mpr (U.witnessed _ w.1 h ns y _ ⟨?_, fun z hz => ky _ _ (.inl (.inl ⟨_, hz, rfl⟩)), fun z hz => ky _ _ (.inr hz),
    fun o p c R pl nl hc => ?_⟩)⟩
  swap
  · obtain ⟨a, ha, -, e1, e2, rfl, rfl⟩ := MainStatementsModel.every_slot M w.1 pl (node_fresh (M.accepted _ o p pl).1 nl) hc
    obtain ⟨b, -, -, v⟩ := w.2 a ha
    rw [← e1, ← e2]
    exact ⟨_, _, (v (e1 ▸ nl)).2, fun j r hj => ky _ _ (.inl (.inr (.inr ⟨a, ha, j, hj, rfl⟩)))⟩
  have k : ∀ z ∈ U.sel ω.1, ∃ x, (item M ω.1 z.1).bind (M.fill ω tp) = some x ∧ S.Rel z.1.id z.1.hd (y (key z.1)) x ∧
      (∀ x ∈ z.2, B.port x = B.out (y (key z.1))) ∧ ∃ t, B.fit z.1.id (grp z.1) (.first (y (key z.1)) t) := by
    intro z hz
    have c := U.cover _ w.1 h z hz
    obtain ⟨o, p, pl, eo⟩ := c.placed
    have ex : ∃ a ∈ M.Need ω.1, key a.rc = key z.1 := (M.need_all _ w.1.1 w.1.2 o p _ pl (eo ▸ c.fresh) (by
      rw [((M.accepted _ o p pl).2.2.1 (eo ▸ c.leaf)).1]; simp)).imp fun a h => ⟨h.1, Prod.ext (eo ▸ h.2.1) (by
        simp only [key]; rw [Bind.grp_need h.1, (Rec.of_q h.2.1).1, h.2.2, eo, grp])⟩
    have ei : item M ω.1 z.1 = some ex.choose := dif_pos ex
    obtain ⟨ha, kq⟩ := ex.choose_spec
    generalize ex.choose = a at *
    obtain ⟨q, g⟩ := Prod.mk.inj kq
    have e1 := (Rec.of_q q).1
    have e2 : a.rc.hd = z.1.hd := Sum.inl.inj (Qry.step.inj q).2.2.1
    obtain ⟨b, hb, f, -⟩ := w.2 a ha
    obtain ⟨⟨x, hx, rel⟩, -⟩ := f (e1 ▸ c.leaf)
    have hd : U.Has ω _ _ := .inl (opn_spec ha hb).2
    rw [← kq, ← ky _ _ hd (e1 ▸ c.leaf), ← e1, ← e2, ← g]
    refine ⟨x, by rw [ei]; exact hx, rel, fun η hη => B.head a.rc.id _ η b.y b.rt (ft _ _ hd) ?_ (not_not.mp fun n =>
      nh ⟨_, mem_univ _, _, b, hd, e1 ▸ c.leaf, rfl, .inr ⟨z, hz, η, hη, kq.symm, found_iff.mpr n⟩⟩), _, ft _ _ hd⟩
    have := c.opens η hη
    rwa [← (Rec.of_q q).2.2.1, d0 _ _ hd, ← e1, ← g] at this
  unfold wits
  generalize U.sel ω.1 = l at k
  induction l with
  | nil => exact .nil
  | cons z l ih =>
    obtain ⟨x, e, r⟩ := k z List.mem_cons_self
    rw [List.filterMap_cons, e]
    exact .cons r (ih fun z hz => k z (List.mem_cons_of_mem _ hz))

theorem split : M.law.P U.Win ≤ M.law.P U.Short + (M.space.PP.real (Ev (Wins M))ᶜ + M.space.PP.real (Ev U.Solved) +
    M.space.μ.P fun ω => ∃ k ∈ univ, U.HeadWin k ω) := by
  refine (Law.P_mono _ (B := fun H => U.Short H ∨ (U.Win H ∧ ¬ U.Short H)) fun H w => by tauto).trans
    ((Law.P_or _ _ _).trans (add_le_add le_rfl ?_))
  have s3 := M.space.real_cut 0 fun ω _ => U.Win ω.1 ∧ ¬ U.Short ω.1
  have s4 := M.space.real_cut 0 fun ω _ => ∃ k ∈ univ, U.HeadWin k ω
  rw [Mean_run] at s3 s4
  rw [show M.law.P _ = M.space.μ.E fun ω => ind (U.Win ω.1 ∧ ¬ U.Short ω.1) by
    simp only [space, Law.E_ext, Law.E_const]; rfl, ← s3, Law.P, ← s4]
  refine le_trans (MeasureTheory.measureReal_mono fun ω x => ?_)
    ((MeasureTheory.measureReal_union_le _ _).trans (add_le_add (MeasureTheory.measureReal_union_le _ _) le_rfl))
  exact or_iff_not_imp_right.mpr fun nh => or_iff_not_imp_left.mpr fun n =>
    (not_not.mp n).mono fun _ w => U.solved w x.1 x.2 nh
/-- The bound, with the mean number of queries to G. -/
theorem bound {Ψ} (wt : S.Weights Ψ) {Q T : ℕ} {N Ws m : ℝ} {Wd} (h : U.Hyp Q T N Ws Wd) (hm : S.Max (charge B Ψ T Ws Wd) m) :
    M.law.P U.Win ≤ M.law.P U.Short + M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) + flat B Q T N Ws Wd +
      m * M.law.E fun H => M.t.nq H := by
  have T0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have TW := div_nonneg T0 ok.W0.le
  have TW' := fun k => div_nonneg T0 (h.Wd0 k).le
  have u0 := div_nonneg T0 h.Ws0.le
  have wk := fun k id hd c => mul_nonneg (ind_nonneg (B.cls id = k)) (w0 ok id hd c)
  have one : ∀ (j : B.Kd) (f : B.Kd → ℝ) (x : ℝ), ∑ k, f k * (ind (j = k) * x) = f j * x := fun j f x => by simp [ind]
  have t0 := fun (ω : M.X) tp => add_nonneg (add_nonneg zero_le_two (sum_nonneg fun a (_ : a ∈ M.Need ω.1) => mul_nonneg
    (mul_nonneg (ind_nonneg (¬ S.leaf a.rc.id)) (ind_nonneg (∃ k, Holds B k a.rc.id a.rc.hd a.c))) (rc_nonneg ω.1 a)))
    (sum_nonneg fun a (_ : a ∈ M.Need ω.1) => add_nonneg (fillTime_nonneg ω tp a) (ind_nonneg (S.leaf a.rc.id)))
  have s1 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg u0 ((M.space.Mean_nonneg 0 t0).trans (wide_time B M ok 0)))
    (h.wide.trans ((mul_le_mul' le_rfl (M.space.MeanU_le t0 (wide_time B M ok))).trans_eq (ENNReal.ofReal_mul u0).symm))
  have s2 := (M.space.μ.P_exists univ U.HeadWin).trans (sum_le_sum fun k _ => (h.head k).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((M.space.Mean_run 0 _).ge.trans (M.rc_le (fun id hd c => ind (Holds B k id hd c)) fun _ _ _ =>
      ind_nonneg _))) (TW' k)))
  have s5 := U.split ok
  have s6 := M.not_open Q T h.hQ h.hT h.QT le_rfl
  have s7 := budget_mean M (fun id hd c i => ?_) hm
  swap
  · have := w0 ok id hd c; have := wh0 ok id hd c; have := ok.ε0 id i; have := ok.W0; have := h.Wd0 (B.cls id)
    have := wt.Ψ0 id hd c; have := Xi0 B ok h.Wd0 this (S.types id hd c); have := ind_nonneg (∃ k, Holds B k id hd c)
    have := h.Ws0; have := ind_nonneg (i = S.last id); have := ind_nonneg (S.leaf id)
    have := (S.rp id hd c).ζ0; have := (S.rp id hd c).n0
    have := ind_nonneg (i = 0); have := ind_nonneg (¬ S.leaf id ∧ i = S.io id)
    have := (ΛNL0 id hd c i).2
    have : 0 ≤ ∑ k, ind (Holds B k id hd c) / Wd k := sum_nonneg fun k _ => div_nonneg (ind_nonneg _) (h.Wd0 k).le
    unfold charge; positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨c1, h1⟩ : ∃ c, ∀ n, M.SI n _ ≤ c := ⟨_, M.dev_cost ok⟩
  obtain ⟨c2, h2, e2⟩ : ∃ c, (∀ n, M.SI n _ ≤ c) ∧ c = _ := ⟨_, M.col_cost ok, rfl⟩
  obtain ⟨c3, h3⟩ : ∃ c, ∀ n, M.SI n _ ≤ c := ⟨_, M.fill_cost ok⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((c1 + c2 + c3) / η)
  have n0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have small : (c1 + c2 + c3) / (k + 1 : ℕ) ≤ η := by
    rw [div_le_iff₀ n0]; rw [div_lt_iff₀ hη] at hk; push_cast; nlinarith
  have a1 := (M.space.compl_le (A := Good M) (B := Wins M) (fun _ _ _ p g => ⟨g.1, fun a ha => (g.2 a ha).imp
    fun b x => ⟨x.1, fun l => (x.2.1 l).wit x.1 p, x.2.2⟩⟩) (k + 1)).trans (fail_le M ok _ n0)
  have a2 := M.missed_le ok (k + 1) wt
  have a3 := M.dirty_le ok (k + 1)
  have a4 := M.caught_le ok _ n0
  have a5 := fun j => M.work (k + 1) (f := fun a => ind (B.cls a.rc.id = j) * a.w) (A := M.DevWin)
    (fun a => wk _ _ _ _) devTime_nonneg h.Z0 (TW' j) (fun _ _ _ _ => DevWin.mono)
    (le_trans (Bind.MeanU_mono _ fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ind_mono B.dev_win)
      (div_nonneg (wk _ _ _ _) h.Z0.le)) (h.dev j)) fun n =>
      dev_cost M n (fun id hd c => ind (B.cls id = j) * S.w id hd c) (wk j)
  replace a5 := sum_le_sum fun j (_ : j ∈ univ) => a5 j
  have a6 := M.work (k + 1) (f := Item.wh) (A := M.ColWin) (fun a => wh0 ok _ _ _) colTime_nonneg h.Z0 TW
    (fun _ _ _ _ => ColWin.mono) h.col h2
  have a8 := C_terms B M ok wt T T0 h.Wd0
  have a9 := M.SI_add (k + 1) (fun ω tp a => (a.w - 1) * ind (M.Caught ω tp a)) fun ω tp a => ind (M.Caught ω tp a)
  have b1 := div_le_div_of_nonneg_right (h1 (k + 1)) n0.le
  have b2 := div_le_div_of_nonneg_right (h2 (k + 1)) n0.le
  have b3 := div_le_div_of_nonneg_right (h3 (k + 1)) n0.le
  replace a5 : M.SI (k + 1) (fun ω tp a => a.w * ind (M.DevWin ω tp a)) ≤ N * S.wb * ∑ j, T / Wd j +
      M.NN (fun id hd c _ => T / Wd (B.cls id) * S.w id hd c) +
      M.CC (fun id hd c => T / Wd (B.cls id) * ((S.last id + 2) * S.w id hd c)) := by
    simp only [mul_add (_ / Wd _), sum_add_distrib, NN_sum, CC_sum, SI_sum, one] at a5
    refine le_trans (le_of_eq ?_) (a5.trans_eq ?_)
    · exact congrArg _ (by funext ω tp a; simp [ind])
    · rw [← sum_mul, mul_comm, add_assoc]
      exact congrArg _ (congrArg _ (congrArg _ (by funext id hd c; simp [ind])))
  simp only [mul_add (_ / Wd _), sum_add_distrib, NN_sum, mul_one] at s2
  have e : M.NN (charge B Ψ T Ws Wd) = M.NN (fun id hd c i => S.w id hd c * S.ε id i) +
      M.NN (fun id hd c _ => T / Wd (B.cls id) * S.w id hd c) +
      T / S.W * M.NN (fun id hd c i => ind (i = 0) * S.wh id hd c * S.ℓ id) +
      M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * ((1 + Ψ id hd c) * (S.rp id hd c).ζ)) +
      M.NN (fun id hd c i => ∑ k, T / Wd k * (ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * ind (Holds B k id hd c)))) +
      M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) *
        ((S.rp id hd c).n * (T * Xi B Wd (Ψ id hd c) (S.types id hd c)))) + T / Ws * (M.NN (fun id hd c i =>
      ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * ind (∃ k, Holds B k id hd c))) +
      M.NN fun id hd c i => S.ΛL id hd c i + ind (i = S.last id) * ind (S.leaf id)) := by
    simp only [← NN_mul, ← NN_add]
    refine congrArg _ ?_
    funext id hd c i
    have : ∑ k, T / Wd k * (ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * ind (Holds B k id hd c))) =
      ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * T * ∑ k, ind (Holds B k id hd c) / Wd k) := by
      simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; unfold charge; ring
  simp only [sub_mul (Item.w _) 1, one_mul, sub_add_cancel] at a2 a9
  simp only [SI_add, SI_div, add_div] at a1 a4 small
  rw [e2] at a6
  rw [e] at s7
  change M.space.PP.real _ ≤ _ at s1
  rw [flat, add_mul, one_mul]
  rw [mul_add, mul_add] at s1 a6
  rw [mul_add] at s7
  clear one hk
  linarith
end Use
end LoggedLedger
