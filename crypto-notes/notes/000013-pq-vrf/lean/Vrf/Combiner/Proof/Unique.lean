import Vrf.Combiner.Proof.Fixed
import Vrf.Core.Proof.Unique
import Vrf.Qrom.Proof.Normal.LateBy
import Vrf.Qrom.Proof.Played.Aside
/-! # Uniqueness and bias -/
noncomputable section
namespace Vrf.Combiner
open Classical Vrf.Core Vrf.Core.Proof Vrf.Qrom Function
open Common hiding right
open scoped ENNReal
variable {Q M Z α β : Type} {R : Q → Type} {V : Z → Type}

theorem or_le (p : PMF α) {P P' P'' : α → Prop} (h : ∀ a, P a → P' a ∨ P'' a) :
    (p.bind fun a => .pure (P a)) True ≤ (p.bind fun a => .pure (P' a)) True + (p.bind fun a => .pure (P'' a)) True := by
  simp only [← mean_ind_true, mean_bind, mean_pure]; exact (mean_ind_mono _ fun a _ => h a).trans (mean_ind_or_le ..)
theorem pairUnique : PairUnique := by
  refine fun Q X R S T N E hE s t => ⟨fun Y μ A => ?_, fun a b A => Normal.pr_le_of hE fun g => ?_⟩
  · simp only [Verifier.forks, bind_map_left, Normal.aside_bind, ← Normal.beside_pr]
    refine Normal.pr_le_of (Normal.tabled_beside hE _) fun g => ?_
    simp only [fx_bind, name, Normal.fixed_outer, fx_left, Hop.fixed_eval _ (s ..), Hop.fixed_eval _ (t ..), PMF.pure_bind, fx_pure, PMF.pure_map, first, second]
    refine or_le _ fun c => ?_
    generalize Hop.eval _ (S.verify _ _ c.1.2.2.1) = y, Hop.eval _ (S.verify _ _ c.2.1) = y', Hop.eval _ (T.verify _ _ c.1.2.2.2) = w,
      Hop.eval _ (T.verify _ _ c.2.2) = w'
    rcases y with _ | y <;> rcases y' with _ | y' <;> rcases w with _ | w <;> rcases w' with _ | w' <;> simp [twin]
    exact fun h => by_contra fun n => by obtain ⟨rfl, rfl⟩ : y = y' ∧ w = w' := (by simpa using n); exact h rfl
  · have one {S : Verifier Q R} (s : Plain S) (a : S.Truth) (l : List S.Claim) := fx_anyOf g l (f := fun c => do
      let v ← S.verify c.1 c.2.1 c.2.2; let t ← a.at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)) fun c => by
        rw [fx_bind, Hop.fixed_eval _ (s ..), PMF.pure_bind, fx_bind, Hop.fixed_eval _ (a.plain ..), PMF.pure_bind, fx_pure]
    have two (l : List (checks N).Claim) := fx_anyOf g l (f := fun c => do
      let v ← (checks N).verify c.1 c.2.1 c.2.2; let t ← (truth N a b).at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)) fun c => by
        simp only [truth, fx_bind, Hop.fixed_eval _ (s ..), Hop.fixed_eval _ (t ..), Hop.fixed_eval _ (a.plain ..), Hop.fixed_eval _ (b.plain ..),
          PMF.pure_bind, fx_pure]; rfl
    simp only [bind_map_left, fx_bind, one s, one t, two]
    refine or_le _ fun l ⟨c, m, h⟩ => ?_
    simp only [List.mem_map, exists_exists_and_eq_and]; rw [← exists_or]
    refine ⟨c, and_or_left.1 ⟨m, by_contra fun n => ?_⟩⟩
    simp only [first, second, not_or, not_and, not_not] at n
    exact h.2 (by rw [← n.1 fun e => h.1 (by rw [e]; rfl), ← n.2 fun e => h.1 (by rw [e]; exact Option.bind_fun_none _)])
theorem pairUnbiased : PairUnbiased := fun Q X Y Note R S T N E μ t u m χ want A ε j q d h hE s s' h0 hχ c =>
  (Normal.By.late Q _ Y Note R (checks N) (name N) Prod.snd E μ (truth N t u) m χ want A ε j q d h (fun _ _ => ⟨trivial, rfl⟩) hE h0 hχ c).trans
    (by gcongr; exact (pairUnique Q X R S T N E hE s s').2 t u _)

/-- At a table, what a logged run gives: its value, and points that it called. -/
theorem logged_bind (g : Table V) (p : Prog Z V α) (f : α → Prog Z V β) (r) (h : r ∈ (fixed g (Qrom.logged (p >>= f))).support) :
    ∃ a ∈ (fixed g (Qrom.logged p)).support, ∃ b ∈ (fixed g (Qrom.logged (f a.1))).support, r.1 = b.1 ∧ a.2 ⊆ r.2 ∧ b.2 ⊆ r.2 := by
  induction p generalizing r with
  | ret a => exact ⟨(a, []), by simp [Qrom.logged, fixed], r, h, rfl, List.nil_subset _, fun _ h => h⟩
  | draw l k ih =>
    obtain ⟨c, hc, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨a, ha, x⟩ := ih c r h; exact ⟨a, (PMF.mem_support_bind_iff _ _ _).2 ⟨c, hc, ha⟩, x⟩
  | ask z k ih =>
    have h : r ∈ (fixed g ((fun r => (r.1, z :: r.2)) <$> Qrom.logged (k (g z) >>= f))).support := h
    rw [fx_map, PMF.mem_support_map_iff] at h; obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨a, ha, b, hb, e, s1, s2⟩ := ih _ s hs
    refine ⟨(a.1, z :: a.2), ?_, b, hb, e, List.cons_subset_cons _ s1, fun _ h => .tail _ (s2 h)⟩
    show _ ∈ (fixed g ((fun r => (r.1, z :: r.2)) <$> Qrom.logged (k (g z)))).support
    rw [fx_map, PMF.mem_support_map_iff]; exact ⟨a, ha, rfl⟩
theorem logged_anyOf (g : Table V) (l : List α) (f : α → Prog Z V Prop) (r) (h : r ∈ (fixed g (Qrom.logged (anyOf l f))).support) (w : r.1) :
    ∃ a ∈ l, ∃ s ∈ (fixed g (Qrom.logged (f a))).support, s.1 ∧ s.2 ⊆ r.2 := by
  induction l generalizing r with
  | nil => rw [show fixed g (Qrom.logged (anyOf [] f)) = .pure (False, []) from rfl, PMF.mem_support_pure_iff] at h; subst h; exact w.elim
  | cons a l ih =>
    obtain ⟨u, hu, b, hb, e, s1, s2⟩ := logged_bind g _ _ r h
    obtain ⟨v, hv, c, hc, e', s3, -⟩ := logged_bind g _ _ b hb
    rw [show fixed g (Qrom.logged (pure (u.1 ∨ v.1))) = .pure (u.1 ∨ v.1, []) from rfl, PMF.mem_support_pure_iff] at hc; subst hc
    rcases (cast (e.trans e') w : u.1 ∨ v.1) with x | x
    · exact ⟨a, .head _, u, hu, x, s1⟩
    · obtain ⟨a, ha, s, hs, y, z⟩ := ih v hv x; exact ⟨a, .tail _ ha, s, hs, y, fun _ m => s2 (s3 (z m))⟩
theorem via_anyOf (l : List α) (f : α → Prog Q R Prop) (h : (x : Q) → Prog Z V (R x)) : (anyOf l f).via h = anyOf l fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (via_bind ..).trans (congrArg _ (funext fun _ => (via_bind ..).trans (congrArg (· >>= _) ih)))

namespace Curve
variable (κ : Curve)
theorem log_spec (Y : κ.G) : Y = κ.log Y • κ.B := by
  have : ∃ x : ZMod κ.ℓ, Y = x • κ.B := let ⟨x, h⟩ := (finrank_eq_one_iff_of_nonzero' _ κ.base).1 κ.line Y; ⟨x, h.symm⟩
  rw [log, dif_pos this]; exact this.choose_spec
/-- The challenge has a response for a false Γ. -/
def Good (v : Fin 5 → κ.G) (c : Fin κ.C) : Prop := v 2 ≠ κ.log (v 0) • v 1 ∧
  ∃ z : ZMod κ.ℓ, v 3 = z • κ.B - κ.scalar c • v 0 ∧ v 4 = z • v 1 - κ.scalar c • v 2
theorem good_one (v) : {c | κ.Good v c}.encard ≤ 1 := Set.encard_le_one_iff.2 fun c c' ⟨n, s, a, b⟩ ⟨_, s', a', b'⟩ => by
  have e1 := a.symm.trans a'; have e2 := b.symm.trans b'
  generalize κ.log (v 0) = x, κ.log_spec (v 0) = e at n
  simp only [e, smul_smul, ← sub_smul] at e1
  have e1 := smul_left_injective _ κ.base e1
  have : (κ.scalar c - κ.scalar c') • (v 2 - x • v 1) = 0 := by
    have s1 : s = s' + (κ.scalar c - κ.scalar c') * x := by linear_combination e1
    rw [s1] at e2; linear_combination (norm := module) -e2
  have := congrArg ZMod.val (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 n)))
  rw [scalar, scalar, ZMod.val_natCast_of_lt (c.2.trans_le κ.short), ZMod.val_natCast_of_lt (c'.2.trans_le κ.short)] at this
  exact Fin.ext this
theorem mean_good (v) : mean (unif (Fin κ.C)) (fun c => ind (κ.Good v c)) ≤ .ofReal (1 / κ.C) := by
  have := mean_unif_set _ 1 (κ.good_one v)
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast NeZero.pos _)]; simpa using this
theorem plain {point : M → Prog Q R κ.G} (h : ∀ m, NoDraw (point m)) : Plain (κ.ecvrf point).toVerifier := fun _ m _ =>
  Hop.noDraw_bind (Hop.noDraw_via (h m) fun _ _ => trivial) fun _ _ => trivial
end Curve
theorem ecvrfUnique : EcvrfUnique := fun Q M R κ point nd E j q d h n A hE hs c => by
  rw [Verifier.wrong, bind_congr_leaves hs fun l w => congrArg (anyOf · _) (List.take_of_length_le w).symm, Curve.oracles, Normal.world,
    Normal.beside_pr, div_eq_mul_one_div]
  refine Normal.pr_le_const hE (mul_nonneg (sq_nonneg _) (by positivity)) fun g => ?_
  rw [Math.fixed_aside]
  simp only [via_bind, via_anyOf, Curve.truth, Truth.left, Curve.challenge, Normal.left_fill, Normal.right_fill, via_map, via_pure,
    Normal.via_noDraw g (nd _), pure_bind, map_pure, LawfulMonad.bind_assoc]
  refine (lucky _ _ (fun _ : M × (Fin 5 → κ.G) => Fin κ.C) _ (fun G z => κ.Good z.2 (G z)) _ _ all (j * 1) q d (1 * h) n (1 / κ.C) (by positivity)
    ⟨fun _ _ _ => rfl, fun G z => by simpa only [update_self] using κ.mean_good z.2⟩
    (c.via (f := Math.fill g) (k := 1) fun | .inl _ => trivial | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun l => ?_)
    fun G _ l _ r hr w => ?_).trans_eq (by rw [mul_one, one_mul])
  · exact calls_mono (calls_anyOf (k := 1) _ fun c => ⟨le_rfl, fun _ => trivial⟩) (by rw [mul_one]; exact List.length_take_le _ _)
  · obtain ⟨⟨Y, x, Γ, c, s⟩, -, u, hu, w, sub⟩ := logged_anyOf G _ _ r hr w
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    refine ⟨_, sub (.head _), ?_⟩
    dsimp only at w; split_ifs at w with t
    · exact ⟨fun e => w.2 (congrArg some e), s, by dsimp only; rw [t.1]; rfl, by dsimp only; rw [t.1]; rfl⟩
    · exact absurd rfl w.1
theorem ecvrfCorrect : EcvrfCorrect := fun Q M R κ point E m hE h => by
  refine ⟨le_antisymm (Normal.pr_le_const hE le_rfl fun g => ?_) (E.pr_nonneg _), κ.plain fun m => (h m).1, fun _ _ m =>
    ⟨Hop.noDraw_map _ (Hop.noDraw_via (h m).1 fun _ _ => trivial), Hop.leaves_map _ fun _ => nofun⟩⟩
  have n := leaves_eval (fun z => g (.inl z)) (h m).1 (h m).2
  obtain ⟨G, hG⟩ : ∃ G : _ → Fin κ.C, ∀ v, fixed g (κ.challenge m v) = .pure (G v) := ⟨fun v => g (.inr (m, v)), fun _ => rfl⟩
  simp only [Scheme.fails, hG, fx_bind, fx_map, fx_left, fx_sample, fx_pure, Hop.fixed_eval _ (h m).1, PMF.pure_map,
    PMF.pure_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, Option.elim, ← mean_ind_true, mean_bind, mean_pure, add_smul, mul_smul, add_sub_cancel_right]
  simp [n, κ.base]
theorem hybridUnique : HybridUnique := fun Q M X Y R κ point S N E μ j q d h A hE fin nd s c => by
  have tb : Quantum.Tabled (κ.oracles E M) all := Normal.tabled_beside hE _
  refine ((pairUnique _ X _ _ _ N _ tb s (κ.plain nd)).1 Y μ A).trans (add_le_add le_rfl ?_)
  refine ((forksAreWrong _ _ _ tb).1 _ (κ.truth point nd) _).trans (ecvrfUnique Q M R κ point nd E j q d h 2 _ hE ?_ ?_)
  · show Leaves _ ((thenDo _).run _ ()); rw [thenDo_run]; exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl
  · show Counted _ _ _ _ _ _ ((thenDo _).run _ ()); rw [thenDo_run, bind_map_left]
    refine ((closed _ _ _ _ _ _).2 _ _ _ _ ((asides Unit _ _ _ _ _ _ all Sum.isRight j q d h (.inr ?_)).2 _ ?_)).2.2.1 _ _ 0 fun _ => trivial
    · rintro (z | z) -; exacts [fin z, inferInstanceAs (Finite (Fin _))]
    · convert c using 1 <;> funext z <;> rcases z with (z | z) | z <;> rfl
theorem hybridUnbiased : HybridUnbiased := fun Q M X Y Note R κ point S N E μ t m χ want A ε q d h hE fin nd s h0 hχ c => by
  have en := enters _ _ _ _ A _ 1 q d h c
  refine (pairUnbiased _ X Y Note _ _ _ N _ μ t (κ.truth point nd) m χ want A.shadow ε 1 q d h (Normal.tabled_beside hE _) s (κ.plain nd) h0 hχ
    (en.1 () _ _ (fun _ u => u) ?_)).trans ?_
  · rintro ((x | z) | x) u <;> first | rfl | cases u
  rw [Nat.cast_one, one_mul]
  refine add_le_add (add_le_add (add_le_add le_rfl (add_le_add le_rfl ?_)) le_rfl) le_rfl
  let L := Normal.toClaimsBy (S := checks N) (N := Note) (name N) μ χ
  refine (ecvrfUnique Q M R κ point nd E (1 * 1) q d (0 + 0 + 0 + 1 * h + 0) m _ hE ?_ (((closed _ _ _ _ _ _).2 _ _ _ _
    ((asides Unit _ _ _ _ _ _ all Sum.isRight _ q d _ (.inr ?_)).2 _ (en.2 _ _ _ _ ⟨L.σ, L.first, L.host, L.last⟩ _ _ 1 0 0 0 () ?_
      (own_zero ?_ _ _) fun _ _ => trivial))).2.2.1 _ _ 0 fun _ => by trivial)).trans_eq (by simp)
  · refine leaves_map' (P := (·.length ≤ m)) (leaves_map' (leaves_served (P := (·.length ≤ m)) ?_ _ _) fun _ => id) fun _ w => by simpa using w
    refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun ⟨p, s⟩ _ => ?_
    cases s; exacts [Nat.zero_le _, (List.length_filterMap_le ..).trans_eq List.length_finRange]
  · rintro (z | z) -; exacts [fin z, inferInstanceAs (Finite (Fin _))]
  · rintro ((x | z) | x) s u <;> first | exact (Bool.false_ne_true u).elim | (refine ⟨_, ?_, rfl⟩; exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩)
  · rintro (x | x) s u
    · exact (u rfl).elim
    · cases s; exacts [fun _ _ => trivial, trivial]
theorem pairCorrect : PairCorrect := fun Q X R S T N E K k k' x c hE s t a b => Normal.pr_le_of hE fun g => by
  simp only [Scheme.fails, fx_bind, Hop.fixed_eval _ (a ..).1, Hop.fixed_eval _ (b ..).1, PMF.pure_bind, fx_pure, PMF.bind_bind, ← mean_ind_true, mean_bind]
  rw [← mean_add_const]
  refine mean_mono _ fun ⟨⟨p, _⟩, _⟩ _ => ?_
  rw [add_comm, ← mean_add_const]
  refine mean_mono _ fun ⟨⟨r, _⟩, _⟩ _ => ?_
  cases p <;> cases r <;> simp only [twin, Option.bind, Option.map, Option.elim, fx_pure, mean_pure, ind_true, le_add_self, le_self_add, fx_map, fx_bind,
    Hop.fixed_eval _ (s ..), Hop.fixed_eval _ (t ..), PMF.pure_bind, PMF.pure_map]
  refine (ind_mono fun w => by_contra fun n => ?_).trans (ind_or_le ..)
  simp only [not_or, not_not] at n
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 n.1.1; obtain ⟨y', e'⟩ := Option.ne_none_iff_exists'.1 n.2.1
  rw [← n.1.2, ← n.2.2, e, e'] at w; simp at w
end Vrf.Combiner
