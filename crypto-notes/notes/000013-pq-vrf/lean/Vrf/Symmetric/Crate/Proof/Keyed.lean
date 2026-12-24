import Vrf.Symmetric.Crate.Proof.Back
import Vrf.Symmetric.Crate.Proof.Counts
import Vrf.Vole.AesHide.Proof.Quantum.Top
/-! # The games for one key -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange Law.Calls
variable {In : Type} {u : Setting} [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] {ν q d h n : ℕ} {A : Foe In u}
  (side : Table (Ans expand In)) (k : Key) (s : Math.Bits 128)

section Generic
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} (e : (z : Z') → Prog Z V (V' z)) (g : Table (Two (Ans X In) V))
omit [Fintype In] [Fintype (St In)]
theorem val_pair {α : Type} (p : World (Ans X In) V α) : val g ((·, k) <$> p) = ((val g ((·, k) <$> p)).1, k) := by rw [val_map]
theorem opens_key : T.Opens (val g (run e (X.read _ (val g ((·, k) <$> run (In := In) e (X.commit _ s k))).1)))
    (val g ((·, k) <$> run (In := In) e (X.commit _ s k))).1 k := by
  simp only [val_map, run, val_via]; exact opens_commit ..
theorem mean_keygen (he h₁ h₂) (φ) : mean (fixed g (frame X In e he h₁ h₂).keygen) φ =
    mean (unif _) fun s => mean (unif Key) fun k => φ (val g ((·, k) <$> run (In := In) e (X.commit _ s k))) := by
  simp only [fixed_bind, Math.fixed_sample, mean_bind]
  exact mean_congr _ fun s _ => mean_congr _ fun k _ => by
    rw [fixed_eq_val _ (Hop.noDraw_map _ (plain_run X e he (plain_commit X _ h₁ h₂ s k))), mean_pure]
theorem pi_same {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [DecidableEq ι] : Subgaussian.pi (fun _ : ι => unif β) = unif (ι → β) :=
  PMF.ext fun v => by simp [Subgaussian.pi_apply, ENNReal.inv_pow]
theorem mean_lin {α : Type} (p : PMF α) {f g h : α → ℝ≥0∞} {a c : ℝ≥0∞} (H : ∀ x, f x ≤ g x + a + c * h x) :
    mean p f ≤ mean p g + a + c * mean p h := (mean_mono _ fun x _ => H x).trans_eq (by rw [mean_add, mean_add, mean_const, mean_mul])
end Generic
section
attribute [local irreducible] Vole.val run
abbrev both' (ω : Ω (params In u)) := Math.join side (tab ω)
def keyOn (ω : Ω (params In u)) : PK := (val (both' side ω) (commits k s)).1
def dataOn (ω : Ω (params In u)) : Data := val (both' side ω) ((frameOf In u).read (keyOn side k s ω))
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem commits_eq (ω : Ω (params In u)) : val (both' side ω) (commits k s) = (keyOn side k s ω, k) := 
  val_pair k (both' side ω) (run (shared (params In u)) (expand.commit _ s k))
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem on_salts (ω : Ω (params In u)) (L c) : keyOn side k s (salts L c ω) = keyOn side k s ω ∧ dataOn side k s (salts L c ω) = dataOn side k s ω := by
  have e : keyOn side k s (salts L c ω) = keyOn side k s ω := congrArg (·.1) (free_salts side ω (quiet k 0 s).2.2 ..)
  exact ⟨e, by rw [dataOn, e]; exact free_salts side ω (quiet k _ s).1.2 ..⟩
attribute [local irreducible] NoDraw in
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem crateKeygen_eq (ω : Ω (params In u)) (φ) : mean (fixed (both' side ω) (frameOf In u).keygen) φ =
    mean (unif _) fun s => mean (unif Key) fun k => φ (keyOn side k s ω, k) :=
  (mean_keygen (X := expand) (shared (params In u)) (both' side ω) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream φ).trans (mean_congr _ fun s _ => mean_congr _ fun k _ => congrArg φ (commits_eq side k s ω))
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem valid_st (ω : Ω (params In u)) (x : In) : Valid (st side k (keyOn side k s ω) (dataOn side k s ω) x) k :=
  ⟨opens_key (X := expand) k s (shared (params In u)) (both' side ω), rfl⟩
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem dataOn_eq (ω : Ω (params In u)) : dataOn side k s ω = val (both' side ω) ((frameOf In u).read (keyOn side k s ω)) := rfl
end
attribute [local irreducible] keyOn dataOn commits
omit [Fintype In] in
/-- The salts of true names may be drawn at the whole statements. -/
theorem mean_mixed (Ψ : Ω (params In u) → ℝ≥0∞) : mean (μ _) Ψ = mean (μ _) fun ω => mean (unif (St In → Dg)) fun T =>
    Ψ (salts (fun _ => True) (mixed side ω k (keyOn side k s ω) (dataOn side k s ω) T) ω) := by
  have i₁ : Involutive fun x : Ω (params In u) × (St In → Dg) => (salts (fun _ => True) x.2 x.1, fun s => x.1.1 (.salt s)) := fun x =>
    Prod.ext (Prod.ext (funext fun z => by cases z <;> simp [salts]) rfl) (funext fun s => by simp [salts])
  let S (ω : Ω (params In u)) := st side k (keyOn side k s ω) (dataOn side k s ω)
  let f (x : Ω (params In u) × (St In → Dg)) : Ω (params In u) × (St In → Dg) :=
    (salts (fun a => a = S x.1 a.x) (fun a => x.2 a.name) x.1, mixed side x.1 k (keyOn side k s x.1) (dataOn side k s x.1) x.2)
  have i₂ : Involutive f := fun x => by
    have e : S (f x).1 = S x.1 := by simp only [S, f, on_salts]
    refine Prod.ext (Prod.ext (funext fun z => ?_) rfl) (funext fun a => ?_)
    · cases z <;> try rfl
      next a =>
        show (if a = S (f x).1 a.x then mixed side x.1 k _ _ x.2 a.name else if a = S x.1 a.x then _ else _) = _
        rw [e]
        split
        · next b => exact (if_pos (congrArg Stmt.name b)).trans (congrArg (fun a => x.1.1 (.salt a)) b.symm)
        · rfl
    · show (if a = (S (f x).1 a.x).name then (if S (f x).1 a.x = S x.1 (S (f x).1 a.x).x then x.2 (S (f x).1 a.x).name else _)
        else if a = (S x.1 a.x).name then _ else _) = _
      rw [e]
      split
      · next b => exact (if_pos rfl).trans (congrArg _ b.symm)
      · rfl
  refine .trans (mean_congr _ fun ω _ => (mean_const (unif (St In → Dg)) _).symm) ((mean_invol _ i₁ fun x => Ψ x.1).symm.trans
    ((mean_invol _ i₂ fun x => Ψ (salts (fun _ => True) x.2 x.1)).symm.trans (mean_congr _ fun ω _ => mean_congr _ fun T _ => congrArg Ψ ?_)))
  exact Prod.ext (funext fun z => by cases z <;> first | exact (if_pos trivial).trans (if_pos trivial).symm | rfl) rfl
/-- The real game if w holds, and else the ideal one, for the key k. -/
def gameOn (A : Foe In u) (w : Prop) : ℝ≥0∞ := mean (μ _) fun ω => mean (Normal.drawn (unif Dg) (Prod.fst <$> Normal.play (valued In u) id Normal.named
  (both' side ω) w A.shadow (fun _ => keyOn side k s ω, fun _ => (k, k)))) ind
def pureOn (A : Foe In u) (w : Prop) (ω : Ω (params In u)) (t : Own In) : ℝ≥0∞ := let pk := keyOn side k s ω; let d := dataOn side k s ω
  mean (lawWith (fun c L => PMF.pure (bareAns side ω k pk d t w L c, nextOf side k pk d L c)) (A.shadow fun _ => pk) []) fun r => ind r.1
theorem gameOn_eq (w) : gameOn side k s A w = mean (μ _) fun ω => mean (unif (Own In)) (pureOn side k s A w ω) := by
  rw [gameOn, mean_mixed side k s]
  refine mean_congr _ fun ω _ => .trans (mean_congr _ fun T _ => ?_) (mean_unif_prod ..).symm
  rw [Normal.drawn, law_random_pi, pi_same, mean_bind, (on_salts ..).1]
  exact mean_congr _ fun t _ => canon_eq (t := (T, t)) (dataOn_eq ..) w _
variable (hA : A.Caps Sum.isLeft 1 q d h) (hn : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n)
include hA in
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem pure_le (w w' ω t T) {τ : ℝ} (hτ : 0 < τ) : pureOn side k s A w ω t ≤ pureOn side k s A w' ω t + .ofReal (τ / 2) +
    .ofReal ((4 * d + 1) / (2 * τ)) * mean (lawWith (shut k side ω T) (finder (q + 1) k (keyOn side k s ω) (dataOn side k s ω) t A) []) fun r => ind r.1 := by
  set pk := keyOn side k s ω; set D := dataOn side k s ω
  have a := three_hosts A (fun _ => pk) hA [] (veiledAns side ω k pk D t) (bareAns side ω k pk D t w) (bareAns side ω k pk D t w')
    (acts ω T t (valid_st side k s ω)).still _ (bare_off side ω k pk D t w) (bare_off side ω k pk D t w')
  have b := (acts ω T t (valid_st side k s ω)).finds (guess := guess pk) (n := q + 1) (win := fun l τ => Wins (q + 1) k pk side l τ.1) (by omega)
    (fun L c g l _ hg ok len m => ⟨g, by rwa [List.take_of_length_le len], ?_, ok⟩) _ (hA.2 fun _ => pk) (by omega) [] A.start (by simp [Fit])
  · rw [law_finder _ _ _ _ (fun _ _ => rfl)]
    have top {α} (m : PMF α) (f : α → Prop) : mean m (fun r => ind (f r)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)
    generalize hx : mean (lawWith _ (watched pk t A) _) _ = F
    have hF : F ≠ ⊤ := hx ▸ top _ _
    have c := (le_of_abs_le a).trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hF (b.trans_eq hx)) (by positivity))).trans
      (root_le (by positivity) hτ))
    have t₁ : pureOn side k s A w ω t ≠ ⊤ := top _ _
    have t₂ : pureOn side k s A w' ω t ≠ ⊤ := top _ _
    change (pureOn side k s A w ω t).toReal - (pureOn side k s A w' ω t).toReal ≤ _ at c
    generalize pureOn side k s A w ω t = X at c t₁ ⊢; generalize pureOn side k s A w' ω t = Y at c t₂ ⊢
    rw [← ENNReal.ofReal_toReal t₁, ← ENNReal.ofReal_toReal t₂,
      ← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_right_comm] at c
    linarith
  · simp only [List.mem_map, not_exists, not_and]
    unfold guess at hg
    split at hg <;> [split at hg; split at hg; cases hg] <;> cases hg
    next e => exact e.2.2
    next e => exact e.2
attribute [local irreducible] NoDraw in
omit [Fintype (Pt (params In u))] in
theorem veiled_player (ω : Ω (params In u)) : (mean (unif (Own In)) fun t => mean (unif (St In → Dg)) fun T =>
      mean (lawWith (shut k side ω T) (finder (q + 1) k (keyOn side k s ω) (dataOn side k s ω) t A) []) fun r => ind r.1) =
    mean (fixed (both' side ω) ((veiled (P := params In u) (player (q + 1) k A s)).via (proving (wit k) (ops _).prove))) ind := by
  refine (mean_comm ..).trans (.trans ?_ (veiled_shut k side ω _).symm)
  refine mean_congr _ fun T _ => ?_
  rw [player, lawWith_seq, law_lifts (shut_lifts k side ω T []) (quiet k 0 s).2.1 (quiet k 0 s).2.2, PMF.pure_bind,
    commits_eq, lawWith_seq, law_lifts (shut_lifts k side ω T []) (quiet k (keyOn side k s ω) s).1.1 (quiet k (keyOn side k s ω) s).1.2, PMF.pure_bind,
    lawWith_sample_seq, mean_bind, ← dataOn_eq]
variable (ν q A) in
def predOn : ℝ≥0∞ := mean (μ _) fun ω => mean (unif (In → Padded.Pads (params In u))) fun a =>
  mean (fixed (both' side ω) ((predictor ν A (keyOn side k s ω)).serve (probed In u).host (keyOn side k s ω, (k, a), []) >>= fun r =>
    (probed In u).predicts (q + 1) r.1 r.2)) ind
include hA hn in
theorem good_le (hc : u.Crate) (hw : u.Wired) (hν : 0 < ν) (good : offset k ≠ 0 ∧ offset k ≠ num 1) (w w') {τ : ℝ} (hτ : 0 < τ) :
    gameOn side k s A w ≤ gameOn side k s A w' + .ofReal (τ / 2) + .ofReal ((4 * d + 1) / (2 * τ)) * (predOn ν q A side k s +
      .ofReal (quantumErr (params In u) ν n (work q d (h + 1280 + n * npHide (params In u) : ℕ)))) := by
  obtain ⟨ok, ex, -⟩ := sets In u hc hw
  have : ∀ g, Nonempty (Ans expand In g) := fun g => ⟨side g⟩
  have H := quantumHides _ ν _ _ (.fixed side) (wit k) _ 1 q d _ n ok ex (constraints In _).2.1 hν (Math.steady_fixed _)
    (fun s => ⟨trivial, fun x hx => by
      split at hx <;> cases hx
      next v => exact ⟨holds_witness v, fun _ => (head_witness s k).trans_ne good.1⟩⟩)
    (fun s x hx => by split at hx <;> cases hx; exact (head_witness s k).symm ▸ good) (plays_player hA hn (q + 1) k s)
  dsimp only at H
  rw [pr_tabled, pr_tabled, pr_fixed, pr_fixed, Nat.cast_one, one_mul] at H
  have top {α} (m : PMF α) (f : α → PMF Prop) : mean m (fun r => mean (f r) ind) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _)
  have sim : (mean (μ _) fun ω => mean (fixed (both' side ω) ((simulate ν (player (q + 1) k A s)).via (replies (wit k)))) ind) = predOn ν q A side k s :=
    mean_congr _ fun ω _ => (mean_const ..).symm.trans (mean_congr _ fun a _ => .trans
      (congrArg (mean · ind) (((Padded.alike _ ν _ _ _ (wit k) (fun s => a s.x) ok).1 _).fixed_eq _).symm)
      (sim_eq side ω k a hν _ A s (commits_eq side k s ω) (dataOn_eq side k s ω ▸ valid_st side k s ω)))
  have H' := ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (le_of_abs_le H))
  rw [ENNReal.ofReal_toReal (top _ _), ENNReal.ofReal_add ENNReal.toReal_nonneg ((abs_nonneg _).trans H), ENNReal.ofReal_toReal (top _ _), sim] at H'
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right H' _))
  simp only [gameOn_eq, ← veiled_player]
  refine mean_lin _ fun ω => mean_lin _ fun t => ?_
  simpa only [mean_const] using mean_lin (unif (St In → Dg)) fun T => pure_le side k s hA w w' ω t T hτ
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem badOffset_le : mean (unif Key) (fun k => ind (¬ (offset k ≠ 0 ∧ offset k ≠ num 1))) ≤ .ofReal (2 / 2 ^ 128) := by
  have one (δ) : mean (unif Key) (fun k => ind (offset k = δ)) = .ofReal (1 / 2 ^ 128) := by
    rw [← mass_offset δ, Core.mass, ← mean_ind, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _))]
  refine (mean_mono _ fun k _ => (ind_mono fun x => by tauto).trans (ind_or_le (offset k = 0) (offset k = num 1))).trans ?_
  rw [mean_add, one, one, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
end Vrf.Symmetric.AsconVrf
