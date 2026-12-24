import Vrf.Symmetric.ManyCrate.Proof.Back
import Vrf.Symmetric.ManyCrate.Proof.Counts
import Vrf.Symmetric.Crate.Proof.Keyed
import Vrf.Symmetric.ManyIdeal.Proof.Bad
/-! # The games for one list of keys -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange Law.Calls
variable {In : Type} {u : Setting} [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] {N ν q d h n : ℕ} {A : Foe In u N}
  (side : Table (Ans expand In)) (y : Seeds N)

abbrev ks : Fin N → Key := fun i => (y i).2
abbrev sds : Fin N → Math.Bits 128 := fun i => (y i).1
def keyOn (ω : Ω (params In u)) : Fin N → PK := fun i => AsconVrf.keyOn side (y i).2 (y i).1 ω
def dataOn (ω : Ω (params In u)) : Fin N → Data := fun i => AsconVrf.dataOn side (y i).2 (y i).1 ω
section
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)]
theorem commit_seed {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} (e : (z : Z') → Prog Z V (V' z))
    (g : Table (Two (Ans X In) V)) (k s) : (val g ((·, k) <$> run (In := In) e (X.commit _ s k))).1.1 = s := by
  simp only [val_map, run, Keys.Expand.commit, via_bind, val_bind, via_pure, val_pure]
attribute [local irreducible] Vole.val run in
theorem seeds_eq (ω : Ω (params In u)) : sds y = fun i => (keyOn side y ω i).1 := funext fun i =>
  (commit_seed (X := expand) (shared (params In u)) (both' side ω) (y i).2 (y i).1).symm
attribute [local irreducible] AsconVrf.keyOn AsconVrf.dataOn commits
theorem keys_eq (ω : Ω (params In u)) : (fun i => (val (both' side ω) (allKeys y) i).1) = keyOn side y ω := by
  funext i; rw [val_each]; exact congrArg (·.1) (commits_eq ..)
theorem dataOn_eq (ω : Ω (params In u)) : dataOn side y ω = val (both' side ω) (allRead (keyOn side y ω)) := by
  rw [val_each]; funext i; exact AsconVrf.dataOn_eq ..
theorem data_at (ω : Ω (params In u)) (i) : dataOn side y ω i = val (both' side ω) ((frameOf In u).read (keyOn side y ω i)) := AsconVrf.dataOn_eq ..
theorem on_salts (ω : Ω (params In u)) (L c) : keyOn side y (salts L c ω) = keyOn side y ω ∧ dataOn side y (salts L c ω) = dataOn side y ω :=
  ⟨funext fun _ => (AsconVrf.on_salts ..).1, funext fun _ => (AsconVrf.on_salts ..).2⟩
theorem valid_st (ω : Ω (params In u)) (e) : Valid (st side (ks y) (keyOn side y ω) (dataOn side y ω) e) (ks y e.1) := AsconVrf.valid_st ..
theorem keys_law (ω : Ω (params In u)) : fixed (both' side ω) (each N fun _ => (frameOf In u).keygen) =
    (unif (Seeds N)).map fun y i => (keyOn side y ω i, (y i).2) := by
  have : fixed (both' side ω) (frameOf In u).keygen = (unif (Math.Bits 128 × Key)).map fun y => (AsconVrf.keyOn side y.2 y.1 ω, y.2) :=
    ext_mean fun φ => by rw [crateKeygen_eq, mean_map, mean_unif_prod]
  rw [Math.fixed_each]; simp only [this]; rw [Symmetric.Ideal.Many.each_map, ← unif_pi]; rfl
variable {y} in
theorem key_inj (inj : Injective (sds y)) (ω : Ω (params In u)) : Injective (keyOn side y ω) := fun i j e =>
  inj (by rw [seeds_eq side y ω]; exact congrArg (·.1) e)
theorem tru_pk (k pk d) (a : St In) : (tru side (m := N) k pk d a).pk = a.pk := by
  unfold tru; rcases h : holder pk a.pk with _ | i; exacts [rfl, holder_spec h]
theorem tru_same (k pk d) {a b : St In} (h : (holder pk a.pk).isSome) (e : b.pk = a.pk) (x : b.x = a.x) :
    tru side (m := N) k pk d b = tru side k pk d a := by
  unfold tru; rw [e, x]; rcases h' : holder pk a.pk with _ | i; exacts [by simp [h'] at h, rfl]
theorem tru_x (k pk d) (a : St In) : (tru side (m := N) k pk d a).x = a.x := by
  unfold tru; rcases holder pk a.pk with _ | i <;> rfl
end
attribute [local irreducible] keyOn dataOn commits
omit [Fintype In] in
/-- The salts of true names may be drawn at the whole statements. -/
theorem mean_mixed (Ψ : Ω (params In u) → ℝ≥0∞) : mean (μ _) Ψ = mean (μ _) fun ω => mean (unif (St In → Dg)) fun T =>
    Ψ (salts (fun _ => True) (mixed side ω (ks y) (keyOn side y ω) (dataOn side y ω) T) ω) := by
  have i₁ : Involutive fun x : Ω (params In u) × (St In → Dg) => (salts (fun _ => True) x.2 x.1, fun s => x.1.1 (.salt s)) := fun x =>
    Prod.ext (Prod.ext (funext fun z => by cases z <;> simp [salts]) rfl) (funext fun s => by simp [salts])
  let S (ω : Ω (params In u)) := tru side (ks y) (keyOn side y ω) (dataOn side y ω)
  let H (ω : Ω (params In u)) (a : St In) : Prop := (holder (keyOn side y ω) a.pk).isSome
  let f (x : Ω (params In u) × (St In → Dg)) : Ω (params In u) × (St In → Dg) :=
    (salts (fun a => H x.1 a ∧ a = S x.1 a) (fun a => x.2 a.name) x.1, mixed side x.1 (ks y) (keyOn side y x.1) (dataOn side y x.1) x.2)
  have i₂ : Involutive f := fun x => by
    have e : S (f x).1 = S x.1 := by simp only [S, f, on_salts]
    have e' : H (f x).1 = H x.1 := by simp only [H, f, on_salts]
    refine Prod.ext (Prod.ext (funext fun z => ?_) rfl) (funext fun a => ?_)
    · cases z <;> try rfl
      next a =>
        by_cases b : H x.1 a ∧ a = S x.1 a
        · refine (if_pos (show H (f x).1 a ∧ a = S (f x).1 a by rwa [e, e'])).trans ?_
          have n : S x.1 a.name = a := (tru_same side _ _ _ (b := a.name) b.1 rfl rfl).trans b.2.symm
          exact (if_pos ⟨b.1, (congrArg Stmt.name n).symm⟩).trans (congrArg (fun a => x.1.1 (.salt a)) n)
        · exact (if_neg (show ¬ (H (f x).1 a ∧ a = S (f x).1 a) by rwa [e, e'])).trans (if_neg b)
    · by_cases b : H x.1 a ∧ a = (S x.1 a).name
      · refine (if_pos (show H (f x).1 a ∧ a = (S (f x).1 a).name by rwa [e, e'])).trans ?_
        refine (congrArg (fun s => (f x).1.1 (.salt s)) (congrFun e a)).trans ?_
        exact (if_pos ⟨by simp only [H, S, tru_pk]; exact b.1, (tru_same side _ _ _ b.1 (tru_pk ..) (tru_x ..)).symm⟩).trans (congrArg x.2 b.2.symm)
      · exact (if_neg (show ¬ (H (f x).1 a ∧ a = (S (f x).1 a).name) by rwa [e, e'])).trans (if_neg b)
  refine .trans (mean_congr _ fun ω _ => (mean_const (unif (St In → Dg)) _).symm) ((mean_invol _ i₁ fun x => Ψ x.1).symm.trans
    ((mean_invol _ i₂ fun x => Ψ (salts (fun _ => True) x.2 x.1)).symm.trans (mean_congr _ fun ω _ => mean_congr _ fun T _ => congrArg Ψ ?_)))
  exact Prod.ext (funext fun z => by cases z <;> first | exact (if_pos trivial).trans (if_pos trivial).symm | rfl) rfl
/-- The real game if w holds, and else the ideal one, for the keys of y. -/
def gameOn (A : Foe In u N) (w : Prop) : ℝ≥0∞ := mean (μ _) fun ω => mean (Normal.drawn (unif Dg) (Prod.fst <$> Normal.play (valued In u N) id Normal.named
  (both' side ω) w A.shadow (keyOn side y ω, fun i => (ks y i, ks y i)))) ind
def pureOn (A : Foe In u N) (w : Prop) (ω : Ω (params In u)) (t : Own In N) : ℝ≥0∞ := let pk := keyOn side y ω; let d := dataOn side y ω
  mean (lawWith (fun c L => PMF.pure (bareAns side ω (ks y) pk d t w L c, nextOf side (ks y) pk d L c)) (A.shadow pk) []) fun r => ind r.1
variable {y} in
theorem gameOn_eq (inj : Injective (sds y)) (w) : gameOn side y A w = mean (μ _) fun ω => mean (unif (Own In N)) (pureOn side y A w ω) := by
  rw [gameOn, mean_mixed side y]
  refine mean_congr _ fun ω _ => .trans (mean_congr _ fun T _ => ?_) (mean_unif_prod ..).symm
  rw [Normal.drawn, law_random_pi, pi_same, mean_bind, (on_salts ..).1]
  exact mean_congr _ fun t _ => canon_eq (t := (T, t)) (key_inj side inj ω) (data_at side y ω) w _
variable (hA : A.Caps Sum.isLeft 1 q d h) (hn : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n)
include hA in
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem pure_le (inj : Injective (sds y)) (w w' ω t T) {τ : ℝ} (hτ : 0 < τ) : pureOn side y A w ω t ≤ pureOn side y A w' ω t + .ofReal (τ / 2) +
    .ofReal ((4 * d + 1) / (2 * τ)) * mean (lawWith (shut (ks y) (sds y) side ω T) (finder (q + 1) (ks y) (keyOn side y ω) (dataOn side y ω) t A) []) fun r => ind r.1 := by
  have hs (i) : holder (sds y) (keyOn side y ω i).1 = some i := (congrArg (holder _) (congrFun (seeds_eq side y ω) i).symm).trans (holder_self inj i)
  set pk := keyOn side y ω; set D := dataOn side y ω
  have a := three_hosts A pk hA [] (veiledAns side ω (ks y) pk D t) (bareAns side ω (ks y) pk D t w) (bareAns side ω (ks y) pk D t w')
    (acts ω T t (valid_st side y ω) hs).still _ (bare_off side ω (ks y) pk D t w) (bare_off side ω (ks y) pk D t w')
  have b := (acts ω T t (valid_st side y ω) hs).finds (guess := guess pk) (n := q + 1) (win := fun l τ => Wins (q + 1) (ks y) pk side l τ.1) (by omega)
    (fun L c g l _ hg ok len m => ⟨g, by rwa [List.take_of_length_le len], ?_, ok⟩) _ (hA.2 pk) (by omega) [] A.start (by simp [Fit])
  · rw [law_finder _ _ _ _ (fun _ _ => rfl)]
    have top {α} (m : PMF α) (f : α → Prop) : mean m (fun r => ind (f r)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)
    generalize hx : mean (lawWith _ (watched pk t A) _) _ = F
    have hF : F ≠ ⊤ := hx ▸ top _ _
    have c := (le_of_abs_le a).trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hF (b.trans_eq hx)) (by positivity))).trans
      (root_le (by positivity) hτ))
    have t₁ : pureOn side y A w ω t ≠ ⊤ := top _ _
    have t₂ : pureOn side y A w' ω t ≠ ⊤ := top _ _
    change (pureOn side y A w ω t).toReal - (pureOn side y A w' ω t).toReal ≤ _ at c
    generalize pureOn side y A w ω t = X at c t₁ ⊢; generalize pureOn side y A w' ω t = Y at c t₂ ⊢
    rw [← ENNReal.ofReal_toReal t₁, ← ENNReal.ofReal_toReal t₂,
      ← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_right_comm] at c
    linarith
  · simp only [List.mem_map, not_exists, not_and]
    unfold guess at hg
    split at hg
    · obtain ⟨i, -, e⟩ := Option.bind_eq_some_iff.1 hg
      split at e <;> cases e
      next e => exact e.2
    · obtain ⟨i, -, e⟩ := Option.bind_eq_some_iff.1 hg
      split at e <;> cases e
      next e => exact e
    · cases hg
attribute [local irreducible] NoDraw in
omit [Fintype (Pt (params In u))] in
theorem veiled_player (ω : Ω (params In u)) : (mean (unif (Own In N)) fun t => mean (unif (St In → Dg)) fun T =>
      mean (lawWith (shut (ks y) (sds y) side ω T) (finder (q + 1) (ks y) (keyOn side y ω) (dataOn side y ω) t A) []) fun r => ind r.1) =
    mean (fixed (both' side ω) ((veiled (P := params In u) (player (q + 1) A y)).via (proving (wit (sds y) (ks y)) (ops _).prove))) ind := by
  refine (mean_comm ..).trans (.trans ?_ (veiled_shut (ks y) (sds y) side ω _).symm)
  refine mean_congr _ fun T _ => ?_
  rw [player, lawWith_seq, law_lifts (shut_lifts (ks y) (sds y) side ω T []) (quiet (keyOn side y ω) y).2.1 (quiet (keyOn side y ω) y).2.2, PMF.pure_bind,
    keys_eq, lawWith_seq, law_lifts (shut_lifts (ks y) (sds y) side ω T []) (quiet (keyOn side y ω) y).1.1 (quiet (keyOn side y ω) y).1.2, PMF.pure_bind,
    lawWith_sample_seq, mean_bind, ← dataOn_eq]
variable (ν q A) in
def predOn : ℝ≥0∞ := mean (μ _) fun ω => mean (unif (Fin N × In → Padded.Pads (params In u))) fun a =>
  mean (fixed (both' side ω) ((predictor ν A (keyOn side y ω)).serve (probed In u N).host (keyOn side y ω, (ks y, a), []) >>= fun r =>
    (probed In u N).predicts (q + 1) r.1 r.2)) ind
include hA hn in
theorem good_le (hc : u.Crate) (hw : u.Wired) (hν : 0 < ν) (good : ∀ i, offset (y i).2 ≠ 0 ∧ offset (y i).2 ≠ num 1) (inj : Injective (sds y)) (w w') {τ : ℝ} (hτ : 0 < τ) :
    gameOn side y A w ≤ gameOn side y A w' + .ofReal (τ / 2) + .ofReal ((4 * d + 1) / (2 * τ)) * (predOn ν q A side y +
      .ofReal (quantumErr (params In u) ν n (work q d (h + 1280 * N + n * npHide (params In u) : ℕ)))) := by
  obtain ⟨ok, ex, -⟩ := sets In u hc hw
  have : ∀ g, Nonempty (Ans expand In g) := fun g => ⟨side g⟩
  have H := quantumHides _ ν _ _ (.fixed side) (wit (sds y) (ks y)) _ 1 q d _ n ok ex (constraints In _).2.1 hν (Math.steady_fixed _)
    (fun s => ⟨trivial, fun x hx => by
      obtain ⟨i, -, hx⟩ := Option.bind_eq_some_iff.1 hx
      split at hx <;> cases hx
      next v => exact ⟨holds_witness v, fun _ => (head_witness s _).trans_ne (good i).1⟩⟩)
    (fun s x hx => by
      obtain ⟨i, -, hx⟩ := Option.bind_eq_some_iff.1 hx
      split at hx <;> cases hx; exact (head_witness s _).symm ▸ good i) (plays_player hA hn (q + 1) y)
  dsimp only at H
  rw [pr_tabled, pr_tabled, pr_fixed, pr_fixed, Nat.cast_one, one_mul] at H
  have top {α} (m : PMF α) (f : α → PMF Prop) : mean m (fun r => mean (f r) ind) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _)
  have sim : (mean (μ _) fun ω => mean (fixed (both' side ω) ((simulate ν (player (q + 1) A y)).via (replies (wit (sds y) (ks y))))) ind) = predOn ν q A side y :=
    mean_congr _ fun ω _ => (mean_const ..).symm.trans (mean_congr _ fun a _ => .trans
      (congrArg (mean · ind) (((Padded.alike _ ν _ _ _ (wit (sds y) (ks y)) (padOf (sds y) a) ok).1 _).fixed_eq _).symm)
      (sim_eq side ω (sds y) (ks y) a hν _ A y rfl (seeds_eq side y ω) inj (keys_eq side y ω) (dataOn_eq side y ω ▸ valid_st side y ω)))
  have H' := ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (le_of_abs_le H))
  rw [ENNReal.ofReal_toReal (top _ _), ENNReal.ofReal_add ENNReal.toReal_nonneg ((abs_nonneg _).trans H), ENNReal.ofReal_toReal (top _ _), sim] at H'
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right H' _))
  simp only [gameOn_eq side inj, ← veiled_player]
  refine mean_lin _ fun ω => mean_lin _ fun t => ?_
  simpa only [mean_const] using mean_lin (unif (St In → Dg)) fun T => pure_le side y hA inj w w' ω t T hτ
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem bad_le : mean (unif (Seeds N)) (fun y => ind (¬ ((∀ i, offset (y i).2 ≠ 0 ∧ offset (y i).2 ≠ num 1) ∧ Injective (sds y)))) ≤ .ofReal (keyErr N) := by
  refine (mean_mono _ fun y _ => (ind_mono fun x => ?_).trans (ind_or_le (∃ i ∈ Finset.univ, ¬ (offset (y i).2 ≠ 0 ∧ offset (y i).2 ≠ num 1))
    (Symmetric.Ideal.Many.Pile (fun _ b (a : Math.Bits 128 × Key) => a.1 = b) 1 y))).trans ?_
  · rcases not_and_or.1 x with x | x
    · obtain ⟨i, x⟩ := not_forall.1 x; exact .inl ⟨i, by simp, x⟩
    · simp only [Injective, not_forall] at x
      obtain ⟨i, j, e, ne⟩ := x
      exact .inr ⟨(y j).1, Finset.one_lt_card.2 ⟨i, by simpa using e, j, by simp, ne⟩⟩
  rw [mean_add, keyErr, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal (2 / 2 ^ 128)) fun i _ => ?_).trans ?_))
    ((Symmetric.Ideal.Many.pile_le _ 1 (p := (Fintype.card (Math.Bits 128) : ℝ≥0∞)⁻¹) fun _ b => ?_).trans_eq ?_)
  · rw [Symmetric.Ideal.Many.mean_coord i fun y : Math.Bits 128 × Key => ind (¬ (offset y.2 ≠ 0 ∧ offset y.2 ≠ num 1)), mean_unif_prod]
    exact mean_le _ fun _ _ => badOffset_le
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg _ (by ring))
  · rw [mean_unif_prod]; simp only [mean_const]; rw [mean_ind_eq, unif_apply]
  · rw [pow_two, mul_assoc, ← mul_assoc (Fintype.card _ : ℝ≥0∞), ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.ofReal_pow zero_le_two]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
end Vrf.Symmetric.AsconVrf.Owners
