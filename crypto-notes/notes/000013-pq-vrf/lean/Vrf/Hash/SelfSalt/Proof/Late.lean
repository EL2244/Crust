import Vrf.Hash.SelfSalt.Proof.Bias
import Vrf.Hash.SelfSalt.Proof.Figures
/-! The bound on bias: the run after the beacon, the beacon, and the run before it. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Core Vrf.Hash.Bias Function
open Quantum.Textbook (Calls Queries Alg random pr)
open scoped ENNReal
variable {X Msg D : Type} {w m L : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X) {inp : Fin m → Node → D → Msg}
  {want : (Fin m → Key w) → Node → List (Shown m L D) → Prop} {T : Tb X} {k : Fin m → Key w}
local notation "ν" => fun _ : X => unif Node
abbrev Names (inp : Fin m → Node → D → Msg) := ∀ i β d i' β' d', inp i β d = inp i' β' d' → i = i' ∧ β = β' ∧ d = d'

omit hw in
theorem outOf_inj (hL : L < 2 ^ 32) (n : Names inp) (β) : Injective (outOf e L k inp β) := by
  rintro ⟨i, t, x, d⟩ ⟨i', t', x', d'⟩ h
  obtain ⟨-, a, rfl, b⟩ := Point.output.inj (e.injective h)
  obtain ⟨rfl, -, rfl⟩ := n _ _ _ _ _ _ b
  have a := congrArg Fin.val a
  simp only [Fin.val_ofNat] at a
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at a
  rw [Fin.ext (Nat.succ_injective a)]
theorem after [Fintype D] {ε : ℝ} {s q : ℕ} {β} (hL : L < 2 ^ 32) (n : Names inp)
    {_ : Fintype (Fin m × Fin L × Str w × D → Node)} (a : mass (unif (Fin m × Fin L × Str w × D → Node)) {R |
      ∃ l : List (Fin m × Fin L × Str w × D), (∀ c ∈ l, c.2.2.1 ∈ values (Known e L T (k c.1)) c.2.1) ∧
        want k β (l.map fun c => (c.1, c.2.1, c.2.2.2, R c))} ≤ ε)
    (sound : ∀ i, Sound (Known e L T (k i))) (fresh : ∀ c, T (outOf e L k inp β c) = none)
    {p : Code X (List (Fin m × List (Move (Str w)) × D))} (hp : Calls p q) :
    mean (lazy ν (p >>= fun l => l.mapM (shown e L inp k β) >>= fun r =>
      pure (skips (l.map (·.2.1)) ≤ s ∧ none ∉ r ∧ want k β r.reduceOption)) T) ind ≤
      .ofReal ε + (q + s + 1 : ℕ) * .ofReal (m / 256 ^ w) := by
  let p' : Code X X := p >>= fun l => pickNew e L T k <$> if skips (l.map (·.2.1)) ≤ s then
    l.mapM fun c => (c.1, ·) <$> replay (step (oracle e) (k c.1).salt) 0 c.2.1 else pure []
  have c : Calls p' (q + s) := calls_seq hp fun l => Law.calls_map.2 (by
    split
    · refine Law.calls_mono (calls_mapM (c := fun c : Fin m × List (Move (Str w)) × D => skips [c.2.1])
        (fun c => Law.calls_map.2 (calls_replay (calls_step e _) 0 c.2.1)) l) ?_
      rename_i u; rwa [skips_eq, List.map_map] at u
    · trivial)
  refine (lazy_le_add (φ₁ := fun R => ind (Wanted L k β want (fun i => Known e L T (k i)) R)) T fun g ag => ?_).trans
    (add_le_add ((lazy_readAll (outOf_inj e hL n β) fresh _).trans ((pr_le_iff (ENNReal.toReal_nonneg.trans a)).1 a))
      (lazy_hit c T (fun x => {y | cw y ∈ Target e L T k x}) fun x =>
        (pr_le_iff (by positivity)).1 (pr_cut _ m (target_le e L T k hL sound x))))
  have f (c : Fin m × List (Move (Str w)) × D) : fixed g ((c.1, ·) <$> replay (step (oracle e) (k c.1).salt) 0 c.2.1) =
      .pure (claimed e k g c) := by rw [Bias.fixed_map, fixed_replay (fixed_step e g _), PMF.pure_map]
  simp only [p', fixed_seq, fixed_pure, fixed_readAll, fixed_mapM (fixed_shown e L k inp β g), mean_bind, mean_pure]
  rw [add_comm, ← mean_add_const]
  refine mean_mono _ fun l _ => ?_
  by_cases u : skips (l.map (·.2.1)) ≤ s; swap
  · simp [u]
  simp only [if_pos u, Bias.fixed_map, fixed_mapM f, mean_map, mean_pure, show ∀ x, fixed g (call x : Code X Node) = .pure (g x) from
    fun _ => rfl]
  refine (ind_mono fun ⟨_, y, z⟩ => ?_).trans (ind_or_le ..)
  obtain ⟨v, o⟩ := wanted_or_new e (T := T) L k inp β want y z
  exact o.symm.imp_left fun o => hit_of e o ag v
omit hw in
/-- A table of at most q points holds an output point of few beacons. -/
theorem stale (n : Names inp) {q : ℕ} (h : Tab.size (V := fun _ => Node) T ≤ q) :
    mean (unif Node) (fun β => ind (¬ ∀ c, T (outOf e L k inp β c) = none)) ≤ .ofReal (q / 2 ^ 256) := by
  let S := {β | ¬ ∀ c, T (outOf e L k inp β c) = none}
  have (β) (hβ : β ∈ S) : ∃ x, T x ≠ none ∧ ∃ c, x = outOf e L k inp β c := let ⟨c, h⟩ := not_forall.1 hβ; ⟨_, h, c, rfl⟩
  have : Nonempty X := ⟨e (.link 0 0 0 0)⟩
  choose! f hf using ‹∀ β ∈ S, _›
  refine (mean_unif_set S q ((Set.encard_le_encard_of_injOn (f := f) (fun β hβ => (hf β hβ).1) fun β a β' a' c => ?_).trans
    h)).trans_eq ?_
  · obtain ⟨_, x⟩ := (hf β a).2; obtain ⟨_, y⟩ := (hf β' a').2
    exact (n _ _ _ _ _ _ (Point.output.inj (e.injective (x.symm.trans (c.trans y)))).2.2.2).2.1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
  simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
/-- The histories known at registration are sound. -/
theorem before {σ : Type} {p : Code X ((Fin m → Key w) × σ)} {q} (hp : Calls p q) :
    mean (lazyT ν p fun _ => none) (fun r => ind (¬ ∀ i, Sound (Known e L r.2 (r.1.1 i)))) ≤ .ofReal (forkBound w q) := by
  let A : Unit → Code X _ := fun _ => p.serve note fun _ => none
  have c (i) : Calls (A i) q := calls_note hp _
  let pick (r : ((Fin m → Key w) × σ) × Tb X) : Shows w := if h : ∃ i, ¬ Sound (Known e L r.2 (r.1.1 i)) then
    (r.1.1 h.choose, Known e L r.2 (r.1.1 h.choose)) else (⟨0, 0, 0⟩, ∅)
  have := unsound_le e (A := A) (pre := pure ()) (n₁ := 0) (n₂ := 0) (post := fun _ r => pure (pick r))
    (p := (fun r => ¬ ∀ i, Sound (Known e L r.2 (r.1.1 i))) <$> A ()) (rule_counted c _) (rule_counted c _) trivial
    (fun _ _ => trivial) fun g => by
      simp only [fixed_seq, fixed_pure, Bias.fixed_map, mean_bind, mean_map, mean_pure]
      refine mean_ind_mono _ fun r hr u => ?_
      have u := not_forall.1 u
      simp only [pick, dif_pos u]
      exact ⟨known_valid e L (agrees_note p (fun _ _ h => by cases h) r hr), u.choose_spec⟩
  rw [rom_pr, random, lazy_map, mean_map, lazy_note] at this
  exact (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) (ENNReal.toReal_nonneg.trans this)).2 this
theorem unbiased : Unbiased := by
  intro w _ X Msg D _ e m L s q q' inp want ε A hL n al h₁ h₂
  have ε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans (al (fun _ => ⟨0, 0, 0⟩) 0 (fun _ => ∅) fun _ _ => by simp [values])
  have f0 : 0 ≤ forkBound w q := by
    have := heavy_nonneg w; unfold forkBound pairBound
    exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity) (this _))) (this _)
  rw [steers, rom_pr]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let C : ℝ≥0∞ := .ofReal ε + (q' + s + 1 : ℕ) * .ofReal (m / 256 ^ w)
  have : ENNReal.ofReal (ε + forkBound w q + q / 2 ^ 256 + m * (q' + s + 1) / 256 ^ w) =
      .ofReal (forkBound w q) + (.ofReal (q / 2 ^ 256) + C) := by
    simp only [C]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ε0 (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add f0 (by positivity)]
    congr 1; push_cast; ring
  rw [this, random, lazy_bind, mean_bind]
  refine le_trans (mean_mono _ fun r hr => ?_) ((mean_add_const ..).trans_le (add_le_add (before e (L := L) h₁) le_rfl))
  have z := ro_table_grows _ h₁ (fun _ => rfl) _ r (lazyT_eq A.first _ ▸ hr)
  rw [show Tab.size (V := fun _ : X => Node) (fun _ => none) = 0 by simp [Tab.size, Tab.dom], zero_add] at z
  by_cases u : ∀ i, Sound (Known e L r.2 (r.1.1 i)); swap
  · rw [ind_pos u]; exact (mean_le_one _ ind_le_one).trans le_self_add
  rw [ind_neg (not_not.2 u), zero_add]
  refine (mean_bind ..).trans_le (le_trans (mean_mono _ fun β _ => ?_)
    ((mean_add_const ..).trans_le (add_le_add (stale e (L := L) (k := r.1.1) n z) le_rfl)))
  by_cases v : ∀ c, r.2 (outOf e L r.1.1 inp β c) = none; swap
  · rw [ind_pos v]; exact (mean_le_one _ ind_le_one).trans le_self_add
  rw [ind_neg (not_not.2 v), zero_add]
  have a := al r.1.1 β _ u
  exact after e hL n a u v (h₂ _ β)
end Vrf.Hash.SelfSalt
