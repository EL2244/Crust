import Vrf.Hash.SelfSalt.Proof.Late
import Vrf.Hash.SelfSalt.Statement.Apart
/-! The bound on bias for keys with distinct salts: a query has one target in all. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Core Vrf.Hash.Bias Function
open Quantum.Textbook (Calls Queries Alg random pr)
open scoped ENNReal
variable {X Msg D : Type} {w m L : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X) {inp : Fin m → Node → D → Msg}
  {want : (Fin m → Key w) → Node → List (Shown m L D) → Prop} {T : Tb X} {k : Fin m → Key w}
local notation "ν" => fun _ : X => unif Node

/-- A point names one salt, and so one key. -/
theorem target_one (hL : L < 2 ^ 32) (s : ∀ i, Sound (Known e L T (k i))) (a : Injective fun i => (k i).salt) (x) :
    (Target e L T k x).encard ≤ (1 : ℕ) := by
  by_cases h : (Target e L T k x).Nonempty; swap
  · simp [Set.not_nonempty_iff_eq_empty.1 h]
  obtain ⟨_, i, _, -, -, -, _, b⟩ := h
  refine (Set.encard_le_encard ?_).trans (target_le e L T (fun _ : Fin 1 => k i) hL (fun _ => s i) x)
  rintro u ⟨j, h, c, l, y, b', z⟩
  obtain rfl : i = j := a (Point.link.inj (e.injective (b.symm.trans z))).1
  exact ⟨0, h, c, l, y, b', z⟩
theorem after_apart [Fintype D] {ε : ℝ} {s q : ℕ} {β} (hL : L < 2 ^ 32) (n : Names inp) (al : Allowed L (refusing want) ε)
    (sound : ∀ i, Sound (Known e L T (k i))) (fresh : ∀ c, T (outOf e L k inp β c) = none)
    {p : Code X (List (Fin m × List (Move (Str w)) × D))} (hp : Calls p q) :
    mean (lazy ν (p >>= fun l => l.mapM (shown e L inp k β) >>= fun r =>
      pure (skips (l.map (·.2.1)) ≤ s ∧ none ∉ r ∧ refusing want k β r.reduceOption)) T) ind ≤
      .ofReal ε + (q + s + 1 : ℕ) * .ofReal ((1 : ℕ) / 256 ^ w) := by
  by_cases apart : Injective fun i => (k i).salt; swap
  · simp only [lazy_bind, mean_bind, lazy_pure, mean_pure]
    exact (mean_le _ fun _ _ => mean_le _ fun _ _ => (ind_neg fun a => apart a.2.2.1).le).trans zero_le
  let p' : Code X X := p >>= fun l => pickNew e L T k <$> if skips (l.map (·.2.1)) ≤ s then
    l.mapM fun c => (c.1, ·) <$> replay (step (oracle e) (k c.1).salt) 0 c.2.1 else pure []
  have c : Calls p' (q + s) := calls_seq hp fun l => Law.calls_map.2 (by
    split
    · refine Law.calls_mono (calls_mapM (c := fun c : Fin m × List (Move (Str w)) × D => skips [c.2.1])
        (fun c => Law.calls_map.2 (calls_replay (calls_step e _) 0 c.2.1)) l) ?_
      rename_i u; rwa [skips_eq, List.map_map] at u
    · trivial)
  have a := al k β _ sound
  refine (lazy_le_add (φ₁ := fun R => ind (Wanted L k β (refusing want) (fun i => Known e L T (k i)) R)) T fun g ag => ?_).trans
    (add_le_add ((lazy_readAll (outOf_inj e hL n β) fresh _).trans ((pr_le_iff (ENNReal.toReal_nonneg.trans a)).1 a))
      (lazy_hit c T (fun x => {y | cw y ∈ Target e L T k x}) fun x =>
        (pr_le_iff (by positivity)).1 (pr_cut _ 1 (target_one e hL sound apart x))))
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
  obtain ⟨v, o⟩ := wanted_or_new e (T := T) L k inp β (refusing want) y z
  exact o.symm.imp_left fun o => hit_of e o ag v
theorem unbiasedApart : UnbiasedApart := by
  intro w _ X Msg D _ e m L s q q' inp want ε A hL n al h₁ h₂
  have ε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans (al (fun _ => ⟨0, 0, 0⟩) 0 (fun _ => ∅) fun _ _ => by simp [values])
  have f0 : 0 ≤ forkBound w q := by
    have := heavy_nonneg w; unfold forkBound pairBound
    exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity) (this _))) (this _)
  rw [steers, rom_pr]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let C : ℝ≥0∞ := .ofReal ε + (q' + s + 1 : ℕ) * .ofReal ((1 : ℕ) / 256 ^ w)
  have : ENNReal.ofReal (ε + forkBound w q + q / 2 ^ 256 + (q' + s + 1) / 256 ^ w) =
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
  exact after_apart e hL n al u v (h₂ _ β)
end Vrf.Hash.SelfSalt
