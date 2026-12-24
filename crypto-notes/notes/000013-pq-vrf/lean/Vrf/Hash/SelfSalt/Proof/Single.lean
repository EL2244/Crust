import Vrf.Hash.SelfSalt.Proof.Late
import Vrf.Hash.SelfSalt.Statement.Single
/-! The bound on bias where no two calls before the beacon have one value. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Core Vrf.Hash.Bias Function
open Quantum.Textbook (Calls Queries Alg random pr)
open scoped ENNReal
variable {X Msg : Type} {w L : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X) {T : Tb X}
local notation "ν" => fun _ : X => unif Node

def Meet (w : ℕ) [Fact (w ≤ 32)] (T : Tb X) : Prop :=
  ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ cw (w := w) v = cw v'
theorem known_eq (n : ¬ Meet w T) {k : Key w} {g h} (a : g ∈ Known e L T k) (b : h ∈ Known e L T k) (s) :
    s < g.length + 2 → s < h.length + 2 → at' k.u k.v g s = at' k.u k.v h s := by
  induction s using Nat.strong_induction_on with | _ s ih => ?_
  rcases s with _ | _ | t
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  intro l l'
  obtain ⟨y, u, v⟩ := a.2 t (by omega)
  obtain ⟨y', u', v'⟩ := b.2 t (by omega)
  have : linkOf e k g t = linkOf e k h t := by_contra fun d =>
    n ⟨_, _, y, y', d, u, u', v.trans ((ih t (by omega) (by omega) (by omega)).trans v'.symm)⟩
  exact (Point.link.inj (e.injective this)).2.2.2
theorem known_single (n : ¬ Meet w T) (k : Key w) (t) : (values (Known e L T k) t).Subsingleton := fun _ a _ b => by
  obtain ⟨g, a', l, rfl⟩ := (mem_values k.u k.v).1 a
  obtain ⟨h, b', l', rfl⟩ := (mem_values k.u k.v).1 b
  exact known_eq e n a' b' _ (by omega) (by omega)
theorem meets_le {α : Type} {p : Code X α} {q} (hp : Calls p q) :
    mean (lazyT ν p fun _ => none) (fun r => ind (Meet w r.2)) ≤ .ofReal (q ^ 2 / 256 ^ w) := by
  have := ro_birthday ν (fun _ v => cw (w := w) v) (γ := .ofReal (1 / 256 ^ w)) (s₀ := 0)
    (fun _ _ v _ => (pr_le_iff (by positivity)).1 (pr_cut_eq _)) p hp (fun _ => none) (by simp [Tab.size, Tab.dom])
  simp only at this
  rw [ind_neg (by rintro ⟨_, _, _, _, -, ⟨⟩, -⟩), zero_add, ← lazyT_eq] at this
  refine this.trans (le_of_eq ?_)
  rw [Nat.cast_zero, zero_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring
theorem unbiasedOne : UnbiasedOne := by
  intro w _ X Msg D _ e m L s q q' inp want ε A hL n al h₁ h₂
  have ε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans (al (fun _ => ⟨0, 0, 0⟩) 0 (fun _ => ∅) fun _ _ => by simp [values])
  rw [steers, rom_pr]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let C : ℝ≥0∞ := .ofReal ε + (q' + s + 1 : ℕ) * .ofReal (m / 256 ^ w)
  have : ENNReal.ofReal (ε + q ^ 2 / 256 ^ w + q / 2 ^ 256 + m * (q' + s + 1) / 256 ^ w) =
      .ofReal (q ^ 2 / 256 ^ w) + (.ofReal (q / 2 ^ 256) + C) := by
    simp only [C]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ε0 (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring
  rw [this, random, lazy_bind, mean_bind]
  refine le_trans (mean_mono _ fun r hr => ?_) ((mean_add_const ..).trans_le (add_le_add (meets_le (w := w) h₁) le_rfl))
  have z := ro_table_grows _ h₁ (fun _ => rfl) _ r (lazyT_eq A.first _ ▸ hr)
  rw [show Tab.size (V := fun _ : X => Node) (fun _ => none) = 0 by simp [Tab.size, Tab.dom], zero_add] at z
  by_cases u : Meet w r.2
  · rw [ind_pos u]; exact (mean_le_one _ ind_le_one).trans le_self_add
  rw [ind_neg u, zero_add]
  refine (mean_bind ..).trans_le (le_trans (mean_mono _ fun β _ => ?_)
    ((mean_add_const ..).trans_le (add_le_add (stale e (L := L) (k := r.1.1) n z) le_rfl)))
  by_cases v : ∀ c, r.2 (outOf e L r.1.1 inp β c) = none; swap
  · rw [ind_pos v]; exact (mean_le_one _ ind_le_one).trans le_self_add
  rw [ind_neg (not_not.2 v), zero_add]
  have one (i t) := known_single e (L := L) u (r.1.1 i) t
  have a := al r.1.1 β _ one
  exact after e hL n a (fun i t => ⟨fun _ => one i t,
    (Set.encard_le_one_iff_subsingleton.2 (one i t)).trans (by norm_num)⟩) v (h₂ _ β)
end Vrf.Hash.SelfSalt
