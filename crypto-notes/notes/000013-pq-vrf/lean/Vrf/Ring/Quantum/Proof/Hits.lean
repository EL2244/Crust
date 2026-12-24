import Vrf.Ring.Quantum.Proof.Counts
import Vrf.Qrom.Proof.Normal.Chosen
/-! # One key on fixed inputs, and bias by choice of key -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)
open scoped ENNReal
section
variable {A C X V Y α : Type}
theorem random_unif [Fintype A] [Fintype C] [Nonempty C] (p : Prog A (fun _ => C) α) :
    (Env.random fun _ => unif C).law p = (unif (A → C)).bind fun g => fixed g p := by
  obtain ⟨τ, e, -, law, -⟩ := randomTable A (fun _ => C) fun _ => unif C
  have : τ = unif (A → C) := PMF.ext fun g => by simp [e, ENNReal.inv_pow]
  rw [law, this]
  refine congrArg _ (funext fun g => ?_)
  rw [Normal.lawWith_held (E := Core.table _ id) (fun _ _ _ => ⟨_, rfl⟩), PMF.map_comp]
  refine (PMF.map_id _).trans (congrArg (fixed · p) (funext fun z => ?_))
  exact (congrArg Prod.fst (Normal.pure_inj (Exists.choose_spec (p := fun v => (PMF.pure (g z, g) : PMF (C × (A → C))) = .pure (v, g)) ⟨_, rfl⟩))).symm
theorem sum_ind [Fintype A] (D : Finset A) : ∑ a, ind (a ∈ D) = (D.card : ℝ≥0∞) := by
  rw [← Finset.sum_subset (Finset.subset_univ D) fun a _ n => ind_neg n, Finset.sum_congr rfl fun a h => ind_pos h]; simp
/-- A cell for each key. -/
def rows (z : V × X) : Prog V (fun _ => X → Y) Y := .ask z.1 fun f => .ret (f z.2)
variable [Fintype X] [Fintype Y] [Nonempty Y]
theorem law_rows [Fintype V] (p : Prog (V × X) (fun _ => Y) α) :
    (Env.random fun _ => unif Y).law p = (Env.random fun _ => unif (X → Y)).law (p.via rows) := by
  rw [random_unif, random_unif, ← unif_map_equiv (Equiv.curry V X Y), PMF.bind_map]
  exact congrArg₂ PMF.bind (by congr!) (funext fun g => (Math.fixed_via (Equiv.curry V X Y g) rows g (fun _ => rfl) p).symm)
theorem row_share {j : ℕ} {x : Fin j → X} (hx : Injective x) {D : Fin j → Finset Y} {p : ℝ}
    (h : ∀ i, ((D i).card : ℝ) ≤ p * Fintype.card Y) : mean (unif (X → Y)) (fun f => ind (∀ i, f (x i) ∈ D i)) ≤ .ofReal (p ^ j) := by
  let T (a : X) : Finset Y := if e : ∃ i, x i = a then D e.choose else Finset.univ
  have hT (i) : T (x i) = D i := (dif_pos ⟨i, rfl⟩).trans (congrArg D (hx (Exists.choose_spec (⟨i, rfl⟩ : ∃ i', x i' = x i))))
  have N : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine (mean_ind_mono _ (E' := (· ∈ Fintype.piFinset T)) fun f _ u => Fintype.mem_piFinset.2 fun a => ?_).trans ?_
  · by_cases e : ∃ i, x i = a
    · obtain ⟨i, rfl⟩ := e; exact hT i ▸ u i
    · simp [T, e]
  have c : ∑ f : X → Y, ind (f ∈ Fintype.piFinset T) = ((Fintype.piFinset T).card : ℝ≥0∞) := sum_ind _
  rw [mean_unif, c, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card _), ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image x)) fun a _ n => by
      rw [show T a = Finset.univ from dif_neg (by simpa using n)]; exact div_self N.ne', Finset.prod_image fun _ _ _ _ e => hx e]
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (div_le_iff₀ N).2 (hT i ▸ h i)).trans (by simp)
end
theorem counted_fill {G P α : Type} {RG : G → Type} {RP : P → Type} {q d h} {p : Prog _ (Two RG RP) α} (g : Table RG)
    (c : Counted all second 1 q d h p) : Counted all all 1 q d h (p.via (Math.fill g)) := by
  simpa using c.via (f := Math.fill g) (a' := all) (o' := all) (k := 1) fun | .inl _ => trivial | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩
theorem qTrialHits : QTrialHits := by
  intro G X V Y N B RG _ _ _ _ E β j x D p P q d h hE hx hD c
  have hp : 0 ≤ p ^ j := by
    rcases j with _ | j
    · simp
    · exact pow_nonneg (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hD 0)) (by exact_mod_cast Fintype.card_pos)) _
  rw [qtrial, Normal.beside_pr]
  refine Normal.pr_le_const hE (mul_nonneg (work_nonneg ..) hp) fun g => ?_
  let last (r : List (Output X V Y) × Said V N B) : Prog V (fun _ => X → Y) Prop :=
    if e : qhitsAll x D r.2 r.1 then .ask e.choose fun f => .ret (∀ i, f (x i) ∈ D i) else pure False
  have ct := (counted_fill g (counted_run β (onLast_eq ▸ c))).via (f := rows) (a' := all) (o' := all) (k := 1)
    fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩
  have := lucky _ _ (fun _ : V => X → Y) (fun _ => unif _) (fun T z => ∀ i, T z (x i) ∈ D i) _ last all _ q d _ 1 _ hp
    ⟨fun _ _ _ => rfl, fun T z => by simpa only [update_self] using row_share hx hD⟩ ct
    (fun r => by simp only [last]; split_ifs <;> [exact ⟨le_rfl, fun _ => trivial⟩; trivial]) fun T _ r _ u hu w => by
      simp only [last] at hu
      split_ifs at hu <;> obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
      exacts [⟨_, List.mem_cons_self, w⟩, w.elim]
  rw [Math.fixed_aside, law_rows]
  refine le_trans (Normal.pr_mono (Quantum.Lifting.tabled_random ..) fun T => ?_) (this.trans_eq (by simp))
  rw [via_bind, via_bind]
  refine Normal.true_le (Math.fixed_seq ..) (Math.fixed_seq ..) fun r => ?_
  rw [Math.fixed_via T rows (fun z => T z.1 z.2) fun _ => rfl, Math.fixed_fill, Math.fixed_seq, fair_fixed, PMF.pure_bind,
    ← mean_ind_true, ← mean_ind_true, Math.fixed_pure, mean_pure]
  by_cases e : qhitsAll x D r.2 r.1
  · rw [show last r = _ from dif_pos e]
    refine (ind_mono fun u i => ?_).trans (mean_pure ..).ge
    obtain ⟨o, ho, one, ox, oy⟩ := e.choose_spec i
    obtain ⟨pk, m, v⟩ := not_not.1 fun n => u.1 ⟨o, ho, n⟩
    rw [← one pk m, ← ox]; exact (show T pk o.x = o.y from v) ▸ oy
  · exact (ind_neg fun u => e u.2).trans_le zero_le
end Vrf.Ring.Owned
