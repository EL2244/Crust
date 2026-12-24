import Common.Tools.Calls
import Common.Tools.OracleTable
import Vrf.Math.Tails
/-! # Runs compared through weights on hidden states, and hashes under hidden keys -/
noncomputable section
namespace Vrf.Handles
open Classical Common Function
open scoped ENNReal
variable {Q α β σ τ ι Z : Type} {R : Q → Type} {V : Z → Type}

/-- A weight on states that passes under means. -/
def Linear (Λ : (σ → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ (β : Type) (q : PMF β) (G : β → σ → ℝ≥0∞), Λ (fun s => mean q (G · s)) = mean q fun b => Λ (G b)
theorem Linear.at (s : σ) : Linear fun F => F s := fun _ _ _ => rfl
theorem Linear.mean (l : PMF β) (f : β → σ) : Linear fun F => mean l fun b => F (f b) := fun _ _ _ => mean_comm ..
theorem Linear.weighted (l : PMF β) (w : β → ℝ≥0∞) (f : β → σ) : Linear fun F => Common.mean l fun b => w b * F (f b) :=
  fun _ q G => by simp only [← mean_mul]; exact mean_comm ..
/-- One call keeps the comparison of the weights, and loses `e`. -/
def Step (Inv : ι → Prop) (Λ : ι → (σ → ℝ≥0∞) → ℝ≥0∞) (Λ' : ι → (τ → ℝ≥0∞) → ℝ≥0∞) (i : ι) (h : σ → PMF (β × σ))
    (h' : τ → PMF (β × τ)) (e : ℝ≥0∞) : Prop :=
  ∀ (F : β × σ → ℝ≥0∞) (F' : β × τ → ℝ≥0∞) c, (∀ r, F r ≤ 1) →
    (∀ b j, Inv j → Λ j (fun s => F (b, s)) ≤ Λ' j (fun t => F' (b, t)) + c) →
    Λ i (fun s => mean (h s) F) ≤ Λ' i (fun t => mean (h' t) F') + c + e
/-- **One program under two hosts.** An index names a weight on the states of each host. -/
theorem run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : ι → Prop} {Λ Λ'} {o : Q → Bool} {ε : ℝ≥0∞}
    (lin : ∀ i, Linear (Λ i) ∧ Linear (Λ' i)) (step : ∀ x i, Inv i → Step Inv Λ Λ' i (h x) (h' x) ((o x).toNat * ε))
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1)
    (last : ∀ a i, Inv i → Λ i (fun s => φ (a, s)) ≤ Λ' i fun t => φ' (a, t)) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) {i}
    (hi : Inv i) : Λ i (fun s => mean (lawWith h p s) φ) ≤ Λ' i (fun t => mean (lawWith h' p t) φ') + n * ε := by
  induction p generalizing n i with
  | ret a => simpa only [lawWith, mean_pure] using (last a i hi).trans le_self_add
  | draw q k ih =>
    simp only [lawWith, mean_bind]
    rw [(lin i).1, (lin i).2, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hp b) hi
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (step x i hi (fun r => mean (lawWith h (k r.1) r.2) φ) (fun r => mean (lawWith h' (k r.1) r.2) φ') _
      (fun r => mean_le_one _ one) fun b j hj => ih b (hp.2 b) hj).trans_eq ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]
/-- A host with a parameter that it never changes. -/
def held {Θ : Type} (h : Θ → (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : Θ × σ) : PMF (R x × Θ × σ) :=
  (h s.1 x s.2).map fun r => (r.1, s.1, r.2)
theorem mean_held {Θ : Type} (h : Θ → (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (θ s) (φ : α × Θ × σ → ℝ≥0∞) :
    mean (lawWith (held h) p (θ, s)) φ = mean (lawWith (h θ) p s) fun r => φ (r.1, θ, r.2) := by
  rw [← lawWith_abs (h := h θ) (θ, ·) (fun _ _ => rfl), mean_map]

/-! ## Tables -/
/-- The table with one more value. -/
def setAt (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem setAt_self (T : Tab V) (z v) : setAt T z v z = some v := update_self ..
theorem setAt_ne (T : Tab V) {z z'} (v) (h : z' ≠ z) : setAt T z v z' = T z' := update_of_ne h ..
variable (ν : (z : Z) → PMF (V z))
theorem mean_ro_some {z} {T : Tab V} {v} (h : T z = some v) (F) : mean (ro ν z T) F = F (v, T) := by rw [ro_some ν h, mean_pure]
theorem mean_ro_none {z} {T : Tab V} (h : T z = none) (F) : mean (ro ν z T) F = mean (ν z) fun v => F (v, setAt T z v) := by
  rw [ro_none ν h, mean_map]; rfl
theorem mean_unif_at {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [Nonempty K] (h : H) (k : K) :
    mean (unif (H → K)) (fun u => ind (u h = k)) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [Math.unif_eq_indep, Math.mean_indep_one _ h fun x => ind (x = k), mean_ind_eq, unif_apply]
theorem mean_indep_update {D W : Type} [Fintype D] [DecidableEq D] (p : D → PMF W) (d : D) (g : (D → W) → ℝ≥0∞) :
    mean (indep p) g = mean (p d) fun v => mean (indep p) fun x => g (update x d v) := by
  simp only [indep, mean_map]
  refine (mean_each_update _ (Fintype.equivFin D d) _).trans ?_
  simp only [Equiv.symm_apply_apply]
  refine mean_congr _ fun v _ => mean_congr _ fun x _ => congrArg g (funext fun y => ?_)
  by_cases c : y = d
  · simp [c]
  · simp [c]
theorem mean_clash {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [Nonempty K] :
    mean (unif (H → K)) (fun u => ind (¬ Injective u)) ≤ Fintype.card H * (Fintype.card H * (Fintype.card K : ℝ≥0∞)⁻¹) := by
  refine (mean_ind_mono _ (E' := fun u => ∃ a ∈ Finset.univ, ∃ b ∈ Finset.univ.erase a, u a = u b) fun u _ c => ?_).trans
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ => (mean_ind_exists_le ..).trans
      ((Finset.sum_le_card_nsmul _ _ (Fintype.card K : ℝ≥0∞)⁻¹ fun b hb => ?_).trans ?_)).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ])))
  · obtain ⟨a, b, e, n⟩ := not_injective_iff.1 c
    exact ⟨a, by simp, b, by simpa using n.symm, e⟩
  · rw [Math.unif_eq_indep, mean_indep_update _ b]
    refine mean_le _ fun v _ => ?_
    simp only [update_self, update_of_ne (Finset.ne_of_mem_erase hb).symm]
    rw [← Math.unif_eq_indep, mean_unif_at]
  · rw [nsmul_eq_mul]; gcongr; exact Finset.card_le_univ _

/-! ## Hashes under hidden keys -/
variable {H K X : Type} {W : X → Type} [Fintype H] [DecidableEq H] [Fintype K] [Nonempty K] (pt : K → X → Z) (e : ∀ k x, V (pt k x) ≃ W x)
/-- A call under the handle `h` goes to the point that its key names. -/
def keyed (u : H → K) : (c : Z ⊕ H × X) → Prog Z V (Two V (W ·.2) c)
  | .inl z => call z
  | .inr y => e _ _ <$> call (pt (u y.1) y.2)
/-- **Hidden keys.** Calls under uniform keys pass for calls of a private table, until a public call meets a key. -/
theorem hidden (inj : ∀ k x k' x', pt k x = pt k' x' → k = k' ∧ x = x') (ν' : (c : Z ⊕ H × X) → PMF (Two V (W ·.2) c))
    (h₁ : ∀ z, ν' (.inl z) = ν z) (h₂ : ∀ k h x, ν' (.inr (h, x)) = (ν (pt k x)).map (e k x))
    {p : Prog (Z ⊕ H × X) (Two V (W ·.2)) α} {q : ℕ} (hp : p.Calls Sum.isLeft q) {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1) :
    mean (unif (H → K)) (fun u => mean (lawWith (ro ν) (p.via (keyed pt e u)) fun _ => none) fun r => φ r.1) ≤
      mean (lawWith (ro ν') p fun _ => none) (fun r => φ r.1) +
        Fintype.card H * (Fintype.card H + q) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  let Good (U : Tab (Two V fun y : H × X => W y.2)) (u : H → K) := Injective u ∧ ∀ h x, U (.inl (pt (u h) x)) = none
  have main := run (h := held fun u x T => lawWith (ro ν) (keyed pt e u x) T) (h' := ro ν') (o := Sum.isLeft)
    (ε := Fintype.card H * (Fintype.card K : ℝ≥0∞)⁻¹)
    (Inv := fun i : Tab (Two V fun y : H × X => W y.2) × ((H → K) → Tab V) => ∀ u, Good i.1 u →
      (∀ z, (∀ h x, z ≠ pt (u h) x) → i.2 u z = i.1 (.inl z)) ∧ ∀ h x, (i.2 u (pt (u h) x)).map (e _ _) = i.1 (.inr (h, x)))
    (Λ := fun i F => mean (unif (H → K)) fun u => ind (Good i.1 u) * F (u, i.2 u)) (Λ' := fun i F => F i.1)
    (fun i => ⟨.weighted _ _ _, .at _⟩) ?_ (φ := fun r => φ r.1) (φ' := fun r => φ r.1) (fun _ => one _)
    (fun a i _ => mean_le _ fun u _ => mul_le_of_le_one_left' (ind_le_one _)) hp (i := (fun _ => none, fun _ _ => none))
    fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [mean_held, ← lawWith_via] at main
    refine (mean_le_add_bad _ (B := fun u => ¬ Injective u) (fun _ => mean_le_one _ fun _ => one _) fun u _ g => ?_).trans
      ((add_le_add main mean_clash).trans_eq (by ring))
    rw [ind_pos ⟨not_not.1 g, fun _ _ => rfl⟩, one_mul]
  rintro (z | ⟨h, x⟩) ⟨U, f⟩ inv F F' c F1 hF <;> simp only [held, keyed, mean_map, mean_lawWith_map, lawWith_call] <;> dsimp only at inv
  · rcases hU : U (.inl z) with _ | v
    · rw [mean_ro_none ν' hU, h₁]
      have hit : mean (unif (H → K)) (fun u => ind (∃ h x, z = pt (u h) x)) ≤ Fintype.card H * (Fintype.card K : ℝ≥0∞)⁻¹ := by
        by_cases c : ∃ k x, z = pt k x
        · obtain ⟨k, x, rfl⟩ := c
          refine (mean_ind_mono _ (E' := fun u => ∃ h ∈ Finset.univ, u h = k) fun u _ ⟨h, x, c⟩ =>
            ⟨h, by simp, (inj _ _ _ _ c).1.symm⟩).trans ((mean_ind_exists_le ..).trans_eq ?_)
          simp only [mean_unif_at, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        · exact mean_le _ fun u _ => by rw [ind_neg fun ⟨h, x, e⟩ => c ⟨_, _, e⟩]; exact zero_le
      refine (mean_le_add_bad _ (B := fun u => ∃ h x, z = pt (u h) x) (g' := fun u => mean (ν z) fun v =>
        ind (Good (setAt U (.inl z) v) u) * F (v, u, setAt (f u) z v)) (fun u => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => F1 _))
        fun u _ miss => ?_).trans (add_le_add ?_ (hit.trans_eq (by simp)))
      · by_cases g : Good U u
        swap; · rw [ind_neg g, zero_mul]; exact zero_le
        push Not at miss
        rw [ind_pos g, one_mul, mean_ro_none ν (((inv u g).1 z miss).trans hU)]
        refine mean_mono _ fun v _ => ?_
        rw [ind_pos ⟨g.1, fun h x => (setAt_ne _ _ fun c => miss h x (Sum.inl.inj c).symm).trans (g.2 h x)⟩, one_mul]
      · rw [mean_comm, ← mean_add_const]
        refine mean_mono _ fun v _ => hF v (setAt U (.inl z) v, fun u => setAt (f u) z v) fun u g => ?_
        have miss (h x) : pt (u h) x ≠ z := fun c => by have := g.2 h x; rw [c] at this; cases (setAt_self U (.inl z) v).symm.trans this
        have g' : Good U u := ⟨g.1, fun h x => (setAt_ne _ _ fun c => miss h x (Sum.inl.inj c)).symm.trans (g.2 h x)⟩
        refine ⟨fun z' n => ?_, fun h x => ?_⟩ <;> dsimp only
        · by_cases c : z' = z
          · subst c; rw [setAt_self, setAt_self]
          · rw [setAt_ne _ _ c, setAt_ne _ _ fun d => c (Sum.inl.inj d), (inv u g').1 z' n]
        · rw [setAt_ne _ _ (miss h x), setAt_ne _ _ Sum.inr_ne_inl, (inv u g').2]
    · rw [mean_ro_some ν' hU]
      refine le_trans (le_of_eq (mean_congr _ fun u _ => ?_)) ((hF v (U, f) inv).trans le_self_add)
      by_cases g : Good U u
      swap; · simp only [ind_neg g, zero_mul]
      rw [mean_ro_some ν (((inv u g).1 z fun h x c => by have := g.2 h x; rw [← c, hU] at this; cases this).trans hU)]
  · rcases hU : U (.inr (h, x)) with _ | w
    · rw [mean_ro_none ν' hU]
      refine le_trans ?_ le_self_add
      rw [← mean_add_const]
      refine le_trans (le_of_eq ?_) (mean_mono _ fun w _ => hF w
        (setAt U (.inr (h, x)) w, fun u => setAt (f u) (pt (u h) x) ((e _ _).symm w)) fun u g => ?_)
      · rw [mean_comm]
        refine mean_congr _ fun u _ => ?_
        have same (w) : Good (setAt U (.inr (h, x)) w) u ↔ Good U u := by simp only [Good, setAt_ne _ _ Sum.inl_ne_inr]
        simp only [same, mean_mul]
        by_cases g : Good U u
        swap; · simp only [ind_neg g, zero_mul]
        rw [mean_ro_none ν (Option.map_eq_none_iff.1 (((inv u g).2 h x).trans hU)), h₂ (u h), mean_map]
        simp only [Equiv.symm_apply_apply]
      · have g' : Good U u := by simpa only [Good, setAt_ne _ _ Sum.inl_ne_inr] using g
        refine ⟨fun z n => ?_, fun h' x' => ?_⟩ <;> dsimp only
        · rw [setAt_ne _ _ (n h x), setAt_ne _ _ Sum.inl_ne_inr, (inv u g').1 z n]
        · by_cases c : (h', x') = (h, x)
          · cases c; rw [setAt_self, setAt_self, Option.map_some, Equiv.apply_symm_apply]
          · rw [setAt_ne _ _ fun d => c (Prod.ext (g.1 (inj _ _ _ _ d).1) (inj _ _ _ _ d).2), setAt_ne _ _ fun d => c (Sum.inr.inj d),
              (inv u g').2]
    · rw [mean_ro_some ν' hU]
      refine le_trans (le_of_eq (mean_congr _ fun u _ => ?_)) ((hF w (U, f) inv).trans le_self_add)
      by_cases g : Good U u
      swap; · simp only [ind_neg g, zero_mul]
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 (((inv u g).2 h x).trans hU)
      rw [mean_ro_some ν hv]
end Vrf.Handles
