import Vrf.Ring.Proof.TrialBase
/-! # Some tried key hits all targets; fresh values are uniform -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function
open scoped ENNReal
variable {T X V Y B : Type} [Fintype Y] [Nonempty Y] {j : ℕ} {x : Fin j → X} {A : Fin j → Finset Y} {p : ℝ}

theorem mean_tsum {α ι : Type} (q : PMF α) (f : α → ι → ℝ≥0∞) : mean q (fun a => ∑' i, f a i) = ∑' i, mean q (f · i) := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

/-- The chance that key `t` hits all targets, given the table. -/
def keyWeight (x : Fin j → X) (A : Fin j → Finset Y) (p : ℝ) (O : T × X → Option Y) (t : T) : ℝ≥0∞ :=
  ∏ i, hitWeight (A i) (.ofReal p) (O (t, x i))
/-- The same, counted only for keys that were tried on a fixed input. -/
def keyTerm (x : Fin j → X) (A : Fin j → Finset Y) (p : ℝ) (O : T × X → Option Y) (t : T) : ℝ≥0∞ :=
  if ∃ i, O (t, x i) ≠ none then keyWeight x A p O t else 0

theorem mean_keyWeight (hx : Injective x) (hA : ∀ i, ((A i).card : ℝ) ≤ p * Fintype.card Y) (a : T × X)
    (O : T × X → Option Y) (t : T) : mean (look a O) (fun r => keyWeight x A p r.2 t) ≤ keyWeight x A p O t := by
  by_cases h : ∃ i, (t, x i) = a
  · obtain ⟨i, rfl⟩ := h
    have e : ∀ r ∈ (look (t, x i) O).support, keyWeight x A p r.2 t = hitWeight (A i) (.ofReal p) (r.2 (t, x i)) *
        ∏ i' ∈ Finset.univ.erase i, hitWeight (A i') (.ofReal p) (O (t, x i')) := fun r hr => by
      rw [keyWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.prod_congr rfl fun i' hi => ?_
      rw [(mem_look hr).1, put_ne fun e => (Finset.mem_erase.1 hi).1 (hx (Prod.ext_iff.1 e).2)]
    rw [mean_congr _ e, mean_mul_const, keyWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_mul_left (mean_weight (hA i) _ _ O) _
  · refine mean_le _ fun r hr => le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [(mem_look hr).1, put_ne fun e => h ⟨i, e⟩]

theorem mean_keyTerm (hx : Injective x) (hA : ∀ i, ((A i).card : ℝ) ≤ p * Fintype.card Y) (a : T × X)
    (O : T × X → Option Y) (t : T) :
    mean (look a O) (fun r => keyTerm x A p r.2 t) ≤ keyTerm x A p O t + if t = a.1 then .ofReal p ^ j else 0 := by
  by_cases ht : t = a.1
  · rw [if_pos ht]
    refine le_trans (mean_mono _ fun r _ => ?_) ((mean_keyWeight hx hA a O t).trans ?_)
    · unfold keyTerm; split <;> simp
    · unfold keyTerm; split
      · exact le_self_add
      · rename_i h
        push Not at h
        simp [keyWeight, h, hitWeight]
  · rw [if_neg ht, add_zero]
    refine mean_le _ fun r hr => le_of_eq ?_
    have : ∀ i, r.2 (t, x i) = O (t, x i) := fun i => by
      rw [(mem_look hr).1, put_ne fun e => ht (Prod.ext_iff.1 e).1]
    simp only [keyTerm, keyWeight, this]

theorem trialHits : TrialHits := by
  intro T X V Y B _ _ β j x A p P q hj hx hA hP
  have hp := dens_nonneg (hA ⟨0, hj⟩)
  rw [trial_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have step := mean_lawWith_le_calls (h := board (T := T) (X := X) (V := V) (Y := Y) β) (o := (· matches .try ..))
    (Ψ := fun s => ∑' t, keyTerm x A p s.O t) (δ := .ofReal p ^ j) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun c s _ _ _ => by
      cases c with
      | «try» t x' =>
        simp only [board, mean_map, mean_tsum]
        refine (ENNReal.tsum_le_tsum fun t' => mean_keyTerm hx hA (t, x') s.O t').trans ?_
        rw [ENNReal.tsum_add, tsum_ite_eq]; simp
      | «show» t pk => simp [board]
      | coin => simp [board]) hP.law (Prog.Calls.none P 0).law (s := .empty) trivial
  refine le_trans (mean_mono _ fun r _ => ?_) (step.trans (le_of_eq ?_))
  · by_cases w : r.2.Fair r.1 ∧ hitsAll x A r.2.events r.1
    · obtain ⟨⟨names, vals⟩, pk, hit⟩ := w
      have key : ∀ i, ∃ a ∈ r.2.names, a.2 = pk ∧ ∃ y ∈ A i, r.2.O (a.1, x i) = some y := fun i => by
        obtain ⟨o, ho, hk, hi, hy⟩ := hit i
        obtain ⟨a, ha, h1, h2⟩ := vals o ho
        exact ⟨a, ha, hk _ h1, o.y, hy, hi ▸ h2⟩
      obtain ⟨a, ha, e, y, -, hy⟩ := key ⟨0, hj⟩
      refine (ind_le_one _).trans (le_trans (le_of_eq ?_) (ENNReal.le_tsum a.1))
      rw [keyTerm, if_pos ⟨⟨0, hj⟩, by simp [hy]⟩, keyWeight]
      refine (Finset.prod_eq_one fun i _ => ?_).symm
      obtain ⟨b, hb, e', y', hA', hy'⟩ := key i
      rw [(names a ha b hb).2 (e.trans e'.symm), hy']
      exact ind_pos hA'
    · rw [ind_neg w]; exact zero_le
  · simp [keyTerm, ENNReal.ofReal_mul, ENNReal.ofReal_pow hp]

theorem fresh_law (β : PMF B) (c : ℕ) (t : Fin c → T) (x : X) (s : Board T X V Y B) (ht : Injective t)
    (hs : ∀ i, s.O (t i, x) = none) :
    (lawWith (board β) (each c fun i => call (R := Move.Reply (V := V) Y B) (.try (t i) x)) s).map Prod.fst
      = each c fun _ => unif Y := by
  induction c generalizing s with
  | zero => exact PMF.pure_map _ _
  | succ c ih =>
    rw [each_succ, each_succ, lawWith_call_seq]
    simp only [board, look_none (hs 0), PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine congrArg (unif Y).bind (funext fun y => ?_)
    have := ih (fun i => t i.succ) { s with O := put s.O (t 0, x) y, events := .tried x y :: s.events }
      (ht.comp (Fin.succ_injective c)) fun i => by
        show put s.O _ _ _ = none
        rw [put_ne fun e => Fin.succ_ne_zero i (ht (Prod.ext_iff.1 e).1), hs]
    rw [← this]
    simp only [Function.comp, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
    exact (PMF.bind_map _ Prod.fst fun v => PMF.pure (Fin.cons y v : Fin (c + 1) → Y)).symm

theorem trialFresh : TrialFresh := by
  intro T X V Y B _ _ β c t x s ht hs
  rw [unif_pi, ← fresh_law β c t x s ht hs, Env.law]
  refine (PMF.pure_bind () _).trans ?_
  erw [lawWith_map, lawWith_trial, PMF.map_comp, PMF.map_comp]
  rfl

end Vrf.Ring
