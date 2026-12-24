import Vrf.Qrom.Proof.KeyedSearch.Steps
/-! # A batch of keyed calls, from the real side -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed.Root
open Classical Common Matrix
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
variable {ν : PMF Sec} {B : Probes M Sec U} {g : (x : G) → σ → PMF (RG x × σ)} {X : Data S ν (no B) g} {η : ℝ} {a b : ℝ≥0∞}
  {V : α × Sec × Log M Sec → Prop} {r : ℕ}
variable {n : ℕ} {c : Fin n → Req M Sec} {l : Log M Sec} {C : Pairs M}

/-- The points of the batch are new and apart. -/
abbrev Goes (c : Fin n → Req M Sec) (l : Log M Sec) (C : Pairs M) (y : Blocks c) (s : Sec) (P : Fam M) : Prop :=
  Clear c l C s (fun i => pt P⁻¹ (ys s y i)) ∧ ∀ i, ∀ r ∈ l, yout s r ≠ ys s y i
theorem swap_back {A D} (h1 : 1 ≤ A) (mA : Mult S A D) (k : Blocks c → Tr S M Sec U RG α) {q d h}
    (hk : ∀ y, (k y).Caps Call.counted (Reads (Call.oracle X.a) Call.counted · r) q d h) (w : σ) (R : Fam M → S.Basis → ℂ) :
    on ν (New l) (fun s P => real' B g V (.ask (.keyed n c) k) s (planted s l P) (R P) (l, w)) ≤
      A * mean (unif (Blocks c)) (fun y => on ν (New l) fun s P => if Goes c l C y s P then
        real' B g V (k y) s (planted s (l ++ lst c y) P) (R P) (l ++ lst c y, w) else nm (R P)) +
      D * ∑ x, load ν zin (lst c 0) x * spread C R x := by
  let τ s (t : Blocks c) := swaps s (lst c t)
  let z s : Blocks c := fun i => (c i).z s
  let Cl s (t : Blocks c) := Clear c l C s fun i => ⟨_, t i⟩
  let F s P (y : Blocks c) ψ := if ∀ i, ∀ r ∈ l, yout s r ≠ ys s y i then real' B g V (k y) s (planted s l P) ψ (l ++ lst c y, w) else nm ψ
  have tilt (s P y) (x x' : S.Basis → ℂ) : F s P y x ≤ A * F s P y x' + D * nm (x - x') := by
    simp only [F]; split
    exacts [form_mult mA _ _ _ (fun r => by split_ifs <;> simp) _ (hk _) _ _ _, mA _ _]
  have each (s) (t : Blocks c) : mean (unif (Fam M)) (fun P => real' B g V (.ask (.keyed n c) k) s (planted s l P) (R P) (l, w)) ≤
      A * mean (unif (Fam M)) (fun P => if Cl s t then F s (P * τ s t) (tell s P t) (R P) else nm (R P)) + D * (ind (Cl s t) * infl R (τ s t)) := by
    by_cases e : Cl s t
    · simp only [if_pos e, ind_pos e, one_mul, infl, ← mean_mul, ← mean_add]
      rw [← mean_shift (τ s t)]
      refine mean_mono _ fun P _ => le_trans ?_ (tilt ..)
      have e1 : tell s (P * τ s t) (z s) = tell s P t := funext fun i =>
        congrArg (fun a => (c i).turn s (P _ a) + (c i).lam s) (pt_mk.1 (swaps_zin s _ e.apart _ (mem_lst.2 ⟨i, rfl⟩)))
      rw [← e1]
      generalize P * τ s t = P'
      simp only [F]
      split
      · next j =>
        have : tell s (planted s l P') (z s) = tell s P' (z s) := funext fun i => congrArg ((c i).turn s · + (c i).lam s)
          (pt_mk.1 (planted_keeps s l P' (zs c s i) (fun r m => (e.2.2 i r m).1) (fun r m e => j i r m (e.trans (by
            simp only [ys, tell, Equiv.coe_fn_mk, add_sub_cancel_right, Equiv.symm_apply_apply]; rfl)))))
        rw [← this]
        simp only [real_ask, ans, mean_map, if_true, mean_pure]
        rfl
      · simp only [real_ask, ans, mean_map, if_true, mean_pure]; exact real_le (hk _) ..
    · simp only [if_neg e, ind_neg e, zero_mul, mul_zero, add_zero]
      refine (mean_mono _ fun P _ => ?_).trans (le_mul_of_one_le_left' h1)
      simp only [real_ask, ans, mean_map, if_true, mean_pure]; exact real_le (hk _) ..
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right (cost_le (l := l) R) _) _)
  simp only [on]
  rw [mean_comm (unif (Blocks c)), ← mean_mul, ← mean_mul, ← mean_add]
  refine mean_mono _ fun s _ => ?_
  by_cases N : (l.map (zin s)).Nodup
  swap; · simp [ind_neg N]
  simp only [ind_pos N, one_mul]
  refine ((mean_const (unif (Blocks c)) _).ge.trans (mean_mono _ fun t _ => each s t)).trans (le_of_eq ?_)
  rw [mean_add, mean_mul, mean_mul, mean_comm, mean_comm (unif (Blocks c))]
  congr 3; funext P
  rw [← mean_unif_equiv (tell s P) fun y => if Goes c l C y s P then _ else _]
  refine congrArg _ (funext fun t => ?_)
  have e : (fun i => pt P⁻¹ (ys s (tell s P t) i)) = fun i => ⟨_, t i⟩ := funext fun i => by
    have : ys s (tell s P t) i = pt P ⟨_, t i⟩ := by simp [ys, tell, pt]
    rw [this, inv_pt]
  simp only [Goes, e]
  by_cases e : Cl s t
  · rw [planted_append, show lst c (tell s P t) = (lst c t).map (told s P) from by rw [List.map_ofFn]; rfl, planted_told s P _ e.apart]
    simp only [F, if_pos e, show Clear c l C s fun i => ⟨_, t i⟩ from e, true_and, List.map_ofFn]
    rfl
  · rw [if_neg e, if_neg fun x => e x.1]
theorem claim_keyed (h0 : b ≠ 0) (ha : a ≠ ∞) (hb : b ≠ ∞) (k : Blocks c → Tr S M Sec U RG α) (ih : ∀ y, Claim' X η a b V r (k y)) :
    Claim' X η a b V r (.ask (.keyed n c) k) := by
  intro q d h m l w C R f o hR
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, (Nat.sub_add_cancel f.2.1).symm⟩
  have fk (y) : Fits' X r (k y) q d h m := ⟨f.1.2 y, f.2.2 y⟩
  have e0 (W s P) : run (no B) g W false P s (.ask (.keyed n c) k) (R P) (l, w) =
      mean (unif (Blocks c)) fun y => run (no B) g W false P s (k y) (R P) (l ++ lst c y, w) := by
    simp only [run_ask, ans, mean_map]; rfl
  have full (y s P) (z : Bad ν X.Q X.ε s (l ++ lst c y)) : wide X V (k y) s P (R P) (l ++ lst c y, w) = nm (R P) :=
    run_full B g (A := Bad ν X.Q X.ε s) (fun _ _ => bad_append _) (fun _ _ h => .inr h) P _ (fk y).1 _ _ _ z
  simp only [wide, late, e0, on_mean]
  by_cases ok : ∃ y, Ok X (l ++ lst c y)
  swap
  · refine le_trans ?_ (le_mul_of_one_le_left' (one_le_wgt ..))
    refine le_add_right (le_add_right ((on_mono fun s P _ => real_le f.1 ..).trans ((mean_const (unif (Blocks c)) _).ge.trans
      (mean_mono _ fun y _ => on_mono fun s P _ => (full y s P (bad_of_not_ok X (fun z => ok ⟨y, z⟩) s)).ge))))
  obtain ⟨y₀, len, lo, -⟩ := ok
  simp only [load_append, load_zin y₀] at lo
  rw [List.length_append, List.length_ofFn] at len
  let Z := rate' X a b (r * q) h (l ++ lst c 0) [] * tot R + due ν X.e l C * tot R + b⁻¹ * pot ν X.e (l ++ lst c 0) C R
  let cl (y : Blocks c) := mean (unif (Fam M)) fun P => mean ν fun s => ind (Clash l s P y) * nm (R P)
  have one (y) : on ν (New l) (fun s P => if Goes c l C y s P then
        real' B g V (k y) s (planted s (l ++ lst c y) P) (R P) (l ++ lst c y, w) else nm (R P)) ≤ wgt a b d m *
      (on ν (New l) (fun s P => wide X V (k y) s P (R P) (l ++ lst c y, w)) + (Z + cl y) +
        ((r * q : ℕ) * (4 * a⁻¹) + h) * late ν B g η (k y) R (l ++ lst c y, w)) := by
    by_cases j : Ok X (l ++ lst c y)
    swap
    · refine le_trans (le_add_right (le_add_right (on_mono fun s P _ => ?_))) (le_mul_of_one_le_left' (one_le_wgt ..))
      rw [full y s P (bad_of_not_ok X j s)]; split; exacts [real_le (fk y).1 .., le_rfl]
    let E s := ∃ x ∈ C, (∃ r ∈ lst c y, zin s r = x.1) ∨ ∃ r ∈ lst c y, yout s r = x.2
    let p := (C.map fun x => load ν zin (lst c y) x.1 + load ν yout (lst c y) x.2).sum
    have cut : on ν (New l) (fun s P => ind (E s) * nm (R P)) ≤ p * tot R := by
      rw [tot, ← mean_mul]
      refine (on_le ..).trans (mean_mono _ fun P _ => ?_)
      rw [mean_mul_const]
      exact mul_le_mul_left ((mean_mono _ fun s _ => ind_list C _).trans ((mean_list ..).trans_le (List.sum_le_sum fun x _ =>
          (mean_ind_or_le ..).trans (add_le_add (touch_le ..) (touch_le ..))))) _
    have sub (F) : on ν (New (l ++ lst c y)) F = on ν (New l) fun s P => ind (New (l ++ lst c y) s P) * F s P := by
      rw [← on_and]; congr; funext s P
      exact propext ⟨fun h => ⟨by rw [New, List.map_append] at h; exact h.of_append_left, h⟩, And.right⟩
    have i := ih y q d h m _ w C R (fk y) j hR
    rw [sub, sub] at i
    have owed : due ν X.e (l ++ lst c y) C + p = due ν X.e l C := by
      rw [due, due, ← List.sum_map_add]
      refine congrArg _ (List.map_congr_left fun x _ => ?_)
      rw [add_add_add_comm, load_append, load_append, tsub_split (load_ne_top _ _ _ _) ((load_append ..).ge.trans (j.2.1 _)),
        tsub_split (load_ne_top _ _ _ _) ((load_append ..).ge.trans (j.2.2 _))]
    refine (on_mono (F' := fun s P => ind (New (l ++ lst c y) s P) * real' B g V (k y) s (planted s (l ++ lst c y) P) (R P) (l ++ lst c y, w) +
      (ind (¬ New (l ++ lst c y) s P) * wide X V (k y) s P (R P) (l ++ lst c y, w) +
        (ind (E s) * nm (R P) + ind (Clash l s P y) * nm (R P)))) fun s P _ => ?_).trans ?_
    · have top : (if Goes c l C y s P then real' B g V (k y) s (planted s (l ++ lst c y) P) (R P) (l ++ lst c y, w) else nm (R P)) ≤ nm (R P) := by
        split; exacts [real_le (fk y).1 .., le_rfl]
      by_cases z : R P = 0
      · exact top.trans (by simp [z])
      by_cases u : New (l ++ lst c y) s P
      swap; · exact top.trans (le_add_left (le_add_right (by rw [ind_pos u, one_mul, full y s P (.inr (.inr (.inr u)))])))
      by_cases e1 : E s
      · exact top.trans (le_add_left (le_add_left (le_add_right (by rw [ind_pos e1, one_mul]))))
      by_cases e2 : Clash l s P y
      · exact top.trans (le_add_left (le_add_left (le_add_left (by rw [ind_pos e2, one_mul]))))
      rw [if_pos (stops (hR P z) u e1 e2), ind_pos u, one_mul]; exact le_self_add
    rw [on_add, on_add, on_add]
    refine (add_le_add i ((add_le_add_right (add_le_add cut (on_le ..)) _).trans (le_mul_of_one_le_left' (one_le_wgt (a := a) (b := b) d m)))).trans
      (le_of_eq ?_)
    have halves (F : Sec → Fam M → ℝ≥0∞) : on ν (New l) F = on ν (New l) (fun s P => ind (New (l ++ lst c y) s P) * F s P) +
        on ν (New l) fun s P => ind (¬ New (l ++ lst c y) s P) * F s P := by
      rw [← on_add]; simp only [← add_mul, ind_add_ind_not, one_mul]
    rw [← mul_add, halves fun s P => wide X V (k y) s P (R P) (l ++ lst c y, w)]
    simp only [Z, cl, err', rate', ← owed, pot, load_append, load_zin y, List.length_append, List.length_ofFn]
    simp only [due, List.map_nil, List.sum_nil]
    ring
  have clash : mean (unif (Blocks c)) cl ≤ n * (2 * X.e) * tot R := by
    simp only [cl, tot]
    rw [mean_comm, ← mean_mul]
    refine mean_mono _ fun P _ => ?_
    rw [mean_comm]
    exact mean_le _ fun s _ => by rw [mean_mul_const]; exact mul_le_mul_left (clash_le l s (by simpa only [load_append] using lo) P) _
  obtain ⟨A, h1, eA, mA⟩ := mult S (one_le_wgt (a := a) (b := b) d m) (by unfold wgt; finiteness) h0 hb
  have ew : wgt a b d m + b = wgt a b d (m + 1) := by simp only [wgt]; push_cast; ring
  rw [ew] at eA mA
  refine (swap_back (X := X) (C := C) h1 mA k (fun y => (fk y).1) w R).trans ((add_le_add_left (mul_le_mul_right (mean_mono _ fun y _ => one y) _) _).trans ?_)
  rw [mean_mul, ← mul_assoc, eA, mul_assoc, ← mul_add, mean_add, mean_add, mean_add, mean_const, mean_mul]
  refine mul_le_mul_right ((add_le_add_left (add_le_add_left (add_le_add_right (add_le_add_right clash _) _) _) _).trans (le_of_eq ?_)) _
  have p : pot ν X.e l C R = pot ν X.e (l ++ lst c 0) C R + ∑ a, load ν zin (lst c 0) a * spread C R a := by
    simp only [pot, ← Finset.sum_add_distrib, ← add_mul, load_append, tsub_split (load_ne_top _ _ _ _) (lo _)]
  simp only [Z, err', rate', late, p, List.length_append, List.length_ofFn, show X.Q - l.length = X.Q - (l.length + n) + n by omega]
  simp only [due, List.map_nil, List.sum_nil]
  push_cast; ring
theorem claim' (hη : .ofReal η ≤ X.μ) (a0 : a ≠ 0) (b0 : b ≠ 0) (ha : a ≠ ∞) (hb : b ≠ ∞) (t : Tr S M Sec U RG α) : Claim' X η a b V r t := by
  induction t with
  | ret a => exact claim_ret a
  | draw p k ih => exact claim_draw p k ih
  | act m op k ih => exact claim_act m op k ih
  | layer L f k ih => exact claim_layer hη a0 ha hb L f k ih
  | ask x k ih =>
    cases x with
    | fwd j a => exact claim_fwd j a k ih
    | inv j a => exact claim_inv j a k ih
    | test x => exact claim_test hη x k ih
    | keyed n c => exact claim_keyed (c := c) b0 ha hb k ih
    | side x => exact claim_side x k ih
end Vrf.Qrom.Keyed.Root
