import Vrf.Qrom.Proof.Keyed.Parts
/-! # A batch of keyed calls -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed
open Classical Common Matrix
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
variable {ν : PMF Sec} {test : Option Sec → (x : T) → U x} {g : (x : G) → σ → PMF (RG x × σ)}
  {X : Data S ν test g} {V : α × Sec × Log M Sec → Prop}
variable {n : ℕ} {c : Fin n → Req M Sec} {l : Log M Sec} {C : Pairs M}

/-- The answers of the family at the blocks `t`. -/
def tell (s : Sec) (P : Fam M) : Blocks c ≃ Blocks c where
  toFun t i := (c i).turn s (P _ (t i)) + (c i).lam s
  invFun y i := (P _).symm (((c i).turn s).symm (y i - (c i).lam s))
  left_inv t := by simp
  right_inv y := by simp
theorem load_zin (y : Blocks c) (a) : load ν zin (lst c y) a = load ν zin (lst c 0) a := by
  simp only [load, List.map_ofFn]; rfl
theorem tsub_split {e a b : ℝ≥0∞} (ha : a ≠ ∞) (h : a + b ≤ e) : e - (a + b) + b = e - a := by
  rw [← tsub_tsub, tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_left ha h)]
/-- The real game moves from the old vector to the swapped one, which is the real game before the batch. -/
theorem swap_real (k : Blocks c → Tr S M Sec U RG α) {q d h} (hk : ∀ y, (k y).Caps Call.counted (Reads (Call.oracle X.a) Call.counted · 1) q d h)
    (w : σ) (R : Fam M → S.Basis → ℂ) {Go : Sec → Fam M → Prop} (hG : Inv l C Go) (J : Blocks c → Prop) :
    mean (unif (Blocks c)) (fun y => ind (J y) * on ν (fun s P => Go s P ∧ (Clear c l C s (fun i => pt P⁻¹ (ys s y i)) ∧
      ∀ i, ∀ r ∈ l, yout s r ≠ ys s y i)) fun s P =>
        real (g := g) (test := test) V (k y) s (planted s (l ++ lst c y) P) (R P) (l ++ lst c y, w)) ≤
    on ν Go (fun s P => real (g := g) (test := test) V (.ask (.keyed n c) k) s (planted s l P) (R P) (l, w)) +
      (X.T₂ * tot R + X.c₂ * ∑ a, load ν zin (lst c 0) a * spread C R a) := by
  let τ s (t : Blocks c) := swaps s (lst c t)
  let z s : Blocks c := fun i => (c i).z s
  let F s P (y : Blocks c) ψ := ind (J y ∧ ∀ i, ∀ r ∈ l, yout s r ≠ ys s y i) *
    real (g := g) (test := test) V (k y) s (planted s l P) ψ (l ++ lst c y, w)
  let Λ (H : Sec → Blocks c → Fam M → ℝ≥0∞) := mean ν fun s => mean (unif (Blocks c)) fun t =>
    ind (Clear c l C s fun i => ⟨_, t i⟩) * mean (unif (Fam M)) fun P => ind (Go s P) * H s t P
  have mono {H H'} (h : ∀ s t P, (Clear c l C s fun i => ⟨_, t i⟩) → H s t P ≤ H' s t P) : Λ H ≤ Λ H' :=
    mean_mono _ fun s _ => mean_mono _ fun t _ => by
      by_cases e : Clear c l C s fun i => ⟨_, t i⟩
      · exact mul_le_mul_right (mean_mono _ fun P _ => mul_le_mul_right (h s t P e) _) _
      · simp [ind_neg e]
  have add (H H') : Λ (fun s t P => H s t P + H' s t P) = Λ H + Λ H' := by simp only [Λ, mul_add, mean_add]
  have mul (a H) : Λ (fun s t P => a * H s t P) = a * Λ H := by simp only [Λ, mul_left_comm _ a, mean_mul]
  have turn (H : Sec → Fam M → ℝ≥0∞) : Λ (fun s t P => H s (P * τ s t)) = Λ fun s _ P => H s P := by
    refine mean_congr _ fun s _ => mean_congr _ fun t _ => ?_
    by_cases e : Clear c l C s fun i => ⟨_, t i⟩
    · rw [← mean_shift (τ s t) fun P => ind (Go s P) * H s P]; simp only [τ, e.same hG]
    · simp [ind_neg e]
  have drop (H : Sec → Fam M → ℝ≥0∞) (H') (h : ∀ s P, (∀ i, ∀ r ∈ l, zin s r ≠ zs c s i) → H s P ≤ H' s P) :
      Λ (fun s _ P => H s P) ≤ on ν Go H' := mean_mono _ fun s _ => mean_le _ fun t _ => by
    by_cases e : Clear c l C s fun i => ⟨_, t i⟩
    · rw [ind_pos e, one_mul]; exact mean_mono _ fun P _ => mul_le_mul_right (h s P fun i r m => (e.2.2 i r m).1) _
    · simp [ind_neg e]
  have top : Λ (fun _ _ P => nm (R P)) ≤ tot R := (drop _ _ fun _ _ _ => le_rfl).trans ((on_le ..).trans_eq (by simp [tot]))
  have step := mono (H := fun s t P => 2 * F s (P * τ s t) (tell s P t) (R P) + nm (R (P * τ s t)))
    (H' := fun s t P => 2 * F s (P * τ s t) (tell s (P * τ s t) (z s)) (R (P * τ s t)) +
      (nm (R P) + (X.T₂ * (nm (R P) + nm (R (P * τ s t))) + 2 * X.c₂ * nm (R (P * τ s t) - R P)))) fun s t P e => by
    have : tell s (P * τ s t) (z s) = tell s P t := funext fun i =>
      congrArg (fun a => (c i).turn s (P _ a) + (c i).lam s) (pt_mk.1 (swaps_zin s _ e.apart _ (mem_lst.2 ⟨i, rfl⟩)))
    rw [this, nm_comm]
    by_cases j : J (tell s P t) ∧ ∀ i, ∀ r ∈ l, yout s r ≠ ys s (tell s P t) i
    · simp only [F, ind_pos j, one_mul]
      exact form_signed X.tilt₂ _ _ _ (fun r => by split_ifs <;> simp) _ (hk _) _ _ _
    · simp only [F, ind_neg j, zero_mul, mul_zero, zero_add]
      exact (X.tilt₂ _ _).trans_eq (by rw [price_comm]; rfl)
  simp only [add, mul] at step
  rw [turn fun _ P => nm (R P), turn fun s P => F s P (tell s P (z s)) (R P), ← two_mul, mul_left_comm, mul_assoc, ← mul_add] at step
  refine le_trans (le_of_eq ?_) ((halve (ne_top_of_le_ne_top (tot_ne_top R) top) step).trans
    (add_le_add (drop _ _ fun s P e => ?_) (add_le_add (mul_le_mul_right top _) (mul_le_mul_right (le_trans ?_ (cost_le (l := l) R)) _))))
  · simp only [on, ← mean_mul, Λ]
    rw [mean_comm]
    refine congrArg _ (funext fun s => ?_)
    rw [mean_comm, mean_comm (unif (Blocks c))]
    refine congrArg _ (funext fun P => ?_)
    rw [← mean_unif_equiv (tell s P)]
    refine congrArg _ (funext fun t => ?_)
    have e : (fun i => pt P⁻¹ (ys s (tell s P t) i)) = fun i => ⟨_, t i⟩ := funext fun i => by
      have : ys s (tell s P t) i = pt P ⟨_, t i⟩ := by simp [ys, tell, pt]
      rw [this, inv_pt]
    rw [e]
    by_cases e : Clear c l C s fun i => ⟨_, t i⟩
    · rw [planted_append, show lst c (tell s P t) = (lst c t).map (told s P) from by rw [List.map_ofFn]; rfl,
        planted_told s P _ e.apart]
      simp only [F, ind_and, ind_pos e, List.map_ofFn, one_mul, mul_assoc]
      rw [mul_left_comm]; rfl
    · simp [ind_and, ind_neg e]
  · by_cases j : J (tell s P (z s)) ∧ ∀ i, ∀ r ∈ l, yout s r ≠ ys s (tell s P (z s)) i
    · have : tell s (planted s l P) (z s) = tell s P (z s) := funext fun i => congrArg ((c i).turn s · + (c i).lam s)
        (pt_mk.1 (planted_keeps s l P (zs c s i) (e i) (fun r m e => j.2 i r m (e.trans (by simp only [ys, tell, Equiv.coe_fn_mk, add_sub_cancel_right, Equiv.symm_apply_apply]; rfl)))))
      rw [ind_pos j, one_mul, ← this]
      simp only [real, run_ask, ans, mean_map, if_true, mean_pure]
      rfl
    · simp [ind_neg j]
  · exact mean_mono _ fun s _ => mean_mono _ fun t _ => mul_le_mul_right
      (mean_mono _ fun P _ => mul_le_of_le_one_left' (ind_le_one _)) _
theorem claim_keyed (k : Blocks c → Tr S M Sec U RG α) (ih : ∀ y, Claim X V (k y)) : Claim X V (.ask (.keyed n c) k) := by
  intro q d h b l w C R Go f o hR hG
  obtain ⟨b, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel f.2.1).symm⟩
  have fk (y) : Fits X (k y) q d h b := ⟨f.1.2 y, f.2.2 y⟩
  have e0 (s P) : ideal X V (.ask (.keyed n c) k) s P (R P) (l, w) =
      mean (unif (Blocks c)) fun y => ideal X V (k y) s P (R P) (l ++ lst c y, w) := by
    simp only [ideal, run_ask, ans, mean_map]; rfl
  simp only [e0, on_mean]
  by_cases ok : ∃ y, Ok X (l ++ lst c y)
  swap
  · refine le_trans (mean_le _ fun y _ => (on_mono (F' := fun _ _ => 0) fun s P _ =>
      (ideal_bad X V _ s P _ _ _ (bad_of_not_ok X (fun z => ok ⟨y, z⟩) s)).le).trans ?_) zero_le
    simp [on]
  obtain ⟨y₀, len, lo, -⟩ := ok
  simp only [load_append, load_zin y₀] at lo
  rw [List.length_append, List.length_ofFn] at len
  let Go' (y : Blocks c) s P := Go s P ∧ (Clear c l C s (fun i => pt P⁻¹ (ys s y i)) ∧ ∀ i, ∀ r ∈ l, yout s r ≠ ys s y i)
  let Z := rate X q d h b (l ++ lst c 0) [] * tot R + due ν X.e l C * tot R + X.c₂ * pot ν X.e (l ++ lst c 0) C R
  let cl (y : Blocks c) := mean (unif (Fam M)) fun P => mean ν fun s => ind (Clash l s P y) * nm (R P)
  have one (y) : on ν Go (fun s P => ideal X V (k y) s P (R P) (l ++ lst c y, w)) ≤ ind (Ok X (l ++ lst c y)) * on ν (Go' y)
      (fun s P => real (g := g) (test := test) V (k y) s (planted s (l ++ lst c y) P) (R P) (l ++ lst c y, w)) + (Z + cl y) := by
    by_cases j : Ok X (l ++ lst c y)
    swap
    · refine le_trans (on_mono (F' := fun _ _ => 0) fun s P _ => (ideal_bad X V _ s P _ _ _ (bad_of_not_ok X j s)).le) ?_
      simp [on]
    let E s := ¬ ∃ x ∈ C, (∃ r ∈ lst c y, zin s r = x.1) ∨ ∃ r ∈ lst c y, yout s r = x.2
    let a := (C.map fun x => load ν zin (lst c y) x.1 + load ν yout (lst c y) x.2).sum
    have cut := on_cut (ν := ν) (R := R) (c := a) Go E (fun s P => run_le (test := test) (g := g)
      (W := fun r => V r ∧ ¬ Bad ν X.Q X.ε r.2.1 r.2.2) (fk y).1 false P s (R P) (l ++ lst c y, w)) (by
        simp only [E, not_not]
        exact (mean_mono _ fun s _ => ind_list C _).trans ((mean_list ..).trans_le (List.sum_le_sum fun x _ =>
          (mean_ind_or_le ..).trans (add_le_add (touch_le ..) (touch_le ..)))))
    have cut' := on_split (ν := ν) (fun s P => Go s P ∧ E s) (fun s P => ¬ Clash l s P y)
      fun s P => ideal X V (k y) s P (R P) (l ++ lst c y, w)
    have keep : on ν (fun s P => (Go s P ∧ E s) ∧ ¬ Clash l s P y) (fun s P => ideal X V (k y) s P (R P) (l ++ lst c y, w)) ≤
        on ν (Go' y) fun s P => ideal X V (k y) s P (R P) (l ++ lst c y, w) := by
      rw [show (fun s P => (Go s P ∧ E s) ∧ ¬ Clash l s P y) = fun s P => Go s P ∧ (E s ∧ ¬ Clash l s P y) from by
        simp only [and_assoc], on_and, on_and]
      refine on_mono fun s P _ => ?_
      by_cases z : R P = 0
      · simp [z, run_zero]
      by_cases u : ((l ++ lst c y).map (zin s)).Nodup
      · exact mul_le_mul_left (ind_mono fun m => stops (hR P z) u m.1 m.2) _
      · rw [ideal_bad X V _ s P _ _ _ (.inr (.inr (.inr u)))]; simp
    have i := ih y q d h b _ w C R (Go' y) (fk y) j hR fun s P ρ h1 h2 => by
      have h3 r (m : r ∈ l) := h1 r (List.mem_append_left _ m)
      have h4 i : pt ρ (zs c s i) = zs c s i := h1 _ (List.mem_append_right _ (mem_lst.2 ⟨i, rfl⟩))
      refine and_congr (hG s P ρ h3 h2) (and_congr_left' ⟨fun m => ?_, fun m => ?_⟩)
      · simpa only [← pt_mul, _root_.mul_inv_rev, mul_inv_cancel_left] using m.move h3 h4 h2
      · simpa only [← pt_mul, _root_.mul_inv_rev] using m.move (fun r m => fix_inv (h3 r m)) (fun i => fix_inv (h4 i)) fun x m => fix_inv (h2 x m)
    have owed : due ν X.e (l ++ lst c y) C + a = due ν X.e l C := by
      rw [due, due, ← List.sum_map_add]
      refine congrArg _ (List.map_congr_left fun x _ => ?_)
      rw [add_add_add_comm, load_append, load_append, tsub_split (load_ne_top _ _ _ _) ((load_append ..).ge.trans (j.2.1 _)),
        tsub_split (load_ne_top _ _ _ _) ((load_append ..).ge.trans (j.2.2 _))]
    rw [ind_pos j, one_mul]
    refine cut.trans ((add_le_add_left (cut'.trans (add_le_add (d := cl y) (keep.trans i) (mean_mono _ fun P _ =>
      mean_mono _ fun s _ => mul_le_mul' (ind_mono not_not.1) (run_le (fk y).1 _ _ _ _ _)))) _).trans (le_of_eq ?_))
    simp only [Z, cl, err, rate, ← owed, pot, load_append, load_zin y, List.length_append, List.length_ofFn]
    simp only [due, List.map_nil, List.sum_nil]
    ring
  have clash : mean (unif (Blocks c)) cl ≤ n * (2 * X.e) * tot R := by
    simp only [cl, tot]
    rw [mean_comm, ← mean_mul]
    refine mean_mono _ fun P _ => ?_
    rw [mean_comm]
    exact mean_le _ fun s _ => by rw [mean_mul_const]; exact mul_le_mul_left (clash_le l s (by simpa only [load_append] using lo) P) _
  refine (mean_mono _ fun y _ => one y).trans ?_
  rw [mean_add, mean_add, mean_const]
  refine (add_le_add (swap_real k (fun y => (fk y).1) w R hG _) (add_le_add_right clash _)).trans (le_of_eq ?_)
  have p : pot ν X.e l C R = pot ν X.e (l ++ lst c 0) C R + ∑ a, load ν zin (lst c 0) a * spread C R a := by
    simp only [pot, ← Finset.sum_add_distrib, ← add_mul, load_append, tsub_split (load_ne_top _ _ _ _) (lo _)]
  simp only [Z, err, rate, p, List.length_append, List.length_ofFn, show X.Q - l.length = X.Q - (l.length + n) + n by omega]
  simp only [due, List.map_nil, List.sum_nil]
  push_cast; ring

theorem claim (t : Tr S M Sec U RG α) : Claim X V t := by
  induction t with
  | ret a => exact claim_ret a
  | draw p k ih => exact claim_draw p k ih
  | act m op k ih => exact claim_act m op k ih
  | layer L f k ih => exact claim_layer L f k ih
  | ask x k ih =>
    cases x with
    | fwd j a => exact claim_fwd j a k ih
    | inv j a => exact claim_inv j a k ih
    | test x => exact claim_test x k ih
    | keyed n c => exact claim_keyed (c := c) k ih
    | side x => exact claim_side x k ih
theorem core : Core := by
  intro K Sec T G α σ M U RG S _ _ _ ν test g a t ψ w q d h b Q ε t₁ t₂ μ V _ h0 h1 h2 two tests hc hb
  have := claim (X := ⟨a, Q, ε, μ, _, _, _, _, two, tests, tilt h1, tilt h2⟩) (V := V) (g := g) t q d h b [] w [] (fun _ => ψ) (fun _ _ => True)
    ⟨hc, hb⟩ ⟨Nat.zero_le _, fun _ => zero_le, fun _ => zero_le⟩ (fun _ _ => nofun) fun _ _ _ _ _ => .rfl
  simp only [on, err, rate, pot, spread, infl, due, tot, planted, ind_true, one_mul, mean_const, sub_self, nm_zero, mul_zero,
    Finset.sum_const_zero, add_zero, List.map_nil, List.sum_nil, List.length_nil, Nat.sub_zero] at this
  exact this
end Vrf.Qrom.Keyed
