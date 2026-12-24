import Vrf.Qrom.Proof.Keyed.Easy
/-! # A layer of queries -/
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

theorem value_pure {Q τ β : Type} {R : Q → Type} [Zero β] {h : (x : Q) → τ → PMF (R x × τ)} {x u r} (e : h x u = .pure r)
    (k : R x → Prog Q R β) : value h u (.ask x k) = value h u (k r.1) := by
  have := (h x u).support_nonempty.some_mem
  generalize hy : (h x u).support_nonempty.some = y at this
  rw [e, PMF.mem_support_pure_iff] at this
  rw [value, hy, this]
theorem reads_side {β : Type} [Zero β] {a : G → Bool} {f : Prog (Call M Sec T G) (Call.Reply U RG) β}
    (hf : Reads (Call.oracle a) Call.counted f 0) (u : Log M Sec × σ) (b b' P P' s s') :
    value (ans test g b P s) u f = value (ans test g b' P' s') u f := by
  induction f with
  | ret => rfl
  | draw => exact hf.elim
  | ask x k ih =>
    cases x with
    | side x => exact ih _ (hf.2.2 _)
    | keyed => exact absurd hf.1 (by simp [Call.oracle])
    | _ => exact absurd hf.2.1 (by simp [Call.counted])
include ν in
/-- A routine reads one pair of the family, one test, or neither. -/
theorem reads {β : Type} [Zero β] {a : G → Bool} {f : Prog (Call M Sec T G) (Call.Reply U RG) β}
    (hf : Reads (Call.oracle a) Call.counted f 1) (P : Fam M) (u : Log M Sec × σ) : let v b P s := value (ans test g b P s) u f
    (∀ b b' P' s s', v b P' s = v b' P s') ∨ (∃ p, ∀ b b' P' s s', pt P' p = pt P p → v b P' s = v b' P s') ∨
    ∃ x, ∀ b b' P' s s', test (if b then some s else none) x = test (if b' then some s' else none) x → v b P' s = v b' P s' := by
  induction f with
  | ret => exact .inl fun _ _ _ _ _ => rfl
  | draw => exact hf.elim
  | ask x k ih =>
    cases x with
    | fwd j a => exact .inr (.inl ⟨⟨j, a⟩, fun b b' P' s s' e => by
        simp only; rw [value_pure rfl, value_pure rfl, pt_mk.1 e]; exact reads_side (hf.2.2 _) ..⟩)
    | inv j a => exact .inr (.inl ⟨⟨j, (P j).symm a⟩, fun b b' P' s s' e => by
        have : (P' j).symm a = (P j).symm a := (Equiv.symm_apply_eq _).2 (by simpa using (pt_mk.1 e).symm)
        simp only; rw [value_pure rfl, value_pure rfl, this]; exact reads_side (hf.2.2 _) ..⟩)
    | test x => exact .inr (.inr ⟨x, fun b b' P' s s' e => by
        simp only; rw [value_pure rfl, value_pure rfl, e]; exact reads_side (hf.2.2 _) ..⟩)
    | keyed => exact absurd hf.1 (by simp [Call.oracle])
    | side x => exact ih (ans test g false P ν.support_nonempty.some (.side x) u).support_nonempty.some.1 (hf.2.2 _)
theorem sum_ind_eq {ι : Type} [Fintype ι] (p : ι) : ∑ a, ind (a = p) = 1 := by simp [ind]
/-- The swaps that move one point weigh at most 2. -/
theorem moved (p : Sigma M) : ∑ a : Sigma M, mean (unif (M a.1)) (fun t => ind (pt (sw a.1 a.2 t) p ≠ p)) ≤ 2 := by
  refine (Finset.sum_le_sum fun a _ => mean_mono (g' := fun t => ind (a = p) + ind (⟨a.1, t⟩ = p)) _ fun t _ =>
    (ind_mono fun h => ?_).trans (ind_or_le _ _)).trans (le_of_eq ?_)
  · by_contra n
    rw [not_or] at n
    exact h (sw_fix (Ne.symm n.1) (Ne.symm n.2))
  · simp only [mean_add, mean_const, Finset.sum_add_distrib, sum_ind_eq]
    rw [← one_add_one_eq_two, Fintype.sum_sigma]
    congr 1
    rw [← sum_ind_eq p, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mean_unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
/-- A layer raises the potential by at most 8 e for each slot. -/
theorem pot_layer (e : ℝ≥0∞) (l : Log M Sec) (C : Pairs M) (R : Fam M → S.Basis → ℂ) (L : Finset (Fin S.K)) (v : Fam M → S.X → S.V)
    (hv : ∀ P x, (∀ P', v P' x = v P x) ∨ ∃ p, ∀ P', pt P' p = pt P p → v P' x = v P x) :
    pot ν e l C (fun P => shift L (v P) (R P)) ≤ pot ν e l C R + 8 * e * L.card * tot R := by
  have one (k a t) : infl (fun P => shift L (v P) (R P)) (sw k a t) ≤ infl R (sw k a t) +
      4 * mean (unif (Fam M)) fun P => hit L (fun x => v (P * sw k a t) x ≠ v P x) (R P) := by
    refine (mean_mono _ fun P _ => nm_layers L _ _ _ _).trans (le_of_eq ?_)
    rw [mean_add, mean_add, mean_mul, mean_mul,
      ← mean_shift (sw k a t) fun P => hit L (fun x => v (P * sw k a t) x ≠ v P x) (R (P * sw k a t))]
    simp only [mul_assoc, sw_sw, mul_one, ne_comm (a := v _ _) (b := v (_ * _) _)]
    rw [add_assoc, ← add_mul, infl]; norm_num
  let Λ (F : ((a : Sigma M) × M a.1) → ℝ≥0∞) := ∑ a : Sigma M, mean (unif (M a.1)) fun t => F ⟨a, t⟩
  have two (P) : Λ (fun y => hit L (fun x => v (P * sw y.1.1 y.1.2 y.2) x ≠ v P x) (R P)) ≤ L.card * 2 * nm (R P) := by
    refine hit_le L (R P) Λ (fun y x => v (P * sw y.1.1 y.1.2 y.2) x ≠ v P x) 2 (fun s f => ?_) (fun f c => ?_) fun x => ?_
    · simp only [Λ, mean_sum]; exact Finset.sum_comm
    · simp only [Λ, mean_mul_const, Finset.sum_mul]
    · rcases hv P x with h | ⟨p, h⟩
      · simp [Λ, h]
      · exact (Finset.sum_le_sum fun a _ => mean_mono _ fun t _ => ind_mono fun n z => n (h _ (by rw [pt_mul, z]))).trans (moved p)
  calc _ ≤ ∑ a : Sigma M, ((e - load ν zin l a) * spread C R a + e * (4 * mean (unif (Fam M)) fun P => mean (unif (M a.1)) fun t =>
          hit L (fun x => v (P * sw a.1 a.2 t) x ≠ v P x) (R P))) := Finset.sum_le_sum fun a _ => by
        refine le_trans (mul_le_mul_right ?_ _) ((mul_add ..).trans_le (add_le_add_right (mul_le_mul_left tsub_le_self _) _))
        rw [spread, spread, ← mean_comm, ← mean_mul, ← mean_add]
        exact mean_mono _ fun t _ => (mul_le_mul_right (one _ _ _) _).trans
          ((mul_add ..).trans_le (add_le_add_right (mul_le_of_le_one_left' (ind_le_one _)) _))
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mean_sum]
        refine add_le_add_right ((mul_le_mul_right (mul_le_mul_right (mean_mono _ fun P _ => two P) _) _).trans (le_of_eq ?_)) _
        rw [mean_mul, tot]; ring
theorem claim_layer (L f) (k : Tr S M Sec U RG α) (ih : Claim X V k) : Claim X V (.layer L f k) := by
  intro q d h b l w C R Go F o hR hG
  obtain ⟨⟨hf, hq, hd, hk⟩, hb⟩ := F
  obtain ⟨d, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  obtain ⟨q, rfl⟩ : ∃ n, q = n + L.card := ⟨q - L.card, (Nat.sub_add_cancel hq).symm⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hk
  let s₀ := ν.support_nonempty.some
  let v b P s x := value (ans test g b P s) (l, w) (f x)
  have same (P s) : v false P s = v false P s₀ := funext fun x => by
    rcases reads (ν := ν) (g := g) (test := test) (hf x) P (l, w) with h | ⟨_, h⟩ | ⟨_, h⟩
    exacts [h .., h _ _ _ _ _ rfl, h _ _ _ _ _ rfl]
  have rare (P x) : mean ν (fun s => ind (v false P s₀ x ≠ v true (planted s l P) s x)) ≤ X.μ := by
    rcases reads (ν := ν) (g := g) (test := test) (hf x) P (l, w) with h | ⟨p, h⟩ | ⟨y, h⟩
    · exact (mean_le _ fun s _ => (ind_neg (not_not.2 (h ..).symm)).le).trans zero_le
    · refine (mean_ind_mono (E' := fun s => (∃ r ∈ l, zin s r = p) ∨ ∃ r ∈ l, yout s r = pt P p) _ fun s _ n => ?_).trans
        ((mean_ind_or_le ..).trans ((add_le_add ((touch_le ..).trans (o.2.1 _)) ((touch_le ..).trans (o.2.2 _))).trans
          ((two_mul _).symm.trans_le X.two)))
      by_contra z
      simp only [not_or, not_exists, not_and] at z
      exact n (h _ _ _ _ _ (planted_keeps s l P p z.1 z.2)).symm
    · exact (mean_ind_mono _ fun s _ n z => n (h true false _ s s₀ z).symm).trans ((mean_ind _ _).trans_le (X.tests y))
  have i := ih q d h b l w C (fun P => shift L (v false P s₀) (R P)) Go ⟨hk, hb⟩ o
    (fun P n => hR P fun e => n (by simp only [e, shift_zero])) hG
  have grow := pot_layer (ν := ν) X.e l C R L (fun P => v false P s₀) fun P x => by
    rcases reads (ν := ν) (g := g) (test := test) (hf x) P (l, w) with h | ⟨p, h⟩ | ⟨y, h⟩
    exacts [.inl fun _ => h .., .inr ⟨p, fun _ => h _ _ _ _ _⟩, .inl fun _ => h _ _ _ _ _ rfl]
  have move (s P) : real (g := g) (test := test) V k s (planted s l P) (shift L (v false P s₀) (R P)) (l, w) ≤
      real (g := g) (test := test) V (.layer L f k) s (planted s l P) (R P) (l, w) + (X.T₁ * nm (R P) +
        X.c₁ * (4 * hit L (fun x => v false P s₀ x ≠ v true (planted s l P) s x) (R P))) := by
    have a := form_signed X.tilt₁ (ans test g true (planted s l P) s) (value (ans test g true (planted s l P) s))
      (fun r => if V (r.1, s, r.2.1) then 1 else 0) (fun r => by split_ifs <;> simp) k hk
      (shift L (v false P s₀) (R P)) (shift L (v true (planted s l P) s) (R P)) (l, w)
    have c := nm_layers L (v false P s₀) (v true (planted s l P) s) (R P) (R P)
    rw [sub_self, nm_zero, zero_add] at c
    refine halve (nm_ne_top (R P)) ?_
    rw [price, nm_shift, nm_shift] at a
    refine a.trans (add_le_add_right (add_le_add_right ((add_le_add_right (mul_le_mul_right c _) _).trans (le_of_eq ?_)) _) _)
    ring
  have hits (P) : mean ν (fun s => hit L (fun x => v false P s₀ x ≠ v true (planted s l P) s x) (R P)) ≤ L.card * X.μ * nm (R P) :=
    hit_le L (R P) (mean ν) _ _ (fun s f => mean_sum s ν f) (mean_mul_const ν) (rare P)
  calc _ = on ν Go fun s P => ideal X V k s P (shift L (v false P s₀) (R P)) (l, w) := by
        refine congrArg _ (funext₂ fun s P => ?_)
        rw [← same P s]; rfl
    _ ≤ _ := i
    _ ≤ _ := add_le_add_left ((on_mono fun s P _ => move s P).trans ((on_add ..).trans_le (add_le_add_right ((on_le ..).trans
        (mean_mono (g' := fun P => (X.T₁ + X.c₁ * (4 * (L.card * X.μ))) * nm (R P)) _ fun P _ => by
          rw [mean_add, mean_const, mean_mul, mean_mul, add_mul, mul_assoc, mul_assoc]
          exact add_le_add_right (mul_le_mul_right (mul_le_mul_right (hits P) _) _) _)) _))) _
    _ ≤ _ := by
        rw [add_assoc, mean_mul]
        refine add_le_add_right ((add_le_add_right (add_le_add_right (mul_le_mul_right grow _) _) _).trans (le_of_eq ?_)) _
        simp only [err, rate, tot, nm_shift]; push_cast; ring
end Vrf.Qrom.Keyed
