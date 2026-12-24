import Vrf.Qrom.Proof.Keyed.State
/-! # Steps with no query in superposition and no keyed call -/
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

theorem run_ask (W : α × Sec × Log M Sec → Prop) (b P s) (x : Call M Sec T G) (k : x.Reply U RG → Tr S M Sec U RG α) (ψ u) :
    run test g W b P s (.ask x k) ψ u = mean (ans test g b P s x u) fun r => run test g W b P s (k r.1) ψ r.2 := rfl
theorem on_split (Go E : Sec → Fam M → Prop) (F : Sec → Fam M → ℝ≥0∞) : on ν Go F ≤
    on ν (fun s P => Go s P ∧ E s P) F + mean (unif (Fam M)) fun P => mean ν fun s => ind (¬ E s P) * F s P := by
  refine le_trans (le_of_eq ?_) (add_le_add_right (on_le Go _) _)
  rw [on_and, ← on_add]; simp only [← add_mul, ind_add_ind_not, one_mul]
/-- An event on the secret alone costs its chance. -/
theorem on_cut (Go : Sec → Fam M → Prop) (E : Sec → Prop) {F : Sec → Fam M → ℝ≥0∞} {R : Fam M → S.Basis → ℂ} {c : ℝ≥0∞}
    (h : ∀ s P, F s P ≤ nm (R P)) (hc : mean ν (fun s => ind (¬ E s)) ≤ c) :
    on ν Go F ≤ on ν (fun s P => Go s P ∧ E s) F + c * tot R := by
  refine (on_split Go (fun s _ => E s) F).trans (add_le_add_right ?_ _)
  rw [tot, ← mean_mul]
  exact mean_mono _ fun P _ => (mean_mono _ fun s _ => mul_le_mul_right (h s P) _).trans
    (by rw [mean_mul_const]; exact mul_le_mul_left hc _)
theorem Inv.and {l : Log M Sec} {C C' : Pairs M} {Go : Sec → Fam M → Prop} (h : Inv l C Go) (E : Sec → Prop) (c : ∀ x ∈ C, x ∈ C') :
    Inv l C' fun s P => Go s P ∧ E s := fun s P ρ a b => and_congr_left' (h s P ρ a fun x m => b x (c x m))

theorem claim_ret (a : α) : Claim X V (.ret a : Tr S M Sec U RG α) := fun _ _ _ _ l w _ R _ _ _ _ _ =>
  le_self_add.trans' <| on_mono fun s P _ => mul_le_mul_left (by
    show ind (V (a, s, l) ∧ _) ≤ ind (V (a, s, l))
    exact ind_mono And.left) _
theorem claim_draw {β} (p : PMF β) (k : β → Tr S M Sec U RG α) (ih : ∀ b, Claim X V (k b)) : Claim X V (.draw p k) := by
  intro q d h b l w C R Go f o hR hG
  have := mean_mono p fun z m => ih z q d h b l w C R Go ⟨f.1 z m, f.2 z m⟩ o hR hG
  rw [mean_add_const, ← on_mean, ← on_mean] at this
  exact this
theorem claim_side (x : G) (k : RG x → Tr S M Sec U RG α) (ih : ∀ b, Claim X V (k b)) : Claim X V (.ask (.side x) k) := by
  intro q d h b l w C R Go f o hR hG
  have := mean_mono (g x w) fun z _ => ih z.1 q d h b l z.2 C R Go ⟨f.1.2 _, f.2.2 _⟩ o hR hG
  rw [mean_add_const, ← on_mean, ← on_mean] at this
  simpa only [ideal, real, run_ask, ans, mean_map] using this
theorem claim_test (x : T) (k : U x → Tr S M Sec U RG α) (ih : ∀ b, Claim X V (k b)) : Claim X V (.ask (.test x) k) := by
  intro q d h b l w C R Go f o hR hG
  obtain ⟨h, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, (Nat.sub_add_cancel f.1.1).symm⟩
  have i := ih (test none x) q d h b l w C R _ ⟨f.1.2 _, f.2.2 _⟩ o hR (hG.and (fun s => test (some s) x = test none x) fun _ m => m)
  have e1 (W P s ψ u) : run test g W false P s (.ask (.test x) k) ψ u = run test g W false P s (k (test none x)) ψ u := by
    rw [run_ask, ans, mean_pure]; rfl
  have e2 (W P s ψ u) : run test g W true P s (.ask (.test x) k) ψ u = run test g W true P s (k (test (some s) x)) ψ u := by
    rw [run_ask, ans, mean_pure]; rfl
  simp only [ideal, real, e1, e2] at i ⊢
  refine (on_cut (R := R) Go (fun s => test (some s) x = test none x) (fun s P => run_le (f.1.2 _) _ _ _ _ _)
    ((mean_ind _ _).trans_le (X.tests x))).trans ((add_le_add_left i _).trans ?_)
  rw [add_assoc]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [on_and]
    refine on_mono fun s P _ => ?_
    by_cases e : test (some s) x = test none x
    · rw [ind_pos e, one_mul, ← e]
    · simp [ind_neg e]
  · simp only [err, rate]; push_cast; ring

/-- Branches whose norms and potentials add up. -/
theorem err_sum {ι : Type} [Fintype ι] {q d h b h' : ℕ} {l : Log M Sec} {C : Pairs M} {C' : ι → Pairs M} {R : Fam M → S.Basis → ℂ}
    {R' : ι → Fam M → S.Basis → ℂ} {c : ι → ℝ≥0∞} (ht : ∀ P, ∑ i, nm (R' i P) = nm (R P))
    (hr : ∀ i, rate X q d h' b l (C' i) + c i ≤ rate X q d h b l C)
    (hp : ∀ k a t P, ∑ i, ind (Free (C' i) ⟨k, a⟩ ∧ Free (C' i) ⟨k, t⟩) * nm (R' i (P * sw k a t) - R' i P) ≤
      ind (Free C ⟨k, a⟩ ∧ Free C ⟨k, t⟩) * nm (R (P * sw k a t) - R P)) :
    ∑ i, (err X q d h' b l (C' i) (R' i) + c i * tot (R' i)) ≤ err X q d h b l C R := by
  have e : ∑ i, tot (R' i) = tot R := by simp only [tot, ← mean_sum, ht]
  simp only [err, add_right_comm _ (X.c₂ * _), ← add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ((Finset.sum_le_sum fun i _ => mul_le_mul_left (hr i) _).trans (by rw [← Finset.mul_sum, e])) (mul_le_mul_right ?_ _)
  simp only [pot]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  simp only [spread, infl, ← mean_mul, ← mean_sum]
  exact mean_mono _ fun t _ => mean_mono _ fun P _ => hp a.1 a.2 t P
theorem claim_act (m op) (k : Fin (m + 1) → Tr S M Sec U RG α) (ih : ∀ b, Claim X V (k b)) : Claim X V (.act m op k) := by
  intro q d h b l w C R Go f o hR hG
  have := Finset.sum_le_sum (s := Finset.univ) fun z _ => ih z q d h b l w C (fun P => op z *ᵥ R P) Go
    ⟨f.1.2 z, f.2 z (by simp)⟩ o (fun P n => hR P fun e => n (by simp only [e, mulVec_zero])) hG
  rw [Finset.sum_add_distrib, ← on_sum, ← on_sum] at this
  refine this.trans (add_le_add_right ?_ _)
  have e := err_sum (X := X) (q := q) (d := d) (h := h) (b := b) (l := l) (C := C) (C' := fun _ => C) (c := fun _ => 0) (R := R)
    (R' := fun z P => op z *ᵥ R P) (fun P => nm_op f.1.1 _) (fun _ => (add_zero _).le) fun k a t P => by
      simp only [← Finset.mul_sum, ← mulVec_sub, nm_op f.1.1, le_refl]
  simpa using e

/-- A classical query: the answer `r` shows the pair `c r`. -/
theorem claim_pair {ι : Type} [Fintype ι] (t : Tr S M Sec U RG α) (k : ι → Tr S M Sec U RG α) (c : ι → Sigma M × Sigma M)
    (ρ : Fam M → ι) (hρ : ∀ P r, r = ρ P ↔ pt P (c r).1 = (c r).2)
    (ht : ∀ W b P s ψ u, run test g W b P s t ψ u = run test g W b P s (k (ρ P)) ψ u)
    (hf : ∀ q d h b, Fits X t q d h b → 1 ≤ h ∧ ∀ r, Fits X (k r) q d (h - 1) b) (ih : ∀ b, Claim X V (k b)) : Claim X V t := by
  intro q d h b l w C R Go f o hR hG
  obtain ⟨h1, f⟩ := hf _ _ _ _ f
  obtain ⟨h, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, (Nat.sub_add_cancel h1).symm⟩
  let R' (r : ι) (P : Fam M) := if r = ρ P then R P else 0
  let E (r : ι) (s : Sec) := ¬ ((∃ x ∈ l, zin s x = (c r).1) ∨ ∃ x ∈ l, yout s x = (c r).2)
  have one (r : ι) : on ν Go (fun s P => ideal X V (k r) s P (R' r P) (l, w)) ≤
      on ν (fun s P => Go s P ∧ E r s) (fun s P => real (g := g) (test := test) V (k r) s (planted s l P) (R' r P) (l, w)) +
        (err X q d h b l (c r :: C) (R' r) + (load ν zin l (c r).1 + load ν yout l (c r).2) * tot (R' r)) := by
    refine (on_cut (R := R' r) (c := load ν zin l (c r).1 + load ν yout l (c r).2) Go (E r) (fun s P => run_le (f r).1 _ _ _ _ _) ?_).trans ?_
    · simp only [E, not_not]
      exact (mean_ind_or_le ..).trans (add_le_add (touch_le ..) (touch_le ..))
    · rw [← add_assoc]
      refine add_le_add_left (ih r q d h b l w _ _ _ (f r) o (fun P n x m => ?_) (hG.and _ fun _ m => .tail _ m)) _
      by_cases e : r = ρ P
      · rcases List.mem_cons.1 m with rfl | m
        exacts [(hρ P r).1 e, hR P (by simpa [R', e] using n) x m]
      · exact absurd (if_neg e) n
  have pick (W b P P' s u) (j : ι → ℝ≥0∞) : ∑ r, j r * run test g W b P' s (k r) (R' r P) u =
      j (ρ P) * run test g W b P' s (k (ρ P)) (R P) u := by
    rw [Finset.sum_eq_single (ρ P) (fun r _ n => by simp [R', n, run_zero]) (by simp)]; simp [R']
  have all := Finset.sum_le_sum (s := Finset.univ) fun r _ => one r
  rw [Finset.sum_add_distrib, ← on_sum] at all
  simp only [on_and, ← on_sum, pick] at all
  refine le_trans (le_of_eq ?_) (all.trans (add_le_add (on_mono fun s P _ => ?_) (err_sum (fun P => ?_) (fun r => ?_) fun j a t P => ?_)))
  · congr 1; funext s P
    simpa [ht] using (pick _ false P P s (l, w) fun _ => 1).symm
  · by_cases e : E (ρ P) s
    · simp only [E, not_or, not_exists, not_and] at e
      have e' := (hρ P _).1 rfl
      rw [real, ht, ← (hρ (planted s l P) (ρ P)).2 (by rw [planted_keeps s l P _ e.1 (e' ▸ e.2), e'])]
      exact mul_le_of_le_one_left' (ind_le_one _)
    · simp [ind_neg e]
  · rw [Finset.sum_eq_single (ρ P) (fun r _ n => by simp [R', n]) (by simp)]; simp [R']
  · have := (add_add_add_comm ..).trans_le ((add_le_add (tsub_add_cancel_of_le (o.2.1 (c r).1)).le
      (tsub_add_cancel_of_le (o.2.2 (c r).2)).le).trans ((two_mul _).symm.trans_le X.two))
    simp only [rate, due, List.map_cons, List.sum_cons]
    generalize (List.map (fun c : Sigma M × Sigma M => X.e - load ν zin l c.1 + (X.e - load ν yout l c.2)) C).sum = A, ((X.Q - l.length : ℕ) : ℝ≥0∞) = B at *
    refine le_trans (le_of_eq ?_) ((add_le_add_right this
      (d * X.T₁ + b * X.T₂ + q * (4 * X.μ * X.c₁ + 8 * X.e * X.c₂) + h * X.μ + B * (2 * X.e) + A)).trans (le_of_eq ?_)) <;> push_cast <;> ring
  · rw [Finset.sum_eq_single (ρ P) (fun r _ n => ?_) (by simp)]
    · by_cases e : Free (c (ρ P) :: C) ⟨j, a⟩ ∧ Free (c (ρ P) :: C) ⟨j, t⟩
      · have e' : ρ P = ρ (P * sw j a t) := (hρ _ _).2 (by
          rw [pt_mul, sw_fix (e.1 _ (.head _)) (e.2 _ (.head _)), (hρ P _).1 rfl])
        rw [ind_pos e, ind_pos ⟨fun x m => e.1 x (.tail _ m), fun x m => e.2 x (.tail _ m)⟩]
        simp [R', ← e']
      · simp [ind_neg e]
    · by_cases e : Free (c r :: C) ⟨j, a⟩ ∧ Free (c r :: C) ⟨j, t⟩
      · have e' : r ≠ ρ (P * sw j a t) := fun z => n ((hρ _ _).2 (by
          rw [← (hρ _ _).1 z, pt_mul, sw_fix (e.1 _ (.head _)) (e.2 _ (.head _))]))
        simp [R', n, e']
      · simp [ind_neg e]
theorem claim_fwd (j : K) (a : M j) (k : M j → Tr S M Sec U RG α) (ih : ∀ b, Claim X V (k b)) : Claim X V (.ask (.fwd j a) k) :=
  claim_pair _ k (fun r => (⟨j, a⟩, ⟨j, r⟩)) (fun P => P j a) (fun _ _ => eq_comm.trans pt_mk.symm)
    (fun _ _ _ _ _ _ => by rw [run_ask, ans, mean_pure]) (fun _ _ _ _ f => ⟨f.1.1, fun r => ⟨f.1.2 r, f.2.2 r⟩⟩) ih
theorem claim_inv (j : K) (a : M j) (k : M j → Tr S M Sec U RG α) (ih : ∀ b, Claim X V (k b)) : Claim X V (.ask (.inv j a) k) :=
  claim_pair _ k (fun r => (⟨j, r⟩, ⟨j, a⟩)) (fun P => (P j).symm a) (fun _ _ => (Equiv.eq_symm_apply _).trans pt_mk.symm)
    (fun _ _ _ _ _ _ => by rw [run_ask, ans, mean_pure]) (fun _ _ _ _ f => ⟨f.1.1, fun r => ⟨f.1.2 r, f.2.2 r⟩⟩) ih
end Vrf.Qrom.Keyed
