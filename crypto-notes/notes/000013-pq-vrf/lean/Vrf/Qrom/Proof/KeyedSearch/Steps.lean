import Vrf.Qrom.Proof.KeyedSearch.State
/-! # Measurements, classical queries and layers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed.Root
open Classical Common Matrix
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
variable {ν : PMF Sec} {B : Probes M Sec U} {g : (x : G) → σ → PMF (RG x × σ)} {X : Data S ν (no B) g} {η : ℝ} {a b : ℝ≥0∞}
  {V : α × Sec × Log M Sec → Prop} {j : ℕ}

theorem err_sum' {ι : Type} [Fintype ι] {q h h' : ℕ} {l : Log M Sec} {C : Pairs M} {C' : ι → Pairs M} {R : Fam M → S.Basis → ℂ}
    {R' : ι → Fam M → S.Basis → ℂ} {c : ι → ℝ≥0∞} (ht : ∀ P, ∑ i, nm (R' i P) = nm (R P))
    (hr : ∀ i, rate' X a b q h' l (C' i) + c i ≤ rate' X a b q h l C)
    (hp : ∀ k a t P, ∑ i, ind (Free (C' i) ⟨k, a⟩ ∧ Free (C' i) ⟨k, t⟩) * nm (R' i (P * sw k a t) - R' i P) ≤
      ind (Free C ⟨k, a⟩ ∧ Free C ⟨k, t⟩) * nm (R (P * sw k a t) - R P)) :
    ∑ i, (err' X a b q h' l (C' i) (R' i) + c i * tot (R' i)) ≤ err' X a b q h l C R := by
  have e : ∑ i, tot (R' i) = tot R := by simp only [tot, ← mean_sum, ht]
  simp only [err', add_right_comm _ (b⁻¹ * _), ← add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ((Finset.sum_le_sum fun i _ => mul_le_mul_left (hr i) _).trans (by rw [← Finset.mul_sum, e])) (mul_le_mul_right ?_ _)
  simp only [pot]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  simp only [spread, infl, ← mean_mul, ← mean_sum]
  exact mean_mono _ fun t _ => mean_mono _ fun P _ => hp a.1 a.2 t P
theorem claim_act (m op) (k : Fin (m + 1) → Tr S M Sec U RG α) (ih : ∀ z, Claim' X η a b V j (k z)) : Claim' X η a b V j (.act m op k) := by
  intro q d h c l w C R f o hR
  have := Finset.sum_le_sum (s := Finset.univ) fun z _ => ih z q d h c l w C (fun P => op z *ᵥ R P)
    ⟨f.1.2 z, f.2 z (by simp)⟩ o (fun P n => hR P fun e => n (by simp only [e, mulVec_zero]))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, late, ← on_sum] at this
  refine this.trans (mul_le_mul_right (add_le_add_left (add_le_add_right ?_ _) _) _)
  have e := err_sum' (X := X) (a := a) (b := b) (q := j * q) (h := h) (l := l) (C := C) (C' := fun _ => C) (c := fun _ => 0) (R := R)
    (R' := fun z P => op z *ᵥ R P) (fun P => nm_op f.1.1 _) (fun _ => (add_zero _).le) fun k a t P => by
      simp only [← Finset.mul_sum, ← mulVec_sub, nm_op f.1.1, le_refl]
  simpa using e
theorem real_zero (t : Tr S M Sec U RG α) (P s u) : real' B g V t s P 0 u = 0 := form_zero ..
theorem claim_pair {ι : Type} [Fintype ι] (t : Tr S M Sec U RG α) (k : ι → Tr S M Sec U RG α) (c : ι → Sigma M × Sigma M)
    (ρ : Fam M → ι) (hρ : ∀ P r, r = ρ P ↔ pt P (c r).1 = (c r).2)
    (ht : ∀ W P s ψ u, run (no B) g W false P s t ψ u = run (no B) g W false P s (k (ρ P)) ψ u)
    (ht' : ∀ P s ψ u, real' B g V t s P ψ u = real' B g V (k (ρ P)) s P ψ u)
    (hf : ∀ q d h b, Fits' X j t q d h b → 1 ≤ h ∧ ∀ r, Fits' X j (k r) q d (h - 1) b) (ih : ∀ z, Claim' X η a b V j (k z)) :
    Claim' X η a b V j t := by
  intro q d h n l w C R f₀ o hR
  obtain ⟨h1, f⟩ := hf _ _ _ _ f₀
  obtain ⟨h, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, (Nat.sub_add_cancel h1).symm⟩
  let R' (r : ι) (P : Fam M) := if r = ρ P then R P else 0
  let E (r : ι) (s : Sec) := (∃ x ∈ l, zin s x = (c r).1) ∨ ∃ x ∈ l, yout s x = (c r).2
  let m (r : ι) := load ν zin l (c r).1 + load ν yout l (c r).2
  have sum {F : ι → (S.Basis → ℂ) → ℝ≥0∞} (z : ∀ r, F r 0 = 0) (P) : ∑ r, F r (R' r P) = F (ρ P) (R P) := by
    rw [Finset.sum_eq_single (ρ P) (fun r _ n => by simp [R', n, z]) (by simp)]; simp [R']
  have all := Finset.sum_le_sum (s := Finset.univ) fun r _ => ih r q d h n l w (c r :: C) (R' r) (f r) o fun P n x m => by
    by_cases e : r = ρ P
    · rcases List.mem_cons.1 m with rfl | m
      exacts [(hρ P r).1 e, hR P (by simpa [R', e] using n) x m]
    · exact absurd (if_neg e) n
  have s1 (s P' u P) : ∑ r, real' B g V (k r) s P' (R' r P) u = real' B g V (k (ρ P)) s P' (R P) u :=
    sum (F := fun r ψ => real' B g V (k r) s P' ψ u) (fun _ => real_zero ..) P
  have s2 (W s u P) : ∑ r, run (no B) g W false P s (k r) (R' r P) u = run (no B) g W false P s t (R P) u :=
    (sum (F := fun r ψ => run (no B) g W false P s (k r) ψ u) (fun _ => run_zero ..) P).trans (ht ..).symm
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, late, wide, ← on_sum, s1, s2] at all
  have cut : on ν (New l) (fun s P => ind (E (ρ P) s) * nm (R P)) ≤ ∑ r, m r * tot (R' r) := by
    simp only [tot, ← mean_mul, ← mean_sum, sum (F := fun r ψ => m r * nm ψ) fun _ => by simp]
    refine (on_le ..).trans (mean_mono _ fun P _ => ?_)
    rw [mean_mul_const]
    exact mul_le_mul_left ((mean_ind_or_le ..).trans (add_le_add (touch_le ..) (touch_le ..))) _
  refine (on_mono (F' := fun s P => real' B g V (k (ρ P)) s (planted s l P) (R P) (l, w) + ind (E (ρ P) s) * nm (R P))
    fun s P _ => ?_).trans ?_
  · by_cases e : E (ρ P) s
    · exact le_add_left (by rw [ind_pos e, one_mul]; exact real_le f₀.1 ..)
    · simp only [E, not_or, not_exists, not_and] at e
      have e' := (hρ P _).1 rfl
      rw [ht', ← (hρ (planted s l P) (ρ P)).2 (by rw [planted_keeps s l P _ e.1 (e' ▸ e.2), e'])]
      exact le_self_add
  rw [on_add]
  refine (add_le_add all (cut.trans (le_mul_of_one_le_left' (one_le_wgt (a := a) (b := b) d n)))).trans ?_
  rw [← mul_add, add_right_comm, add_assoc (on _ _ _), ← Finset.sum_add_distrib]
  refine mul_le_mul_right (add_le_add (add_le_add_right (err_sum' (sum fun _ => nm_zero) (fun r => ?_) fun i a t P => ?_) _)
    (mul_le_mul_left (by push_cast; exact add_le_add_right le_self_add _) _)) _
  · have := (add_add_add_comm ..).trans_le ((add_le_add (tsub_add_cancel_of_le (o.2.1 (c r).1)).le
      (tsub_add_cancel_of_le (o.2.2 (c r).2)).le).trans ((two_mul _).symm.trans_le X.two))
    simp only [rate', due, List.map_cons, List.sum_cons, m]
    generalize (List.map (fun c : Sigma M × Sigma M => X.e - load ν zin l c.1 + (X.e - load ν yout l c.2)) C).sum = A, ((X.Q - l.length : ℕ) : ℝ≥0∞) = D at *
    refine le_trans (le_of_eq ?_) ((add_le_add_right this
      ((j * q : ℕ) * (4 * X.μ * a⁻¹ + 8 * X.e * b⁻¹) + h * X.μ + D * (2 * X.e) + A)).trans (le_of_eq ?_)) <;> push_cast <;> ring
  · rw [Finset.sum_eq_single (ρ P) (fun r _ n => ?_) (by simp)]
    · by_cases e : Free (c (ρ P) :: C) ⟨i, a⟩ ∧ Free (c (ρ P) :: C) ⟨i, t⟩
      · have e' : ρ P = ρ (P * sw i a t) := (hρ _ _).2 (by
          rw [pt_mul, sw_fix (e.1 _ (.head _)) (e.2 _ (.head _)), (hρ P _).1 rfl])
        rw [ind_pos e, ind_pos ⟨fun x m => e.1 x (.tail _ m), fun x m => e.2 x (.tail _ m)⟩]
        simp [R', ← e']
      · simp [ind_neg e]
    · by_cases e : Free (c r :: C) ⟨i, a⟩ ∧ Free (c r :: C) ⟨i, t⟩
      · have e' : r ≠ ρ (P * sw i a t) := fun z => n ((hρ _ _).2 (by
          rw [← (hρ _ _).1 z, pt_mul, sw_fix (e.1 _ (.head _)) (e.2 _ (.head _))]))
        simp [R', n, e']
      · simp [ind_neg e]
theorem claim_fwd (i : K) (x : M i) (k : M i → Tr S M Sec U RG α) (ih : ∀ z, Claim' X η a b V j (k z)) : Claim' X η a b V j (.ask (.fwd i x) k) :=
  claim_pair _ k (fun r => (⟨i, x⟩, ⟨i, r⟩)) (fun P => P i x) (fun _ _ => eq_comm.trans pt_mk.symm)
    (fun _ _ _ _ _ => by rw [run_ask, ans, mean_pure]) (fun _ _ _ _ => by rw [real_ask, ans, mean_pure])
    (fun _ _ _ _ f => ⟨f.1.1, fun r => ⟨f.1.2 r, f.2.2 r⟩⟩) ih
theorem claim_inv (i : K) (x : M i) (k : M i → Tr S M Sec U RG α) (ih : ∀ z, Claim' X η a b V j (k z)) : Claim' X η a b V j (.ask (.inv i x) k) :=
  claim_pair _ k (fun r => (⟨i, r⟩, ⟨i, x⟩)) (fun P => (P i).symm x) (fun _ _ => (Equiv.eq_symm_apply _).trans pt_mk.symm)
    (fun _ _ _ _ _ => by rw [run_ask, ans, mean_pure]) (fun _ _ _ _ => by rw [real_ask, ans, mean_pure])
    (fun _ _ _ _ f => ⟨f.1.1, fun r => ⟨f.1.2 r, f.2.2 r⟩⟩) ih

theorem value_yes {β : Type} [Zero β] (P s u) (f : Prog (Call M Sec T G) (Call.Reply U RG) β) :
    value (yes B g P s) u f = value (ans (B.at P u.1) g true P s) u f := by
  induction f with
  | ret => rfl
  | draw => rfl
  | ask x k ih => exact ih _
/-- A routine keeps its ideal value unless one of j pairs or tests differs. -/
theorem reads' {β : Type} [Zero β] {o : G → Bool} {f : Prog (Call M Sec T G) (Call.Reply U RG) β}
    (hf : Reads (Call.oracle o) Call.counted f j) (P : Fam M) (s₀ : Sec) (u : Log M Sec × σ) : ∃ (ps : List (Sigma M)) (xs : List T),
    ps.length + xs.length ≤ j ∧ ∀ t c P' s, (∀ p ∈ ps, pt P' p = pt P p) → (∀ x ∈ xs, t (if c then some s else none) x = B.test none x) →
      value (ans t g c P' s) u f = value (ans (no B) g false P s₀) u f := by
  induction f generalizing j with
  | ret => exact ⟨[], [], Nat.zero_le _, fun _ _ _ _ _ _ => rfl⟩
  | draw => exact hf.elim
  | ask x k ih =>
    have one := hf.2.1
    cases x with
    | fwd i a =>
      obtain ⟨ps, xs, n, h⟩ := ih (P i a) (hf.2.2 _)
      exact ⟨⟨i, a⟩ :: ps, xs, by simp [Call.counted] at one n ⊢; omega, fun t c P' s e e' => by
        rw [value_pure rfl, value_pure rfl, pt_mk.1 (e _ (.head _))]; exact h _ _ _ _ (fun p m => e p (.tail _ m)) e'⟩
    | inv i a =>
      obtain ⟨ps, xs, n, h⟩ := ih ((P i).symm a) (hf.2.2 _)
      exact ⟨⟨i, (P i).symm a⟩ :: ps, xs, by simp [Call.counted] at one n ⊢; omega, fun t c P' s e e' => by
        have : (P' i).symm a = (P i).symm a := (Equiv.symm_apply_eq _).2 (by simpa using (pt_mk.1 (e _ (.head _))).symm)
        rw [value_pure rfl, value_pure rfl, this]; exact h _ _ _ _ (fun p m => e p (.tail _ m)) e'⟩
    | test x =>
      obtain ⟨ps, xs, n, h⟩ := ih (B.test none x) (hf.2.2 _)
      exact ⟨ps, x :: xs, by simp [Call.counted] at one n ⊢; omega, fun t c P' s e e' => by
        rw [value_pure rfl, value_pure rfl, e' _ (.head _)]; exact h _ _ _ _ e fun p m => e' p (.tail _ m)⟩
    | keyed => exact absurd hf.1 (by simp [Call.oracle])
    | side x => exact ih (ans (no B) g false P s₀ (.side x) u).support_nonempty.some.1 (hf.2.2 _)
/-- A layer raises the potential by at most 8 e j for each slot. -/
theorem pot_layer' (e : ℝ≥0∞) (l : Log M Sec) (C : Pairs M) (R : Fam M → S.Basis → ℂ) (L : Finset (Fin S.K)) (v : Fam M → S.X → S.V)
    (hv : ∀ P x, ∃ ps : List (Sigma M), ps.length ≤ j ∧ ∀ P', (∀ p ∈ ps, pt P' p = pt P p) → v P' x = v P x) :
    pot ν e l C (fun P => shift L (v P) (R P)) ≤ pot ν e l C R + 8 * e * (j * L.card) * tot R := by
  have one (k a t) : infl (fun P => shift L (v P) (R P)) (sw k a t) ≤ infl R (sw k a t) +
      4 * mean (unif (Fam M)) fun P => hit L (fun x => v (P * sw k a t) x ≠ v P x) (R P) := by
    refine (mean_mono _ fun P _ => nm_layers L _ _ _ _).trans (le_of_eq ?_)
    rw [mean_add, mean_add, mean_mul, mean_mul,
      ← mean_shift (sw k a t) fun P => hit L (fun x => v (P * sw k a t) x ≠ v P x) (R (P * sw k a t))]
    simp only [mul_assoc, sw_sw, mul_one, ne_comm (a := v _ _) (b := v (_ * _) _)]
    rw [add_assoc, ← add_mul, infl]; norm_num
  let Λ (F : ((a : Sigma M) × M a.1) → ℝ≥0∞) := ∑ a : Sigma M, mean (unif (M a.1)) fun t => F ⟨a, t⟩
  have two (P) : Λ (fun y => hit L (fun x => v (P * sw y.1.1 y.1.2 y.2) x ≠ v P x) (R P)) ≤ L.card * (j * 2) * nm (R P) := by
    refine hit_le L (R P) Λ (fun y x => v (P * sw y.1.1 y.1.2 y.2) x ≠ v P x) _ (fun s f => ?_) (fun f c => ?_) fun x => ?_
    · simp only [Λ, mean_sum]; exact Finset.sum_comm
    · simp only [Λ, mean_mul_const, Finset.sum_mul]
    · obtain ⟨ps, n, h⟩ := hv P x
      refine (Finset.sum_le_sum fun a _ => mean_mono _ fun t _ => (ind_mono (p' := ∃ p ∈ ps, pt (sw a.1 a.2 t) p ≠ p) fun n => ?_).trans
        (ind_list ps _)).trans (le_trans ?_ (mul_le_mul_left (Nat.cast_le.2 n) 2))
      · by_contra z; simp only [not_exists, not_and, not_not] at z
        exact n (h _ fun p m => by rw [pt_mul, z p m])
      · clear n h
        induction ps with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, mean_add, Finset.sum_add_distrib, List.length_cons]
          exact (add_le_add (moved p) ih).trans_eq (by push_cast; ring)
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
theorem claim_layer (hη : .ofReal η ≤ X.μ) (h0 : a ≠ 0) (ha : a ≠ ∞) (hb : b ≠ ∞) (L f) (k : Tr S M Sec U RG α) (ih : Claim' X η a b V j k) :
    Claim' X η a b V j (.layer L f k) := by
  intro q d h n l w C R F o hR
  obtain ⟨⟨hf, hq, hd, hk⟩, hn⟩ := F
  obtain ⟨d, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  obtain ⟨q, rfl⟩ : ∃ n, q = n + L.card := ⟨q - L.card, (Nat.sub_add_cancel hq).symm⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hk
  let s₀ := ν.support_nonempty.some
  let v P s x := value (ans (no B) g false P s) (l, w) (f x)
  let v' P s x := value (yes B g P s) (l, w) (f x)
  have same (P s) : v P s = v P s₀ := funext fun x => by
    obtain ⟨ps, xs, -, h⟩ := reads' (B := B) (g := g) (hf x) P s₀ (l, w)
    exact h _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl
  have rare (P x) : mean ν (fun s => ind (v P s₀ x ≠ v' (planted s l P) s x)) ≤ j * (X.μ + ind (B.Spoilt ν η P l)) := by
    simp only [v', value_yes]
    obtain ⟨ps, xs, len, h⟩ := reads' (B := B) (g := g) (hf x) P s₀ (l, w)
    have sum {ι : Type} (m : List ι) (E : ι → Sec → Prop) (b : ∀ i, mean ν (fun s => ind (E i s)) ≤ X.μ + ind (B.Spoilt ν η P l)) :
        mean ν (fun s => ind (∃ i ∈ m, E i s)) ≤ m.length * (X.μ + ind (B.Spoilt ν η P l)) :=
      (mean_mono _ fun s _ => ind_list m _).trans ((mean_list ν m fun i s => ind (E i s)).trans_le (by
        simpa using List.sum_le_card_nsmul (m.map fun i => mean ν fun s => ind (E i s)) _ (by simpa using fun i _ => b i)))
    refine (mean_ind_mono (E' := fun s => (∃ p ∈ ps, (∃ r ∈ l, zin s r = p) ∨ ∃ r ∈ l, yout s r = pt P p) ∨
      ∃ y ∈ xs, B.at (planted s l P) l (some s) y ≠ B.test none y) _ fun s _ n => ?_).trans ((mean_ind_or_le ..).trans ((add_le_add
        (sum ps _ fun p => le_add_right ((mean_ind_or_le ..).trans ((add_le_add ((touch_le ..).trans (o.2.1 _)) ((touch_le ..).trans (o.2.2 _))).trans
          ((two_mul _).symm.trans_le X.two)))) (sum xs _ (test_rare hη l P))).trans (by
            rw [← add_mul, ← Nat.cast_add]; exact mul_le_mul_left (Nat.cast_le.2 len) _)))
    by_contra z
    simp only [not_or, not_exists, not_and, not_not] at z
    exact n (h _ true _ s (fun p m => planted_keeps s l P p (z.1 p m).1 (z.1 p m).2) z.2).symm
  have i := ih q d h n l w C (fun P => shift L (v P s₀) (R P)) ⟨hk, hn⟩ o (fun P n => hR P fun e => n (by simp only [e, shift_zero]))
  have grow := pot_layer' (ν := ν) (j := j) X.e l C R L (fun P => v P s₀) fun P x => by
    obtain ⟨ps, xs, len, h⟩ := reads' (B := B) (g := g) (hf x) P s₀ (l, w)
    exact ⟨ps, by omega, fun _ e => h _ _ _ _ e fun _ _ => rfl⟩
  obtain ⟨A, -, eA, mA⟩ := mult S (one_le_wgt (a := a) (b := b) d n) (by unfold wgt; finiteness) h0 ha
  have ew : wgt a b d n + a = wgt a b (d + 1) n := by simp only [wgt]; push_cast; ring
  rw [ew] at eA mA
  have move (s P) : real' B g V (.layer L f k) s (planted s l P) (R P) (l, w) ≤
      A * real' B g V k s (planted s l P) (shift L (v P s₀) (R P)) (l, w) +
        wgt a b (d + 1) n * a⁻¹ * (4 * hit L (fun x => v' (planted s l P) s x ≠ v P s₀ x) (R P)) := by
    have c := nm_layers L (v' (planted s l P) s) (v P s₀) (R P) (R P)
    rw [sub_self, nm_zero, zero_add, ← add_mul] at c
    exact (form_mult mA _ _ _ (fun r => by split_ifs <;> simp) k hk _ _ _).trans (add_le_add_right (mul_le_mul_right (c.trans_eq (by norm_num)) _) _)
  have hits (P) : mean ν (fun s => hit L (fun x => v' (planted s l P) s x ≠ v P s₀ x) (R P)) ≤
      L.card * (j * (X.μ + ind (B.Spoilt ν η P l))) * nm (R P) :=
    hit_le L (R P) (mean ν) _ _ (fun s f => mean_sum s ν f) (mean_mul_const ν) fun x => by simpa only [ne_comm] using rare P x
  have back (W : Fam M → _) (Go) : on ν Go (fun s P => run (no B) g (W P) false P s k (shift L (v P s₀) (R P)) (l, w)) =
      on ν Go fun s P => run (no B) g (W P) false P s (.layer L f k) (R P) (l, w) :=
    congrArg _ (funext₂ fun s P => by rw [← same P s]; rfl)
  have lt := late_ge (ν := ν) (B := B) (g := g) (η := η) (t := .layer L f k) (q := q + L.card) (d := d + 1) (h := h)
    ⟨hf, hq, hd, by simpa using hk⟩ R l w
  simp only [wide, late, back (fun _ r => V r ∨ Bad ν X.Q X.ε r.2.1 r.2.2), back fun P r => B.Spoilt ν η P r.2.2] at i lt ⊢
  refine (on_mono fun s P _ => move s P).trans ?_
  rw [on_add, on_mul, on_mul, on_mul]
  refine (add_le_add (mul_le_mul_right i _) (mul_le_mul_right (mul_le_mul_right ((on_le ..).trans (mean_mono _ fun P _ => hits P)) _) _)).trans ?_
  simp only [mul_add (L.card : ℝ≥0∞), mul_add (j : ℝ≥0∞), add_mul, mul_assoc (L.card : ℝ≥0∞), mul_assoc (j : ℝ≥0∞), mean_add, mean_mul]
  rw [← mul_assoc A, eA, mul_assoc (wgt a b (d + 1) n), ← mul_add]
  refine mul_le_mul_right ?_ _
  simp only [err', rate', tot, nm_shift] at grow ⊢
  grw [grow, lt]
  push_cast; exact le_of_eq (by ring)
end Vrf.Qrom.Keyed.Root
