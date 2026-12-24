import SeedDeviceProofs.SharedTools
/-! Fold lookup. F is any finite field of characteristic 2. -/
open Finset Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WitnessUpkeep.PaddedFoldLookup
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

abbrev Tab (F : Type) (m : ℕ) := (Fin m → Bool) → F
def bit (b : Bool) : F := if b then 1 else 0

/-- f_i(y) = f_{i-1}(0,y) + r (f_{i-1}(0,y) + f_{i-1}(1,y)) -/
def fold1 {m : ℕ} (r : F) (f : Tab F (m+1)) : Tab F m := fun y =>
  f (Fin.cons false y) + r * (f (Fin.cons false y) + f (Fin.cons true y))

/-- v = f_m -/
def foldAll : {m : ℕ} → (Fin m → F) → Tab F m → F
  | 0, _, f => f Fin.elim0
  | _+1, r, f => foldAll (Fin.tail r) (fold1 (r 0) f)

def delta1 {m : ℕ} (f : Tab F (m+1)) (z : Fin (m+1) → Bool) : F :=
  f (Fin.cons false (Fin.tail z)) + f (Fin.cons true (Fin.tail z))

/-- Honest prover for a family K of inputs that share the challenges: unpadded messages delta_i. -/
def honest {K : Type} : {m : ℕ} → Tab F m → (K → Fin m → Bool) → Strat (K → F) F m
  | 0, _, _ => ()
  | _+1, f, z => (fun k => delta1 f (z k), fun r => honest (fold1 r f) fun k => Fin.tail (z k))

def comb {m : ℕ} (T0 T1 : Tab F m) (β : F) : Tab F m := fun x => T0 x + β * T1 x

/-- The hidden claim. -/
def Hidden {m : ℕ} (R0 R1 σ : F) (z p : Fin m → F) (β : F) (r e : Fin m → F) (v : F) : Prop :=
  R0 + β * R1 + σ + ∑ i, r i * p i + ∑ i, e i * z i = v + ∑ i, r i * e i

/-- The public claim: v is the multilinear extension of f_0 at r. -/
def mle {m : ℕ} (f : Tab F m) (r : Fin m → F) : F :=
  ∑ x, f x * ∏ i, if x i then r i else 1 - r i

theorem two : (2 : F) = 0 := CharTwo.two_eq_zero

theorem foldAll_eq_mle : ∀ {m : ℕ} (r : Fin m → F) (f : Tab F m), foldAll r f = mle f r
  | 0, r, f => by simp [foldAll, mle]; congr 1
  | m+1, r, f => by
    rw [foldAll, foldAll_eq_mle, mle, mle, ← (Fin.consEquiv (fun _ => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      fold1, Fin.tail, if_true, Bool.false_eq_true, if_false]
    linear_combination (r 0 * f (Fin.cons false y) *
      ∏ i : Fin m, if y i then r i.succ else 1 - r i.succ) * (two : (2:F) = 0)

theorem fold1_step {m : ℕ} (r : F) (f : Tab F (m+1)) (z : Fin (m+1) → Bool) :
    fold1 r f (Fin.tail z) = f z + (r + bit (z 0)) * delta1 f z := by
  have hz : f z = f (Fin.cons (z 0) (Fin.tail z)) := by rw [Fin.cons_self_tail]
  rw [hz]
  cases z 0 <;> simp only [fold1, delta1, bit, if_true, Bool.false_eq_true, if_false]
  · ring
  · linear_combination (- f (Fin.cons true (Fin.tail z))) * (two : (2:F) = 0)

theorem fold_identity {K : Type} (k : K) : ∀ {m : ℕ} (r : Fin m → F) (f : Tab F m)
    (z : K → Fin m → Bool),
    foldAll r f = f (z k) + ∑ i, (r i + bit (z k i)) * (honest f z).msgs r i k
  | 0, r, f, z => by simp [foldAll]; congr 1; exact Subsingleton.elim _ _
  | m+1, r, f, z => by
    rw [foldAll, fold_identity k _ _ (fun k => Fin.tail (z k)), fold1_step, Fin.sum_univ_succ]
    simp only [honest, Strat.msgs, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

/-- With d_i = e_i + p_i the hidden claim reads R0 + β R1 + (σ + Σ z_i p_i) + Σ (r_i + z_i) d_i = v. -/
theorem hidden_iff {m : ℕ} (R0 R1 σ : F) (z p : Fin m → F) (β : F) (r e : Fin m → F) (v : F) :
    Hidden R0 R1 σ z p β r e v ↔
      R0 + β * R1 + (σ + ∑ i, z i * p i) + ∑ i, (r i + z i) * (e i + p i) = v := by
  have : ∑ i, (r i + z i) * (e i + p i)
      = ∑ i, r i * e i + ∑ i, r i * p i + ∑ i, e i * z i + ∑ i, z i * p i := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [Hidden, this]
  constructor <;> intro h
  · linear_combination h + (∑ i, r i * e i + ∑ i, z i * p i) * (two : (2:F) = 0)
  · linear_combination h - (∑ i, r i * e i + ∑ i, z i * p i) * (two : (2:F) = 0)

/-- An honest run on ANY table verifies iff the combined entry at z matches (a corrupted
entry is a reaction oracle for z). -/
theorem honest_iff {K : Type} {m : ℕ} (T0 T1 : Tab F m) (z : K → Fin m → Bool) (k : K) (R0 R1 : F)
    (p : Fin m → K → F) (β : F) (r : Fin m → F) :
    Hidden R0 R1 (∑ i, bit (z k i) * p i k) (fun i => bit (z k i)) (fun i => p i k) β r
      (fun i => ((honest (comb T0 T1 β) z).msgs r + p) i k) (mle (comb T0 T1 β) r)
    ↔ R0 + β * R1 = T0 (z k) + β * T1 (z k) := by
  rw [hidden_iff, ← foldAll_eq_mle, fold_identity k r _ z]
  simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero, comb]
  simp only [← add_assoc, add_left_inj]

/-- Completeness, for all inputs sharing beta, r, v, and for all challenges. -/
theorem complete {K : Type} {m : ℕ} (T0 T1 : Tab F m) (z : K → Fin m → Bool)
    (p : Fin m → K → F) (β : F) (r : Fin m → F) (k : K) :
    Hidden (T0 (z k)) (T1 (z k)) (∑ i, bit (z k i) * p i k) (fun i => bit (z k i)) (fun i => p i k)
      β r (fun i => ((honest (comb T0 T1 β) z).msgs r + p) i k) (mle (comb T0 T1 β) r) :=
  (honest_iff ..).2 rfl

/-- Soundness, challenge beta. -/
theorem round_beta {m : ℕ} (T0 T1 : Tab F m) (z : Fin m → Bool) (R0 R1 : F)
    (h : (R0, R1) ≠ (T0 z, T1 z)) : #{β | R0 + β * R1 = comb T0 T1 β z} ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and] at ha hb
  unfold comb at ha hb
  by_contra hab
  have h1 : R1 = T1 z := by
    have : (a - b) * (R1 - T1 z) = 0 := by linear_combination ha - hb
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab))
  exact h (Prod.ext (by rw [h1] at ha; exact add_right_cancel ha) h1)

/-- Soundness, challenge r_i: from a doomed state (a ≠ f z), for any message e and pad p,
at most one challenge leads to a state that is not doomed. -/
theorem round_r {m : ℕ} (f : Tab F (m+1)) (z : Fin (m+1) → Bool) (a e p : F) (h : a ≠ f z) :
    #{r | a + (r + bit (z 0)) * (e + p) = fold1 r f (Fin.tail z)} ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  simp only [mem_filter, mem_univ, true_and, fold1_step] at hx hy
  by_contra hxy
  have h1 : e + p = delta1 f z := by
    have : (x - y) * (e + p - delta1 f z) = 0 := by linear_combination hx - hy
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy))
  rw [h1] at hx; exact h (add_right_cancel hx)

/-- The bound 1/|F| is attained: every target challenge other than z_i can be prepared for. -/
theorem round_r_tight {m : ℕ} (f : Tab F (m+1)) (z : Fin (m+1) → Bool) (a p r : F)
    (hr : r + bit (z 0) ≠ 0) : ∃ e, a + (r + bit (z 0)) * (e + p) = fold1 r f (Fin.tail z) :=
  ⟨(fold1 r f (Fin.tail z) - a) / (r + bit (z 0)) - p, by field_simp; ring⟩

theorem rounds {K : Type} (k : K) : ∀ {m : ℕ} (f : Tab F m) (z : Fin m → Bool) (p : Fin m → F)
    (a : F) (P : Strat (K → F) F m), a ≠ f z →
    #{r : Fin m → F | a + ∑ i, (r i + bit (z i)) * (P.msgs r i k + p i) = foldAll r f}
      * Fintype.card F ≤ m * Fintype.card F ^ m
  | 0, f, z, p, a, P, h => by
    have : f Fin.elim0 = f z := by congr 1; exact Subsingleton.elim _ _
    simp [foldAll, this, h]
  | m+1, f, z, p, a, P, h => by
    have := count_step (k := 1) (X := m)
      (fun r : Fin (m+1) → F =>
        a + ∑ i, (r i + bit (z i)) * (P.msgs r i k + p i) = foldAll r f) _
      (by convert round_r f z a (P.1 k) (p 0) h) fun t ht => by
        have := rounds k (fold1 t f) (Fin.tail z) (Fin.tail p) _ (P.2 t) ht
        convert this using 4 with r
        simp only [Fin.sum_univ_succ, Strat.msgs, foldAll, Fin.cons_zero, Fin.cons_succ,
          Fin.tail_cons, add_assoc]
        rfl
    convert this

/-- Soundness, whole protocol. c = (beta, r). Any adaptive prover P, any final value v. If input
k has Boolean z, correct sigma and R ≠ T(z), both claims hold with probability ≤ (m+1)/|F|. -/
theorem sound {K : Type} (k : K) {m : ℕ} (T0 T1 : Tab F m) (z : Fin m → Bool) (p : Fin m → F)
    (R0 R1 : F) (h : (R0, R1) ≠ (T0 z, T1 z)) (P : F → Strat (K → F) F m)
    (v : (Fin (m+1) → F) → F) :
    #{c : Fin (m+1) → F | v c = mle (comb T0 T1 (c 0)) (Fin.tail c) ∧
        Hidden R0 R1 (∑ i, bit (z i) * p i) (fun i => bit (z i)) p (c 0) (Fin.tail c)
          (fun i => (P (c 0)).msgs (Fin.tail c) i k) (v c)} * Fintype.card F
      ≤ (m + 1) * Fintype.card F ^ (m + 1) := by
  have := count_step (k := 1) (X := m)
    (fun c : Fin (m+1) → F => v c = mle (comb T0 T1 (c 0)) (Fin.tail c) ∧
        Hidden R0 R1 (∑ i, bit (z i) * p i) (fun i => bit (z i)) p (c 0) (Fin.tail c)
          (fun i => (P (c 0)).msgs (Fin.tail c) i k) (v c)) _
    (by convert round_beta T0 T1 z R0 R1 h) fun t ht => by
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun r hr => ?_))
        (rounds k (comb T0 T1 t) z p _ (P t) ht)
      simp only [mem_filter, mem_univ, true_and, Fin.cons_zero, Fin.tail_cons, hidden_iff,
        CharTwo.add_self_eq_zero, add_zero] at hr ⊢
      rw [hr.2, hr.1, foldAll_eq_mle]
  convert this

/-- Hiding: for every beta and every adaptive verifier, pads → messages of all inputs is a
bijection, so the messages are uniform whatever z is. (v = mle f_0 r does not mention z.) -/
theorem hides {K : Type} {m : ℕ} (T0 T1 : Tab F m) (z : K → Fin m → Bool) (β : F)
    (V : VStrat (K → F) F m) : Function.Bijective (padRun (honest (comb T0 T1 β) z) V) :=
  pad_bijective _ _

/-- The real adaptive run passes the hidden claim, so the claim itself adds nothing to the view. -/
theorem complete_adaptive {K : Type} {m : ℕ} (T0 T1 : Tab F m) (z : K → Fin m → Bool)
    (p : Fin m → K → F) (β : F) (V : VStrat (K → F) F m) (k : K) :
    let e := padRun (honest (comb T0 T1 β) z) V p
    Hidden (T0 (z k)) (T1 (z k)) (∑ i, bit (z k i) * p i k) (fun i => bit (z k i)) (fun i => p i k)
      β (V.chal e) (fun i => e i k) (mle (comb T0 T1 β) (V.chal e)) := by
  intro e
  have h := complete T0 T1 z p β (V.chal e) k
  rwa [(padRun_iff _ V p e).1 rfl] at h

/-- "sigma correct" is necessary: with a free sigma any R0 passes for all challenges. -/
theorem sigma_needed {m : ℕ} (T0 T1 : Tab F m) (z : Unit → Fin m → Bool) (p : Fin m → Unit → F)
    (R0 : F) : ∃ σ, ∀ β r, Hidden R0 (T1 (z ())) σ (fun i => bit (z () i)) (fun i => p i ()) β r
      (fun i => ((honest (comb T0 T1 β) z).msgs r + p) i ()) (mle (comb T0 T1 β) r) := by
  refine ⟨∑ i, bit (z () i) * p i () + (T0 (z ()) - R0), fun β r => ?_⟩
  have := complete T0 T1 z p β r ()
  unfold Hidden at this ⊢
  linear_combination this

/-- "z Boolean" is necessary: at m = 1 every point of the line through the two entries passes. -/
theorem boolean_needed (T0 T1 : Tab F 1) (ζ p β : F) : ∃ e, ∀ r,
    Hidden (mle T0 ![ζ]) (mle T1 ![ζ]) (ζ * p) ![ζ] ![p] β ![r] ![e] (mle (comb T0 T1 β) ![r]) := by
  refine ⟨delta1 (comb T0 T1 β) ![false] + p, fun r => ?_⟩
  have h : Fin.tail ![false] = Fin.elim0 := Subsingleton.elim _ _
  simp only [hidden_iff, ← foldAll_eq_mle, foldAll, fold1, delta1, comb, h, Fin.sum_univ_succ,
    Matrix.cons_val_zero, sum_empty, univ_eq_empty, add_zero, add_assoc, CharTwo.add_self_eq_zero]
  linear_combination (ζ * (T0 (Fin.cons false Fin.elim0) + T0 (Fin.cons true Fin.elim0)
    + β * T1 (Fin.cons false Fin.elim0) + β * T1 (Fin.cons true Fin.elim0))) * (two : (2:F) = 0)

end WitnessUpkeep.PaddedFoldLookup
