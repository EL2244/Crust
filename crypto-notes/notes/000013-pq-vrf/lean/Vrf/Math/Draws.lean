import Common.Hardness
import Common.Hops.Proof.Basic
import Common.Tools.LatticeSum
import Common.Tools.Product
import Common.Tools.Same
/-! # Tools for hybrid arguments over independent draws

Overwriting a part of a uniform value, mixing families of independent draws, programs with no calls, and telescoping. -/
noncomputable section
namespace Vrf.Math.Draws
open Classical Common Common.Subgaussian Function
open Finset hiding pi
open scoped ENNReal
variable {ι α β γ X A : Type}

theorem indep_eq [Fintype ι] (p : ι → PMF β) : indep p = pi p := PMF.ext fun x => by rw [indep_apply, pi_apply]
theorem unif_eq [Fintype ι] [Fintype β] [Nonempty β] [i : Fintype (ι → β)] : unif (ι → β) = pi fun _ => unif β :=
  PMF.ext fun x => by rw [Subsingleton.elim i Pi.instFintype, pi_apply]; simp [ENNReal.inv_pow]

/-- A part of a uniform value may be overwritten by a fresh uniform part. -/
theorem mean_put [Fintype X] [Nonempty X] [Fintype A] [Nonempty A] (get : X → A) (put : X → A → X)
    (h₁ : ∀ x, put x (get x) = x) (h₂ : ∀ x a, get (put x a) = a) (h₃ : ∀ x a b, put (put x a) b = put x b) (g : X → ℝ≥0∞) :
    mean (unif A) (fun a => mean (unif X) fun x => g (put x a)) = mean (unif X) g := by
  have inv : Involutive fun y : A × X => (get y.2, put y.2 y.1) := fun y => by simp [h₁, h₂, h₃]
  have := mean_unif_equiv inv.toPerm fun y => g y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (mean_const (unif A) (mean (unif X) g))
theorem mean_unif_add [Fintype A] [AddCommGroup A] (m : A) (g : A → ℝ≥0∞) : mean (unif A) (fun a => g (a + m)) = mean (unif A) g :=
  mean_unif_equiv (Equiv.addRight m) g

variable [Fintype ι]
theorem mean_coord (P : ι → PMF β) (j : ι) (f : β → ℝ≥0∞) : mean (pi P) (fun y => f (y j)) = mean (P j) f := by
  simpa using mean_pi_apart P j f (fun _ => 1) fun _ _ => rfl
/-- Coordinates picked from two families. -/
theorem mean_pick (P P' : ι → PMF β) (c : ι → Prop) [DecidablePred c] (g : (ι → β) → ℝ≥0∞) :
    mean (pi P) (fun y => mean (pi P') fun y' => g fun i => if c i then y i else y' i) =
      mean (pi fun i => if c i then P i else P' i) g := by
  have e : (fun i => if c i then P i else P' i) = fun i => (P i).bind fun a => (P' i).map fun b => if c i then a else b := by
    funext i; by_cases h : c i
    · simp only [h, if_true]
      have (a : β) : (P' i).map (fun _ => a) = PMF.pure a := PMF.map_const _ _
      simp only [this, PMF.bind_pure]
    · simp only [h, if_false]
      have : (P' i).map (fun b => b) = P' i := PMF.map_id _
      simp only [this, PMF.bind_const]
  rw [e, pi_bind]; simp only [pi_map, mean_bind, mean_map]
/-- One coordinate drawn apart. -/
theorem mean_update [DecidableEq ι] (P : ι → PMF β) (j : ι) (ξ : PMF β) (g : (ι → β) → ℝ≥0∞) :
    mean ξ (fun x => mean (pi P) fun y => g (update y j x)) = mean (pi (update P j ξ)) g := by
  have e : update P j ξ = fun i => if i = j then ξ else P i := by funext i; simp [update_apply]
  rw [e, ← mean_pick (fun _ => ξ) P (· = j) g, ← mean_coord (fun _ : ι => ξ) j]
  refine mean_congr _ fun y _ => mean_congr _ fun y' _ => congrArg g (funext fun i => ?_)
  by_cases h : i = j <;> simp [h]
theorem mean_again [DecidableEq ι] (P : ι → PMF β) (j : ι) (g : (ι → β) → ℝ≥0∞) :
    mean (P j) (fun x => mean (pi P) fun y => g (update y j x)) = mean (pi P) g := by rw [mean_update, update_eq_self]
/-- The draw of a hybrid: one family before, a challenge at the place, another family after. -/
theorem mean_hybrid [DecidableEq ι] (P P' : ι → PMF β) (c : ι → Prop) [DecidablePred c] (j : ι) (ξ : PMF β)
    (g : (ι → β) → ℝ≥0∞) :
    mean ξ (fun x => mean (pi P) fun y => mean (pi P') fun y' => g fun i => if c i then y i else if i = j then x else y' i) =
      mean (pi fun i => if c i then P i else if i = j then ξ else P' i) g := by
  have e : (fun i => if i = j then ξ else P' i) = update P' j ξ := by funext i; simp [update_apply]
  rw [← mean_pick P (fun i => if i = j then ξ else P' i) c g, mean_comm, e]
  refine mean_congr _ fun y _ => ?_
  rw [← mean_update]
  refine mean_congr _ fun x _ => mean_congr _ fun y' _ => congrArg g (funext fun i => ?_)
  simp [update_apply]
theorem mean_pi_bind (P : ι → PMF β) (f : ι → β → PMF γ) (g : (ι → γ) → ℝ≥0∞) :
    mean (pi fun i => (P i).bind (f i)) g = mean (pi P) fun y => mean (pi fun i => f i (y i)) g := by rw [pi_bind, mean_bind]
theorem mean_pi_map (P : ι → PMF β) (f : ι → β → γ) (g : (ι → γ) → ℝ≥0∞) :
    mean (pi fun i => (P i).map (f i)) g = mean (pi P) fun y => g fun i => f i (y i) := by rw [pi_map, mean_map]
theorem mean_two (p : PMF β) (g : β → β → ℝ≥0∞) :
    mean (pi fun _ : Fin 2 => p) (fun y => g (y 0) (y 1)) = mean p fun a => mean p (g a) := by
  rw [pi_eq_each]; simp [each]

/-! ## Programs with no calls -/
/-- The mean of φ over the result. -/
def ev (p : Closed α) (φ : α → ℝ≥0∞) : ℝ≥0∞ := mean (Env.closed.law p) φ
theorem ev_eq (p : Closed α) (φ : α → ℝ≥0∞) : ev p φ = mean (lawWith Env.closed.answer p ()) fun r => φ r.1 := by
  rw [ev, Env.mean_law]; exact mean_pure _ _
@[simp] theorem ev_bind (p : Closed α) (f : α → Closed β) (φ : β → ℝ≥0∞) : ev (p >>= f) φ = ev p fun a => ev (f a) φ := by
  simp only [ev_eq]; exact mean_lawWith_seq _ _ _ _ _
@[simp] theorem ev_pure (a : α) (φ : α → ℝ≥0∞) : ev (pure a) φ = φ a := by rw [ev, Env.law_pure, mean_pure]
@[simp] theorem ev_sample (l : PMF α) (φ : α → ℝ≥0∞) : ev (sample l) φ = mean l φ := by rw [ev, Env.law_sample]
@[simp] theorem ev_map (f : α → β) (p : Closed α) (φ : β → ℝ≥0∞) : ev (f <$> p) φ = ev p fun a => φ (f a) := by
  rw [ev, Env.law_map, mean_map, ev]
theorem pr_eq (p : Closed Prop) : Env.closed.Pr p = (ev p ind).toReal := by rw [Env.Pr, ev, mean_ind_true]
theorem ev_le_one (p : Closed α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) : ev p φ ≤ 1 := mean_le_one _ h
theorem ev_mono (p : Closed α) {φ ψ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ ψ a) : ev p φ ≤ ev p ψ := mean_mono _ fun a _ => h a
theorem ev_comm (l : PMF β) (p : Closed α) (φ : β → α → ℝ≥0∞) :
    mean l (fun b => ev p (φ b)) = ev p fun a => mean l (φ · a) := mean_comm _ _ _
/-- The two sides of an LWE problem with a uniform public value. -/
theorem lwe_eq {S T : Type} [Fintype A] [Nonempty A] [Fintype T] [Nonempty T] (f : A → S → T) (χ : PMF S)
    (D : A → T → Closed Prop) : lwe Env.closed (sample (unif A)) f χ D =
      (mean (unif A) fun a => mean χ fun s => ev (D a (f a s)) ind).toReal -
      (mean (unif A) fun a => mean (unif T) fun t => ev (D a t) ind).toReal := by
  simp only [lwe, pr_eq, ev_bind, ev_sample]

/-- A host with no calls, as a host that draws. -/
theorem ev_serve {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Closed (R x × σ)) (p : Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    ev (p.serve h s) φ = mean (lawWith (fun x s => Env.closed.law (h x s)) p s) φ := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp
  | hs _ l f ih => simp [mean_lawWith_sample_seq, ih]
  | hc x f ih => simp only [serve_seq, serve_call, ev_bind, mean_lawWith_call_seq, ih]; rfl
theorem mean_curry {κ : Type} [Fintype κ] (p : PMF β) (g : (ι → κ → β) → ℝ≥0∞) :
    mean (pi fun _ : ι × κ => p) (fun y => g (curry y)) = mean (pi fun _ => pi fun _ => p) g := by
  rw [← mean_map _ curry g]; congr 1; ext z
  refine (map_equiv_apply _ (Equiv.curry ι κ β) z).trans ?_
  simp only [pi_apply, Fintype.prod_prod_type]; rfl
theorem mean_bool (p : PMF β) (g : β → β → ℝ≥0∞) :
    mean (pi fun _ : Bool => p) (fun y => g (y false) (y true)) = mean p fun a => mean p (g a) := by
  rw [← mean_again _ false]
  exact mean_congr _ fun a _ => by simpa using mean_coord (fun _ : Bool => p) true (g a)
section
variable {Q σ K : Type} {R : Q → Type} {o : Q → Bool}
/-- A key that one step alone reads may be drawn at that step. -/
theorem mean_late (κ : PMF K) (h : K → (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → σ → PMF (R x × σ)) (After : σ → Prop)
    (a₁ : ∀ k x s, After s → h k x s = h' x s) (a₂ : ∀ x s, After s → ∀ r ∈ (h' x s).support, After r.2)
    (b : ∀ x s, (∀ k, h k x s = h' x s) ∨ ∀ φ ψ : _ → ℝ≥0∞, (∀ r : R x × σ, After r.2 → φ r = ψ r) →
      ∀ Φ : K → _ → ℝ≥0∞, (∀ k r, After r.2 → Φ k r = φ r) → (∀ r, ¬ After r.2 → mean κ (Φ · r) = ψ r) →
      mean κ (fun k => mean (h k x s) (Φ k)) = mean (h' x s) ψ)
    (p : Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) : mean κ (fun k => mean (lawWith (h k) p s) φ) = mean (lawWith h' p s) φ := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp
  | hs _ l f ih => simp only [mean_lawWith_sample_seq, ← ih]; exact mean_comm _ _ _
  | hc x f ih =>
    simp only [mean_lawWith_call_seq]
    rcases b x s with e | e
    · simp only [e, ← ih]; exact mean_comm _ _ _
    · exact e _ _ (fun _ _ => rfl) _ (fun k r a => by rw [← lawWith_congr (fun x s a => (a₁ k x s a).symm) a₂ _ a]) fun r _ => ih _ _
/-- Hosts that agree while a count of marked calls stays below N. -/
theorem lawWith_count (h h' : (x : Q) → σ → PMF (R x × σ)) (c : σ → ℕ) (N : ℕ)
    (e : ∀ x s, c s + (o x).toNat ≤ N → h x s = h' x s) (g : ∀ x s, ∀ r ∈ (h x s).support, c r.2 ≤ c s + (o x).toNat)
    (p : Prog Q R α) (s : σ) (n : ℕ) (hp : Law.Calls o p n) (l : c s + n ≤ N) : lawWith h p s = lawWith h' p s := by
  induction p generalizing s n with
  | ret a => rfl
  | draw d k ih => exact bind_congr_support _ fun b hb => ih b s n (hp b hb) l
  | ask x k ih =>
    show (h x s).bind _ = (h' x s).bind _
    have := hp.1
    rw [← e x s (by omega)]
    exact bind_congr_support _ fun r hr => ih r.1 r.2 _ (hp.2 _) (by have := g x s r hr; omega)
theorem calls_serve {Q' : Type} {R' : Q' → Type} {o' : Q' → Bool} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (e : ∀ x s, Law.Calls o' (h x s) (o x).toNat) (p : Prog Q R α) (s : σ) (n : ℕ) (hp : Law.Calls o p n) :
    Law.Calls o' (p.serve h s) n := by
  induction p generalizing s n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b s n (hp b hb)
  | ask x k ih => exact Hop.calls_le (e x s) (fun r => ih r.1 r.2 _ (hp.2 _)) (by have := hp.1; omega)
end
theorem telescope (g : ℕ → ℝ) (n : ℕ) : |g n - g 0| ≤ ∑ i : Fin n, |g (i + 1) - g i| := by
  rw [← Finset.sum_range_sub g, Fin.sum_univ_eq_sum_range fun i => |g (i + 1) - g i|]; exact abs_sum_le_sum_abs _ _
end Vrf.Math.Draws
