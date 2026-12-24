import Vrf.Select.Proof.Chain
/-! # The process that stops when it names the last point, and the chain lemma from a bound on the database -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B α : Type} {V : X → Type}
set_option linter.unusedSectionVars false
attribute [local irreducible] nsq tables

def Step.tabbed {ι : Type} (s : Step V B ι) (m : Mode) (z : X) (v : V z) : Step V B ι := ⟨fun i g => s.op i (m.tab g z v), s.touch⟩
/-- The branch none holds the state at the time of naming, with the name in a register. -/
def Step.freeze {ι : Type} (s : Step V B ι) (m : Mode) (κ : Kind X) (seen : Finset X) (r : ℕ) : Step V (Option X × B) (Option ι) where
  touch p := s.touch p.2
  op i g := match i with
    | none => joined fun n => n.elim 0 fun x => if m.now κ seen x then ((1 / √r : ℝ) : ℂ) • (sel κ s.touch x).comp (comp none) else 0
    | some i => joined fun n => n.elim (((√((r - m.cost κ : ℕ) / r) : ℝ) : ℂ) • (s.op i g).comp (comp none)) fun _ => 0
namespace Skel
def patch (z : X) (v : V z) : (T : Skel X α) → T.Ops V B → T.Ops V B
  | .ret _, _ => ()
  | .node _ _ k, P => (P.1.tabbed .new z v, fun i => (k i).patch z v (P.2 i))
theorem fin_patch (z : X) (v : V z) (T : Skel X α) (P : T.Ops V B) (g π) : T.fin (T.patch z v P) g π = T.fin P (update g z v) π := by
  induction T with
  | ret a => rfl
  | node ι κ k ih => simp only [fin, patch, ih]; rfl
def exits : Skel X α → Skel X Unit
  | .ret _ => .ret ()
  | .node ι κ k => .node (Option ι) κ fun o => o.elim (.ret ()) fun i => (k i).exits
def freeze (m : Mode) : (T : Skel X α) → T.Ops V B → Finset X → ℕ → T.exits.Ops V (Option X × B)
  | .ret _, _, _, _ => ()
  | .node _ κ k, P, seen, r => (P.1.freeze m κ seen r, fun o => o.casesOn
      (motive := fun o => Skel.Ops V (Option X × B) (o.elim (Skel.ret ()) fun i => (k i).exits)) ()
      fun i => (k i).freeze m (P.2 i) (κ.see seen) (r - m.cost κ))
theorem Caps.mono {T : Skel X α} {q d h q' d' h'} (c : T.Caps q d h) (a : q ≤ q') (b : d ≤ d') (e : h ≤ h') : T.Caps q' d' h' := by
  induction T generalizing q d h q' d' h' with
  | ret a => trivial
  | node ι κ k ih =>
    cases κ with
    | free => exact fun i => ih i (c i) a b e
    | ask y => exact ⟨c.1.trans e, fun i => ih i (c.2 i) a b (by omega)⟩
    | layer w => exact ⟨c.1.trans a, c.2.1.trans b, fun i => ih i (c.2.2 i) (by omega) (by omega) e⟩
theorem Caps.below {ι κ} {k : ι → Skel X α} {q d h} (c : (node ι κ k).Caps q d h) (i) : (k i).Caps q d h := by
  cases κ with
  | free => exact c i
  | ask y => exact (c.2 i).mono le_rfl le_rfl (by omega)
  | layer w => exact (c.2.2 i).mono (by omega) (by omega) le_rfl
theorem Caps.exits {T : Skel X α} {q d h} (c : T.Caps q d h) : T.exits.Caps q d h := by
  induction T generalizing q d h with
  | ret a => trivial
  | node ι κ k ih =>
    cases κ with
    | free => rintro (_ | i); exacts [trivial, ih i (c i)]
    | ask y => exact ⟨c.1, by rintro (_ | i); exacts [trivial, ih i (c.2 i)]⟩
    | layer w => exact ⟨c.1, c.2.1, by rintro (_ | i); exacts [trivial, ih i (c.2.2 i)]⟩
end Skel
theorem tsum_option' {ι : Type} (f : Option ι → ℝ≥0∞) : ∑' i, f i = f none + ∑' i, f (some i) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} ι).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]; simp
theorem tsum_exits {ι κ} {k : ι → Skel X α} (f : (Skel.node ι κ k).exits.Path → ℝ≥0∞) :
    ∑' π, f π = f ⟨none, ()⟩ + ∑' i, ∑' π : (k i).exits.Path, f ⟨some i, π⟩ :=
  (Skel.tsum_node f).trans ((tsum_option' _).trans (congrArg (· + _) (Skel.tsum_ret _)))

variable [Fintype X] [∀ x, Fintype (V x)] [Fintype B]
theorem Step.Ok.tabbed {ι : Type} {s : Step V B ι} {κ} (ok : s.Ok κ) (m : Mode) (z v) : (s.tabbed m z v).Ok κ where
  allows := ok.allows
  norm _ ψ := ok.norm _ ψ
  near i g x u ψ h := by
    have : s.op i (update (update g x u) z v) ψ = s.op i (update g z v) ψ := by
      by_cases e : x = z
      · subst e; rw [update_idem]
      · rw [update_comm e, ok.near i _ x u ψ h]
    cases m; exacts [this, ok.near i g x u ψ h, this]
theorem Step.Ok.freeze {ι : Type} {s : Step V B ι} {κ} (ok : s.Ok κ) (m : Mode) (seen) {r} (hr : m.cost κ ≤ r) :
    (s.freeze m κ seen r).Ok κ where
  allows p := ok.allows p.2
  near i g x v Ψ h := by
    cases i; · rfl
    refine comp_ext fun n => ?_
    cases n <;> simp [Step.freeze, ok.near _ g x v (comp none Ψ) fun b hb => h (none, b) hb]
  norm g Ψ := by
    rw [tsum_option']
    simp only [nsq_comp, Step.freeze, comp_joined, Fintype.sum_option, Option.elim, LinearMap.zero_apply, nsq_zero, zero_add,
      Finset.sum_const_zero, add_zero]
    refine le_add_right (le_trans (add_le_add (b := .ofReal (m.cost κ / r) * nsq (comp none Ψ)) ?_ (ok.scaled _ g _)) ?_)
    · calc _ = ∑ x, ENNReal.ofReal (1 / r) * (ind (m.now κ seen x) * nsq (sel κ s.touch x (comp none Ψ))) :=
            Finset.sum_congr rfl fun x _ => by
              unfold ind; split_ifs
              · rw [LinearMap.smul_apply, nsq_smul, enorm_real_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow, one_mul]; rfl
              · simp
        _ ≤ .ofReal (1 / r) * (m.cost κ * nsq (comp none Ψ)) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_right (sum_sel m ok.allows seen _) _
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub hr,
        ← add_div, add_sub_cancel]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (div_self_le_one _))
namespace Skel
theorem patch_ok (z : X) (v : V z) (T : Skel X α) (P : T.Ops V B) (ok : T.Ok P) : T.Ok (T.patch z v P) := by
  induction T with
  | ret a => trivial
  | node ι κ k ih => exact ⟨ok.1.tabbed _ z v, fun i => ih i _ (ok.2 i)⟩
theorem freeze_ok (m : Mode) (T : Skel X α) (P : T.Ops V B) {q d h} (seen) (c : T.Caps q d h) (ok : T.Ok P) :
    T.exits.Ok (T.freeze m P seen (m.budget q h)) := by
  induction T generalizing q d h seen with
  | ret a => trivial
  | node ι κ k ih =>
    obtain ⟨hc, -, q', h', e, c'⟩ := caps_step c m
    refine ⟨ok.1.freeze m seen hc, ?_⟩
    rintro (_ | i); · trivial
    have := ih i (P.2 i) (κ.see seen) (c' i) (ok.2 i); rw [e] at this; exact this
end Skel

variable (ν : (x : X) → PMF (V x)) {Γ : Db V → ℝ≥0∞} {K : ℝ≥0∞} {w : Table V → α → (z : X) → V z → ℝ≥0∞} {q₀ d₀ h₀ : ℕ}
/-- What follows the name is bounded by K times the mean of Γ at the time of naming. -/
def After (B : Type) [Fintype B] (Γ : Db V → ℝ≥0∞) (K : ℝ≥0∞) (w : Table V → α → (z : X) → V z → ℝ≥0∞) (q d h : ℕ) : Prop :=
  ∀ (T : Skel X α), T.Caps q d h → ∀ z (P : V z → T.Ops V B), (∀ v, T.Ok (P v)) → ∀ χ : Table V → Vec B,
    ∑' π, ∑ g, ∑ v, w g (T.out π) z v * nsq (T.fin (P v) g π (χ g)) ≤ K * db ν Γ χ
theorem named_le (A : After ν B Γ K w q₀ d₀ h₀) (m : Mode) (S : Finset ℕ) (T : Skel X α) (P : T.Ops V B) {q d h} (seen)
    (c₀ : T.Caps q₀ d₀ h₀) (c : T.Caps q d h) (ok : T.Ok P) (χ : Table V → Vec B) (Ψ : Table V → Vec (Option X × B))
    (h0 : ∀ g, comp none (Ψ g) = ((√(m.budget q h) : ℝ) : ℂ) • χ g) :
    ∑' π, ∑ z, ∑ g, ∑ v, w g (T.out π) z v * ∑ s ∈ S, nsq (T.term m g z v s P seen d π (χ g)) ≤
      K * ∑' π, db ν Γ fun g => T.exits.fin (T.freeze m P seen (m.budget q h)) g π (Ψ g) := by
  induction T generalizing q d h seen χ Ψ with
  | ret a => simp [Skel.term]
  | node ι κ k ih =>
    obtain ⟨hc, -, q', h', e, c'⟩ := Skel.caps_step c m
    let P' (z) (v : V z) : (Skel.node ι κ k).Ops V B := (P.1.tabbed m z v, fun i => (k i).patch z v (P.2 i))
    have now : ∀ z, m.now κ seen z → ∀ g, comp (some z) ((P.1.freeze m κ seen (m.budget q h)).op none g (Ψ g)) =
        sel κ P.1.touch z (χ g) := fun z n g => by
      simp only [Step.freeze, comp_joined, Option.elim, if_pos n, LinearMap.smul_apply, LinearMap.comp_apply, h0, map_smul, smul_smul]
      by_cases r : m.budget q h = 0
      · have := sum_sel m ok.1.allows seen (χ g)
        rw [show m.cost κ = 0 by omega, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff] at this
        have := this _ (Finset.mem_univ z)
        unfold nsq at this
        rw [ind, if_pos n, one_mul, Finset.sum_eq_zero_iff] at this
        rw [show sel κ P.1.touch z (χ g) = 0 from funext fun b => by simpa using this b (Finset.mem_univ _)]; simp
      · rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (by positivity))]; simp
    calc _ ≤ ∑' π, (∑ z, ind (m.now κ seen z) * ∑ g, ∑ v, w g ((Skel.node ι κ k).out π) z v *
            nsq ((Skel.node ι κ k).fin (P' z v) g π (sel κ P.1.touch z (χ g))) + ∑ z, ∑ g, ∑ v, w g ((k π.1).out π.2) z v *
            ∑ s ∈ S, nsq ((k π.1).term m g z v s (P.2 π.1) (κ.see seen) (κ.down d) π.2 (P.1.op π.1 g (χ g)))) := by
          refine ENNReal.tsum_le_tsum fun π => ?_
          simp only [Finset.mul_sum (s := Finset.univ), ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun v _ => ?_
          rw [mul_left_comm, Skel.out, ← mul_add]
          refine mul_le_mul_right (le_trans (Finset.sum_le_sum (g := fun s => (if s = m.clock d then ind (m.now κ seen z) *
            nsq ((Skel.node ι κ k).fin (P' z v) g π (sel κ P.1.touch z (χ g))) else 0) +
            nsq ((k π.1).term m g z v s (P.2 π.1) (κ.see seen) (κ.down d) π.2 (P.1.op π.1 g (χ g)))) fun s _ => ?_) ?_) _
          · rw [Skel.term]; split_ifs with a b b
            · rw [ind, if_pos a.2, one_mul]
              exact le_add_right (le_of_eq (by simp only [Skel.fin, P', Skel.fin_patch]; rfl))
            · exact (b a.1).elim
            · exact le_add_self
            · exact le_add_self
          · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            exact add_le_add_left (by split_ifs <;> simp) _
      _ ≤ _ := by
          rw [ENNReal.tsum_add, tsum_exits, mul_add]
          refine add_le_add ?_ ?_
          · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, db, dbOn_comp, Fintype.sum_option, mul_add,
              Finset.mul_sum]
            refine le_add_left (Finset.sum_le_sum fun z _ => ?_)
            by_cases n : m.now κ seen z
            swap; · simp [ind, n]
            simp only [ind, if_pos n, one_mul]
            refine (A _ c₀ z (P' z) (fun v => ⟨ok.1.tabbed m z v, fun i => Skel.patch_ok z v _ _ (ok.2 i)⟩) _).trans (le_of_eq ?_)
            rw [db]; congr 2; funext g; exact (now z n g).symm
          · rw [Skel.tsum_node, ← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun i => ?_
            have := ih i (P.2 i) (κ.see seen) (c₀.below i) (c' i) (ok.2 i) (fun g => P.1.op i g (χ g))
              (fun g => (P.1.freeze m κ seen (m.budget q h)).op (some i) g (Ψ g)) fun g => by
                simp only [Step.freeze, comp_joined, Option.elim, LinearMap.smul_apply, LinearMap.comp_apply, h0, map_smul, smul_smul, e]
                rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
                by_cases z : m.budget q h = 0
                · simp [z]
                · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 z)]
            rw [e] at this; exact this

/-- κ bounds the mean of Γ at the end of each process with these counts. -/
def Holds (Γ : Db V → ℝ≥0∞) (κ : ℝ≥0∞) (q d h : ℕ) : Prop := ∀ (α B : Type) [Fintype B] (T : Skel X α) (P : T.Ops V B) ψ,
  T.Caps q d h → T.Ok P → ∑' π, db ν Γ (fun g => T.fin P g π ψ) ≤ κ * nsq ψ
theorem whole_le {κ} {q d h} (A : After ν B Γ K w q d h) (H : Holds ν Γ κ q d h) (s : α → Option X)
    (hs : ∀ g y z v, w g y z v ≠ 0 → s y = some z) (T : Skel X α) (P : T.Ops V B) (c : T.Caps q d h) (ok : T.Ok P) (ψ : Vec B) :
    ∑' π, ∑ z, ∑ g, ∑ v, w g (T.out π) z v * nsq (T.fin P (update g z v) π ψ) ≤ wk q d h * (K * κ * nsq ψ) := by
  have flat : ∀ F : T.Path → Table V → (z : X) → V z → ℝ≥0∞, ∑' i : T.Path × Table V × Σ z, V z, F i.1 i.2.1 i.2.2.1 i.2.2.2 =
      ∑' π, ∑ z, ∑ g, ∑ v, F π g z v := fun F => by
    rw [ENNReal.tsum_prod']; simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_sigma]
    exact tsum_congr fun π => Finset.sum_comm
  have := split T P c ok (fun _ => ψ) false (fun i : T.Path × Table V × Σ z, V z => i.1) (·.2.2.1) (·.2.2.2)
    (fun i => Pi.single i.2.1 1) (fun i => w i.2.1 (T.out i.1) i.2.2.1 i.2.2.2) (K := K * κ * nsq ψ) ?_ fun m => ?_
  · rw [← flat fun π g z v => w g (T.out π) z v * nsq (T.fin P (update g z v) π ψ)]
    simpa only [mix_single, Bool.false_eq_true, if_false, sub_zero, one_mul] using this
  · simp only [mix_single, Bool.false_eq_true, if_false, one_mul]
    refine le_trans (ENNReal.tsum_le_tsum fun i => mul_le_mul_right (mul_le_of_le_one_left' (Common.ind_le_one _)) _) ?_
    rw [flat fun π g z v => w g (T.out π) z v * nsq (T.fin P g π ψ), mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (H _ _ T P ψ c ok) _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun π => ?_
    have one := fun z => A (.ret (T.out π)) trivial z (fun _ => ()) (fun _ => trivial) fun g => T.fin P g π ψ
    cases hz : s (T.out π) with
    | none => exact (Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun v _ => by
        rw [show w g _ z v = 0 from not_not.1 fun k => by simpa [hz] using hs g _ z v k, zero_mul]).trans_le zero_le
    | some z =>
      rw [Finset.sum_eq_single z (fun z' _ n => Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun v _ => by
        rw [show w g _ z' v = 0 from not_not.1 fun k => n (Option.some.inj ((hs g _ z' v k).symm.trans hz)), zero_mul]) (by simp)]
      exact (Skel.tsum_ret _).symm.trans_le (one z)
  · simp only [mix_single]
    rw [flat fun π g z v => w g (T.out π) z v * ∑ s ∈ Finset.range (d + 1), nsq (T.term m g z v s P ∅ d π ψ)]
    refine (named_le ν A m _ T P ∅ c c ok (fun _ => ψ) (fun _ => ((√(m.budget q h) : ℝ) : ℂ) • lift ψ)
      fun g => by simp [comp_lift]).trans ((mul_le_mul_right (H _ _ _ _ _ c.exits (T.freeze_ok m P ∅ c ok)) _).trans (le_of_eq ?_))
    rw [nsq_smul, enorm_real_sq, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsq_lift]; ring
end Vrf.Select
