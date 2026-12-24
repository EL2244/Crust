import Vrf.Qrom.Statement.KeyedSearch
import Vrf.Qrom.Proof.Keyed.Batch
/-! # The claim of the induction, from the real game to the ideal one, and its plain steps -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed.Root
open Classical Common Matrix
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal

def Mult (S : Regs) (A c : ℝ≥0∞) : Prop := ∀ x y : S.Basis → ℂ, nm x ≤ A * nm y + c * nm (x - y)
theorem mult (S : Regs) {w a : ℝ≥0∞} (h1 : 1 ≤ w) (hw : w ≠ ∞) (h0 : a ≠ 0) (ha : a ≠ ∞) :
    ∃ A, 1 ≤ A ∧ A * w = w + a ∧ Mult S A ((w + a) * a⁻¹) := by
  lift w to NNReal using hw; lift a to NNReal using ha
  have w0 : (0 : ℝ) < w := lt_of_lt_of_le zero_lt_one (by exact_mod_cast h1)
  have a0 : (0 : ℝ) < a := by positivity [show a ≠ 0 by exact_mod_cast h0]
  have wn : (w : ℝ≥0∞) ≠ 0 := by exact_mod_cast w0.ne'
  refine ⟨1 + a * (w : ℝ≥0∞)⁻¹, le_self_add, by rw [add_mul, one_mul, mul_assoc, ENNReal.inv_mul_cancel wn ENNReal.coe_ne_top, mul_one],
    fun x y => ?_⟩
  have e1 : (1 + a * (w : ℝ≥0∞)⁻¹) = .ofReal (1 + a / w) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_div_of_pos w0]; simp [div_eq_mul_inv]
  have e2 : ((w + a) * (a : ℝ≥0∞)⁻¹) = .ofReal ((w + a) / a) := by
    rw [ENNReal.ofReal_div_of_pos a0, ENNReal.ofReal_add w0.le a0.le]; simp [div_eq_mul_inv]
  rw [e1, e2, nm_eq, nm_eq, nm_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [sq1, Pi.sub_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t : ‖x z‖ ≤ ‖y z‖ + ‖x z - y z‖ := by simpa using norm_add_le (y z) (x z - y z)
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
  generalize ‖y z‖ = u, ‖x z - y z‖ = v, (w : ℝ) = w, (a : ℝ) = a at *
  rw [← sub_nonneg, show (1 + a / w) * u ^ 2 + (w + a) / a * v ^ 2 - (u + v) ^ 2 = (a * u - w * v) ^ 2 / (w * a) by field_simp; ring]
  positivity
theorem form_mult {Q α σ : Type} {R : Q → Type} {S : Regs} {A c} (hT : Mult S A c) (h : (x : Q) → σ → PMF (R x × σ)) (val)
    (φ : α × σ → ℝ≥0∞) (hφ : ∀ r, φ r = 0 ∨ φ r = 1) {o ok} (t : Tree S Q R α) : ∀ {q d n}, t.Caps o ok q d n → ∀ x y s,
    t.form h val φ x s ≤ A * t.form h val φ y s + c * nm (x - y) := by
  have mix {ι : Type} (p : PMF ι) {F F' : ι → ℝ≥0∞} {v} (h : ∀ i ∈ p.support, F i ≤ A * F' i + v) :
      ∑' i, p i * F i ≤ A * (∑' i, p i * F' i) + v := by
    have := Common.mean_mono p h
    rwa [mean_add_const, Common.mean_mul] at this
  induction t with
  | ret a =>
    intro _ _ _ _ x y s
    simp only [Tree.form]
    rcases hφ (a, s) with e | e <;> rw [e]
    · simp
    · simpa only [one_mul, nm] using hT x y
  | draw p k ih => exact fun hc x y s => mix p fun b hb => ih b (hc b hb) x y s
  | ask z k ih => exact fun hc x y s => mix _ fun r _ => ih r.1 (hc.2 _) x y r.2
  | act m op k ih =>
    intro _ _ _ hc x y s
    have := Finset.sum_le_sum (s := Finset.univ) fun o _ => ih o (hc.2 o) (op o *ᵥ x) (op o *ᵥ y) s
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← mulVec_sub, nm_op hc.1] at this
    exact this
  | layer l f k ih =>
    intro _ _ _ hc x y s
    have := ih hc.2.2.2 (shift l (fun a => val s (f a)) x) (shift l (fun a => val s (f a)) y) s
    rw [← shift_sub, nm_shift] at this
    exact this

variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
variable {ν : PMF Sec} (B : Probes M Sec U) (g : (x : G) → σ → PMF (RG x × σ))
/-- The ideal answers of tests, and the real host. -/
abbrev no : Option Sec → (x : T) → U x := fun _ => B.test none
def yes (P : Fam M) (s : Sec) (x : Call M Sec T G) (u : Log M Sec × σ) : PMF (x.Reply U RG × Log M Sec × σ) :=
  ans (B.at P u.1) g true P s x u
def real' (V : α × Sec × Log M Sec → Prop) (t : Tr S M Sec U RG α) (s : Sec) (P : Fam M) (ψ : S.Basis → ℂ) (u : Log M Sec × σ) : ℝ≥0∞ :=
  t.form (yes B g P s) (value (yes B g P s)) (fun r => if V (r.1, s, r.2.1) then 1 else 0) ψ u
/-- An event on the log that holds and stays has the whole weight. -/
theorem run_full {W : α × Sec × Log M Sec → Prop} {s : Sec} {A : Log M Sec → Prop} (st : ∀ l l', A l → A (l ++ l'))
    (hW : ∀ a l, A l → W (a, s, l)) {o ok} (P) (t : Tr S M Sec U RG α) : ∀ {q d h}, t.Caps o ok q d h → ∀ ψ l w, A l →
    run (no B) g W false P s t ψ (l, w) = nm ψ := by
  induction t with
  | ret a => intro _ _ _ _ ψ l w h; simp [run, Tree.form, hW a l h, nm]
  | draw p k ih =>
    intro _ _ _ c ψ l w h
    exact (mean_congr p fun b m => ih b (c b m) ψ l w h).trans (mean_const ..)
  | act m op k ih =>
    intro _ _ _ c ψ l w h
    exact (Finset.sum_congr rfl fun b _ => ih b (c.2 b) (op b *ᵥ ψ) l w h).trans (nm_op c.1 _)
  | layer _ f k ih => intro _ _ _ c ψ l w h; exact (ih c.2.2.2 _ l w h).trans (nm_shift ..)
  | ask x k ih =>
    intro _ _ _ c ψ l w h
    rw [run_ask]
    cases x <;> simp only [ans, mean_pure, mean_map]
    · exact ih _ (c.2 _) _ _ _ h
    · exact ih _ (c.2 _) _ _ _ h
    · exact ih _ (c.2 _) _ _ _ h
    · simp only [ih _ (c.2 _) _ _ _ (st _ _ h), mean_const]
    · simp only [ih _ (c.2 _) _ _ _ h, mean_const]
variable {B g} (X : Data S ν (no B) g) (η : ℝ) (a b : ℝ≥0∞) (V : α × Sec × Log M Sec → Prop) (j : ℕ)
abbrev wide (t : Tr S M Sec U RG α) (s : Sec) (P : Fam M) (ψ : S.Basis → ℂ) (u : Log M Sec × σ) : ℝ≥0∞ :=
  run (no B) g (fun r => V r ∨ Bad ν X.Q X.ε r.2.1 r.2.2) false P s t ψ u
variable (ν B g) in
/-- The ideal weight of Spoilt. -/
def late (t : Tr S M Sec U RG α) (R : Fam M → S.Basis → ℂ) (u : Log M Sec × σ) : ℝ≥0∞ :=
  on ν (fun _ _ => True) fun s P => run (no B) g (fun r => B.Spoilt ν η P r.2.2) false P s t (R P) u
def rate' (q h : ℕ) (l : Log M Sec) (C : Pairs M) : ℝ≥0∞ :=
  q * (4 * X.μ * a⁻¹ + 8 * X.e * b⁻¹) + h * X.μ + (X.Q - l.length : ℕ) * (2 * X.e) + due ν X.e l C
def err' (q h : ℕ) (l : Log M Sec) (C : Pairs M) (R : Fam M → S.Basis → ℂ) : ℝ≥0∞ :=
  rate' X a b q h l C * tot R + b⁻¹ * pot ν X.e l C R
abbrev New (l : Log M Sec) (s : Sec) (_ : Fam M) : Prop := (l.map (zin s)).Nodup
def wgt (d c : ℕ) : ℝ≥0∞ := 1 + d * a + c * b
abbrev Fits' (t : Tr S M Sec U RG α) (q d h b : ℕ) : Prop :=
  t.Caps Call.counted (Reads (Call.oracle X.a) Call.counted · j) q d h ∧ Law.Calls Call.batch t.skel b
def Claim' (t : Tr S M Sec U RG α) : Prop := ∀ q d h c l w C R, Fits' X j t q d h c → Ok X l → Holds C R →
  on ν (New l) (fun s P => real' B g V t s (planted s l P) (R P) (l, w)) ≤ wgt a b d c *
    (on ν (New l) (fun s P => wide X V t s P (R P) (l, w)) + err' X a b (j * q) h l C R + ((j * q : ℕ) * (4 * a⁻¹) + h) * late ν B g η t R (l, w))
variable {X η a b V j}
theorem one_le_wgt (d c) : 1 ≤ wgt a b d c := le_add_right le_self_add
theorem real_le {t : Tr S M Sec U RG α} {o ok q d h} (c : t.Caps o ok q d h) (P s ψ u) : real' B g V t s P ψ u ≤ nm ψ :=
  form_le_mass _ _ c (fun _ => by split_ifs <;> simp) _ _
theorem real_ask (P s) (x : Call M Sec T G) (k : x.Reply U RG → Tr S M Sec U RG α) (ψ u) :
    real' B g V (.ask x k) s P ψ u = mean (ans (B.at P u.1) g true P s x u) fun r => real' B g V (k r.1) s P ψ r.2 := rfl
theorem spoilt_append {P : Fam M} (l l' : Log M Sec) (h : B.Spoilt ν η P l) : B.Spoilt ν η P (l ++ l') :=
  let ⟨m, x, p, r⟩ := h; ⟨m, x, p.trans (List.prefix_append ..), r⟩
/-- The share of secrets for which a test on the planted family passes. -/
theorem test_rare (hη : .ofReal η ≤ X.μ) (l : Log M Sec) (P x) :
    mean ν (fun s => ind (B.at (planted s l P) l (some s) x ≠ B.test none x)) ≤ X.μ + ind (B.Spoilt ν η P l) := by
  by_cases z : B.Spoilt ν η P l
  · exact (mean_le _ fun _ _ => ind_le_one _).trans (by rw [ind_pos z]; exact le_add_self)
  by_cases m : B.mute l x
  · simp [Probes.at, m]
  have := not_lt.1 fun y => z ⟨l, x, List.prefix_refl _, m, y⟩
  refine le_add_right (le_trans ?_ (((mean_ind _ _).trans_le ((ENNReal.ofReal_toReal (by
    rw [← mean_ind]; exact mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal this))).trans hη))
  refine mean_ind_mono _ fun s _ n => ?_
  by_contra y
  rw [not_or, not_not, not_and] at y
  refine n (.trans ?_ y.1)
  simp only [Probes.at, Option.bind_some, if_neg m]
  by_contra f
  exact f (congrArg (fun v => B.test (some (s, v)) x) (planted_keeps s l P _ (fun r m e => y.2 ⟨_, _, f⟩ ⟨r, m, .inl e⟩)
    fun r m e => y.2 ⟨_, _, f⟩ ⟨r, m, .inr e⟩))
theorem late_ge {t : Tr S M Sec U RG α} {o ok q d h} (c : t.Caps o ok q d h) (R l w) :
    mean (unif (Fam M)) (fun P => ind (B.Spoilt ν η P l) * nm (R P)) ≤ late ν B g η t R (l, w) := by
  rw [← mean_const ν (mean _ _)]
  refine mean_mono _ fun s _ => mean_mono _ fun P _ => ?_
  by_cases z : B.Spoilt ν η P l
  · rw [ind_pos z, ind_true]
    exact mul_le_mul_right (run_full B g (W := fun r => B.Spoilt ν η P r.2.2) spoilt_append (fun _ _ h => h) P t c _ _ _ z).ge _
  · rw [ind_neg z, zero_mul]; exact zero_le

theorem claim_ret (x : α) : Claim' X η a b V j (.ret x : Tr S M Sec U RG α) := fun _ d _ c l w _ R _ _ _ =>
  le_trans (le_add_right <| le_add_right <| on_mono fun s P _ => mul_le_mul_left (by
    show ind (V (x, s, l)) ≤ ind (V (x, s, l) ∨ _)
    exact ind_mono Or.inl) _) (le_mul_of_one_le_left' (one_le_wgt d c))
theorem claim_draw {β} (p : PMF β) (k : β → Tr S M Sec U RG α) (ih : ∀ z, Claim' X η a b V j (k z)) : Claim' X η a b V j (.draw p k) := by
  intro q d h c l w C R f o hR
  have := mean_mono p fun z m => ih z q d h c l w C R ⟨f.1 z m, f.2 z m⟩ o hR
  simp only [mean_mul, mean_add, mean_const, late, ← on_mean] at this
  exact this
theorem claim_side (x : G) (k : RG x → Tr S M Sec U RG α) (ih : ∀ z, Claim' X η a b V j (k z)) : Claim' X η a b V j (.ask (.side x) k) := by
  intro q d h c l w C R f o hR
  have := mean_mono (g x w) fun z _ => ih z.1 q d h c l z.2 C R ⟨f.1.2 _, f.2.2 _⟩ o hR
  simp only [mean_mul, mean_add, mean_const, late, ← on_mean] at this
  simpa only [wide, late, run_ask, real_ask, ans, mean_map] using this
theorem claim_test (hη : .ofReal η ≤ X.μ) (x : T) (k : U x → Tr S M Sec U RG α) (ih : ∀ z, Claim' X η a b V j (k z)) :
    Claim' X η a b V j (.ask (.test x) k) := by
  intro q d h c l w C R f o hR
  obtain ⟨h, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, (Nat.sub_add_cancel f.1.1).symm⟩
  have i := ih (B.test none x) q d h c l w C R ⟨f.1.2 _, f.2.2 _⟩ o hR
  have e1 (W P s ψ u) : run (no B) g W false P s (.ask (.test x) k) ψ u = run (no B) g W false P s (k (B.test none x)) ψ u := by
    rw [run_ask, ans, mean_pure]
  have lt := late_ge (ν := ν) (B := B) (g := g) (η := η) (f.1.2 (B.test none x)) R l w
  simp only [wide, late, e1] at i lt ⊢
  refine (on_mono (F' := fun s P => real' B g V (k (B.test none x)) s (planted s l P) (R P) (l, w) +
    ind (B.at (planted s l P) l (some s) x ≠ B.test none x) * nm (R P)) fun s P _ => ?_).trans ?_
  · rw [real_ask, ans, mean_pure]
    by_cases e : B.at (planted s l P) l (some s) x = B.test none x
    · simp [e]
    · exact le_add_left (by rw [ind_pos e, one_mul]; exact real_le (f.1.2 _) ..)
  rw [on_add]
  refine (add_le_add i (((on_le ..).trans (mean_mono (g' := fun P => X.μ * nm (R P) + ind (B.Spoilt ν η P l) * nm (R P)) _ fun P _ => by
    rw [mean_mul_const, ← add_mul]; exact mul_le_mul_left (test_rare hη l P x) _)).trans (le_mul_of_one_le_left' (one_le_wgt (a := a) (b := b) d c)))).trans ?_
  rw [← mul_add, mean_add, mean_mul]
  refine mul_le_mul_right ((add_le_add_right (add_le_add_right lt _) _).trans (le_of_eq ?_)) _
  simp only [err', rate', tot]; push_cast; ring
end Vrf.Qrom.Keyed.Root
