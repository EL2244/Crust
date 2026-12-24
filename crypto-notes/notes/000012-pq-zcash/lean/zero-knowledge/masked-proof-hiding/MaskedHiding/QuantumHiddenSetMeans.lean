import MaskedHiding.QuantumHiddenSets
/-! Hidden sets under quantum queries: means over the tables -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Val Rq Rc Out σ Ω Y : Type} [Fintype B]

theorem E_splitS (μ : Law Ω) (g : Ω → Y) (F : Ω → ℝ) :
    μ.E F = ∑ y ∈ μ.w.support.image g, μ.E fun ω => if g ω = y then F ω else 0 := by
  rw [← E_sum]
  refine E_congr' _ fun ω m => ?_
  rw [sum_ite_eq, if_pos (mem_image_of_mem g (Finsupp.mem_support_iff.mpr m))]

theorem split_leS (μ : Law Ω) (g : Ω → Y) (F : Y → Ω → Vec B → ℝ) (F0 : ∀ y ω, F y ω 0 = 0)
    (ψ : Ω → Vec B) {c : ℝ} (h : ∀ y, (μ.E fun ω => F y ω (if g ω = y then ψ ω else 0))
      ≤ c * μ.E fun ω => ‖if g ω = y then ψ ω else 0‖ ^ 2) :
    (μ.E fun ω => F (g ω) ω (ψ ω)) ≤ c * μ.E fun ω => ‖ψ ω‖ ^ 2 := by
  rw [E_splitS μ g, E_splitS μ g fun ω => ‖ψ ω‖ ^ 2, mul_sum]
  refine sum_le_sum fun y _ => ?_
  convert h y using 3 with ω ω
  · split_ifs with c
    · rw [c]
    · rw [F0]
  · funext ω; split_ifs <;> simp

theorem CondLe.list {μ : Law Ω} {R : Ω → Ω → Prop} {p : Y → Ω → Prop} {P : ℝ}
    (h : ∀ y, CondLe μ R (p y) P) (l : List Y) : CondLe μ R (fun ω => ∃ y ∈ l, p y ω) (l.length * P) := by
  intro φ φ0 φm
  induction l with
  | nil => simp
  | cons y l ih =>
    have a := h y φ φ0 φm
    have := μ.E_mono (f := fun ω => if ∃ z ∈ y :: l, p z ω then φ ω else 0)
      (g := fun ω => (if p y ω then φ ω else 0) + if ∃ z ∈ l, p z ω then φ ω else 0) fun ω => by
        have := φ0 ω
        by_cases c1 : p y ω <;> by_cases c2 : ∃ z ∈ l, p z ω <;> simp [c1, c2, this]
    rw [E_add] at this
    push_cast [List.length_cons]
    refine le_trans (le_of_eq (E_congr _ fun ω => by congr)) (this.trans ?_)
    have ih' : (μ.E fun ω => if ∃ z ∈ l, p z ω then φ ω else 0) ≤ l.length * P * μ.E φ :=
      le_trans (le_of_eq (E_congr _ fun ω => by congr)) ih
    linarith

theorem opt_t {Δ d X K : ℝ} (d0 : 0 ≤ d) (X0 : 0 ≤ X)
    (h : ∀ e t : ℝ, 0 < e → 0 < t → 2 * Δ ≤ t + 4 * (e + d) / t * X + 2 * K) : Δ ≤ 2 * √(d * X) + K := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have s0 := Real.sqrt_nonneg (d * X)
  have s2 := Real.sq_sqrt (mul_nonneg d0 X0)
  generalize √(d * X) = s at *
  have t0 : 0 < 2 * s + ε := by linarith
  have := h (ε * (2 * s + ε) / (4 * (X + 1))) (2 * s + ε) (by positivity) t0
  have a : 4 * (ε * (2 * s + ε) / (4 * (X + 1)) + d) / (2 * s + ε) * X
      = ε * (X / (X + 1)) + 4 * s ^ 2 / (2 * s + ε) := by rw [s2]; field_simp
  have b : X / (X + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have c : 4 * s ^ 2 / (2 * s + ε) ≤ 2 * s := by rw [div_le_iff₀ t0]; nlinarith
  nlinarith

namespace QAdv
variable (μ : Law Ω) (h h' : Ω → σ → Pt → Val) (a a' : Ω → σ → Rq → Rc) (tick : σ → Option ℕ → σ)
  (nx : σ → Rq → Rc → σ) (R : σ → Ω → Ω → Prop) (live : σ → Prop)

theorem exp_cst (hR : Filt R h a tick nx) (hl : ∀ ω s, ¬ live s → h' ω s = h ω s ∧ a' ω s = a ω s)
    {P P' α : ℝ} (P0 : 0 ≤ P) (P0' : 0 ≤ P') (α0 : 0 ≤ α)
    (hP : ∀ s x, live s → CondLe μ (R s) (fun ω => h' ω s x ≠ h ω s x) P)
    (hP' : ∀ s q, live s → CondLe μ (R s) (fun ω => a' ω s q ≠ a ω s q) P')
    (A : QAdv B Pt Val Rq Rc Out) : ∀ s (ψ : Ω → Vec B) (d T C N : ℕ),
    (∀ ω ω', R s ω ω' → ψ ω = ψ ω') → A.BudFree live tick nx s d T C N →
    (μ.E fun ω => cst (h ω) (h' ω) (a ω) (a' ω) tick nx α A s (ψ ω))
      ≤ (α * (T * P) + 2 * (C * P + N * P')) * μ.E fun ω => ‖ψ ω‖ ^ 2 := by
  induction A with
  | done o =>
    intro s ψ d T C N _ _
    simp only [cst, E_const]
    exact mul_nonneg (by positivity) (E_nonneg _ fun ω => by positivity)
  | call x k ih =>
    intro s ψ d T C N m ⟨C', hC, b⟩
    have n0 : 0 ≤ μ.E fun ω => ‖ψ ω‖ ^ 2 := E_nonneg _ fun ω => by positivity
    simp only [cst, E_add, E_mul]
    have i := split_leS μ (fun ω => h ω s x)
      (fun y ω v => cst (h ω) (h' ω) (a ω) (a' ω) tick nx α (k y) (tick s none) v)
      (fun y ω => cst_zero _ _ _ _ _ _ _ _ _) ψ fun y => ih y _ _ d T C' N (fun ω ω' r => by
        obtain ⟨r1, r2⟩ := hR.tick _ _ _ _ r; simp only [r2, m _ _ r1]) (b y)
    have pn := mul_nonneg P0 n0
    by_cases c : live s
    · rw [if_pos c] at hC
      have hC' : (C' : ℝ) + 1 ≤ C := by exact_mod_cast hC
      have j : (μ.E fun ω => if h' ω s x ≠ h ω s x then ‖ψ ω‖ ^ 2 else 0) ≤ _ :=
        le_trans (le_of_eq (E_congr _ fun ω => by congr))
          (hP s x c (fun ω => ‖ψ ω‖ ^ 2) (fun ω => by positivity) fun ω ω' r => by simp only [m _ _ r])
      nlinarith
    · rw [if_neg c] at hC
      have hC' : (C' : ℝ) ≤ C := by exact_mod_cast hC
      simp only [fun ω => (hl ω s c).1, ne_eq, not_true, if_false, E_const]
      nlinarith
  | req q k ih =>
    intro s ψ d T C N m ⟨N', hC, b⟩
    have n0 : 0 ≤ μ.E fun ω => ‖ψ ω‖ ^ 2 := E_nonneg _ fun ω => by positivity
    simp only [cst, E_add, E_mul]
    have i := split_leS μ (fun ω => a ω s q)
      (fun y ω v => cst (h ω) (h' ω) (a ω) (a' ω) tick nx α (k y) (nx s q y) v)
      (fun y ω => cst_zero _ _ _ _ _ _ _ _ _) ψ fun y => ih y _ _ d T C N' (fun ω ω' r => by
        obtain ⟨r1, r2⟩ := hR.nx _ _ _ _ _ r; simp only [r2, m _ _ r1]) (b y)
    have pn := mul_nonneg P0' n0
    by_cases c : live s
    · rw [if_pos c] at hC
      have hC' : (N' : ℝ) + 1 ≤ N := by exact_mod_cast hC
      have j : (μ.E fun ω => if a' ω s q ≠ a ω s q then ‖ψ ω‖ ^ 2 else 0) ≤ _ :=
        le_trans (le_of_eq (E_congr _ fun ω => by congr))
          (hP' s q c (fun ω => ‖ψ ω‖ ^ 2) (fun ω => by positivity) fun ω ω' r => by simp only [m _ _ r])
      nlinarith
    · rw [if_neg c] at hC
      have hC' : (N' : ℝ) ≤ N := by exact_mod_cast hC
      simp only [fun ω => (hl ω s c).2, ne_eq, not_true, if_false, E_const]
      nlinarith
  | query Q k ih =>
    intro s ψ d T C N m ⟨d', T', _, hT, b⟩
    have n0 : 0 ≤ μ.E fun ω => ‖ψ ω‖ ^ 2 := E_nonneg _ fun ω => by positivity
    simp only [cst, E_add, E_mul]
    have i := ih _ (fun ω => Q.U (h ω s) (ψ ω)) d' T' C N (fun ω ω' r => by
        obtain ⟨r1, r2⟩ := hR.tick _ _ _ _ r; simp only [r2, m _ _ r1]) b
    simp only [LinearIsometryEquiv.norm_map] at i
    have pn := mul_nonneg α0 (mul_nonneg P0 n0)
    by_cases c : live s ∧ ¬ ∀ b, Q.pts b = []
    · rw [if_pos c] at hT
      have hT' : (T' : ℝ) + Q.s ≤ T := by exact_mod_cast hT
      have j : (μ.E fun ω => Q.wt (h ω s) (h' ω s) (ψ ω)) ≤ Q.s * P * μ.E fun ω => ‖ψ ω‖ ^ 2 := by
        simp only [Qry.wt, EuclideanSpace.norm_sq_eq, E_sum, mul_sum]
        refine sum_le_sum fun b _ => ?_
        have := CondLe.list (fun x => hP s x c.1) (Q.pts b) (fun ω => ‖ψ ω b‖ ^ 2) (fun ω => by positivity)
          fun ω ω' r => by simp only [m _ _ r]
        refine le_trans (E_mono _ fun ω => ?_) (this.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Q.len b) P0) (E_nonneg _ fun ω => by positivity)))
        split_ifs with c1 c2
        · exact le_rfl
        · exact (c1 (Q.loc _ _ _ fun x mx => by by_contra z; exact c2 ⟨x, mx, z⟩)).elim
        · positivity
        · exact le_rfl
      have := mul_le_mul_of_nonneg_left j α0
      nlinarith
    · rw [if_neg c] at hT
      have hT' : (T' : ℝ) ≤ T := by exact_mod_cast hT
      simp only [Qry.wt, fun ω => free_act Q (fun n => (hl ω s n).1) c, ne_eq, not_true, if_false, E_const, sum_const_zero]
      nlinarith
  | meas n M hM k ih =>
    intro s ψ d T C N m b
    simp only [cst, E_sum]
    refine (sum_le_sum fun i _ => ih i s (fun ω => M i (ψ ω)) d T C N
      (fun ω ω' r => by simp only [m _ _ r]) (b i)).trans (le_of_eq ?_)
    rw [← mul_sum, ← E_sum]; simp only [hM]

theorem hiddenQ (hR : Filt R h a tick nx) (hl : ∀ ω s, ¬ live s → h' ω s = h ω s ∧ a' ω s = a ω s)
    {P P' : ℝ} (P0 : 0 ≤ P) (P0' : 0 ≤ P')
    (hP : ∀ s x, live s → CondLe μ (R s) (fun ω => h' ω s x ≠ h ω s x) P)
    (hP' : ∀ s q, live s → CondLe μ (R s) (fun ω => a' ω s q ≠ a ω s q) P')
    (A : QAdv B Pt Val Rq Rc Bool) (s : σ) (ψ : Vec B) (h1 : ‖ψ‖ = 1) {d T C N : ℕ}
    (b : A.BudFree live tick nx s d T C N) :
    |(μ.E fun ω => A.pr (h ω) (a ω) tick nx s ψ) - μ.E fun ω => A.pr (h' ω) (a' ω) tick nx s ψ|
      ≤ 2 * √(d * (T * P)) + (C * P + N * P') := by
  have key : ∀ c : ℝ, c = 1 ∨ c = -1 →
      c * ((μ.E fun ω => A.pr (h ω) (a ω) tick nx s ψ) - μ.E fun ω => A.pr (h' ω) (a' ω) tick nx s ψ)
      ≤ 2 * √(d * (T * P)) + (C * P + N * P') := by
    intro c hc
    refine opt_t (by positivity) (by positivity) fun e t e0 t0 => ?_
    have x := exp_cst μ h h' a a' tick nx R live hR hl P0 P0' (α := 4 * (e + d) / t) (by positivity)
      hP hP' A s (fun _ => ψ) d T C N (fun _ _ _ => rfl) b
    have y := μ.E_mono fun ω => core (h ω) (h' ω) (a ω) (a' ω) tick nx live (fun s n => (hl ω s n).1)
      (f := fun (o : Bool) _ => 2 * c * (if o = true then 1 else 0) + -c)
      (fun o _ => by rcases hc with rfl | rfl <;> cases o <;> norm_num) t0 A s ψ ψ d T C N e e0 le_rfl b
    simp only [val_aff, h1, sub_self, norm_zero, E_add, E_sub, E_mul, E_const] at x y
    unfold pr
    norm_num at x y ⊢
    linarith
  rw [abs_le]; have := key 1 (Or.inl rfl); have := key (-1) (Or.inr rfl)
  constructor <;> linarith
end QAdv
end MaskedHiding
