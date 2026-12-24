import RedrawFloors.WindowPinnedCells
/-! The dual chain rule at one scale. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma a_pow_leE {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (t : ℕ) : a * (1 - a) ^ t ≤ 1 / (t + 1) := by
  have key : ∀ t : ℕ, (1 + t * a) * (1 - a) ^ t ≤ 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hp : 0 ≤ (1 - a) ^ t := pow_nonneg (by linarith) _
      have : (1 + (t + 1) * a) * (1 - a) ≤ 1 + t * a := by
        have : (0 : ℝ) ≤ t := by positivity
        nlinarith [mul_nonneg this (mul_nonneg h0 h0)]
      rw [pow_succ]; push_cast; nlinarith
  have hp : 0 ≤ (1 - a) ^ t := pow_nonneg (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  nlinarith [key t]

def lsum {Ω : Type} (g : Ω → List Ω → ℝ) : List Ω → ℝ
  | [] => 0
  | ρ :: l => g ρ l + lsum g l

lemma Scheme.late_cell (sc : Scheme X Y M R0 R SK PK S) (r f x) (g k : ℕ) :
    (sc.rho.iid g [] fun gl => sc.rho.iid k [] fun l => ind (x ∈ sc.D r f (l ++ gl) \ sc.D r f gl))
      ≤ k / (g + 1) := by
  set a := sc.rho.E fun ρ => ind (x ∈ sc.runCells r f ρ) with ha
  have a0 : 0 ≤ a := Law.E_nonneg _ fun _ => ind_nonneg _
  have a1 : a ≤ 1 := Law.E_le _ fun _ => ind_le_one _
  have h1 : ∀ g : ℕ, (sc.rho.iid g [] fun gl => ind (x ∉ sc.D r f gl)) ≤ (1 - a) ^ g := by
    intro g
    induction g with
    | zero => simpa [Law.iid] using ind_le_one _
    | succ g ih =>
      rw [Law.iid_succ]
      simp only [sc.mem_D_cons, not_or, ind_and, Law.E_mul', Law.iid_mul]
      simp only [ind_not (x ∈ sc.runCells r f _), Law.E_sub, Law.E_const]
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (by linarith)
  have h2 : ∀ gl (k : ℕ), (sc.rho.iid k [] fun l => ind (x ∈ sc.D r f (l ++ gl) \ sc.D r f gl))
      ≤ k * a * ind (x ∉ sc.D r f gl) := by
    intro gl k
    induction k with
    | zero => simp [Law.iid, ind]
    | succ k ih =>
      rw [Law.iid_succ]
      refine le_trans (Law.iid_mono _ _ _ (H := fun l => a * ind (x ∉ sc.D r f gl) +
        ind (x ∈ sc.D r f (l ++ gl) \ sc.D r f gl)) fun l => ?_) ?_
      · rw [ha, ← Law.E_mul', ← sc.rho.E_const (ind (x ∈ _ \ _)), ← Law.E_add]
        refine Law.E_mono _ fun ρ => ?_
        simp only [List.cons_append, mem_sdiff, sc.mem_D_cons]
        by_cases c1 : x ∈ sc.runCells r f ρ <;> by_cases c2 : x ∈ sc.D r f (l ++ gl) <;>
          by_cases c3 : x ∈ sc.D r f gl <;> simp [ind, c1, c2, c3]
      · rw [Law.iid_add, Law.iid_const]; push_cast; linarith
  refine (Law.iid_mono _ _ _ fun gl => h2 gl k).trans ?_
  rw [Law.iid_mul, mul_assoc, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h1 g) a0).trans (a_pow_leE a0 a1 g))
    (by positivity)

variable [Fintype S]
namespace MS
open Scheme
variable (sc : MS X Y M R0 R SK PK S)

def s1 : ℝ := sc.EW fun r f => sc.rho.E fun ρ => ind (sc.Acc r f ρ f) * (sc.V r f ρ f \ sc.D r f []).card
def phi1 (r : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) : ℝ :=
  ind (sc.Acc r f ρ f) * ((sc.V r f ρ f \ sc.D r f []) ∩ sc.D r f l).card
def phi (g : ℕ) : ℝ := sc.EE g fun r f l => sc.rho.E (sc.phi1 r f l)
def goodE (r : R0) (f : X → Y) (gl : List (M × R)) (ρ : M × R) (l : List (M × R)) : Prop :=
  sc.Acc r f ρ f ∧ Disjoint (sc.V r f ρ f) (sc.D r f (l ++ gl) \ sc.D r f gl)

lemma phi_bd (g : ℕ) : 0 ≤ sc.phi g ∧ sc.phi g ≤ sc.s1 := by
  constructor
  · exact (sc.EE_const g 0).ge.trans (sc.EE_mono fun _ _ _ _ => Law.E_nonneg _ fun _ =>
      mul_nonneg (ind_nonneg _) (by positivity))
  · rw [s1, ← sc.EE_world g]
    exact sc.EE_mono fun _ _ _ _ => Law.E_mono _ fun _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_card inter_subset_left) (ind_nonneg _)

lemma good_ge (g k : ℕ) : sc.alpha - k / (g + 1) * sc.s1 ≤
    sc.E2 g k fun r f gl l => sc.rho.E fun ρ => ind (sc.goodE r f gl ρ l) := by
  simp only [alpha, s1, E2, EE, EW, ← Law.E_mul, ← Law.E_sub, Law.iid_comm]
  refine Law.E_mono _ fun r => Law.E_mono _ fun f => Law.E_mono _ fun ρ => ?_
  by_cases hA : sc.Acc r f ρ f
  swap
  · simp [goodE, hA, ind]
  refine le_trans ?_ (Law.iid_mono _ _ _ fun gl => Law.iid_mono _ _ _ (G := fun l => 1 + -1 *
    ∑ x ∈ sc.V r f ρ f \ sc.D r f [], ind (x ∈ sc.D r f (l ++ gl) \ sc.D r f gl)) fun l => ?_)
  · simp only [Law.iid_add, Law.iid_mul, Law.iid_sum, Law.iid_const]
    have := sum_le_card_nsmul (sc.V r f ρ f \ sc.D r f []) _ _ fun x _ => sc.late_cell r f x g k
    rw [nsmul_eq_mul] at this
    rw [ind_pos hA]; linarith
  · by_cases h : sc.goodE r f gl ρ l
    · rw [ind_pos h]
      linarith [sum_nonneg (s := sc.V r f ρ f \ sc.D r f []) fun x _ =>
        ind_nonneg (x ∈ sc.D r f (l ++ gl) \ sc.D r f gl)]
    · obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 fun h' => h ⟨hA, h'⟩
      have := single_le_sum (s := sc.V r f ρ f \ sc.D r f []) (fun x _ =>
        ind_nonneg (x ∈ sc.D r f (l ++ gl) \ sc.D r f gl)) (mem_sdiff.2 ⟨h1, fun h3 =>
          (mem_sdiff.1 h2).2 ((sc.mem_D r f x gl).2 (Or.inr h3))⟩)
      rw [ind_pos h2] at this
      rw [ind_neg h]; linarith

lemma E2_lsum (φ : R0 → (X → Y) → List (M × R) → M × R → List (M × R) → ℝ) (g : ℕ) (b : ℝ) : ∀ n : ℕ,
    (∀ k < n, b ≤ sc.E2 g k fun r f gl l => sc.rho.E fun ρ => φ r f gl ρ l) →
    n * b ≤ sc.E2 g n fun r f gl => lsum (φ r f gl)
  | 0, _ => by simp [E2, Law.iid, lsum, EE_const]
  | n + 1, h => by
      have h1 := E2_lsum φ g b n fun k hk => h k (by omega)
      have h2 := h n (by omega)
      have : (sc.E2 g (n + 1) fun r f gl => lsum (φ r f gl)) = sc.E2 g n fun r f gl l =>
          (sc.rho.E fun ρ => φ r f gl ρ l) + lsum (φ r f gl) l := by
        simp only [E2, Law.iid_succ, lsum, Law.E_add, Law.E_const]
      rw [this, E2_add]; push_cast; linarith

section
variable (ε : ℝ) (Bl : Finset X) (r : R0) (gl : List (M × R))
def EvE (l : List (M × R)) (f : X → Y) (ρ : M × R) (g : X → Y) : ℝ :=
  ind (sc.Acc r f ρ g ∧ Disjoint (sc.V r f ρ g) (sc.D r f (l ++ gl) \ (sc.D r f gl ∩ Bl)))
def XE (l : List (M × R)) (f : X → Y) (ρ : M × R) (g : X → Y) : ℝ :=
  1 / 2 / max (sc.EFresh r f (l ++ gl) (sc.EvE Bl r gl l f)) ε * sc.EvE Bl r gl l f ρ g + 1 / 2
def PX : List (M × R) → (X → Y) → ℝ
  | [], _ => 1
  | ρ :: l, f => PX l f * sc.XE ε Bl r gl l f ρ f

lemma XE_hist (l) : sc.OfHist r (l ++ gl) (sc.XE ε Bl r gl l) := fun f g H => by
  obtain ⟨-, -, a3, a4, a5⟩ := sc.all_hist r _ H
  have b1 : sc.D r g (l ++ gl) = sc.D r f (l ++ gl) := sc.D_hist r _ f g H
  have b2 : sc.D r g gl = sc.D r f gl := (sc.D_hist r gl).append sc.toScheme l f g H
  have b3 : sc.EvE Bl r gl l g = sc.EvE Bl r gl l f := by
    funext ρ u; simp only [EvE, a3, a4, b1, b2]
  funext ρ u; simp only [XE, b3, a5]
lemma PX_hist : ∀ l, sc.OfHist r (l ++ gl) (sc.PX ε Bl r gl l)
  | [] => fun _ _ _ => rfl
  | ρ :: l => fun f g H => by
      have a1 := (PX_hist l).append sc.toScheme [ρ] f g H
      have a2 := (sc.XE_hist ε Bl r gl l).append sc.toScheme [ρ] f g H
      have a3 := sc.head_hist r ρ _ f g H
      obtain ⟨-, -, a4, a5, -⟩ := sc.all_hist r _ H
      simp only [Prod.mk.injEq, a4, a5] at a3
      simp only [PX, a1, a2]
      simp only [XE, EvE, a3.2.1, a3.2.2]
variable {ε}
lemma XE_ge (hε : 0 < ε) (l f ρ g) : 1 / 2 ≤ sc.XE ε Bl r gl l f ρ g :=
  le_add_of_nonneg_left (mul_nonneg (div_nonneg (by norm_num) (le_max_of_le_right hε.le)) (ind_nonneg _))
lemma PX_nonneg (hε : 0 < ε) (f) : ∀ l, 0 ≤ sc.PX ε Bl r gl l f
  | [] => zero_le_one
  | ρ :: l => mul_nonneg (PX_nonneg hε f l) (by linarith [sc.XE_ge Bl r gl hε l f ρ f])
lemma martE (hε : 0 < ε) (Z : (X → Y) → ℝ) (hZ : sc.OfHist r gl Z) (Z0 : ∀ f, 0 ≤ Z f) : ∀ n : ℕ,
    (sc.rho.iid n [] fun l => (Law.pi sc.μ).E fun f => Z f * sc.PX ε Bl r gl l f) ≤ (Law.pi sc.μ).E Z
  | 0 => by simp [Law.iid, PX]
  | n + 1 => by
      refine le_trans ?_ (martE hε Z hZ Z0 n)
      rw [Law.iid_succ]
      refine Law.iid_mono _ _ _ fun l => ?_
      rw [Law.E_comm]
      simp only [PX, ← mul_assoc]
      rw [sc.stopped_law r (l ++ gl) (fun f ρ g => Z f * sc.PX ε Bl r gl l f * sc.XE ε Bl r gl l f ρ g)
        fun f g H => by simp only [hZ.append sc.toScheme l f g H, sc.PX_hist ε Bl r gl l f g H,
          sc.XE_hist ε Bl r gl l f g H]]
      refine Law.E_mono _ fun f => ?_
      have e : sc.EFresh r f (l ++ gl) (fun ρ g => Z f * sc.PX ε Bl r gl l f * sc.XE ε Bl r gl l f ρ g)
          = Z f * sc.PX ε Bl r gl l f * (1 / 2 * (sc.EFresh r f (l ++ gl) (sc.EvE Bl r gl l f) /
            max (sc.EFresh r f (l ++ gl) (sc.EvE Bl r gl l f)) ε) + 1 / 2) := by
        rw [EFresh]; simp only [XE, Law.E_mul, Law.E_add, Law.E_const]
        rw [div_mul_eq_mul_div, mul_div_assoc]; rfl
      rw [e]
      refine mul_le_of_le_one_right (mul_nonneg (Z0 f) (sc.PX_nonneg Bl r gl hε f l)) ?_
      linarith [div_le_one_of_le₀ (le_max_left (sc.EFresh r f (l ++ gl) (sc.EvE Bl r gl l f)) ε)
        (le_max_of_le_right hε.le)]

def IE (f : X → Y) : List (M × R) → Finset X
  | [] => ∅
  | ρ :: l => (if sc.Acc r f ρ f then sc.V r f ρ f ∩ sc.D r f gl else ∅) ∪ IE f l

lemma IE_sub (f) : ∀ l, sc.IE r gl f l ⊆ sc.SeenT r f (l.map (sc.rec1 r f))
  | [] => empty_subset _
  | ρ :: l => by
      have := IE_sub f l
      simp only [SeenT, List.map_cons, List.toFinset_cons, biUnion_insert, IE] at this ⊢
      refine union_subset_union ?_ this
      unfold rec1; split_ifs
      · exact inter_subset_left.trans (sc.sub ..)
      · exact empty_subset _

lemma PX_ge {H c : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) (f) (w : Prop) (g' : ℕ)
    (hw : ¬ w → ∀ l, sc.EFresh r f (l ++ gl) (sc.EvE Bl r gl l f) ≤ Real.exp (-H)) :
    ∀ l, sc.IE r gl f l ⊆ Bl → Real.exp (lsum (fun ρ l => H * ind (sc.goodE r f gl ρ l)
      + -c * (sc.phi1 r f gl ρ - sc.phi1 r f (suf g' gl) ρ)) l
      + c * (sc.IE r gl f l \ sc.D r f (suf g' gl)).card - l.length * (H * ind w + Real.log 2))
      ≤ sc.PX (Real.exp (-H)) Bl r gl l f
  | [], _ => by simp [lsum, IE, PX]
  | ρ :: l, h => by
      simp only [IE, union_subset_iff] at h
      have ih := PX_ge hH hc f w g' hw l h.2
      have e1 : Real.exp (H * ind (sc.goodE r f gl ρ l) - (H * ind w + Real.log 2))
          ≤ sc.XE (Real.exp (-H)) Bl r gl l f ρ f := by
        by_cases hh : ¬ w ∧ sc.goodE r f gl ρ l
        · have h1 := h.1
          rw [if_pos hh.2.1] at h1
          have hd : Disjoint (sc.V r f ρ f) (sc.D r f (l ++ gl) \ (sc.D r f gl ∩ Bl)) :=
            disjoint_left.2 fun x a b => by
              have h2 := disjoint_left.1 hh.2.2 a
              have h3 := @h1 x
              simp only [mem_sdiff, mem_inter] at h2 h3 b; tauto
          rw [XE, max_eq_right (hw hh.1 l), EvE, ind_pos hh.2, ind_neg hh.1, ind_pos ⟨hh.2.1, hd⟩, mul_zero, zero_add, mul_one, mul_one, Real.exp_sub,
            Real.exp_log (by norm_num), Real.exp_neg, div_inv_eq_mul]
          linarith
        · refine le_trans ?_ (sc.XE_ge Bl r gl (Real.exp_pos _) ..)
          rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), one_div, Real.log_inv]
          have := mul_le_mul_of_nonneg_left (ind_mono (p := sc.goodE r f gl ρ l) (q := w) (by tauto)) hH
          exact Real.exp_le_exp.2 (by linarith)
      have e2 : ((sc.IE r gl f (ρ :: l) \ sc.D r f (suf g' gl)).card : ℝ) ≤
          sc.phi1 r f gl ρ - sc.phi1 r f (suf g' gl) ρ + (sc.IE r gl f l \ sc.D r f (suf g' gl)).card := by
        simp only [IE, phi1]
        by_cases hA : sc.Acc r f ρ f
        · rw [if_pos hA, ind_pos hA, one_mul, one_mul, union_sdiff_distrib,
            ← card_sdiff_add_card_eq_card (inter_subset_inter_left (s := sc.V r f ρ f \ sc.D r f [])
              (sc.D_suf r f g' gl))]
          push_cast
          rw [add_sub_cancel_right]
          exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_le_card fun x hx => by
            have := (sc.mem_D r f x (suf g' gl)).2
            simp only [mem_sdiff, mem_inter] at *; tauto) _)
        · simp [hA, ind]
      refine le_trans ?_ (mul_le_mul ih e1 (Real.exp_pos _).le (sc.PX_nonneg Bl r gl (Real.exp_pos _) f l))
      rw [← Real.exp_add]
      have := mul_le_mul_of_nonneg_left e2 hc
      simp only [lsum, List.length_cons]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
end

lemma scaleE {Q0 qS v q} (hb : sc.toScheme.Bounds Q0 qS v) (hq : qS + v ≤ q) {nr T W}
    (hf : sc.Fins nr T W) (G : ℝ) {H x : ℝ} (hH : 0 ≤ H) (hx : 0 < x) {g' g n : ℕ} (hg : g' ≤ g)
    (hn : Q0 + q * g' ≤ n) :
    n * (H * (sc.alpha - n / (g + 1) * sc.s1) - Real.log (1 + x) * (sc.phi g - sc.phi g')) ≤
      n * H * (sc.E2 g n fun r f gl l =>
        ind (sc.WinE (sc.goalE nr T W (Real.exp (-H))) G g' r gl (l.map (sc.rec1 r f)) f))
      + Real.log (1 + 1 / x) * (sc.E2 g n fun r f gl l =>
        (sc.Bx (sc.goalE nr T W (Real.exp (-H))) G g' r gl (l.map (sc.rec1 r f)) f).card)
      + 2 * n * Real.log 2 := by
  set goal := sc.goalE nr T W (Real.exp (-H))
  have c0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  let ν : R0 → List (M × R) → (X → Y) → X → Law Bool := fun r gl f z =>
    if z ∈ sc.D r f (suf g' gl) then bern (1 / 2) (by norm_num) (by norm_num)
    else bern (x / (1 + x)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  let Yv : R0 → (X → Y) → List (M × R) → List (M × R) → ℝ := fun r f gl l =>
    (Law.pi (ν r gl f)).E fun col => sc.PX (Real.exp (-H)) (blue col) r gl l f
  have hY : sc.E2 g n Yv ≤ 1 := by
    refine sc.E2_le fun r gl _ => ?_
    rw [← Law.iid_comm]
    have e : ∀ l f, Yv r f gl l = ∑ col, (Law.pi (ν r gl f)).p col *
      sc.PX (Real.exp (-H)) (blue col) r gl l f := fun _ _ => rfl
    simp only [e, Law.E_sum, Law.iid_sum]
    refine (sum_le_sum fun col _ => sc.martE (blue col) r gl (Real.exp_pos _)
      (fun f => (Law.pi (ν r gl f)).p col) (fun f g H => ?_) (fun f => Law.nonneg _ _) n).trans ?_
    · have : sc.D r g (suf g' gl) = sc.D r f (suf g' gl) :=
        sc.D_hist r _ f g fun z hz => H z (sc.D_suf r f g' gl hz)
      simp only [ν, this]
    · rw [← Law.E_sum]; simp only [Law.sum_one, Law.E_const, le_refl]
  have h1 := sc.E2_lsum (fun r f gl ρ l => H * ind (sc.goodE r f gl ρ l)
      + -Real.log (1 + x) * (sc.phi1 r f gl ρ - sc.phi1 r f (suf g' gl) ρ)) g
      (H * (sc.alpha - n / (g + 1) * sc.s1) - Real.log (1 + x) * (sc.phi g - sc.phi g')) n fun k hk => by
    simp only [Law.E_add, Law.E_mul, E2_add, E2_mul]
    have e : (sc.E2 g k fun r f gl _ => sc.rho.E fun ρ =>
        sc.phi1 r f gl ρ - sc.phi1 r f (suf g' gl) ρ) = sc.phi g + -1 * sc.phi g' := by
      rw [phi, phi, ← sc.EE_suf hg, ← EE_mul, ← EE_add]
      simp only [E2, Law.iid_const, Law.E_sub]
      congr 1; funext r f l; ring
    have s0 : 0 ≤ sc.s1 := (sc.phi_bd 0).1.trans (sc.phi_bd 0).2
    have : (k : ℝ) / (g + 1) * sc.s1 ≤ n / (g + 1) * sc.s1 := by gcongr
    have := mul_le_mul_of_nonneg_left ((sub_le_sub_left this _).trans (sc.good_ge g k)) hH
    rw [e]; linarith
  refine h1.trans (le_trans (sc.E2_mono (Ψ := fun r f gl l =>
    n * H * ind (sc.WinE goal G g' r gl (l.map (sc.rec1 r f)) f)
      + Real.log (1 + 1 / x) * (sc.Bx goal G g' r gl (l.map (sc.rec1 r f)) f).card
      + (Yv r f gl l + (2 * n * Real.log 2 - 1))) fun r f gl l hgl hl => ?_) ?_)
  swap
  · rw [E2_add, E2_add, E2_add, E2_mul, E2_mul, E2_const]; linarith
  set t := l.map (sc.rec1 r f)
  set DG := sc.D r f (suf g' gl) with hDG
  set I := sc.IE r gl f l
  set B0 := sc.B0 g' r gl t f
  set B := sc.Bx goal G g' r gl t f
  have hI : I ⊆ sc.SeenT r f t := sc.IE_sub r gl f l
  have hB := sc.Bx_off goal G g' r gl t f
  have d0 : Disjoint I B0 := disjoint_sdiff.mono_left hI
  have d1 : Disjoint DG B := hB.mono_left subset_union_left
  have b0 : B0 ⊆ DG := sdiff_subset
  have c1 := colour' (ν r gl f) (disjoint_union_right.2 ⟨d0, hB.mono_left (hI.trans subset_union_right)⟩)
  rw [prod_union (d1.mono_left b0), ← prod_inter_mul_prod_diff I DG,
    prod_eq_pow_card (s := I ∩ DG) (b := Real.exp (-Real.log 2)) fun z hz => by
      simp only [ν, ← hDG, if_pos (mem_inter.1 hz).2, bern]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
    prod_eq_pow_card (s := I \ DG) (b := Real.exp (-Real.log (1 + x))) fun z hz => by
      simp only [ν, ← hDG, if_neg (mem_sdiff.1 hz).2, bern]
      rw [Real.exp_neg, Real.exp_log (by positivity)]; simp; field_simp; ring,
    prod_eq_pow_card (s := B0) (b := Real.exp (-Real.log 2)) fun z hz => by
      simp only [ν, ← hDG, if_pos (b0 hz), bern]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
    prod_eq_pow_card (s := B) (b := Real.exp (-Real.log (1 + 1 / x))) fun z hz => by
      simp only [ν, ← hDG, if_neg (disjoint_right.1 d1 hz), bern]
      rw [Real.exp_neg, Real.exp_log (by positivity)]; simp; field_simp; ring] at c1
  simp only [← Real.exp_nat_mul, ← Real.exp_add] at c1
  have c2 : ((I ∩ DG).card : ℝ) + B0.card ≤ n := by
    have a1 := card_le_card (union_subset (inter_subset_right (s₁ := I)) b0)
    rw [card_union_of_disjoint (d0.mono_left inter_subset_left)] at a1
    have a2 := sc.D_card hb hq r f (suf g' gl)
    rw [suf_length (hgl ▸ hg)] at a2
    exact_mod_cast a1.trans (a2.trans hn)
  have c3 := mul_le_mul_of_nonneg_right c2 (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  set z := lsum (fun ρ l => H * ind (sc.goodE r f gl ρ l)
      + -Real.log (1 + x) * (sc.phi1 r f gl ρ - sc.phi1 r f (suf g' gl) ρ)) l
      + Real.log (1 + x) * (I \ DG).card
      - l.length * (H * ind (sc.WinE goal G g' r gl t f) + Real.log 2) with hz
  have c4 := mul_le_mul_of_nonneg_right c1 (Real.exp_pos z).le
  rw [← Law.E_mul', ← Real.exp_add] at c4
  have c5 := (Real.add_one_le_exp _).trans (c4.trans (show _ ≤ Yv r f gl l from
    Law.E_mono _ fun col => by
      by_cases h : I ⊆ blue col ∧ Disjoint (B0 ∪ B) (blue col)
      · rw [ind_pos h, one_mul]
        exact sc.PX_ge (blue col) r gl hH c0 f _ g' (fun hw l' => sc.lose G g' hf hw _ h.2) l h.1
      · rw [ind_neg h, zero_mul]; exact sc.PX_nonneg _ r gl (Real.exp_pos _) f l))
  rw [hz, hl] at c5
  linarith
end MS
end PlainSigFloors
