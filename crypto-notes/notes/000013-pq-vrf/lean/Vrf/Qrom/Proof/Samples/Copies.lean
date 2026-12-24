import Vrf.Qrom.Proof.Samples.Cells
import Vrf.Qrom.Proof.Samples.Counts
/-! # Samples, part four: fresh copies, and the mean over those that a test has used -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Finset Function Sum
set_option linter.unusedSectionVars false
variable {X Y B C : Type} {n m : ℕ} [Fintype X] [Fintype Y] [Fintype B] {p : Y → ℝ}

theorem resample {J : Type} [Fintype J] [DecidableEq J] (one : ∑ y, p y = 1) (j : J) (F : Y → (J → Y) → ℂ)
    (hF : ∀ y c y', F y (update c j y') = F y c) :
    ∑ c : J → Y, ((∏ i, p (c i) : ℝ) : ℂ) * F (c j) c = ∑ y, (p y : ℂ) * ∑ c : J → Y, ((∏ i, p (c i) : ℝ) : ℂ) * F y c := by
  have inv : Involutive fun a : Y × (J → Y) => (a.2 j, update a.2 j a.1) := fun a => by simp
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp inv.toPerm, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun c _ => ?_
  rw [← one_mul (_ * F _ _), ← one' one, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [Involutive.coe_toPerm, hF]
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => p (update c j y i)) (mem_univ j), update_self,
    prod_congr (f := fun i => p (update c j y i)) (g := fun i => p (c i)) rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
  push_cast; ring

def mv (x : Option X) (τ : (Place X n m → Bool) → X → Equiv.Perm (Place X n m)) (κ : Place X n m → Option C) : Place X n m → Option C :=
  κ ∘ ⇑(x.elim 1 (τ (shape κ)))
theorem shape_trade (x : Option X) (t i) (κ : Place X n m → Option C) : shape (mv x (trade t i) κ) = shape κ := by
  cases x with
  | none => rfl
  | some x => exact full_trade (full := shape κ) (x := x) t i
theorem mv_comm (x : Option X) (t i) (κ : Place X n m → Option C) : mv x flip (mv x (trade t i) κ) = mv x (trade t i) (mv x flip κ) := by
  cases x with
  | none => rfl
  | some x =>
    have f : shape (mv (some x) flip κ) = shape κ ∘ flip (shape κ) x := rfl
    conv_lhs => rw [mv, shape_trade]
    conv_rhs => rw [mv, f]
    simp only [mv, Option.elim]
    cases h : ends (shape κ) x with
    | none => simp [flip, trade, h]
    | some e =>
      rw [trade, trade, ends_flip h, flip, h]
      obtain ⟨c, -, -, -, -, he⟩ := ends_some h
      simp only [Option.elim, comp_assoc, ← Equiv.Perm.coe_mul, Prod.fst_swap]
      rw [Equiv.mul_swap_eq_swap_mul (Equiv.swap e.1 e.2), Equiv.swap_apply_right]
      congr 4
      cases i using Fin.cases with
      | zero => simp
      | succ j => rcases he with rfl | rfl <;> simp [Equiv.swap_apply_of_ne_of_ne]
/-- One outcome of a test, on the samples that the places hold. -/
def tst (q : B → Option X) (t : Fin (2 * n)) (i : Fin (m + 1)) (G : (Place X n m → Option C) × B → ℂ) (a : (Place X n m → Option C) × B) : ℂ :=
  G a + (m + 1 : ℂ)⁻¹ * ∑ j, (G (mv (q a.2) (trade t j) (mv (q a.2) flip (mv (q a.2) (trade t i) a.1)), a.2) -
    G (mv (q a.2) (trade t j) (mv (q a.2) (trade t i) a.1), a.2))
def join (ρ : X ⊕ Fin n → Option Y) (c : Fin (2 * n) × Fin m → Y) : Place X n m → Option Y := Sum.elim ρ fun j => some (c j)
variable (p m) in
def avg (G : (Place X n m → Option Y) × B → ℂ) (a : (X ⊕ Fin n → Option Y) × B) : ℂ :=
  ∑ c : Fin (2 * n) × Fin m → Y, ((∏ j, p (c j) : ℝ) : ℂ) * G (join a.1 c, a.2)
def Low (t : ℕ) : Place X n m → Prop | inl _ => True | inr c => c.1 < t
def Agree (t : ℕ) (κ κ' : Place X n m → Option Y) : Prop :=
  (∀ c, (κ (inr c)).isSome) ∧ (∀ c, (κ' (inr c)).isSome) ∧ ∀ c, Low t c → κ c = κ' c
/-- The state does not read the copies of tests from number `t` on. -/
def Indep (t : ℕ) (G : (Place X n m → Option Y) × B → ℂ) : Prop := ∀ κ κ' z, Agree t κ κ' → G (κ, z) = G (κ', z)
theorem Agree.shape {t} {κ κ' : Place X n m → Option Y} (h : Agree t κ κ') : shape κ = shape κ' := by
  funext c
  rcases c with c | c
  · simp only [Samples.shape, h.2.2 (inl c) trivial]
  · simp only [Samples.shape, h.1, h.2.1]
theorem Agree.mono {t t'} {κ κ' : Place X n m → Option Y} (h : Agree t' κ κ') (l : t ≤ t') : Agree t κ κ' :=
  ⟨h.1, h.2.1, fun c hc => h.2.2 c (by cases c; trivial; exact lt_of_lt_of_le hc l)⟩
theorem Agree.swap {t} {κ κ' : Place X n m → Option Y} (h : Agree t κ κ') {x τ}
    (low : ∀ x c, Low t c → Low t (τ (Samples.shape κ) x c)) (full : ∀ c, Samples.shape (mv x τ κ) (inr c)) :
    Agree t (mv x τ κ) (mv x τ κ') := by
  have e : Samples.shape (mv x τ κ) = Samples.shape (mv x τ κ') := by
    show Samples.shape κ ∘ _ = Samples.shape κ' ∘ _
    rw [h.shape]
  refine ⟨full, fun c => (congrFun e _).symm.trans (full c), fun c hc => ?_⟩
  simp only [mv, ← h.shape]
  cases x with
  | none => exact h.2.2 c hc
  | some x => exact h.2.2 _ (low x c hc)
theorem low_swap {t} {a b c : Place X n m} (ha : Low t a) (hb : Low t b) (hc : Low t c) : Low t (Equiv.swap a b c) := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption
theorem Agree.trade {t : Fin (2 * n)} {κ κ' : Place X n m → Option Y} (h : Agree (t + 1) κ κ') (x i) :
    Agree (t + 1) (mv x (trade t i) κ) (mv x (trade t i) κ') := by
  refine h.swap (fun x c hc => ?_) fun c => by rw [shape_trade]; exact h.1 c
  unfold Samples.trade
  cases e : ends (Samples.shape κ) x with
  | none => exact hc
  | some e' =>
    obtain ⟨_, -, -, -, -, he⟩ := ends_some e
    have : Low (t + 1) e'.1 := by rcases he with rfl | rfl <;> trivial
    exact low_swap this (by cases i using Fin.cases; exact this; exact Nat.lt_succ_self _) hc
theorem Agree.flip {t} {κ κ' : Place X n m → Option Y} (h : Agree t κ κ') (x) : Agree t (mv x flip κ) (mv x flip κ') := by
  refine h.swap (fun x c hc => ?_) fun c => ?_
  · unfold Samples.flip
    cases e : ends (Samples.shape κ) x with
    | none => exact hc
    | some e' =>
      obtain ⟨_, -, -, -, -, he⟩ := ends_some e
      rcases he with rfl | rfl <;> exact low_swap trivial trivial hc
  · cases x with
    | none => exact h.1 c
    | some x =>
      simp only [mv, Samples.flip, Option.elim]
      cases e : ends (Samples.shape κ) x with
      | none => exact h.1 c
      | some e' =>
        obtain ⟨_, -, -, -, -, he⟩ := ends_some e
        rcases he with rfl | rfl <;> simpa [Samples.shape, Equiv.swap_apply_of_ne_of_ne] using h.1 c
theorem Indep.tst {t : Fin (2 * n)} {G : (Place X n m → Option Y) × B → ℂ} (h : Indep t G) (q i) : Indep (t + 1) (tst q t i G) := by
  intro κ κ' z a
  have l := Nat.le_succ (t : ℕ)
  simp only [Samples.tst, h _ _ z (a.mono l), h _ _ z ((((a.trade _ i).flip _).trade _ _).mono l), h _ _ z (((a.trade _ i).trade _ _).mono l)]

theorem ends_join (ρ : X ⊕ Fin n → Option Y) (c : Fin (2 * n) × Fin m → Y) (x) :
    ends (shape (join ρ c)) x = (cell (shape ρ) x).map (Prod.map inl inl) := by
  unfold cell
  by_cases k : top (shape ρ) x < n
  · rw [dif_pos k, ends_eq ⟨_, k⟩ rfl fun _ => rfl, apply_ite (Option.map _), apply_ite (Option.map _)]; rfl
  · rw [dif_neg k]; exact dif_neg fun h => k h.1
theorem flip_join (q : B → Option X) (ρ : X ⊕ Fin n → Option Y) (c : Fin (2 * n) × Fin m → Y) (z) :
    mv (q z) flip (join ρ c) = join (fl q (ρ, z)).1 c := by
  unfold fl en mv
  cases q z with
  | none => rfl
  | some x =>
    simp only [Option.elim, flip, ends_join, Option.bind_some]
    cases cell (shape ρ) x with
    | none => rfl
    | some e =>
      funext k
      rcases k with k | k
      · simp only [Option.map_some, Prod.map, comp, ← inl_injective.map_swap, join, elim_inl]
      · simp [join, Equiv.swap_apply_of_ne_of_ne]
variable (one : ∑ y, p y = 1)
include one
theorem mean_one {J : Type} [Fintype J] [DecidableEq J] : ∑ c : J → Y, ∏ j, p (c j) = 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [one]
/-- Two swaps with copies show the cell itself once in `m + 1` times, and otherwise a fresh sample in its place. -/
theorem avg_trade {t : Fin (2 * n)} {G : (Place X n m → Option Y) × B → ℂ} (h : Indep t G) (q : B → Option X) (i) (ρ z) :
    ∑ c : Fin (2 * n) × Fin m → Y, ((∏ j, p (c j) : ℝ) : ℂ) * ∑ j, G (mv (q z) (trade t j) (mv (q z) (trade t i) (join ρ c)), z) =
      avg m p G (ρ, z) + m * (cache n p q).proj (avg m p G) (ρ, z) := by
  cases he : en q (ρ, z) with
  | none =>
    have e (j : Fin (m + 1)) (c) : mv (q z) (trade t j) (join ρ c) = join ρ c := by
      unfold en at he
      cases hx : q z with
      | none => rfl
      | some x =>
        simp only [hx, Option.bind_some] at he
        simp [mv, trade, ends_join, he]
    simp only [e, proj_none one he, avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by push_cast; ring
  | some e =>
    obtain ⟨x, hx, hc⟩ := en_some he
    let pos (j : Fin (m + 1)) : Place X n m := j.cases (inl e.1) fun j => inr (t, j)
    have inj : Injective pos := fun a b => by
      cases a using Fin.cases <;> cases b using Fin.cases <;> simp [pos]
    have each (c j) : G (mv (q z) (trade t j) (mv (q z) (trade t i) (join ρ c)), z) =
        G (join (update ρ e.1 (join ρ c (pos (Equiv.swap 0 i j)))) c, z) := by
      refine h _ _ _ ⟨fun k => ?_, fun _ => rfl, fun k hk => ?_⟩
      · exact (congrFun ((shape_trade _ _ _ _).trans (shape_trade _ _ _ _)) (inr k)).trans rfl
      rw [mv, shape_trade]
      simp only [mv, hx, Option.elim, trade, ends_join, show cell (shape ρ) x = some e from hc, Option.map_some, Prod.map, comp]
      show join ρ c (Equiv.swap (pos 0) (pos i) (Equiv.swap (pos 0) (pos j) k)) = _
      by_cases k0 : k = pos 0
      · subst k0
        rw [Equiv.swap_apply_left, ← inj.map_swap]; simp [pos, join]
      · have out (j) : k ≠ pos j := by
          cases j using Fin.cases with
          | zero => exact k0
          | succ j => rintro rfl; exact lt_irrefl _ hk
        rw [Equiv.swap_apply_of_ne_of_ne k0 (out j), Equiv.swap_apply_of_ne_of_ne k0 (out i)]
        rcases k with k | k
        · exact (update_of_ne (fun e' => k0 (congrArg inl e')) _ _).symm
        · rfl
    have re (j : Fin m) := resample one (t, j) (fun y c => G (join (update ρ e.1 (some y)) c, z)) fun y c y' =>
      h _ _ _ ⟨fun _ => rfl, fun _ => rfl, fun k hk => by
        rcases k with k | k
        · rfl
        · exact congrArg some (update_of_ne (by rintro rfl; exact lt_irrefl _ hk) _ _)⟩
    have all (c) : ∑ j, G (mv (q z) (trade t j) (mv (q z) (trade t i) (join ρ c)), z) =
        G (join ρ c, z) + ∑ j : Fin m, G (join (update ρ e.1 (some (c (t, j)))) c, z) := by
      simp only [each]
      rw [Equiv.sum_comp (Equiv.swap 0 i) fun j => G (join (update ρ e.1 (join ρ c (pos j))) c, z), Fin.sum_univ_succ]
      exact congrArg (fun u => G (join u c, z) + _) (update_eq_self _ _)
    simp only [all, mul_add, sum_add_distrib, proj_some he]
    congr 1
    simp only [mul_sum (s := (univ : Finset (Fin m)))]
    rw [sum_comm, sum_congr rfl fun j _ => re j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
theorem avg_tst {t : Fin (2 * n)} {G : (Place X n m → Option Y) × B → ℂ} (h : Indep t G) (q : B → Option X) (i) :
    avg m p (tst q t i G) = (cache n p q).rough (1 / (m + 1)) (avg m p G) := by
  funext ⟨ρ, z⟩
  have a := avg_trade one h q i ρ z
  have b := avg_trade one h q i (fl q (ρ, z)).1 z
  have e : ((fl q (ρ, z)).1, z) = (cache n p q).fl (ρ, z) := by
    show _ = fl q (ρ, z)
    unfold fl; cases en q (ρ, z) <;> rfl
  rw [e] at b
  have : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  calc _ = avg m p G (ρ, z) + (m + 1 : ℂ)⁻¹ * ((avg m p G ((cache n p q).fl (ρ, z)) +
          m * (cache n p q).proj (avg m p G) ((cache n p q).fl (ρ, z))) - (avg m p G (ρ, z) + m * (cache n p q).proj (avg m p G) (ρ, z))) := by
        rw [← a, ← b]
        simp only [avg, tst, mv_comm, flip_join, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun c _ => by simp only [mul_add, mul_sum, mul_sub]; congr 1; exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [Flip.rough, Flip.exact, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, comp, smul_eq_mul]
        push_cast; field_simp; ring
theorem sq_avg (hp : ∀ y, 0 ≤ p y) (G : (Place X n m → Option Y) × B → ℂ) : sq (wt₂ p) (avg m p G) ≤ sq (wt₂ p) G := by
  let e (a : ((X ⊕ Fin n → Option Y) × B) × (Fin (2 * n) × Fin m → Y)) : (Place X n m → Option Y) × B := (join a.1.1 a.2, a.1.2)
  have inj : Injective e := fun a b h => Prod.ext (Prod.ext (funext fun k => congrFun (congrArg Prod.fst h) (inl k)) (congrArg (fun u : (Place X n m → Option Y) × B => u.2) h))
    (funext fun k => Option.some.inj (congrFun (congrArg Prod.fst h) (inr k)))
  refine le_trans (b := ∑ a, wt₂ p (e a) * ‖G (e a)‖ ^ 2) ?_ ?_
  · rw [Fintype.sum_prod_type]
    refine sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (jensen (fun c => prod_nonneg fun _ _ => hp _) (mean_one one) _)
      (wt_nonneg hp _)).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by simp [e, wt₂, wt, join, Fintype.prod_sum_type, w₀, mul_assoc]
  · rw [← sum_image (f := fun a => wt₂ p a * ‖G a‖ ^ 2) inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (wt_nonneg hp _) (sq_nonneg _)
end Vrf.Qrom.Samples
