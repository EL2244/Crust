import TowerProofs.SearchMassBound
/-! The mass bound for q quantum queries and c MEASURED calls: the calls add probabilities, sqrt(mass) <= 2 q sqrt(e + 2n) + sqrt(c (e + n)) + terms in (q + c) sqrt(n). -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel
theorem mink {ι} (s : Finset ι) (f g : ι → ℝ) : √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have c := Real.sum_mul_le_sqrt_mul_sqrt s f g
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]; linarith
theorem mink3 {ι} {s : Finset ι} {t r c a : ι → ℝ} {β α : ℝ} (b0 : 0 ≤ β) (a0 : 0 ≤ α) (p : ∀ i, 0 ≤ r i ∧ 0 ≤ c i ∧ 0 ≤ a i) (h : ∀ i ∈ s, √(t i) ≤ √(r i) + β * √(c i) + α * √(a i)) :
    √(∑ i ∈ s, t i) ≤ √(∑ i ∈ s, r i) + β * √(∑ i ∈ s, c i) + α * √(∑ i ∈ s, a i) := by
  refine (Real.sqrt_le_sqrt (sum_le_sum fun i m => (Real.sqrt_le_iff.1 (h i m)).2)).trans ((mink ..).trans (add_le_add ((mink ..).trans_eq ?_) (le_of_eq ?_))) <;>
    simp only [mul_pow, Real.sq_sqrt (p _).1, Real.sq_sqrt (p _).2.1, Real.sq_sqrt (p _).2.2, ← mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq b0, Real.sqrt_sq a0]
theorem rt {x y k β : ℝ} (b0 : 0 ≤ β) (y0 : 0 ≤ y) (h : x ≤ k * y) (l : k ≤ β ^ 2) : √x ≤ β * √y :=
  (Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right l y0))).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq b0])
variable {X Y H : Type} [Fintype X] [Fintype Y] [Nonempty Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section cell
variable {p b g : Option Y → Prop} {φ u : Option Y → H} {α β E κ : ℝ}
noncomputable def rp {A B : Type} [Zero B] (p : A → Prop) (φ : A → B) : A → B := fun c => if p c then φ c else 0
omit [Nonempty Y] [InnerProductSpace ℝ H]
theorem nsq_rp : nsq (rp p φ) = ∑ c with p c, ‖φ c‖ ^ 2 := by rw [sum_filter]; exact sum_congr rfl fun c _ => by by_cases u : p c <;> simp [rp, u]
theorem rp_le : nsq (rp p φ) ≤ nsq φ := nsq_rp.trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
theorem tri {x : Option Y → H} (e : ∀ c, x c = φ c + u c) : √(nsq x) ≤ √(nsq φ) + √(nsq u) :=
  (Real.sqrt_le_sqrt (sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (e c ▸ norm_add_le _ _) 2)).trans (mink univ (‖φ ·‖) (‖u ·‖))
/-- a part u that lives on b is carried by W; what leaves b is charged -/
theorem carry {W} (B : Block κ W) (pb : ∀ c, b c → p c) (s : ∀ c, ¬ b c → u c = 0) (b0 : 0 ≤ β) (l : κ * ((flips b : ℝ) / Fintype.card Y) ≤ β ^ 2) : √(nsq (rp p (W φ) - rp b (W u))) ≤ √(nsq (φ - u)) + β * √(nsq u) := by
  have e := B.add (φ - u) u; rw [sub_add_cancel] at e
  refine (tri (φ := rp p (W (φ - u))) (u := rp p (rp (¬ b ·) (W u))) fun c => ?_).trans (add_le_add (Real.sqrt_le_sqrt (rp_le.trans (B.contr _))) (rt b0 (nsq_nonneg _) (rp_le.trans (nsq_rp.trans_le (B.flip _ u s))) ?_))
  · have := pb c; by_cases x : b c <;> by_cases y : p c <;> simp_all [rp]
  · simpa only [flips, not_iff_not] using l
variable [Nonempty Y] [InnerProductSpace ℝ H]
theorem zb (o : Cop φ none = 0) (k : ¬ p none) : ∑ c with p c, ‖v Y c • m φ‖ ^ 2 ≤ (flips p : ℝ) / Fintype.card Y * nsq φ := by
  have a1 : ‖m φ‖ ^ 2 ≤ nsq φ := by
    rw [show m φ = -φ none from eq_neg_of_add_eq_zero_right (by simpa [Cop, v] using o), norm_neg]; exact single_le_sum (f := fun c => ‖φ c‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [← v_sum_flips, show (univ.filter fun c => ¬ (p c ↔ p none)) = univ.filter p by ext c; simp [k], sum_mul]
  exact sum_le_sum fun c _ => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; gcongr
theorem block_cop : Block 2 (Cop (Y := Y) (H := H)) := ⟨Cop_add, fun φ => (nsq_Cop φ).le, fun p φ h => by
  rw [sum_congr rfl fun c i => show ‖Cop φ c‖ ^ 2 = v Y c ^ 2 * ‖m φ‖ ^ 2 by simp [Cop, h c (mf.1 i).2, norm_smul, mul_pow], ← sum_mul, ← v_sum_flips]
  by_cases k : p none
  · rw [mul_assoc]; exact mul_le_mul ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans_eq v_sq) (m_sq_le φ _ fun c i => h c (by simpa [k] using i)) (sq_nonneg _) zero_le_two
  · rw [show (univ.filter fun c => ¬ (p c ↔ p none)) = univ.filter p by ext c; simp [k], mul_comm 2, mul_assoc]; exact mul_le_mul_of_nonneg_left (m_sq_le_two φ) (by positivity)⟩
omit [Nonempty Y] [InnerProductSpace ℝ H] in
theorem block_diag (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖) : Block 0 (Uop U) :=
  ⟨fun _ _ => funext fun c => map_add _ _ _, nsq_Uop U hU, fun p φ h => (sum_eq_zero fun c i => by simp [Uop, h c (mf.1 i).2]).trans_le (by simp)⟩
/-- what one step does to a cell: u' = the part that is kept on G -/
def One (p G : Option Y → Prop) (φ u x : Option Y → H) (E β α : ℝ) : Prop := ∃ u', (∀ c, ¬ G c → u' c = 0) ∧ nsq u' ≤ nsq u + E * nsq φ ∧ √(nsq (rp p x - u')) ≤ √(nsq (rp p φ - u)) + β * √(nsq u) + α * √(nsq φ)
variable (o : Cop φ none = 0) (pb : ∀ c, b c → p c) (s : ∀ c, ¬ b c → u c = 0) (b0 : 0 ≤ β) (a0 : 0 ≤ α) (l : 8 * ((flips b : ℝ) / Fintype.card Y) ≤ β ^ 2)
include o pb s b0 a0 l
theorem one_q (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖) (k : (if p none then 8 else 4) * ((flips p : ℝ) / Fintype.card Y) ≤ α ^ 2) : One p b φ u (query U φ) 0 β α := by
  have B := block_query U hU
  by_cases n : p none
  · refine ⟨rp b (query U u), fun c h => if_neg h, by simpa using rp_le.trans (B.contr _), (tri (u := rp p (query U (rp (¬ p ·) φ))) fun c => ?_).trans (add_le_add (carry B pb s b0 l)
      (rt a0 (nsq_nonneg _) (nsq_rp.trans_le ((B.flip p _ fun c h => if_neg (not_not.2 h)).trans (mul_le_mul_of_nonneg_left rp_le (by positivity)))) (by rwa [if_pos n] at k)))⟩
    have := congrFun (B.add (rp p φ) (rp (¬ p ·) φ)) c
    rw [show rp p φ + rp (¬ p ·) φ = φ from funext fun c => by by_cases u : p c <;> simp [rp, u]] at this
    simp only [rp, Pi.sub_apply, Pi.add_apply] at this ⊢; rw [this]; split_ifs <;> abel
  have a2 := zb (φ := Cop (Uop U (Cop φ))) (p := p) (by rw [Cop_Cop, Uop, o, map_zero]) n
  have z : m (Cop (Uop U (Cop φ))) = -m (Uop U (Cop φ)) := by have := congrFun (Cop_Cop (Uop U (Cop φ))) none; rw [Cop, Cop] at this; exact eq_neg_of_add_eq_zero_right (by simpa [v, add_assoc] using this)
  rw [z, nsq_Cop] at a2; replace a2 := a2.trans (mul_le_mul_of_nonneg_left ((nsq_Uop U hU _).trans_eq (nsq_Cop φ)) (by positivity))
  refine ⟨rp b (Uop U u), fun c h => if_neg h, by simpa using rp_le.trans (nsq_Uop U hU _), (tri (u := rp p fun c => -U c (v Y c • m φ) + v Y c • -m (Uop U (Cop φ))) fun c => ?_).trans (add_le_add (carry (block_diag U hU) pb s b0 (by simp; positivity))
    (rt a0 (nsq_nonneg _) (nsq_rp.trans_le ((sum_le_sum fun c _ => (add_sq_le _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_neg _).trans_le (hU c _)) 2) zero_le_two) _)).trans ?_)) k))⟩
  · simp only [rp, Pi.sub_apply, query, Cop, Uop, map_sub, smul_neg]; split_ifs <;> abel
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, if_neg n]; linarith [zb o n]
theorem one_c (gp : ∀ c, g c → p c ∧ ¬ b c) (E0 : 0 ≤ E) (k : if p none then 2 * ((flips p : ℝ) / Fintype.card Y) ≤ α ^ 2 else (flips p : ℝ) / Fintype.card Y ≤ E ∧ (flips fun c => p c ∧ ¬ g c : ℝ) / Fintype.card Y ≤ α ^ 2) :
    One p (fun c => b c ∨ g c) φ u (Cop φ) E β α := by
  have B := block_cop (Y := Y) (H := H); have := nsq_nonneg φ
  split_ifs at k with n
  · refine ⟨rp b (Cop u), fun c h => if_neg fun x => h (.inl x), (rp_le.trans (B.contr _)).trans (le_add_of_nonneg_right (by positivity)), (tri (u := rp p (Cop (rp (¬ p ·) φ))) fun c => ?_).trans (add_le_add (carry B pb s b0 (le_trans (by gcongr; norm_num) l))
      (rt a0 (nsq_nonneg _) (nsq_rp.trans_le ((B.flip p _ fun c h => if_neg (not_not.2 h)).trans (mul_le_mul_of_nonneg_left rp_le (by positivity)))) k))⟩
    have := congrFun (B.add (rp p φ) (rp (¬ p ·) φ)) c
    rw [show rp p φ + rp (¬ p ·) φ = φ from funext fun c => by by_cases u : p c <;> simp [rp, u]] at this
    simp only [rp, Pi.sub_apply, Pi.add_apply] at this ⊢; rw [this]; split_ifs <;> abel
  refine ⟨fun c => if g c then -(v Y c • m φ) else u c, fun c h => (if_neg fun x => h (.inr x)).trans (s c fun x => h (.inl x)), le_trans ?_ (add_le_add_right ((zb o n).trans (mul_le_mul_of_nonneg_right k.1 this)) _),
    (tri (φ := rp p φ - u) (u := rp (fun c => p c ∧ ¬ g c) fun c => -(v Y c • m φ)) fun c => ?_).trans (add_le_add (le_add_of_nonneg_right (by positivity)) (rt a0 this (nsq_rp.trans_le ?_) k.2))⟩
  · rw [nsq, nsq, sum_filter, ← sum_add_distrib]; refine sum_le_sum fun c _ => ?_
    by_cases x : g c
    · rw [if_pos x, if_pos (gp c x).1, norm_neg]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [if_neg x]; exact le_add_of_nonneg_right (by positivity)
  · have := gp c; have := s c; by_cases x : g c <;> by_cases y : p c <;> simp_all [rp, Cop]; abel
  · simpa only [norm_neg] using zb (p := fun c => p c ∧ ¬ g c) o fun x => n x.1
end cell
abbrev DB (X Y : Type) := X → Option Y
noncomputable def nm (Ψ : HashProofs.CompressedOracleModel.St X Y H) : ℝ := mass (fun _ => True) Ψ
section
omit [Nonempty Y] [InnerProductSpace ℝ H]
variable {Ψ C : HashProofs.CompressedOracleModel.St X Y H} {P : DB X Y → Prop}
theorem nm_eq : nm Ψ = ∑ z : DB X Y × X, ‖Ψ z.1 z.2‖ ^ 2 := by rw [nm, mass, filter_true, Fintype.sum_prod_type]
theorem nm0 : 0 ≤ nm Ψ := by rw [nm_eq]; positivity
theorem nm_blk : nm Ψ = ∑ z : X × DB X Y with (z.2 z.1).isNone, nsq fun c => Ψ (update z.2 z.1 c) z.1 := by
  rw [nm, mass_blocks, sum_filter, Fintype.sum_prod_type]; exact sum_congr rfl fun x _ => by rw [sum_filter]; simp only [filter_true, nsq]
theorem nm_rp : nm (rp P Ψ) = mass P Ψ := by
  simp only [nm, mass, filter_true, sum_filter]; exact sum_congr rfl fun D _ => by by_cases u : P D <;> simp [rp, u]
theorem nm_tri {Φ : HashProofs.CompressedOracleModel.St X Y H} (e : ∀ D x, ‖Φ D x‖ ≤ ‖Ψ D x‖ + ‖C D x‖) : √(nm Φ) ≤ √(nm Ψ) + √(nm C) := by
  simp only [nm_eq]; exact (Real.sqrt_le_sqrt (sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (e _ _) 2)).trans (mink univ (fun z : DB X Y × X => ‖Ψ z.1 z.2‖) fun z => ‖C z.1 z.2‖)
theorem glob {V : X → (Option Y → H) → Option Y → H} {G : DB X Y → X → Prop} {E β α : ℝ} {t : ℕ} (b0 : 0 ≤ β) (a0 : 0 ≤ α) (v0 : ∀ x, V x 0 = 0) (z : ∀ D, t < size D → Ψ D = 0 ∧ C D = 0)
    (h : ∀ D x, D x = none → size D ≤ t → One (fun c => P (update D x c)) (fun c => G (update D x c) x) (fun c => Ψ (update D x c) x) (fun c => C (update D x c) x) (V x fun c => Ψ (update D x c) x) E β α) :
    ∃ C' : HashProofs.CompressedOracleModel.St X Y H, (∀ D x, ¬ G D x → C' D x = 0) ∧ (∀ D, t + 1 < size D → C' D = 0) ∧ nm C' ≤ nm C + E * nm Ψ ∧ √(nm (rp P (lift (fun _ => V) Ψ) - C')) ≤ √(nm (rp P Ψ - C)) + β * √(nm C) + α * √(nm Ψ) := by
  have k : ∀ D x, D x = none → One (fun c => P (update D x c)) (fun c => size D ≤ t ∧ G (update D x c) x) (fun c => Ψ (update D x c) x) (fun c => C (update D x c) x) (V x fun c => Ψ (update D x c) x) E β α := fun D x d => by
    by_cases l : size D ≤ t; simpa only [l, true_and] using h D x d l
    have y := fun c => z (update D x c) ((not_le.1 l).trans_le (by have := size_erase_le D x c; rwa [← d, update_eq_self] at this))
    refine ⟨0, fun _ _ => rfl, ?_⟩; rw [show (fun c => Ψ (update D x c) x) = 0 from funext fun c => congrFun (y c).1 x, show (fun c => C (update D x c) x) = 0 from funext fun c => congrFun (y c).2 x, v0]; simp [nsq, rp]
  choose! u k using k
  have e : ∀ D x, ¬ (size (update D x none) ≤ t ∧ G D x) → lift (fun D x _ => u D x) Ψ D x = 0 := fun D x n => (k _ x (update_self ..)).1 _ (by simpa using n)
  refine ⟨lift (fun D x _ => u D x) Ψ, fun D x n => e D x fun y => n y.2, fun D l => funext fun x => e D x fun y => by have := size_le_erase D x; omega, ?_, ?_⟩ <;> simp only [nm_blk]
  · rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun y m => by simp only [lift_update _ Ψ _ _ (mf.1 m).2]; exact (k _ _ (by simpa using (mf.1 m).2)).2.1
  refine mink3 b0 a0 (fun _ => ⟨nsq_nonneg _, nsq_nonneg _, nsq_nonneg _⟩) fun y m => ?_
  convert (k y.2 y.1 (by simpa using (mf.1 m).2)).2.2 using 5 <;> simp only [rp, Pi.sub_apply, ite_apply, Pi.zero_apply, lift_update _ Ψ _ _ (mf.1 m).2, funext_iff, implies_true]
/-- the part with register x and value y in cell x -/
noncomputable def cut (g : X × Y) (Ψ : HashProofs.CompressedOracleModel.St X Y H) : HashProofs.CompressedOracleModel.St X Y H := fun D x => if x = g.1 ∧ D x = some g.2 then Ψ D x else 0
theorem cut_le : ∑ g, nm (cut g Ψ) ≤ nm Ψ := by
  simp only [nm_eq]; rw [sum_comm]; refine sum_le_sum fun z _ => ?_
  cases d : z.1 z.2 with
  | none => simp [cut, d]
  | some y => rw [sum_eq_single (z.2, y) (fun g _ n => by rw [cut, if_neg fun e => n (Prod.ext e.1.symm (Option.some.inj (e.2.symm.trans d)))]; simp) (by simp)]; simp [cut, d]
end
theorem recomp (g : X × Y) (Ψ : HashProofs.CompressedOracleModel.St X Y H) : nm (lift (fun _ _ => Cop) (cut g Ψ) - cut g Ψ) ≤ 2 * (1 / Fintype.card Y) * nm (cut g Ψ) := by
  simp only [nm_blk]; rw [mul_sum]; refine sum_le_sum fun z i => ?_
  have := m_sq_le (fun c => cut g Ψ (update z.2 z.1 c) z.1) {some g.2} fun c n => if_neg fun e => n (by simpa using e.2)
  rw [sum_singleton, v_some_sq, ← one_div] at this
  simp only [Pi.sub_apply, lift_update _ _ _ _ (mf.1 i).2, Cop, sub_sub_cancel_left]
  rw [nsq]; simp only [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← sum_mul, v_sq]; linarith
/-- a measured call: after A the register is found to hold x, the oracle to hold y there -/
noncomputable def meas (A : (X → H) →ₗ[ℝ] (X → H)) (g : X × Y) : Step X Y H := ⟨A, fun x c => if x = g.1 ∧ c = some g.2 then .id else 0⟩
omit [Nonempty Y] in
theorem meas_eq {φ : X → H} {A l} (g : X × Y) : runC φ (meas A g :: l) = lift (fun _ _ => Cop) (cut g (lift (fun _ _ => Cop) fun D => A (runC φ l D))) := funext₂ fun D x => by
  simp only [runC, lift, query]; congr 1; funext c; simp only [Uop, meas, cut, lift, update_self, update_idem]; split_ifs <;> rfl
theorem meas_le {φ : X → H} {A : (X → H) →ₗ[ℝ] (X → H)} {l} (a : ∀ φ, ∑ x, ‖A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) : ∑ g : X × Y, nm (runC φ (meas A g :: l)) ≤ nm (runC φ l) :=
  (sum_le_sum fun g _ => (congrArg nm (meas_eq g)).trans_le (lift_contr (fun _ _ => block_cop) _)).trans (cut_le.trans ((lift_contr (fun _ _ => block_cop) _).trans (sum_le_sum fun _ _ => a _)))
theorem big {T w w0 : ℕ} (N : 2 ^ 259 ≤ Fintype.card Y) (u : 1 ≤ w) : 8 * ((T : ℝ) / Fintype.card Y) ≤ (w0 + w * T) * (1 / 2 ^ 256) := by
  have a : (2 ^ 3 * 2 ^ 256 : ℝ) ≤ Fintype.card Y := by rw [← pow_add]; exact_mod_cast N
  have b : (T : ℝ) ≤ w0 + w * T := by exact_mod_cast (Nat.le_mul_of_pos_left T u).trans (Nat.le_add_left ..)
  exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) b (by positivity) a) (by norm_num)).trans_eq (by ring)
/-- a step that does not touch the oracle -/
def idle (A : (X → H) →ₗ[ℝ] (X → H)) : Step X Y H := ⟨A, fun _ _ => .id⟩
theorem idle_eq {φ : X → H} {A l} : runC (Y := Y) φ (idle A :: l) = fun D => A (runC φ l D) := funext₂ fun D x => (congrFun (Cop_Cop fun c => A (runC φ l (update D x c)) x) (D x)).trans (by rw [update_eq_self])
omit [Nonempty Y] in
theorem br_le {j} {M : Fin j → (X → H) →ₗ[ℝ] (X → H)} (a : ∀ φ, ∑ o, ∑ x, ‖M o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (Ψ : HashProofs.CompressedOracleModel.St X Y H) : ∑ o, nm (fun D => M o (Ψ D)) ≤ nm Ψ := by
  simp only [nm, mass]; rw [sum_comm]; exact sum_le_sum fun _ _ => a _
/-- programs that branch on the outcomes of their calls and of their own measurements -/
inductive HP (X Y H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  | ret
  | qry (s : Step X Y H) (k : HP X Y H)
  | cal (A : (X → H) →ₗ[ℝ] (X → H)) (k : X × Y → HP X Y H)
  | br (j : ℕ) (M : Fin j → (X → H) →ₗ[ℝ] (X → H)) (k : Fin j → HP X Y H)
/-- the sum of f over the branches; each branch is a list of steps (runC, runT, view_eq) -/
noncomputable def HP.sum (f : List (Step X Y H) → ℝ) : HP X Y H → List (Step X Y H) → ℝ
  | .ret, l => f l
  | .qry s k, l => k.sum f (s :: l)
  | .cal A k, l => ∑ g, (k g).sum f (meas A g :: l)
  | .br _ M k, l => ∑ o, (k o).sum f (idle (M o) :: l)
/-- contractions; at most q queries and c calls on every branch -/
inductive HP.Ok : ℕ → ℕ → HP X Y H → Prop
  | ret {q c} : Ok q c .ret
  | qry {q c s k} : (∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → (∀ x c h, ‖s.U x c h‖ ≤ ‖h‖) → Ok q c k → Ok (q + 1) c (.qry s k)
  | cal {q c A k} : (∀ φ, ∑ x, ‖A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → (∀ g, Ok q c (k g)) → Ok q (c + 1) (.cal A k)
  | br {q c j M k} : (∀ φ, ∑ o, ∑ x, ‖M o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → (∀ o, Ok q c (k o)) → Ok q c (.br j M k)
/-- P holds if an entry is bad; off a share n of named values, a new entry makes P only by being bad and changes the badness of no old entry -/
def Hyb (P : DB X Y → Prop) (Bd : DB X Y → X × Y → Prop) (T : ℕ) (n : ℝ) : Prop := (∀ D g, D g.1 = some g.2 → Bd D g → P D) ∧ ∀ D x, D x = none → size D < T → ∃ L : Finset Y, (#L : ℝ) ≤ n * Fintype.card Y ∧
  ∀ y ∉ L, (P (update D x (some y)) → P D ∨ Bd (update D x (some y)) (x, y)) ∧ ∀ g, D g.1 = some g.2 → (Bd (update D x (some y)) g ↔ Bd D g)
variable {P : DB X Y → Prop} {Bd : DB X Y → X × Y → Prop} {T : ℕ} {e n : ℝ}
def BH (Bd : DB X Y → X × Y → Prop) (h : List (X × Y)) (D : DB X Y) : Prop := ∃ g ∈ h, D g.1 = some g.2 ∧ Bd D g
theorem Hyb.fl (k : Hyb P Bd T n) {h : List (X × Y)} (l : h.length ≤ T) {D x} (d : D x = none) (s : size D < T) : (flips fun c => BH Bd h (update D x c) : ℝ) / Fintype.card Y ≤ n + T / Fintype.card Y ∧
    (¬ P D → (flips fun c => P (update D x c) ∧ ¬ (BH Bd ((update D x c x).toList.map (x, ·)) (update D x c) ∧ ¬ BH Bd h (update D x c)) : ℝ) / Fintype.card Y ≤ n + T / Fintype.card Y) := by
  obtain ⟨L, a, b⟩ := k.2 D x d s
  have u : update D x none = D := d ▸ update_eq_self x D
  have N : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have w : ∀ p : Option Y → Prop, (∀ y ∉ L, (x, y) ∉ h → (p (some y) ↔ p none)) → (flips p : ℝ) / Fintype.card Y ≤ n + T / Fintype.card Y := fun p z => by
    rw [div_le_iff₀ N, add_mul, div_mul_cancel₀ _ N.ne']
    refine le_trans ?_ (add_le_add a (Nat.cast_le.2 ((card_image_le (f := Prod.snd) (s := h.toFinset)).trans ((List.toFinset_card_le h).trans l))))
    rw [← Nat.cast_add, flips]; exact Nat.cast_le.2 ((card_le_card fun y m => by_contra fun c => absurd (z y (fun i => c (mem_union_left _ i)) fun i => c (mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.2 i)))) (mf.1 m).2).trans (card_union_le _ _))
  have st : ∀ y ∉ L, (x, y) ∉ h → (BH Bd h (update D x (some y)) ↔ BH Bd h D) := fun y i j => exists_congr fun g => and_congr_right fun m => by
    by_cases c : g.1 = x
    · exact iff_of_false (fun z => j (by have := z.1; rw [c, update_self] at this; cases this; exact c ▸ m)) fun z => by simp [c, d] at z
    · rw [update_of_ne c]; exact and_congr_right ((b y i).2 g)
  exact ⟨w _ fun y i j => by rw [u]; exact st y i j, fun r => w _ fun y i j => iff_of_false (fun z => z.2 ⟨⟨(x, y), by simp, update_self .., ((b y i).1 z.1).resolve_left r⟩, fun v => have ⟨g, _, v⟩ := (st y i j).1 v; r (k.1 D g v.1 v.2)⟩) fun z => r (u ▸ z.1)⟩
theorem valid (φ : X → H) (l : List (Step X Y H)) (A : (X → H) →ₗ[ℝ] (X → H)) (D x) : Cop (fun c => A (runC φ l (update D x c)) x) none = 0 := by
  have := congrFun (Call_adv [x] A (runC φ l) x) (update D x none)
  rw [show (fun x' => Call [x] (fun D => runC φ l D x') (update D x none)) = 0 from funext fun x' => orth φ x l x' _ (update_self ..), map_zero] at this
  simpa [Call, Cz] using this
theorem hyb_ind (e0 : 0 ≤ e) (n0 : 0 ≤ n) (i : InstEntry P T e n) (k : Hyb P Bd T n) (φ : X → H) {ν α : ℝ} (v0 : 0 ≤ ν) (a0 : 0 ≤ α) (hν : 2 * (n + T / Fintype.card Y) ≤ ν ^ 2) (hα : 4 * (e + 2 * n) ≤ α ^ 2) {q c t} (o : HP.Ok q c t) :
    ∀ l τ (h : List (X × Y)) (C : HashProofs.CompressedOracleModel.St X Y H), τ + q + c ≤ T → h.length ≤ τ → (∀ D, τ < size D → runC φ l D = 0 ∧ C D = 0) → (∀ D x, ¬ BH Bd h D → C D x = 0) →
    √(t.sum (fun l => mass P (runC φ l)) l) ≤ √(nm (rp P (runC φ l) - C)) + (1 + (q + c) * (2 * ν)) * √(nm C + c * (e + n) * nm (runC φ l)) + (q * α + c * (2 * ν)) * √(nm (runC φ l)) := by
  have ad : ∀ {A : (X → H) →ₗ[ℝ] (X → H)}, (∀ φ, ∑ x, ‖A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → ∀ Ψ C : HashProofs.CompressedOracleModel.St X Y H, nm (fun D => A (Ψ D)) ≤ nm Ψ ∧ nm (rp P (fun D => A (Ψ D)) - fun D => A (C D)) ≤ nm (rp P Ψ - C) := fun {A} a Ψ C =>
    ⟨sum_le_sum fun D _ => a _, sum_le_sum fun D _ => le_trans (le_of_eq (by by_cases u : P D <;> simp [rp, u])) (a _)⟩
  have pb : ∀ h D, BH Bd h D → P D := fun _ D ⟨g, _, v⟩ => k.1 D g v.1 v.2
  have T0 : (0 : ℝ) ≤ T / Fintype.card Y := by positivity
  induction o with
  | @ret q c =>
    intro l _ h C _ _ _ _; have := nm0 (Ψ := runC φ l)
    rw [HP.sum, ← nm_rp]; refine (nm_tri (Ψ := rp P (runC φ l) - C) (C := C) fun D x => norm_le_norm_sub_add _ _).trans (le_add_of_le_of_nonneg (add_le_add_right ?_ _) (by positivity))
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  | @qry q c s t a u _ ih =>
    intro l τ h C r j z w
    have B := fun x => block_query (fun c => (s.U x c).toAddMonoidHom) (u x)
    obtain ⟨C', w', z', b1, b2⟩ := glob (P := P) (t := τ) (Ψ := fun D => s.A (runC φ l D)) (C := fun D => s.A (C D)) (G := fun D _ => BH Bd h D) (β := 2 * ν) (by positivity) a0 (fun x => (B x).zero) (fun D y => by simp [z D y]) fun D x d y =>
      one_q (valid φ l _ D x) (fun _ => pb _ _) (fun c b => by rw [show C _ = 0 from funext fun x => w _ x b]; simp) (by positivity) a0 (by linarith [(k.fl (h := h) (by omega) d (by omega)).1]) _ (u x) (by
        have := i D x d (by omega); rw [show update D x none = D from d ▸ update_eq_self x D]; split_ifs at this ⊢ <;> linarith)
    have m1 : nm (runC φ (s :: l)) ≤ nm (runC φ l) := (lift_contr (fun _ => B) _).trans (ad a _ C).1
    replace b1 : nm C' ≤ nm C := by linarith [(ad a C C).1]
    refine (ih (s :: l) (τ + 1) h C' (by omega) (by omega) (fun D y => ⟨lift_supp (fun _ => B) _ _ (fun D y => by simp [z D y]) D y, z' D y⟩) w').trans ?_
    have c1 := Real.sqrt_le_sqrt m1; have c2 := Real.sqrt_le_sqrt (ad a (runC φ l) C).1; have c3 := Real.sqrt_le_sqrt (ad a (runC φ l) C).2; have := nm0 (Ψ := runC φ l)
    have c4 : √(nm fun D => s.A (C D)) ≤ √(nm C + c * (e + n) * nm (runC φ l)) := Real.sqrt_le_sqrt ((ad a C C).1.trans (le_add_of_nonneg_right (by positivity)))
    have c5 : √(nm C' + c * (e + n) * nm (runC φ (s :: l))) ≤ √(nm C + c * (e + n) * nm (runC φ l)) := by gcongr
    refine (add_le_add_three (b2.trans (add_le_add_three c3 (mul_le_mul_of_nonneg_left c4 (by positivity)) (mul_le_mul_of_nonneg_left c2 a0))) (mul_le_mul_of_nonneg_left c5 (by positivity)) (mul_le_mul_of_nonneg_left c1 (by positivity))).trans_eq ?_
    push_cast; ring
  | @cal q c A t a _ ih =>
    intro l τ h C r j z w
    have B := block_cop (Y := Y) (H := H)
    obtain ⟨C', w', z', b1, b2⟩ := glob (P := P) (t := τ) (V := fun _ => Cop) (Ψ := fun D => A (runC φ l D)) (C := fun D => A (C D)) (G := fun D x => BH Bd h D ∨ BH Bd ((D x).toList.map (x, ·)) D ∧ ¬ BH Bd h D) (E := e + n) (β := 2 * ν) (by positivity) v0 (fun _ => B.zero) (fun D y => by simp [z D y]) fun D x d y =>
      have f := k.fl (h := h) (by omega) d (by omega)
      one_c (valid φ l _ D x) (fun _ => pb _ _) (fun c b => by rw [show C _ = 0 from funext fun x => w _ x b]; simp) (by positivity) v0 (by linarith [f.1]) (fun _ b => ⟨pb _ _ b.1, b.2⟩) (by positivity) (by
        have := i D x d (by omega); rw [show update D x none = D from d ▸ update_eq_self x D]; split_ifs at this ⊢ with p; exacts [by linarith, ⟨this, by linarith [f.2 p]⟩])
    generalize hS : lift (fun _ _ => Cop) (fun D => A (runC φ l D)) = S at b2
    have m0 : nm S ≤ nm (runC φ l) := hS ▸ (lift_contr (fun _ _ => B) _).trans (ad a _ C).1
    have ru : ∀ g, runC φ (meas A g :: l) = lift (fun _ _ => Cop) (cut g S) := hS ▸ meas_eq; have m1 := meas_le (φ := φ) (l := l) a
    have := nm0 (Ψ := runC φ l)
    refine (mink3 (by positivity) (by positivity) (fun g => ⟨nm0, add_nonneg nm0 (mul_nonneg (by positivity) nm0), nm0⟩) fun g _ => ih g (meas A g :: l) (τ + 1) (g :: h) (cut g C') (by omega) (by simpa using j)
      (fun D y => ⟨lift_supp (fun _ x => block_query (fun c => ((meas A g).U x c).toAddMonoidHom) fun c h => by simp only [meas]; split_ifs <;> simp) _ _ (fun D y => by simp [z D y]) D y, funext fun x => by simp [cut, z' D y]⟩) fun D x b => ?_).trans ?_
    · refine ite_eq_right_iff.2 fun y => w' D x fun v => b (v.elim (fun ⟨u, m, v⟩ => ⟨u, .tail _ m, v⟩) fun ⟨⟨u, m, v⟩, _⟩ => ⟨u, ?_, v⟩)
      rw [y.2, y.1] at m; cases List.mem_singleton.1 m; exact .head _
    have N : 2 * (1 / Fintype.card Y : ℝ) ≤ ν ^ 2 := by
      have : (1 : ℝ) / Fintype.card Y ≤ T / Fintype.card Y := by gcongr; exact_mod_cast (by omega : 1 ≤ T)
      linarith
    have c0 := mink3 (s := univ) (t := fun g => nm (rp P (runC φ (meas A g :: l)) - cut g C')) (r := fun g => nm (cut g (rp P S - C'))) (c := fun g => nm (cut g S)) (a := fun _ => 0) v0 le_rfl (fun _ => ⟨nm0, nm0, le_rfl⟩) fun g _ => by
      rw [zero_mul, add_zero, ru]; refine (nm_tri (Ψ := cut g (rp P S - C')) (C := rp P (lift (fun _ _ => Cop) (cut g S) - cut g S)) fun D x => le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)).trans (add_le_add_right (rt v0 nm0 ((nm_rp.trans_le (HashProofs.CompressedOracleModel.mass_mono _ _)).trans (recomp g S)) N) _)
      simp only [rp, cut, Pi.sub_apply, ite_apply, Pi.zero_apply]; split_ifs <;> abel
    rw [zero_mul, add_zero] at c0
    have c1 := Real.sqrt_le_sqrt m1; have c2 := Real.sqrt_le_sqrt (ad a (runC φ l) C).1; have c3 := Real.sqrt_le_sqrt (ad a (runC φ l) C).2
    have c4 : √(nm fun D => A (C D)) ≤ √(nm C + (c + 1 : ℕ) * (e + n) * nm (runC φ l)) := Real.sqrt_le_sqrt ((ad a C C).1.trans (le_add_of_nonneg_right (by positivity)))
    have c5 : √(∑ g, (nm (cut g C') + c * (e + n) * nm (runC φ (meas A g :: l)))) ≤ √(nm C + (c + 1 : ℕ) * (e + n) * nm (runC φ l)) := Real.sqrt_le_sqrt (by
      rw [sum_add_distrib, ← mul_sum]; push_cast
      linarith [cut_le (Ψ := C'), (ad a C C).1, mul_le_mul_of_nonneg_left m1 (show 0 ≤ c * (e + n) by positivity), mul_le_mul_of_nonneg_left (ad a (runC φ l) C).1 (show 0 ≤ e + n by positivity)])
    refine (add_le_add_three (c0.trans (add_le_add ((Real.sqrt_le_sqrt cut_le).trans (b2.trans (add_le_add_three c3 (mul_le_mul_of_nonneg_left c4 (by positivity)) (mul_le_mul_of_nonneg_left c2 v0))))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (cut_le.trans m0)) v0))) (mul_le_mul_of_nonneg_left c5 (by positivity)) (mul_le_mul_of_nonneg_left c1 (by positivity))).trans_eq ?_
    push_cast; ring
  | @br q c _ M t a _ ih =>
    intro l τ h C r j z w; have := nm0 (Ψ := runC φ l)
    refine (mink3 (by positivity) (by positivity) (fun g => ⟨nm0, add_nonneg nm0 (mul_nonneg (by positivity) nm0), nm0⟩) fun o _ => ih o (idle (M o) :: l) τ h (fun D => M o (C D)) r j (fun D y => by simp [idle_eq, z D y])
      fun D x b => by rw [show C D = 0 from funext fun x => w _ x b]; simp).trans ?_
    simp only [idle_eq, sum_add_distrib, ← mul_sum]; gcongr; exacts [le_trans (sum_le_sum fun o _ => le_of_eq (congrArg nm (funext fun D => by by_cases u : P D <;> simp [rp, u]))) (br_le a _), br_le a _, br_le a _, br_le a _]
/-- after any program of q queries and c calls the databases in E have amplitude at most b -/
def QH (q c : ℕ) (E : DB X Y → Prop) (b : ℝ) : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : X → H) (t : HP X Y H), ∑ x, ‖φ x‖ ^ 2 ≤ 1 → t.Ok q c → √(t.sum (fun l => mass E (runC φ l)) []) ≤ b
noncomputable def amp (q c e n : ℝ) : ℝ := 2 * q * √(e + 2 * n) + (1 + 3 * (q + c) * √n) * √(c * (e + n)) + 3 * c * √n
omit [Nonempty Y] in
theorem HP.mono {f g : List (Step X Y H) → ℝ} (h : ∀ l, f l ≤ g l) (t : HP X Y H) : ∀ l, t.sum f l ≤ t.sum g l := by
  induction t with | ret => exact h | qry _ _ ih => exact fun _ => ih _ | cal _ _ ih | br _ _ _ ih => exact fun _ => sum_le_sum fun _ _ => ih _ _
variable {q c : ℕ} {E : DB X Y → Prop}
theorem QH.imp {b} (h : QH q c P b) (g : ∀ D, E D → P D) : QH q c E b := fun H _ _ φ t a o => (Real.sqrt_le_sqrt (t.mono (fun _ => mass_mono g _) _)).trans (h H φ t a o)
theorem nm_init {φ : X → H} (a : ∑ x, ‖φ x‖ ^ 2 ≤ 1) : nm (runC (Y := Y) φ []) ≤ 1 := (reach_runC φ a [] nofun nofun).inv.1
/-- The mass bound with measured calls -/
theorem mass_bound_calls (hP : ¬ P fun _ => none) (e0 : 0 ≤ e) (i : InstEntry P (q + c) e n) (k : Hyb P Bd (q + c) n) (N : 8 * ((q + c : ℕ) / Fintype.card Y) ≤ n) : QH q c P (amp q c e n) := fun H _ _ φ t a o => by
  have n0 : 0 ≤ n := le_trans (by positivity) N
  have := hyb_ind e0 n0 i k φ (ν := 3 / 2 * √n) (α := 2 * √(e + 2 * n)) (by positivity) (by positivity) (by rw [mul_pow, Real.sq_sqrt n0]; linarith) (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith) o [] 0 [] 0
    (by simp) le_rfl (fun D y => ⟨(reach_runC φ a [] nofun nofun).inv.2 D y, rfl⟩) fun _ _ _ => rfl
  rw [sub_zero, nm_rp, show mass P (runC φ []) = 0 from sum_eq_zero fun D m => by simp [runC, show D ≠ fun _ => none from fun e => hP (e ▸ (mf.1 m).2)], show nm (0 : HashProofs.CompressedOracleModel.St X Y H) = 0 by simp [nm_eq], Real.sqrt_zero, zero_add, zero_add] at this
  refine (this.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) (nm_init a))) (by positivity)) (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 (nm_init a))))).trans_eq ?_
  unfold amp; ring
/-- On branches: M l o = an accepting outcome, which occurs only if the oracle holds the k pairs L l o; pairs (outcome, measured database) that are not Good have mass at most b^2 + 2k/N -/
theorem QH.join {b} (h : QH q c E b) {O : Type} [Fintype O] (φ : X → H) (t : HP X Y H) (a : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (o : t.Ok q c) (M : List (Step X Y H) → O → (X → H) →ₗ[ℝ] (X → H)) (hM : ∀ l φ, ∑ o, ∑ x, ‖M l o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2)
    (L : List (Step X Y H) → O → Finset (X × Y)) {k : ℕ} (hk : ∀ l o, #(L l o) ≤ k) (rd : ∀ l o D, ∀ e ∈ L l o, D e.1 ≠ some e.2 → M l o (runT D φ l) = 0) {Good : List (Step X Y H) → O → DB X Y → Prop}
    (g : ∀ l o D, (∀ e ∈ L l o, D e.1 = some e.2) → ¬ E D → Good l o D) : t.sum (fun l => ∑ o, ∑ D with ¬ Good l o D, ∑ x, ‖M l o (runC φ l D) x‖ ^ 2) [] ≤ b ^ 2 + 2 * k / Fintype.card Y := by
  have s : ∀ {f κ}, 0 ≤ κ → ∀ l, t.sum (fun l => f l + κ * nm (runC φ l)) l ≤ t.sum f l + κ * nm (runC φ l) := fun {f κ} κ0 => by
    clear h; induction o with
    | ret => exact fun _ => le_rfl
    | qry a u _ ih => exact fun l => (ih _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ((lift_contr (fun _ x => block_query _ (u x)) _).trans (sum_le_sum fun D _ => a _)) κ0) _)
    | cal a _ ih => exact fun l => (sum_le_sum fun g _ => ih g _).trans (by rw [sum_add_distrib, ← mul_sum]; exact add_le_add_right (mul_le_mul_of_nonneg_left (meas_le a) κ0) _)
    | br a _ ih => exact fun l => (sum_le_sum fun g _ => ih g _).trans (by rw [sum_add_distrib, ← mul_sum]; simp only [idle_eq]; exact add_le_add_right (mul_le_mul_of_nonneg_left (br_le a _) κ0) _)
  refine (t.mono (fun l => ?_) _).trans ((s (f := fun l => mass E (runC φ l)) (κ := 2 * k / Fintype.card Y) (by positivity) _).trans (add_le_add (Real.sqrt_le_iff.1 (h H φ t a o)).2 (mul_le_of_le_one_right (by positivity) (nm_init a))))
  replace hM := hM l; replace hk := hk l; replace rd := rd l; replace g := g l; generalize M l = M at *; generalize L l = L at *; generalize Good l = Good at *
  have tot : ∀ Q : (X → Option Y) → Prop, ∑ o, ∑ D with Q D, ∑ x, ‖M o (runC φ l D) x‖ ^ 2 ≤ mass Q (runC φ l) := fun Q => by
    rw [sum_comm]; exact sum_le_sum fun D _ => hM _
  have one : ∀ o, ∀ e ∈ L o, ∑ D with D e.1 ≠ some e.2, ∑ x, ‖M o (runC φ l D) x‖ ^ 2 ≤ 2 / Fintype.card Y * ∑ D, ∑ x, ‖M o (runC φ l D) x‖ ^ 2 := fun o e i => by
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun D x => ‖M o (runC φ l D) x‖ ^ 2), mul_sum]
    refine sum_le_sum fun x _ => SupQ.mass (by
      refine (if_pos (mem_toList.mpr (mem_univ _))).mp (SupQ.call univ.toList (nodup_toList _) fun D n => ?_)
      rw [Call_adv]; simp only [Call_runC]
      exact (congrFun (map_smul (M o) _ (runT D φ l)) x).trans (by simp [rd o D e i n]))
  have all := tot fun _ => True
  simp only [filter_true] at all
  refine le_trans (sum_le_sum fun o _ => (?_ : _ ≤ ∑ D with E D, ∑ x, ‖M o (runC φ l D) x‖ ^ 2 + 2 * k / Fintype.card Y * ∑ D, ∑ x, ‖M o (runC φ l D) x‖ ^ 2)) ?_
  · refine le_trans ?_ (add_le_add_right ((sum_le_card_nsmul _ _ _ (one o)).trans (by
      rw [nsmul_eq_mul, ← mul_assoc, mul_div_assoc', mul_comm _ 2]; gcongr; exact hk o)) _)
    simp only [sum_filter]
    rw [sum_comm (s := L o), ← sum_add_distrib]
    refine sum_le_sum fun D _ => ?_
    split_ifs with a b b
    · positivity
    · positivity
    · exact le_add_of_nonneg_right (by positivity)
    · obtain ⟨e, i, n⟩ : ∃ e ∈ L o, D e.1 ≠ some e.2 := by by_contra c; push Not at c; exact a (g o D c b)
      rw [zero_add]; exact le_trans (le_of_eq (if_pos n).symm) (single_le_sum (f := fun e : X × Y => if D e.1 ≠ some e.2 then _ else 0) (fun _ _ => by positivity) i)
  · rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (tot E) (mul_le_mul_of_nonneg_left all (by positivity))
theorem hyb_of {σ : Sig X Y} {ok} {f : X → Y → Y} {R Nw L p w w0 v v0} (V : Evt σ R Nw L w w0) (W : σ.Wt p v v0) (hf : ∀ x y, σ.dg (x, f x y) = σ.dg (x, y)) {B : Finset (X × Y) → X × Y → Prop} (b : ∀ D, ∀ e ∈ D, B D e → R D)
    (nw : ∀ D n, Nw D n → B D n) (st : ∀ D n, σ.dg n ∉ L D n.1 → ∀ e ∈ insert n D, B (insert n D) e ↔ B D e) : Hyb (fun D => R (dbF ∅ ok f D)) (fun D g => ok g.1 ∧ B (dbF ∅ ok f D) (g.1, f g.1 g.2)) T ((w0 + w * T) * p) := by
  have m : ∀ D (g : X × Y), D g.1 = some g.2 → ok g.1 → (g.1, f g.1 g.2) ∈ dbF ∅ ok f D := fun D g a o => by unfold dbF; simp [db, a, o]
  refine ⟨fun D g a o => b _ _ (m D g a o.1) o.2, fun D x h s => ⟨univ.filter fun y => σ.dg (x, y) ∈ L (dbF ∅ ok f D) x, ?_, fun y u => ?_⟩⟩
  · have := W.p0
    have z : size (fun x => if ok x then (D x).map (f x) else none) ≤ size D := card_le_card fun a m => by by_cases o : ok a <;> simp_all
    have c : #(dbF ∅ ok f D) ≤ T := by unfold dbF; exact (db_card ∅ _).trans (by rw [card_empty, zero_add]; exact z.trans s.le)
    have l : (#(L (dbF ∅ ok f D) x) : ℝ) ≤ w0 + w * T := by exact_mod_cast (V.card _ x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ c) _)
    exact (Sig.hit_card W.hp x _).trans (by gcongr)
  have u : σ.dg (x, f x y) ∉ L (dbF ∅ ok f D) x := fun k => u (mf.2 ⟨mem_univ _, hf x y ▸ k⟩)
  simp only [dbF_update h]; split_ifs with o; swap; exact ⟨.inl, fun _ _ => .rfl⟩
  exact ⟨fun r => (V.into _ _ u r).imp_right fun z => ⟨o, (st _ _ u _ (mem_insert_self ..)).2 (nw _ _ z)⟩, fun g a => and_congr_right fun o => st _ _ u _ (mem_insert_of_mem (m D g a o))⟩
theorem rb_hyb {σ : Sig X Y} {ok} {f : X → Y → Y} {Bad p w w0} (W : σ.Wt p w w0) (hf : ∀ x y, σ.dg (x, f x y) = σ.dg (x, y)) : ∃ B, Hyb (fun D => σ.Rb Bad (dbF ∅ ok f D)) B T ((w0 + w * T) * p) :=
  ⟨_, hyb_of (Evt.rb W Bad) W hf (fun _ e m b => .inr ⟨e, m, b⟩) (fun _ _ => id) fun _ _ g _ m => by rw [Sig.reach_insert g m]⟩
/-- weight 1, cells without squeezes apart -/
theorem rb_qh {σ : Sig X Y} {Bad} (W : σ.Wt (1 / 2 ^ 256) 1 0) (e0 : 0 ≤ e) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ e * Fintype.card Y) (N : 2 ^ 259 ≤ Fintype.card Y) : QH q c (fun D => σ.Rb Bad (db ∅ D)) (amp q c e ((q + c) / 2 ^ 256)) := by
  have k := (Evt.rb W Bad).inst2 (T := q + c) (ok := fun _ => True) (f := fun _ y => y) W e0 (fun _ _ => rfl) fun D x _ => hB (σ.Reach (· ∈ D) (σ.W x)) x
  obtain ⟨B, h⟩ := rb_hyb (T := q + c) (ok := fun _ => True) (f := fun _ y => y) (Bad := Bad) W fun _ _ => rfl
  have := mass_bound_calls (by unfold dbF; simpa [db] using Sig.not_rb_empty) e0 k h (big N le_rfl)
  unfold dbF at this; simpa [div_eq_mul_inv] using this
#print axioms mass_bound_calls
#print axioms QH.join
end TowerProofs
