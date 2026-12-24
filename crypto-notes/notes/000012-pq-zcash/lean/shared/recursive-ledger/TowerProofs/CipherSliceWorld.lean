import TowerProofs.BackwardQueryBound
/-! A run on an ideal cipher and the same run in the slice world W (a random function on the slice, a uniform background) are 2 T sqrt(ν) apart. -/
open Finset Classical Function Equiv
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
variable {O H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : ℝ} {q b c : ℕ}
def Near (x y e : ℝ) : Prop := √x ≤ √y + e ∧ √y ≤ √x + e
theorem Near.le {x y e e'} (h : Near x y e) (l : e ≤ e') : Near x y e' := ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩
theorem Near.sum {ι : Type} [Fintype ι] {x y d n : ι → ℝ} {α} (a : 0 ≤ α) (p : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ d i ∧ 0 ≤ n i) (h : ∀ i, Near (x i) (y i) (√(d i) + α * √(n i))) :
    Near (∑ i, x i) (∑ i, y i) (√(∑ i, d i) + α * √(∑ i, n i)) :=
  ⟨(mink3 zero_le_one a (fun i => (p i).2) fun i _ => (h i).1.trans_eq (by ring)).trans_eq (by ring), (mink3 zero_le_one a (fun i => ⟨(p i).1, (p i).2.2⟩) fun i _ => (h i).2.trans_eq (by ring)).trans_eq (by ring)⟩
section bbbv
variable {R Z A B : Type} [Fintype R] [Fintype Z] [Fintype A] [Fintype B] {G : O → Prop}
omit [Fintype Z] in
theorem val0 (w) (t : Pg2 R Z O H) : (∀ φ, 0 ≤ t.val w G φ) ∧ t.val w G 0 = 0 := by
  induction t with
  | ret => exact ⟨fun _ => by unfold Pg2.val; split; exact n20; rfl, by simp [Pg2.val, n2]⟩
  | ask _ _ _ _ ih => exact ⟨fun _ => ih.1 _, by simp only [Pg2.val, map_zero, Pi.zero_apply]; exact ih.2⟩
  | cal _ _ ih => exact ⟨fun _ => sum_nonneg fun _ _ => (ih _ _).1 _, sum_eq_zero fun _ _ => .trans (congrArg _ (funext fun _ => by simp [rp])) (ih _ _).2⟩
  | br _ _ _ ih => exact ⟨fun _ => sum_nonneg fun _ _ => (ih _).1 _, sum_eq_zero fun _ _ => by rw [map_zero, (ih _).2]⟩
theorem val_cal (w) (L) (k : R → Z → Pg2 R Z O H) (φ) : (Pg2.cal L k).val w G φ = ∑ p : R × Z, (k p.1 p.2).val w G (rp (fun r => (r, w false r) = p) (L φ)) := by
  rw [Pg2.val, Fintype.sum_prod_type]; refine sum_congr rfl fun r _ => .symm ((sum_eq_single (w false r) (fun z _ n => .trans (congrArg _ (funext fun u => if_neg ?_)) (val0 w _).2) (by simp)).trans (congrArg _ (funext fun u => ?_)))
  · intro e; cases e; exact n rfl
  · by_cases e : u = r <;> simp [rp, e]
/-- run 1 reads only b; at each point the oracles differ for a share ν of the a -/
theorem bbbv {w1 : B → Bool → R → Z} {w2 : A × B → Bool → R → Z} (d : ∀ β s r, (#{a | w1 β s r ≠ w2 (a, β) s r} : ℝ) ≤ ν * Fintype.card A) {t : Pg2 R Z O H} (o : t.Ok q b c) :
    ∀ (φ : B → R → H) (ψ : A × B → R → H), Near (∑ ω : A × B, t.val (w1 ω.2) G (φ ω.2)) (∑ ω, t.val (w2 ω) G (ψ ω)) (√(∑ ω : A × B, n2 (φ ω.2 - ψ ω)) + 2 * (q + b + c) * √ν * √(∑ ω : A × B, n2 (φ ω.2))) := by
  have st : ∀ {L : (R → H) →ₗ[ℝ] (R → H)}, (∀ φ, n2 (L φ) ≤ n2 φ) → ∀ s (φ : B → R → H) (ψ : A × B → R → H) {x y n : ℝ}, 0 ≤ n → y ≤ ∑ ω : A × B, n2 (L (φ ω.2)) →
      x ≤ ∑ ω : A × B, ∑ r, (‖L (φ ω.2) r - L (ψ ω) r‖ + if w1 ω.2 s r = w2 ω s r then 0 else 2 * ‖L (φ ω.2) r‖) ^ 2 →
      √x + 2 * n * √ν * √y ≤ √(∑ ω : A × B, n2 (φ ω.2 - ψ ω)) + 2 * (n + 1) * √ν * √(∑ ω : A × B, n2 (φ ω.2)) := fun {L} l s φ ψ x y n n0 e f => by
    have m := Real.sqrt_le_sqrt (sum_le_sum (s := univ) fun (ω : A × B) _ => l (φ ω.2))
    rw [← Fintype.sum_prod_type'] at f; replace f := (Real.sqrt_le_sqrt f).trans (mink ..); simp only [Fintype.sum_prod_type (α₁ := A × B)] at f
    have g : ∑ ω : A × B, ∑ r, (if w1 ω.2 s r = w2 ω s r then 0 else 2 * ‖L (φ ω.2) r‖) ^ 2 ≤ 2 ^ 2 * (ν * ∑ ω : A × B, n2 (L (φ ω.2))) := by
      simp only [Fintype.sum_prod_type_right, n2, mul_sum]; refine sum_le_sum fun β _ => ?_
      rw [sum_comm, sum_comm (t := univ (α := R))]; refine sum_le_sum fun r _ => ?_
      simp only [ite_pow, zero_pow two_ne_zero, sum_ite, sum_const, nsmul_eq_mul, mul_zero, zero_add, card_univ]
      nlinarith [mul_le_mul_of_nonneg_right (d β s r) (sq_nonneg ‖L (φ β) r‖)]
    replace g := Real.sqrt_le_sqrt g; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul' _ (sum_nonneg fun _ _ => n20)] at g
    have u := Real.sqrt_le_sqrt (sum_le_sum (s := univ) fun (ω : A × B) _ => (congrArg n2 (map_sub L ..)).symm.trans_le (l (φ ω.2 - ψ ω)))
    have := mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg ν); have := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt e).trans m) (show 0 ≤ n * √ν by positivity)
    exact (add_le_add_left (f.trans (add_le_add u g)) _).trans (by linarith)
  have ak : ∀ {U : R → Z → H →ₗ[ℝ] H}, (∀ r z h, ‖U r z h‖ ≤ ‖h‖) → ∀ r z z' x y, ‖U r z x - U r z' y‖ ^ 2 ≤ (‖x - y‖ + if z = z' then 0 else 2 * ‖x‖) ^ 2 := fun {U} u r z z' x y => pow_le_pow_left₀ (norm_nonneg _) (by
    have := u r z' (x - y); rw [map_sub] at this; split
    · simpa only [‹z = z'›, add_zero]
    · linarith [norm_sub_le_norm_sub_add_norm_sub (U r z x) (U r z' x) (U r z' y), norm_sub_le (U r z x) (U r z' x), u r z x, u r z' x]) 2
  have s0 : ∀ {f : A × B → R → H}, 0 ≤ ∑ ω, n2 (f ω) := sum_nonneg fun _ _ => n20
  induction o with
  | ret =>
    refine fun φ ψ => .sum (by positivity) (fun _ => ⟨(val0 ..).1 _, (val0 ..).1 _, n20, n20⟩) fun ω => .le (e := √(n2 (φ ω.2 - ψ ω))) ?_ (le_add_of_nonneg_right (by positivity))
    unfold Pg2.val; split
    · exact ⟨n2_tri fun _ => norm_le_norm_add_norm_sub' .., n2_tri fun _ => norm_le_norm_add_norm_sub ..⟩
    · exact ⟨by simp, by simp⟩
  | @fw _ _ _ L U _ l u _ ih | @bw _ _ _ L U _ l u _ ih =>
    refine fun φ ψ => (ih (fun β r => U r (w1 β _ r) (L (φ β) r)) fun ω r => U r (w2 ω _ r) (L (ψ ω) r)).le (.trans (st l _ φ ψ (by positivity) (sum_le_sum fun _ _ => n2_le fun _ => u ..) (sum_le_sum fun _ _ => sum_le_sum fun _ _ => ak u ..)) (le_of_eq ?_))
    push_cast; ring
  | @cal _ _ _ L _ l _ ih =>
    intro φ ψ; simp only [val_cal, sum_comm (s := univ (α := A × B)) (t := univ (α := R × Z))]
    refine (Near.sum (by positivity) (fun _ => ⟨sum_nonneg fun _ _ => (val0 ..).1 _, sum_nonneg fun _ _ => (val0 ..).1 _, s0, s0⟩) fun p => ih p.1 p.2 (fun β => rp (fun r => (r, w1 β false r) = p) (L (φ β))) _).le
      ((st l false φ ψ (by positivity) ?_ ?_).trans_eq (by push_cast; ring)) <;> rw [sum_comm] <;> refine sum_le_sum fun ω _ => sum_comm.trans_le (sum_le_sum fun r _ => ?_)
    · simp [rp, apply_ite (‖·‖ ^ 2 : H → ℝ)]
    simp only [Pi.sub_apply, rp]; generalize L (φ ω.2) r = x, L (ψ ω) r = y; split
    · simp [‹_ = _›, ite_sub_ite, apply_ite (‖·‖ ^ 2 : H → ℝ)]
    · refine (sum_le_sum (g := fun p => (if (r, w1 ω.2 false r) = p then ‖x‖ ^ 2 else 0) + if (r, w2 ω false r) = p then ‖y‖ ^ 2 else 0) fun p _ => ?_).trans ?_
      · split_ifs with e f <;> first | exact (‹¬ _› (congrArg (·.2) (e.trans f.symm))).elim | simp
      · simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub x y) 2, norm_nonneg x, norm_nonneg (x - y)]
  | @br _ _ _ j M _ l _ ih =>
    intro φ ψ; simp only [Pg2.val, sum_comm (s := univ (α := A × B)) (t := univ (α := Fin j))]
    refine (Near.sum (by positivity) (fun _ => ⟨sum_nonneg fun _ _ => (val0 ..).1 _, sum_nonneg fun _ _ => (val0 ..).1 _, s0, s0⟩) fun i => ih i (fun β => M i (φ β)) _).le ?_
    simp only [← map_sub]; gcongr ?_ + _ * ?_ <;> exact Real.sqrt_le_sqrt (sum_comm.trans_le (sum_le_sum fun _ _ => l _))
end bbbv
variable {K V : Type} [Fintype K] [Fintype V] [Nonempty V] (S : K × V → Prop) (inv : (K × V → V) → (K → Perm V) → K × V → V)
/-- the cipher and its inverse -/
def wCi (E : K → Perm V) : Bool → K × V → V | false, p => E p.1 p.2 | true, p => (E p.1)⁻¹ p.2
/-- world W: f on the slice, E off it; inv answers backward -/
noncomputable def wW (f : K × V → V) (E : K → Perm V) : Bool → K × V → V | false, p => if S p then f p else E p.1 p.2 | true, p => inv f E p
/-- the ideal cipher, both ways: the cipher and its inverse -/
theorem idealCipher (dens : ∀ k, (#{v | S (k, v)} : ℝ) ≤ ν * Fintype.card V) (i1 : ∀ f E k u, S (k, u) → (∀ u', S (k, u') → f (k, u') = f (k, u) → u' = u) → inv f E (k, f (k, u)) = u)
    (i0 : ∀ f E k y, (∀ u, S (k, u) → f (k, u) ≠ y) → inv f E (k, y) = (E k)⁻¹ y) {t : Pg2 (K × V) V O H} (o : t.Ok q b c) {φ} (h : n2 φ ≤ 1) (G : O → Prop) :
    let PE := (∑ E, t.val (wCi E) G φ) / Fintype.card (K → Perm V); let PW := (∑ x : (K × V → V) × (K → Perm V), t.val (wW S inv x.1 x.2) G φ) / Fintype.card ((K × V → V) × (K → Perm V))
    √PE ≤ √PW + 2 * (q + b + c) * √ν ∧ √PW ≤ √PE + 2 * (q + b + c) * √ν := by
  intro PE PW
  let A := (K × V → V) × (K → Perm V); let F := fun a : A => wW S inv a.1 a.2 false; let Gd := fun (a : A) k x => ∀ u, S (k, u) → a.1 (k, u) = F a (k, x) → u = x
  choose E1 e1 using fun (a : A) k => Perm.exists_extending_pair (f := Subtype.val) (g := fun x : {x // Gd a k x} => F a (k, x)) Subtype.val_injective fun x y e => Subtype.ext (by
    by_cases m : S (k, x); exact y.2 _ m ((if_pos m).symm.trans e)
    by_cases n : S (k, y); exact (x.2 _ n ((if_pos n).symm.trans e.symm)).symm
    exact (a.2 k).injective (((if_neg m).symm.trans e).trans (if_neg n)))
  let mv := fun (σ : K → Perm V) (a : A) => (((fun p => σ p.1 (a.1 p)), σ * a.2) : A)
  have few : ∀ k x, (#{a | ¬ Gd a k x} : ℝ) ≤ ν * Fintype.card A := fun k x => by
    have N : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    refine le_of_mul_le_mul_right (le_trans ?_ ((mul_le_mul_of_nonneg_right (dens k) (Nat.cast_nonneg (Fintype.card A))).trans_eq (mul_right_comm ..))) N
    have : ∀ a, ∃ u, ¬ Gd a k x → S (k, u) ∧ a.1 (k, u) = F a (k, x) ∧ u ≠ x := fun a => by by_cases g : Gd a k x; exact ⟨x, absurd g⟩; simp only [Gd, not_forall] at g; obtain ⟨u, g, i, j⟩ := g; exact ⟨u, fun _ => ⟨g, i, j⟩⟩
    choose u m using this
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← card_univ, ← card_univ, ← card_product, ← card_product]
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun z => (u z.1, update z.1.1 (k, u z.1) z.2, z.1.2)) (fun z i => by simpa using (m _ (by simpa using i)).1) fun z i y j e => ?_)
    have i := m z.1 (by simpa using i); have j := m y.1 (by simpa using j); obtain ⟨e1, e⟩ := Prod.mk.inj e; obtain ⟨e2, e3⟩ := Prod.mk.inj e
    rw [← e1] at e2 j; have r : ∀ p ≠ (k, u z.1), z.1.1 p = y.1.1 p := fun p n => by simpa [n] using congrFun e2 p
    refine Prod.ext (Prod.ext (funext fun p => ?_) e3) (by simpa using congrFun e2 (k, u z.1))
    by_cases n : p = (k, u z.1); swap; exact r p n
    rw [n, i.2.1, j.2.1]; simp only [F, wW, e3, r (k, x) fun e => i.2.2 (congrArg (·.2) e).symm]
  have := bbbv (G := G) (w1 := wCi) (w2 := fun ω : A × _ => let a := mv (ω.2 * (E1 ω.1)⁻¹) ω.1; wW S inv a.1 a.2) (fun E s ⟨k, y⟩ => by
    have f : ∀ a x, Gd a k x → E k x = (E * (E1 a)⁻¹) k (F a (k, x)) := fun a x g => by simp [← e1 a k ⟨x, g⟩]
    refine le_trans (Nat.cast_le.2 (card_le_card fun a m => mf.2 ⟨mem_univ _, fun g => (mf.1 m).2 ?_⟩)) (few k (cond s ((E k)⁻¹ y) y))
    have f := f a _ g; cases s
    · exact f.trans (apply_ite ..)
    generalize (E * (E1 a)⁻¹) = σ at f ⊢; simp only [wCi, cond] at f g ⊢; generalize n : (E k)⁻¹ y = x at f g ⊢; obtain rfl : y = σ k (F a (k, x)) := by rw [← f, ← n]; simp
    by_cases s : S (k, x)
    · have z : F a (k, x) = _ := if_pos s; rw [z]; exact (i1 (mv σ a).1 _ k x s fun u i j => g u i (((σ k).injective j).trans z.symm)).symm
    · have z : F a (k, x) = _ := if_neg s; exact .symm ((i0 (mv σ a).1 _ k (σ k (F a (k, x))) fun u i j => s (g u i ((σ k).injective j) ▸ i)).trans (by simp [mv, z]))) o (fun _ => φ) fun _ => φ
  have N : (0 : ℝ) < Fintype.card A * Fintype.card (K → Perm V) := by exact_mod_cast mul_pos Fintype.card_pos Fintype.card_pos
  have x : ∑ ω : A × (K → Perm V), t.val (wCi ω.2) G φ = PE * (Fintype.card A * Fintype.card (K → Perm V)) := by
    rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, nsmul_eq_mul, PE]; field_simp
  have y : ∑ ω : A × (K → Perm V), t.val (let a := mv (ω.2 * (E1 ω.1)⁻¹) ω.1; wW S inv a.1 a.2) G φ = PW * (Fintype.card A * Fintype.card (K → Perm V)) := by
    refine ((Fintype.sum_prod_type _).trans (sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.mulRight (E1 a)⁻¹) fun σ => t.val (wW S inv (mv σ a).1 (mv σ a).2) G φ)).trans ?_
    rw [sum_comm, sum_congr rfl fun σ _ => (Finite.injective_iff_bijective.1 (LeftInverse.injective (g := mv σ⁻¹) (f := mv σ) fun a => by simp [mv])).sum_comp fun a => t.val (wW S inv a.1 a.2) G φ]
    simp only [sum_const, card_univ, nsmul_eq_mul, PW, A]; field_simp
  rw [x, y] at this
  replace this := this.le (e' := 2 * (q + b + c) * √ν * √(Fintype.card A * Fintype.card (K → Perm V))) (by
    simp only [sub_self, show n2 (0 : K × V → H) = 0 by simp [n2], sum_const, card_univ, nsmul_eq_mul, mul_zero, Real.sqrt_zero, zero_add, Fintype.card_prod A, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right N.le h)) (by positivity))
  simp only [Near, Real.sqrt_mul' _ N.le, ← add_mul] at this
  exact this.imp (le_of_mul_le_mul_right · (Real.sqrt_pos.2 N)) (le_of_mul_le_mul_right · (Real.sqrt_pos.2 N))
#print axioms idealCipher
end TowerProofs
