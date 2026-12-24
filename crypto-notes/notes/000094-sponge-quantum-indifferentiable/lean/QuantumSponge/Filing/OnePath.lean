import QuantumSponge.Filing.Map

/-! # Changing the state of one path

Whatever `write` does at the path `q` can be done to the table beforehand, and `write q` then stores the result as it is. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum Function
variable {Φ Z M Ω X G : Type} {S : Setting Φ Z M Ω X G} [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G]

/-- Overwrites the table's entry for `q`. -/
def put (q : S.paths) (x : S.Table) (o : Option X) : S.Table := (update x.1 q o, x.2)

/-- Applies `R` to the table's entry for `q`. -/
def atPath (q : S.paths) (R : Matrix X (Option X) ℂ) (y : Ket S.Table) : Ket S.Table :=
  fun x => (x.1 q).elim 0 fun w => ∑ o, R w o * y (put q x o)

variable {q : S.paths} {x : S.Table} {o o' : Option X} {p : List M} {w s : X} {y : Ket S.Table}

@[simp] theorem put_put : put q (put q x o) o' = put q x o' := by simp [put]

@[simp] theorem put_apply : (put q x o).1 q = o := by simp [put]

@[simp] theorem put_self : put q x (x.1 q) = x := by simp [put]

theorem put_eq_self : put q x o = x ↔ x.1 q = o := ⟨fun h => by rw [← h, put_apply], fun h => by rw [← h, put_self]⟩

theorem has_put : S.Has (put q x (some w)).1 p ↔ p = q ∨ S.Has x.1 p := by
  by_cases e : p = q
  · rw [e, has_coe]; simp
  · rw [or_iff_right e]
    exact has_congr fun hp => Eq.congr_left (update_of_ne (fun h => e (congrArg Subtype.val h)) _ _)

theorem has_put_of_has (h : S.Has x.1 q) : S.Has (put q x (some w)).1 = S.Has x.1 :=
  funext fun _ => propext (has_put.trans (or_iff_right_of_imp fun e => e ▸ h))

theorem sum_put {R : Type} [AddCommMonoid R] (q : S.paths) (H : S.Table → Option X → R) :
    ∑ x, ∑ o, H (put q x o) (x.1 q) = ∑ x, ∑ o, H x o := by
  simp only [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun U _ => sum_swap_cell q fun σ o => H (σ, U) o

theorem exists_of_atPath_ne_zero {R : Matrix X (Option X) ℂ} (h : atPath q R y x ≠ 0) : ∃ x₀ w, y x₀ ≠ 0 ∧ put q x₀ (some w) = x := by
  cases e : x.1 q with
  | none => simp [atPath, e] at h
  | some w =>
    simp only [atPath, e, Option.elim] at h
    obtain ⟨o, -, ho⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨_, w, right_ne_zero_of_mul ho, by rw [put_put, put_eq_self, e]⟩

theorem mulVec_atPath (A : Matrix S.Ideal S.Table ℂ) (R : Matrix X (Option X) ℂ) :
    A *ᵥ atPath q R y = (of fun k x => ∑ w, A k (put q x (some w)) * R w (x.1 q)) *ᵥ y := by
  funext k
  refine Eq.trans (sum_congr rfl fun x _ => ?_)
    ((sum_put q fun x o => o.elim 0 fun w => A k (put q x o) * R w (x.1 q) * y x).trans (sum_congr rfl fun x _ => ?_))
  · simp only [put_put, put_self, put_apply, atPath]
    cases x.1 q <;> simp only [Option.elim, mul_zero, sum_const_zero, mul_sum, mul_assoc]
  · simp [Fintype.sum_option, sum_mul]

theorem write_eq_sum (same : ∀ w (p' : S.paths), p' ≠ q →
      (Childless (S.Has (put q x (some w)).1) p' ↔ Childless (S.Has x.1) p' ∧ p'.val ≠ p)) (k : S.Ideal) :
    S.write p k x = ∑ w, S.write q k (put q x (some w)) * prepare (Childless (S.Has x.1) q ∧ q.val ≠ p) w (x.1 q) := by
  simp only [write, of_apply, ← mul_prod_erase _ _ (mem_univ q), put_apply, show (q.val ≠ q.val) = False by simp, and_false]
  rw [S.cell_eq_sum _ (id : ¬False), sum_mul, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  have rest : ∏ p' ∈ univ.erase q, S.cell p' (Childless (S.Has (put q x (some w)).1) p' ∧ p'.val ≠ q) (k.1 p', k.2.1 p')
      ((put q x (some w)).1 p') = ∏ p' ∈ univ.erase q, S.cell p' (Childless (S.Has x.1) p' ∧ p'.val ≠ p) (k.1 p', k.2.1 p') (x.1 p') :=
    prod_congr rfl fun p' hp' => by
      have ne := ne_of_mem_erase hp'
      rw [and_iff_left fun e => ne (Subtype.ext e), same w p' ne, show (put q x (some w)).1 p' = x.1 p' from update_of_ne ne _ _]
  rw [rest, show (put q x (some w)).2 = x.2 from rfl]
  ring

theorem normSq_atPath_mean (known : ∀ x, y x ≠ 0 → x.1 q = some s) :
    normSq (atPath q (of fun _ _ => (Fintype.card X : ℂ)⁻¹) y) = 1 / Fintype.card X * normSq y := by
  have single (x o) (ne : o ≠ some s) : y (put q x o) = 0 := by_contra fun hx => ne (put_apply.symm.trans (known _ hx))
  let weight (x : S.Table) (o : Option X) : ℝ := o.elim 0 fun _ => ‖(Fintype.card X : ℂ)⁻¹ * y x‖ ^ 2
  calc _ = ∑ x : S.Table, ∑ o : Option X, weight (put q x o) (x.1 q) := sum_congr rfl fun x _ => by
        unfold atPath weight
        cases x.1 q with
        | none => simp
        | some w =>
          simp only [Option.elim, of_apply]
          rw [Fintype.sum_eq_single (some s) fun o ne => by simp [single x o ne],
            Fintype.sum_eq_single (some s) fun o ne => by simp [single x o ne]]
    _ = ∑ x : S.Table, ∑ o : Option X, weight x o := sum_put q weight
    _ = 1 / Fintype.card X * normSq y := by
        rw [normSq, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have : (Fintype.card X : ℝ) ≠ 0 := by simp
        simp only [weight, Fintype.sum_option, Option.elim, sum_const, card_univ, nsmul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
          zero_add]
        field_simp

/-- At a path whose state is known, the projection takes away only 1/√N. -/
theorem norm_write_sub_le (h : ∀ x, y x ≠ 0 → PrefixClosed (S.Has x.1) ∧ S.stateOf x.1 p = some s) :
    ‖S.write [] *ᵥ y - S.write p *ᵥ y‖₂ ≤ √(1 / Fintype.card X) * ‖y‖₂ := by
  classical
  by_cases hp : p ∈ S.paths
  swap
  · rw [mulVec_congr (A := S.write p) fun x _ k => write_eq_write_nil_of_notMem hp k x, sub_self, norm₂_zero]
    positivity
  obtain ⟨q, rfl⟩ : ∃ q : S.paths, q.val = p := ⟨⟨p, hp⟩, rfl⟩
  let y' := mask (fun x => Childless (S.Has x.1) q) y
  have known (x) (hx : y' x ≠ 0) : x.1 q = some s := (stateOf_coe q).symm.trans (h x (mask_ne_zero.1 hx).2).2
  have difference : S.write q *ᵥ y - S.write [] *ᵥ y = S.write q *ᵥ atPath q (of fun _ _ => (Fintype.card X : ℂ)⁻¹) y' := by
    rw [mulVec_atPath, ← sub_mulVec]
    refine funext fun k => sum_congr rfl fun x _ => ?_
    by_cases hx : y x = 0
    · simp [y', mask, hx]
    have state := (h x hx).2
    show (S.write q k x - S.write [] k x) * y x = (∑ w, S.write q k (put q x (some w)) * (Fintype.card X : ℂ)⁻¹) * y' x
    rw [write_eq_sum (q := q) (x := x) (p := q) fun w p' ne => by rw [has_put_of_has ⟨s, state⟩, and_iff_left fun e => ne (Subtype.ext e)],
      write_eq_sum (q := q) (x := x) (p := []) fun w p' _ => by rw [has_put_of_has ⟨s, state⟩, and_iff_left (ne_nil_of_mem p'.2)],
      ← sum_sub_distrib, (stateOf_coe q).symm.trans state]
    by_cases leaf : Childless (S.Has x.1) q <;> simp [← mul_sub, prepare, y', mask, leaf, ne_nil_of_mem q.2]
  rw [norm₂_sub_comm, difference]
  refine (norm_write_le fun x hx => ?_).trans (norm₂_le_sqrt_mul ?_)
  · obtain ⟨x₀, w, hx₀, rfl⟩ := exists_of_atPath_ne_zero hx
    obtain ⟨closed, state⟩ := h x₀ (mask_ne_zero.1 hx₀).2
    rw [Fits, has_put_of_has ⟨s, state⟩]
    exact ⟨closed, s, state⟩
  rw [normSq_atPath_mean known]
  exact mul_le_mul_of_nonneg_left (normSq_mask_le _ _) (by positivity)

end QuantumSponge.Setting
