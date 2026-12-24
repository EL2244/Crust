import Vrf.Math.Leftover.Statement
/-! # Exact rescaling: the quotient and remainder by `q` run once through all pairs -/
noncomputable section
namespace Vrf.Leftover.Proof
open Classical Common Subgaussian Digest
open scoped ENNReal

theorem unif_map_fst (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (unif (α × β)).map Prod.fst = unif α := ext_mean fun φ => by simp only [mean_map, mean_unif_prod, mean_const]
theorem unif_map_of_equiv {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (e : α ≃ β × γ) (f : α → β) (h : ∀ a, f a = (e a).1) : (unif α).map f = unif β := by
  rw [← unif_map_fst β γ, ← unif_map_equiv e, PMF.map_comp]; congr 1; funext a; exact h a

variable {q g Q Q' : ℕ}
/-- The integer that is divided by `q`. -/
def scaled (j : Fin g) (a : ZMod Q') : ℤ := a.val * g + j.val - (g / 2 : ℕ)
def split (q Q : ℕ) [NeZero q] (u : Fin g × ZMod Q') : ZMod Q × Fin q :=
  (rescale q Q u.1 u.2, ⟨(scaled u.1 u.2 % q).toNat, by
    have h : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
    have := Int.emod_lt_of_pos (scaled u.1 u.2) h
    have := Int.emod_nonneg (scaled u.1 u.2) h.ne'
    omega⟩)
theorem split_injective [NeZero q] [NeZero Q'] (h : Q' * g = Q * q) : Function.Injective (split (g := g) (Q' := Q') q Q) := by
  rintro ⟨j, a⟩ ⟨j', a'⟩ e
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have e1 : ((scaled j a / q : ℤ) : ZMod Q) = (scaled j' a' / q : ℤ) := congrArg Prod.fst e
  have e2 : (scaled j a % q).toNat = (scaled j' a' % q).toNat := congrArg (fun x => x.2.val) e
  have n1 := Int.emod_nonneg (scaled j a) hq.ne'; have n2 := Int.emod_nonneg (scaled j' a') hq.ne'
  have e3 : scaled j a % q = scaled j' a' % q := by omega
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e1
  have d1 := Int.mul_ediv_add_emod (scaled j a) q; have d2 := Int.mul_ediv_add_emod (scaled j' a') q
  have hz : (Q' : ℤ) * g = Q * q := by exact_mod_cast h
  have k : scaled j' a' - scaled j a = Q' * g * t := by rw [hz]; linear_combination q * ht - d2 + d1 - e3
  have lt (j : Fin g) (a : ZMod Q') : a.val * g + j.val < Q' * g := by
    have := ZMod.val_lt a; have := j.isLt
    calc a.val * g + j.val < (a.val + 1) * g := by rw [add_mul]; omega
      _ ≤ Q' * g := Nat.mul_le_mul_right _ (by omega)
  have l1 := lt j a; have l2 := lt j' a'
  have k' : ((a'.val * g + j'.val : ℕ) : ℤ) - (a.val * g + j.val : ℕ) = (Q' * g : ℕ) * t := by
    unfold scaled at k; push_cast; linear_combination k
  have t0 : t = 0 := by
    generalize a'.val * g + j'.val = x at *; generalize a.val * g + j.val = y at *; generalize Q' * g = N at *
    by_contra ht0
    rcases lt_or_gt_of_ne ht0 with h0 | h0 <;> nlinarith
  rw [t0, mul_zero, sub_eq_zero, Nat.cast_inj] at k'
  have gp : 0 < g := j.pos
  have ea : a'.val = a.val := by
    have := congrArg (· / g) k'
    simpa [Nat.add_div_of_dvd_right, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt, gp] using this
  rw [ea] at k'
  exact Prod.ext (Fin.ext (by simp only; omega)) (ZMod.val_injective _ ea.symm)

theorem exact : Exact := by
  intro q g Q Q' _ _ _ h
  have : NeZero q := ⟨fun hq => by simp [hq, NeZero.ne] at h⟩
  let e : Fin g × ZMod Q' ≃ ZMod Q × Fin q := .ofBijective (split q Q) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨split_injective h, by simp [ZMod.card, ← h, mul_comm]⟩)
  refine ⟨unif_map_of_equiv e _ fun _ => rfl, fun ι _ _ => ?_, fun n d m _ => ?_⟩
  · exact unif_map_of_equiv (α := (ι → Fin g) × (ι → ZMod Q')) (β := ι → ZMod Q) (γ := ι → Fin q)
      ⟨fun u => (fun i => (e (u.1 i, u.2 i)).1, fun i => (e (u.1 i, u.2 i)).2),
        fun u => (fun i => (e.symm (u.1 i, u.2 i)).1, fun i => (e.symm (u.1 i, u.2 i)).2), fun u => by simp, fun u => by simp⟩ _
      fun _ => rfl
  · exact unif_map_of_equiv (α := Coin n d m g × Vec n d (ZMod Q') × (Fin m → ZMod Q'))
      (β := Vec n d (ZMod Q) × (Fin m → ZMod Q)) (γ := Coin n d m q)
      ⟨fun u => ((fun l k => (e (u.1.1 l k, u.2.1 l k)).1, fun i => (e (u.1.2 i, u.2.2 i)).1),
          fun l k => (e (u.1.1 l k, u.2.1 l k)).2, fun i => (e (u.1.2 i, u.2.2 i)).2),
        fun u => ((fun l k => (e.symm (u.1.1 l k, u.2.1 l k)).1, fun i => (e.symm (u.1.2 i, u.2.2 i)).1),
          fun l k => (e.symm (u.1.1 l k, u.2.1 l k)).2, fun i => (e.symm (u.1.2 i, u.2.2 i)).2),
        fun u => by simp only [Prod.mk.eta, Equiv.symm_apply_apply],
        fun u => by simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩ _ fun _ => rfl
end Vrf.Leftover.Proof
