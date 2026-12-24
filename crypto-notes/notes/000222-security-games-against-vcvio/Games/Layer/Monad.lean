import Games.Layer.Coins
import Games.Layer.Subst
/-! Laws of programs and of distributions that several bridges use. -/
open Sylvanite
namespace Games
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem adv_toReal (p q : PMF Bool) : (adv p q).toReal = |(p true).toReal - (q true).toReal| := by
  have a := p.apply_ne_top true; have b := q.apply_ne_top true
  rcases le_total (p true) (q true) with h | h
  · rw [adv, tsub_eq_zero_of_le h, sup_eq_right.2 zero_le, ENNReal.toReal_sub_of_le h b, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono b h))]
  · rw [adv, tsub_eq_zero_of_le h, sup_eq_left.2 zero_le, ENNReal.toReal_sub_of_le h a, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono a h))]

theorem unif_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : A × B → PMF α) :
    (PMF.uniformOfFintype (A × B)).bind f = (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).bind fun b => f (a, b) := by
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp)]; simp only [mul_assoc]

theorem bind_le {p : PMF α} {f g : α → PMF β} {b : β} (h : ∀ a, f a b ≤ g a b) : p.bind f b ≤ p.bind g b := by
  simp only [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _

theorem cost_map (w : Q → ℕ) (c : Comp Q R α) (f : α → β) (n) : (c.bind fun a => .pure (f a)).Cost w n ↔ c.Cost w n := by
  induction c generalizing n with
  | pure a => exact ⟨fun _ => .pure _ _, fun _ => .pure _ _⟩
  | sample p k ih => simp only [Comp.bind, cost_sample, ih]
  | query q k ih => simp only [Comp.bind, cost_query, ih]

theorem cost_le {w w' : Q → ℕ} (h : ∀ q, w' q ≤ w q) {c : Comp Q R α} {n} (hc : c.Cost w n) : c.Cost w' n := by
  suffices ∀ m, n ≤ m → c.Cost w' m from this n le_rfl
  induction hc with
  | pure => exact fun _ _ => .pure _ _
  | sample p k n _ ih => exact fun m e => .sample _ _ _ fun b => ih b m e
  | query q k n _ ih => exact fun m e => cost_query.2 ⟨by have := h q; omega, fun r => ih r _ (by have := h q; omega)⟩

theorem unif_finset (s : Finset α) (h : s.Nonempty) [Nonempty s] : PMF.uniformOfFinset s h = (PMF.uniformOfFintype s).map Subtype.val := by
  classical
  ext c
  by_cases hc : c ∈ s
  · rw [PMF.map_apply, tsum_eq_single ⟨c, hc⟩ fun y hy => if_neg fun e => hy (Subtype.ext e.symm)]; simp [hc]
  · rw [PMF.map_apply, PMF.uniformOfFinset_apply_of_notMem _ hc]
    exact (ENNReal.tsum_eq_zero.2 fun y : s => if_neg fun e : c = y.1 => hc (e ▸ y.2)).symm

end Games
