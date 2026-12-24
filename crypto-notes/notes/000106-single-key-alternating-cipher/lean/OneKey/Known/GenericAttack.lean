import OneKey.Known.Distinguishers
import OneKey.Known.RandomQueries
import OneKey.Statements

/-!
# The generic attack

Encrypt `qe` plaintexts, and query each round at `m` random points. Accept if some choice of round keys explains `r + 2` of
the ciphertexts from those queries alone. Once `qe * m ^ r` is well above `N ^ r`, the true keys usually do. In the ideal
world none of the `N ^ (r + 1)` choices is likely to.
-/

namespace OneKey
open Equiv Finset

namespace Known

/-- Encryption looks up one input `u j x` in each round `j`, and different plaintexts look up different inputs. -/
theorem exists_inputs {n r : ℕ} (k : Fin (r + 1) → Block n) (P : Fin r → Perm (Block n)) :
    ∃ u : Fin r → Perm (Block n), ∀ x (P' : Fin r → Perm (Block n)),
      (∀ j, P' j (u j x) = P j (u j x)) → keyAlternating k P' x = keyAlternating k P x := by
  induction r with
  | zero => exact ⟨fun _ => 1, fun _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨u, hu⟩ := ih (Fin.init k) (Fin.init P)
    refine ⟨Fin.snoc u (keyAlternating (Fin.init k) (Fin.init P)), fun x P' same => ?_⟩
    have last := same (Fin.last r)
    rw [Fin.snoc_last] at last
    simp only [keyAlternating, Perm.mul_apply]
    rw [hu x (Fin.init P') fun j => by simpa only [Fin.snoc_castSucc, Fin.init] using same j.castSucc, last]

/-- The attack works however the rounds share permutations. Round `j` uses the permutation `ρ j`. -/
theorem generic_attack {ι : Type} [Finite ι] [DecidableEq ι] {n r m qe qp : ℕ} (ρ : Fin r → ι)
    (keys : Law (Fin (r + 1) → Block n)) (hr : 1 ≤ r) (distinct : qe ≤ 2 ^ n) (few : m ≤ 2 ^ n) (budget : r * m ≤ qp)
    (wide : 16 * (r + 2) * 2 ^ r ≤ 2 ^ n) (enough : 16 * (r + 2) * 2 ^ r * (2 ^ n) ^ r ≤ qe * m ^ r) :
    1 / 2 ≤ Adv keys (fun k P => keyAlternating k fun j => P (ρ j)) qe qp := by
  obtain ⟨texts, -, size⟩ := exists_subset_card_eq (s := (univ : Finset (Block n))) (n := qe) (by rwa [card_univ, card_block])
  -- The queries `L` settle the encryption of `x` under `k`.
  let Settled (L : Fin r → Fin m → Block n) (P : ι → Perm (Block n)) (k : Fin (r + 1) → Block n) (x : Block n) : Prop :=
    ∀ P' : ι → Perm (Block n), (∀ j l, P' (ρ j) (L j l) = P (ρ j) (L j l)) →
      keyAlternating k (fun j => P' (ρ j)) x = keyAlternating k (fun j => P (ρ j)) x
  let Explains L (E : Perm (Block n)) P k : Prop := (∃ S ⊆ texts, #S = r + 2 ∧ ∀ x ∈ S, Settled L P k x) ∧
    ∀ x ∈ texts, Settled L P k x → E x = keyAlternating k (fun j => P (ρ j)) x
  have ideal (L P) : ((unif (Perm (Block n))).pr fun E => ∃ k, Explains L E P k) ≤ 1 / 4 := by
    refine (Law.pr_exists_le_card_mul_const _ (p := (2 / Fintype.card (Block n)) ^ (r + 2)) fun k => ?_).trans ?_
    · by_cases settled : ∃ S ⊆ texts, #S = r + 2 ∧ ∀ x ∈ S, Settled L P k x
      · obtain ⟨S, sub, count, settled⟩ := settled
        refine le_trans (Law.pr_mono _ fun E h x hx => h.2 x (sub hx) (settled x hx))
          (count ▸ pr_predictions_le_pow S Function.injective_id (keyAlternating k fun j => P (ρ j)) Fintype.card_pos ?_)
        rw [card_block, count]
        exact le_trans (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r))) wide
      · rw [Law.pr_eq_zero _ fun E h => settled h.1]
        positivity
    · have : (16 * 2 ^ r : ℝ) ≤ 2 ^ n := by exact_mod_cast le_trans (Nat.mul_le_mul_right (2 ^ r) (by omega)) wide
      rw [Fintype.card_fun, card_block, Fintype.card_fin]
      push_cast
      calc _ = (4 * 2 ^ r / 2 ^ n : ℝ) := by rw [div_pow]; field_simp; ring
        _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  have real (P k) :
      3 / 4 ≤ (unif (Fin r → Fin m → Block n)).pr fun L => ∃ k', Explains L (keyAlternating k fun j => P (ρ j)) P k' := by
    obtain ⟨u, hu⟩ := exists_inputs k fun j => P (ρ j)
    refine (le_pr_many_complete u texts (t := r + 2) (by omega) (card_block n ▸ few) ?_).trans
      (Law.pr_mono _ fun L many => ?_)
    · rw [size, card_block, div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_pow, ← mul_assoc]
      exact_mod_cast enough
    · obtain ⟨S, sub, count⟩ := exists_subset_card_eq many
      refine ⟨k, ⟨S, sub.trans (filter_subset _ _), count, fun x hx P' same => hu x _ fun j => ?_⟩, fun _ _ _ => rfl⟩
      obtain ⟨l, hl⟩ := (mem_filter.1 (sub hx)).2 j
      exact hl ▸ same j l
  have cheap (L : Fin r → Fin m → Block n) : Learnable (budgets qe qp) fun E P =>
      (texts.toList.map (E ·), univ.toList.map fun j : Fin r × Fin m => P (ρ j.1) (L j.1 j.2)) :=
    ((Learnable.list Learnable.cipher _).pair (Learnable.list (b := budgets 0 1) (fun j : Fin r × Fin m =>
      (Learnable.primitive (ρ j.1) (L j.1 j.2)).mono fun a => by cases a <;> grind [budgets]) _)).mono fun a => by
        cases a <;> simp [budgets, size, budget]
  have each (L : Fin r → Fin m → Block n) := (cheap L).sub_le_Adv (key := keys)
    (cipher := fun k P => keyAlternating k fun j => P (ρ j)) (fun E P => ∃ k, Explains L E P k) (by
      rintro E P E' P' same ⟨k, ⟨S, sub, count, settled⟩, explains⟩
      simp only [Prod.mk.injEq, List.map_inj_left, mem_toList] at same
      have agree (j l) : P' (ρ j) (L j l) = P (ρ j) (L j l) := same.2 (j, l) (mem_univ _)
      have transfer {P P' x} (agree : ∀ j l, P' (ρ j) (L j l) = P (ρ j) (L j l)) (h : Settled L P k x) : Settled L P' k x :=
        fun P'' eq => (h P'' fun j l => (eq j l).trans (agree j l)).trans (h P' agree).symm
      refine ⟨k, ⟨S, sub, count, fun x hx => transfer agree (settled x hx)⟩, fun x hx h => ?_⟩
      have h' := transfer (fun j l => (agree j l).symm) h
      exact (same.1 x hx).trans ((explains x hx h').trans (h' P' agree).symm))
    (ideal L)
  -- Average over the random queries.
  refine le_trans ?_ ((unif _).ex_le_const each)
  rw [Law.ex_sub, Law.ex_const, Law.ex_comm, le_sub_iff_add_le]
  exact Law.const_le_ex _ fun P => le_trans (by norm_num) ((keys.const_le_ex (real P)).trans_eq (Law.ex_comm _ _ _))

end Known

theorem trade_off_is_optimal : TradeOffIsOptimal := fun r hr => by
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * (r + 2) * 2 ^ r := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ Nat.mul_pos (by omega) (Nat.two_pow_pos r)
  have d0 : 0 < (2 * r) ^ r := Nat.pow_pos (by omega)
  refine ⟨c * (2 * r) ^ r, fun n qe qp keys he hp many => ?_⟩
  have N0 : 0 < (2 ^ n) ^ r := by positivity
  have wide : c ≤ 2 ^ n := (Nat.le_mul_of_pos_right c d0).trans (Nat.le_of_mul_le_mul_right (many.trans (by gcongr)) N0)
  have rounds : 2 * r ≤ qp := by
    refine le_of_pow_le_pow_left₀ (n := r) (by omega) qp.zero_le ((Nat.le_mul_of_pos_left _ c0).trans ?_)
    refine Nat.le_of_mul_le_mul_right (many.trans ((mul_comm _ _).trans_le ?_)) N0
    exact Nat.mul_le_mul_left _ (he.trans (Nat.le_self_pow (by omega) _))
  -- The rounds may share a permutation, so each gets `qp / r` queries.
  have share : qp ≤ 2 * r * (qp / r) := by linarith [Nat.div_add_mod qp r, Nat.mod_lt qp hr]
  have enough : c * (2 ^ n) ^ r ≤ qe * (qp / r) ^ r := by
    refine Nat.le_of_mul_le_mul_right ?_ d0
    calc _ = c * (2 * r) ^ r * (2 ^ n) ^ r := by ring
      _ ≤ qe * (2 * r * (qp / r)) ^ r := many.trans (by gcongr)
      _ = _ := by ring
  have few := (qp.div_le_self r).trans hp
  exact ⟨Known.generic_attack id keys hr he few (qp.mul_div_le r) (hc ▸ wide) (hc ▸ enough),
    Known.generic_attack (fun _ => ()) keys hr he few (qp.mul_div_le r) (hc ▸ wide) (hc ▸ enough)⟩

theorem exponent_is_optimal : ExponentIsOptimal := fun r hr => by
  obtain ⟨C, attack⟩ := trade_off_is_optimal r hr
  refine ⟨C, fun n q keys large budget => ?_⟩
  obtain few | many := le_total q (2 ^ n)
  · have power := pow_le_pow_left₀ (by positivity) budget (r + 1)
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_succ, div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast, pow_succ' (q : ℝ)] at power
    exact attack n q q keys few few
      ((Nat.mul_le_mul_right _ (Nat.le_self_pow r.succ_ne_zero C)).trans (by exact_mod_cast power))
  · have all := attack n _ _ keys le_rfl le_rfl (Nat.mul_le_mul_right _ ((Nat.cast_le.1 large).trans Nat.lt_two_pow_self.le))
    exact ⟨all.1.trans (Adv_mono many many), all.2.trans (Adv_mono many many)⟩

end OneKey
