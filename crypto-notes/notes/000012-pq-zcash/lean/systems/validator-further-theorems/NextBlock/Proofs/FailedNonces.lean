import NextBlock.Proofs.SureTrees
import NextBlock.Code.OctetProver
import Acceptance.AcceptanceProofs.GoodAnswers
/-! All nonces of some round fail: a union over every prefix and pair of words, free of the number of calls. -/
open Finset Classical
set_option linter.deprecated false
set_option exponentiation.threshold 3000
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
section
variable {ι : Type} [Fintype ι] (S : ι → Finset Pt) (E : ι → Ans → Prop) (q : ℝ) (N : ℕ)
noncomputable def fac (κ : ι) (g : Log) (x : Pt) : ℝ := (g x).elim q fun a => ind (E κ a)
noncomputable def allPot (g : Log) : ℝ := ∑ κ, ind (#(S κ) = N) * ∏ x ∈ S κ, fac E q κ g x
def AllBad (g : Log) : Prop := ∃ κ, #(S κ) = N ∧ ∀ x ∈ S κ, ∃ a, g x = some a ∧ E κ a
variable {E q}
theorem all_pot (q0 : 0 ≤ q) (e : ∀ κ, (U Ans).P (E κ) ≤ q) : Pot (AllBad S E N) (allPot S E q N) 0 := by
  have f : ∀ κ g x, 0 ≤ fac E q κ g x := fun κ g x => by unfold fac; cases g x; exacts [q0, ind_nonneg _]
  have p : ∀ g κ, 0 ≤ ind (#(S κ) = N) * ∏ x ∈ S κ, fac E q κ g x := fun g κ => mul_nonneg (ind_nonneg _) (prod_nonneg fun x _ => f κ g x)
  refine ⟨fun g => sum_nonneg fun κ _ => p g κ, fun g ⟨κ, c, h⟩ => le_trans ?_ (single_le_sum (fun κ _ => p g κ) (mem_univ κ)), fun g x => ?_⟩
  · rw [ind_pos c, one_mul, prod_eq_one fun x m => by obtain ⟨a, u, v⟩ := h x m; rw [fac, u]; exact ind_pos v]
  simp only [allPot, E_eq, add_zero]
  rw [sum_comm, sum_div]
  refine sum_le_sum fun κ _ => ?_
  rw [← mul_sum, mul_div_assoc, ← E_eq]
  refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
  by_cases c : x ∈ S κ ∧ g x = none
  · simp only [← mul_prod_erase _ _ c.1]
    rw [Law.E_congr _ (g := fun a => ind (E κ a) * ∏ y ∈ (S κ).erase x, fac E q κ g y) fun a => by
      rw [fac, Log.put_self c.2, prod_congr rfl fun y m => by rw [fac, Log.put_ne (ne_of_mem_erase m).symm]]; rfl, Law.E_mul', fac, c.2]
    exact mul_le_mul_of_nonneg_right (e κ) (prod_nonneg fun x _ => f κ g x)
  · refine Law.E_le _ fun a => (prod_congr rfl fun y m => ?_).le
    unfold fac Log.put
    by_cases d : x = y
    · subst d; cases u : g x; exacts [(c ⟨m, u⟩).elim, rfl]
    · rw [if_neg d, Option.or_none]
theorem all_nil (q0 : 0 ≤ q) : allPot S E q N (fun _ => none) ≤ Fintype.card ι * q ^ N := by
  refine (sum_le_card_nsmul _ _ (q ^ N) fun κ _ => ?_).trans_eq (nsmul_eq_mul _ _)
  by_cases c : #(S κ) = N
  · rw [ind_pos c, one_mul, ← c]; exact (prod_const q).le
  · rw [ind_neg c, zero_mul]; exact pow_nonneg q0 _
end
namespace SealProver
/-- Prefix, two words, octet, round, two sizes of the tables. -/
abbrev Fam := (Fin 3 → Wd 64) × Fin 256 × Fin 7 × Fin 33 × Fin 161
noncomputable def Fam.pts (N : ℕ) (κ : Fam) : Finset Pt := (range N).image fun n => (κ.1 0).1 ++ tl κ.2.1 κ.2.2.1 (tip κ.2.2.1 (κ.1 1).1 (κ.1 2).1 n)
def Fam.bad (κ : Fam) (a : Ans) : Prop := ∃ T : Tables, T.Ok ∧ T.be = κ.2.2.2.1 ∧ T.nO = κ.2.2.2.2 ∧ ¬ good T κ.2.2.1 a
attribute [local irreducible] Xt List.range Ans.out wt first4 kws dot in
theorem good_eq {T T' : Tables} (b : T.be = T'.be) (o : T.nO = T'.nO) {i} (l : i < 7) (a) : good T i a = good T' i a := by
  interval_cases i <;> simp only [good, Tables.coin, Tables.m3, b, o, Option.isSome_some, Cn.Mx, Tables.cn]
theorem bad_law (κ : Fam) : (U Ans).P κ.bad ≤ 1 - 1 / 2 ^ 21 := by
  by_cases c : ∃ a, κ.bad a
  · obtain ⟨-, T, k, b, o, -⟩ := c
    exact (Law.P_mono _ fun a ⟨T', _, b', o', h⟩ => good_eq (b'.trans b.symm) (o'.trans o.symm) κ.2.2.1.2 a ▸ h).trans
      (((U Ans).P_not _).trans_le (sub_le_sub_left (good_law k (by omega) κ.2.2.1.2) _))
  · exact Law.E_le _ fun a => (ind_neg fun h => c ⟨a, h⟩).trans_le (by norm_num)
end SealProver
open SealProver
def DryN (N : ℕ) : Log → Prop := AllBad (Fam.pts N) Fam.bad N
def Dry : Log → Prop := DryN (2 ^ 32)
theorem Dry.mono {g h : Log} (l : g.Le h) : Dry g → Dry h := .imp fun _ => .imp_right fun u x m => (u x m).imp fun _ => .imp_left (l _ _)
attribute [local irreducible] Fam.pts in
theorem dry_pot : ∃ φ, Pot Dry φ 0 ∧ φ (fun _ => none) ≤ 1 / 2 ^ 480 := by
  refine ⟨_, all_pot _ _ (by norm_num) bad_law, (all_nil _ _ (by norm_num)).trans ((mul_le_mul_of_nonneg_left
    (le_of_eq_of_le (congrArg _ (by norm_num)) (Reach.few' 21 2048)) (Nat.cast_nonneg _)).trans ?_)⟩
  have : Fintype.card Fam ≤ 2 ^ 1568 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [(Fintype.card_congr (.refl _)).trans (wd_card 64)]; norm_num
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (by positivity)).trans ?_
  norm_num
end ByteValidator
#print axioms ByteValidator.dry_pot
