import Acceptance.WalletRows.HonestProver
import Validator.ValidatorProofs.LeafWords
/-! Good answers are likely; places lie in their ranges. -/
open Finset Polynomial
open scoped Classical
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.SealProver
open TapeTheorems _root_.ByteValidator.Core
theorem Pr_mem {α : Type} [Fintype α] (S : Finset α) : PolyMultLevels.Pr (· ∈ S) = #S / Fintype.card α := by unfold PolyMultLevels.Pr; congr 3; ext; simp
theorem zb_ge (i) : 1 / 2 ^ 20 ≤ (U Ans).P (zbits i ·) := by
  have := Pr_slice (σ := fun t : Fin 3 => (0, ⟨t, by omega⟩)) (fun x y e => by simpa [Fin.ext_iff] using e) (i := inferInstance)
    (· ∈ univ.image fun j : Fin 16 => (![0, 0, Fin.ofNat 256 (16 * j)] : Fin 3 → Byte))
  rw [P_unif]
  refine le_trans ?_ ((this.symm.trans (Pr_inst _ _ _)).trans_le (PolyMultLevels.Pr_mono fun a m => ?_))
  · rw [Pr_mem, card_image_of_injective _ fun a b e => by have := congrArg (· 2 |>.1) e; simp at this; omega]
    norm_num
  · obtain ⟨j, -, e⟩ := mem_image.1 m
    have x : (a 0).1[0]! = 0 := (congrFun e 0).symm
    have y : (a 0).1[1]! = 0 := (congrFun e 1).symm
    have z : (a 0).1[2]! = Fin.ofNat 256 (16 * j) := (congrFun e 2).symm
    simp only [zbits, x, y, z]
    clear e z
    revert j
    split <;> decide +kernel
theorem of_few {i} {C : Ans → Prop} (h : (U Ans).P (fun a => zbits i a ∧ ¬ C a) ≤ 1 / 2 ^ 18 * (1 / 8)) : 1 / 2 ^ 21 ≤ (U Ans).P fun a => zbits i a ∧ C a := by
  have := (zb_ge i).trans ((Law.P_mono _ fun a z => (em (C a)).imp (And.intro z) (And.intro z)).trans (Law.P_or _ _ _))
  linarith
theorem few_F {S : Finset F} (h : #S ≤ 2 ^ 64) : PolyMultLevels.Pr (· ∈ S) ≤ 1 / 8 :=
  (PolyMultLevels.Pr_le_of_card (n := 2 ^ 64) ((card_le_card fun _ m => (@mem_filter _ _ (_) _ _).1 m |>.2).trans h)).trans (by rw [F.card]; norm_num)
theorem first_law {i n k p} (u : i ≠ 6) (l : 16 * (k + 4) ≤ n) (m : k < 2) {S : Finset F} (h : #S ≤ 2 ^ 64) (e : ∀ x, phi x ∉ S → p x) :
    1 / 2 ^ 21 ≤ (U Ans).P fun a => zbits i a ∧ (first4 (a.out n 1) k p).isSome := by
  refine of_few (le_trans (Law.P_mono _ fun a => .imp_right fun x => by_contra fun y => x ?_) ((wlaw (σ := fun _ : Unit => k) (fun _ _ _ => rfl) (fun _ => by omega) u
    fun y => kwE (y ()) ∈ S).trans (mul_le_mul_of_nonneg_left (((Pr_inst _ _ _).trans (PolyMultLevels.Pr_equiv ((Equiv.funUnique _ _).trans kwE) (· ∈ S))).trans_le (few_F h)) (by norm_num))))
  rw [← Option.isSome_map (f := (F.word · 0)), first4_eq l, List.ofFn_succ, List.find?_cons_of_pos (by exact e _ y)]; rfl
theorem axis_law {i n} (u : i ≠ 6) (l : n ≤ 129) : 1 / 2 ^ 21 ≤ (U Ans).P fun a => zbits i a ∧ (first4 (a.out 64 1) 0 (offAxis n)).isSome :=
  first_law u le_rfl (by decide) (S := (range n).image wt) (card_image_le.trans (by simp; omega)) fun x y => by simpa [offAxis] using y
attribute [local irreducible] Xt Tables.cn List.range Ans.out wt in
theorem good_law {T : Tables} (k : T.Ok) (_ : T.nO ≤ 160) {i} (l : i < 7) : 1 / 2 ^ 21 ≤ (U Ans).P (good T i ·) := by
  have m : T.m3 ≤ 129 := by have := k.n; unfold Tables.m3; omega
  have z := fun i => le_trans (by norm_num : (1 : ℝ) / 2 ^ 21 ≤ 1 / 2 ^ 20) (zb_ge i)
  interval_cases i <;> simp only [good, Bool.and_eq_true, Tables.coin, Option.isSome_some, and_true, Nat.reduceBNe, Bool.true_or, Bool.false_or, Option.isSome_map]
  · let S := fun w : Fin 639 → F => (range 65536).image fun p => aeval (wt p) (Xp 640) + ∑ j, w j * aeval (wt p) (Xp (j + 1))
    refine of_few (le_trans (Law.P_mono _ fun a x => ⟨⟨x.1, rfl⟩, ?_⟩) ((T.law1 fun c => c.1 0 ∈ S (Fin.tail c.1)).trans (mul_le_mul_of_nonneg_left
      (((Pr_inst _ _ _).trans ((Pr_fst fun w : Fin 640 → F => w 0 ∈ S (Fin.tail w)).trans (PolyMultLevels.Pr_equiv (Fin.consEquiv fun _ => F) _).symm)).trans_le
        ((PolyMultLevels.Pr_swap _).trans_le (PolyMultLevels.Pr_prod_le' (by norm_num) fun w => few_F (S := S w) (card_image_le.trans (by simp))))) (by norm_num))))
    obtain ⟨p, u, v⟩ := List.all_eq_false.1 (Bool.eq_false_iff.2 x.2)
    refine mem_image.2 ⟨p, mem_range.2 (List.mem_range.1 u), CharTwo.add_eq_zero.1 (Eq.trans ?_ (by simpa using v))⟩
    rw [Cn.Mx, dot_eq, sum_range_succ' _ 639, sum_range, add_assoc, Xt_get _ _ (by decide), Xt_get _ _ (by decide), Tables.cn_M _ _ (by decide), one_mul, one_mul,
      show Xp 0 = 1 by simp [Xp], map_one, mul_one]
    exact congrArg _ (congrArg₂ _ (sum_congr rfl fun j _ => by rw [Xt_get _ _ (by omega), one_mul, Tables.cn_M _ _ (by omega)]; rfl) rfl)
  exacts [z 1, axis_law (by decide) (by decide), axis_law (by decide) (by decide), axis_law (by decide) m,
    first_law (by decide) (by omega) (by decide) (S := univ.image (Subtype.val : Sub 64 → F)) (card_image_le.trans (card_univ.trans card64).le)
      fun x y => by simpa [phi_mem64] using y, z 6]
theorem rise {l : List ℕ} (h : l.Pairwise (· < ·)) {i} : ∀ d (u : i + d < l.length), l[i] + d ≤ l[i + d]
  | 0, _ => le_rfl
  | d + 1, u => (Nat.succ_le_succ (rise h d (by omega))).trans (List.pairwise_iff_getElem.1 h _ _ _ u (by omega))
theorem places_rng (a : Ans) {q} (l : q < 40) : q ≤ (places a)[q]! / 1024 ∧ (places a)[q]! / 1024 ≤ q + 24 := by
  have n := opnL_len fun k => w32n a (40 + k)
  have h : (opnL fun k => w32n a (40 + k)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have x := rise h (i := 0) q (by omega)
  have y := rise h (i := q) (39 - q) (by omega)
  have z := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem (l := opnL fun k => w32n a (40 + k)) (n := q + (39 - q)) (by omega))).1
  have := (w32n a q).2
  rw [places_eq, getElem!_pos _ q (by simpa [n] using l)]
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add] at x ⊢
  omega
end ByteValidator.SealProver
