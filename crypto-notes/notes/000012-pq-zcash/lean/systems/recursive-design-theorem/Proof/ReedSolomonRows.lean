import Statement.KeyedStatement
import Validator.OuterCodes
/-! Interleaved Reed-Solomon rows on limbs: values, one table through a places, few tables near a word. -/
open Finset Classical
set_option linter.deprecated false
namespace ReadStatement
open TowerProofs TowerProofs.HiddenFolds TowerField RecursiveVerifier
noncomputable def eu (x : U) : FF := ek x.toBitVec
theorem eu_inj : Function.Injective eu := fun _ _ e => UInt64.toBitVec_inj.1 (ek_inj e)
theorem eu_xor (a b) : eu (a ^^^ b) = eu a + eu b := ek_xor ..
theorem eu_mul (a b) : eu (RowChecker.kU a b) = eu a * eu b := by rw [eu, RowChecker.kU_eq, ek_mul]; rfl
theorem eu_fold (g : ℕ → U) (s) : ∀ n : ℕ, eu (n.fold (fun i _ u => u ^^^ g i) s) = eu s + ∑ i ∈ range n, eu (g i)
  | 0 => (add_zero _).symm
  | n + 1 => by rw [Nat.fold_succ, eu_xor, eu_fold g s n, sum_range_succ, add_assoc]
theorem eu_ev {q k} (a : q < 2 ^ 24) (b : k ≤ 2 ^ 32) (t) : eu (evU q k t) = (cmb XP k fun i => eu (t i)).eval (ptE q) := by
  rw [evU, eu_fold, cmb_ev, show eu 0 = 0 from ek_0, zero_add]
  refine sum_congr rfl fun i m => ?_
  rw [eu_mul, xw_eq 32 i _ ((mem_range.1 m).trans_le b)]; congr 1
  suffices ∀ n ≤ 32, eu (n.fold (fun b _ x => if i.testBit b then RowChecker.kU x ((Array.range 32).map fun b => (⟨NodeText.omK (q / 2 ^ b)⟩ : U))[b]! else x) 1) = ∏ b ∈ range n, if i.testBit b then σ^[b] (ptE q) else 1 from this _ le_rfl
  intro n l; induction n with
  | zero => exact ek_1
  | succ n ih =>
    rw [Nat.fold_succ, prod_range_succ, ← ih (by omega)]; split; swap; exact (mul_one _).symm
    rw [eu_mul, getElem!_pos _ n (by simpa), ptE, σ_om cantor _ _ (by omega)]; simp only [Array.getElem_map, Array.getElem_range]; exact congrArg _ (NodeText.om_eq ((Nat.div_le_self ..).trans_lt a))
variable {n k a w : ℕ} {rt : ℕ → List (List (Fin 3))} {ix : ℕ → ℕ → ℕ} {dc : ℕ → (ℕ → U) → U} (z : n ≤ 2 ^ 24 ∧ k ≤ a ∧ a ≤ n) (on : ∀ y < w * k, ∃ j < w, ∃ i < k, ix j i = y)
include z
theorem at_iff {v : Table} {q s} (l : q < n) : (rs n k a w rt ix dc).at v q = (List.range w).map s ↔ ∀ j < w, (cmb XP k fun i => eu (v.getD (ix j i) 0)).eval (ptE q) = eu (s j) := by
  simp only [Code.at, rs, List.map_inj_left, List.mem_range, ← eu_inj.eq_iff, eu_ev (show q < _ by omega) (show k ≤ _ by omega)]
include on
theorem tab_ext {v v' : Table} (l : v.length = w * k) (l' : v'.length = w * k) (e : ∀ j < w, ∀ i < k, eu (v.getD (ix j i) 0) = eu (v'.getD (ix j i) 0)) : v = v' :=
  List.ext_getElem (l.trans l'.symm) fun y p q => by obtain ⟨j, b, i, c, rfl⟩ := on y (l ▸ p); simpa [p, q] using eu_inj (e j b i c)
omit z in
theorem tab_of (t : ℕ → ℕ → U) : ∃ v : Table, v.length = w * k ∧ ∀ j < w, ∀ i < k, v.getD (ix j i) 0 = t j i := by
  choose! a b c d e using on
  refine ⟨(List.range (w * k)).map fun y => t (a y) (c y), by simp, fun j p i q => ?_⟩
  obtain ⟨y, m, g⟩ := surjOn_of_injOn_of_card_le (s := range (w * k)) (t := range w ×ˢ range k) (fun y => (a y, c y)) (fun y m => by simp at m; simp [b y m, d y m])
    (fun x m y n g => by simp at m n g; rw [← e x m, g.1, g.2, e y n]) (by simp) (show (j, i) ∈ _ by simp [p, q])
  simp at m; cases g; simp [e y m, m]
/-- a table through all columns of S, with a places among them, is the only one -/
theorem rs_one {S : Set (ℕ × List U)} {I : Finset (Fin n)} (c : a ≤ #I) (i : ∀ x ∈ I, ∃ s, (x.1, s) ∈ S) {v} : let K := rs n k a w rt ix dc; v.length = K.k → (∀ x ∈ S, K.at v x.1 = x.2) →
    K.a ≤ S.encard ∧ ∀ v', v'.length = K.k ∧ (∀ x ∈ S, K.at v' x.1 = x.2) ↔ v' = v := fun l h => ⟨by
    refine le_trans ?_ (Set.encard_image_le Prod.fst S); refine le_trans ?_ (Set.encard_le_encard (s := (I.map Fin.valEmbedding : Finset ℕ)) fun x m => ?_)
    · rw [Set.encard_coe_eq_coe_finsetCard, card_map]; exact_mod_cast c
    · obtain ⟨y, u, rfl⟩ := mem_map.1 m; exact have ⟨_, p⟩ := i y u; ⟨_, p, rfl⟩,
  fun v' => ⟨fun ⟨l', h'⟩ => tab_ext z on l' l fun j b => same (ptE_inj (by omega)) (z.2.1.trans c) fun x m => have ⟨_, p⟩ := i x m
    ((at_iff z x.2).1 ((h' _ p).trans (h _ p).symm) j b).trans ((at_iff (rt := rt) (dc := dc) z x.2).1 rfl j b).symm, by rintro rfl; exact ⟨l, h⟩⟩⟩
theorem rs_few {L : ℕ} (j : (n : ℤ) * (a - (k - 1 : ℕ)) < (L + 1) * (a ^ 2 - n * (k - 1 : ℕ))) (s : ℕ → List U) : let K := rs n k a w rt ix dc
    {v : Table | v.length = K.k ∧ K.a ≤ {q < K.n | K.at v q = s q}.encard}.encard ≤ L := by
  obtain ⟨P, c, p⟩ := list (ptE_inj (show n ≤ _ by omega)) j w fun q => some fun r => eu ((s q).getD r 0)
  refine le_trans (Set.encard_le_encard_of_injOn (t := P) (f := fun v r i => if r < w ∧ i < k then eu (v.getD (ix r i) 0) else 0) (fun v m => (p _).2 ⟨fun _ _ _ => if_neg (by omega), ?_⟩)
    fun v m v' m' e => tab_ext z on m.1 m'.1 fun r b i c => by simpa [b, c] using congrFun₂ e r i) (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast c)
  rw [← card_map Fin.valEmbedding, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
  refine m.2.trans (Set.encard_le_encard fun q u => mem_map.2 ⟨⟨q, u.1⟩, mem_filter.2 ⟨mem_univ _, _, rfl, fun r b => ?_⟩, rfl⟩)
  have := (at_iff (rt := rt) (dc := dc) (ix := ix) (v := v) z u.1).1 rfl r b
  have e := u.2; dsimp only; rw [← e, cmb_ev, sum_congr rfl fun i c => by rw [if_pos ⟨b, mem_range.1 c⟩], ← cmb_ev, this]; simp [Code.at, rs, b]
end ReadStatement
