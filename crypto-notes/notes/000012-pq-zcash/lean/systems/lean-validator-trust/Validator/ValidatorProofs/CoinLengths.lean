import Validator.ValidatorParts.Coin
import Validator.ValidatorProofs.Unif
import Join.StrataDraw
/-! Lengths of coins; the draw of places. -/
open Finset LoggedLedger.ApprovalProof
set_option linter.deprecated false
namespace ByteValidator
theorem flat_len (a : ℕ → Wd 64) (m) : ((List.range m).map fun i => (a i).1).flatten.length = 64 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]; simp [(a m).2]; omega
theorem out_len (a : Ans) (n j) : (a.out n j).length = n := by
  rw [Ans.out, List.length_take, flat_len fun i => a (Fin.ofNat 512 (j + i))]; omega
theorem sl_len {s : Str} {o n} (h : o + n ≤ s.length) : (sl s o n).length = n := by simp [sl]; omega
theorem first4_mem {y k p w} (h : first4 y k p = some w) : p (F.word w 0) ∧ ∃ i < 4, w = sl y (16 * (k + i)) 16 := by
  obtain ⟨i, l, e⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact ⟨List.find?_some (p := fun w => p (F.word w 0)) h, i, List.mem_range.1 l, e.symm⟩
theorem first4_len {y k p w} (l : 16 * (k + 4) ≤ y.length) (h : first4 y k p = some w) : w.length = 16 := by
  obtain ⟨-, i, a, rfl⟩ := first4_mem h
  exact sl_len (by omega)
abbrev red (m w : ℕ) : ℕ := w * m / 2 ^ 32
theorem arrN_eq (X : ℕ → Fin (2 ^ 32)) : ∀ i ≤ 24, ∀ j : Fin 64, arrN (X ·) i j = Draw.arr red X i j
  | 0, _, _ => rfl
  | i + 1, h, j => by
    have r : red (64 - i) (X i) < 64 - i := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (X i).2 (by omega))
    rw [Draw.arr, Equiv.Perm.mul_apply, ← arrN_eq X i (by omega), arrN, Equiv.swap_apply_def]
    congr 1
    simp only [Fin.ext_iff, apply_ite Fin.val, Draw.val_of (show i < 64 by omega), Draw.val_of (show i + red (64 - i) (X i) < 64 by omega)]
/-- The strata left open by the words X. -/
noncomputable def opn (X : ℕ → Fin (2 ^ 32)) : Finset (Fin 64) := (ClaimLayer.chosen (Draw.step red) 24 fun k => X (24 - 1 - k)).toFinsetᶜ
theorem mem_opn (X) (s : Fin 64) : s ∈ opn X ↔ s.1 ∉ shutOf (X ·) := by
  rw [opn, mem_compl, List.mem_toFinset, ← (Draw.picks_eq red X 24).2.2, Draw.mem_picks, shutOf, List.mem_map]
  refine not_congr (exists_congr fun k => and_congr List.mem_range.symm Iff.rfl |>.trans (and_congr_right fun l => ?_))
  have l := List.mem_range.1 l
  rw [Draw.pick, Fin.ext_iff, ← arrN_eq X _ l, Draw.val_of (by omega)]
theorem opn_card (X) : #(opn X) = 40 := by
  rw [opn, card_compl, List.toFinset_card_of_nodup (ClaimLayer.LayerProofs.chosen_nodup Draw.shift _ (by simp) _), ClaimLayer.LayerProofs.chosen_len]; rfl
def opnL (X : ℕ → ℕ) : List ℕ := (List.range 64).filter (· ∉ shutOf X)
theorem opnL_nodup (X) : (opnL X).Nodup := List.nodup_range.filter _
theorem mem_opnL {X : ℕ → Fin (2 ^ 32)} {s} : s ∈ opnL (X ·) ↔ ∃ t ∈ opn X, t.1 = s := by
  rw [opnL, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨s, h.1⟩, (mem_opn _ _).2 h.2, rfl⟩, by rintro ⟨t, h, rfl⟩; exact ⟨t.2, (mem_opn _ _).1 h⟩⟩
theorem opnL_len (X : ℕ → Fin (2 ^ 32)) : (opnL (X ·)).length = 40 := by
  rw [← List.toFinset_card_of_nodup (opnL_nodup _), ← opn_card X, ← card_map Fin.valEmbedding]
  exact congrArg _ (Finset.ext fun s => by simp [mem_opnL])
/-- Word i (32 bits) of the answer after block 0. -/
def w32n (a : Ans) (i : ℕ) : Fin (2 ^ 32) := ⟨val (sl (a.out 256 1) (4 * i) 4),
  (val_lt _).trans_le (Nat.pow_le_pow_right (n := 256) (j := 4) (by decide) (List.length_take_le _ _))⟩
theorem arrN_congr {X Y : ℕ → ℕ} : ∀ i, (∀ k < i, X k = Y k) → ∀ j, arrN X i j = arrN Y i j
  | 0, _, _ => rfl
  | i + 1, h, j => by rw [arrN, arrN, h i (by omega), arrN_congr i fun k l => h k (by omega)]
theorem places_eq (a : Ans) : places a = (opnL fun k => w32n a (40 + k)).zipIdx.map fun z => 1024 * z.1 + (w32n a z.2).1 / 2 ^ 22 := by
  have e : shutOf (fun k => (tab 64 fun i => val (sl (a.out 256 1) (4 * i) 4))[40 + k]!) = shutOf fun k => w32n a (40 + k) :=
    List.map_congr_left fun k l => arrN_congr _ (fun i h => tab_get _ (by have := List.mem_range.1 l; omega)) _
  rw [places, e]
  refine List.map_congr_left fun z m => ?_
  have := (List.mem_zipIdx' m).1
  rw [tab_get _ (this.trans_le ((List.length_filter_le _ _).trans_eq List.length_range))]; rfl
theorem places_len (a) : (places a).length = 40 := by rw [places_eq, List.length_map, List.length_zipIdx, opnL_len]
theorem places_lt (a) : ∀ p ∈ places a, p < 2 ^ 16 := by
  rw [places_eq]
  refine List.forall_mem_map.2 fun z m => ?_
  obtain ⟨t, -, e⟩ := mem_opnL.1 (List.fst_mem_of_mem_zipIdx m)
  have := t.2; have := (w32n a z.2).2
  omega
theorem placesOf_le : ∀ l : List ℕ, (∀ p ∈ l, p < 2 ^ 16) → placesOf l.length (l.flatMap (le 4)) = l
  | [], _ => rfl
  | p :: l, h => by
    have := h p (.head _)
    rw [List.flatMap_cons, List.length_cons, placesOf, List.take_left' (le_len _ _), List.drop_left' (le_len _ _), val_le,
      Nat.mod_eq_of_lt (by omega), placesOf_le l fun q m => h q (.tail _ m)]
namespace Tables
variable {T : Tables}
/-- The six coins, one by one. -/
theorem coins6 {a : ℕ → Ans} {t co} (h : T.coins 0 ((List.range 6).map a ++ t) = some co) : ∃ (x : ℕ → Str) (y : Str), (∀ i < 6, T.coin i (a i) = some (x i)) ∧
    T.coins 6 t = some y ∧ co = x 0 ++ (x 1 ++ (x 2 ++ (x 3 ++ (x 4 ++ (x 5 ++ y))))) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append, coins,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x0, h0, _, ⟨x1, h1, _, ⟨x2, h2, _, ⟨x3, h3, _, ⟨x4, h4, _, ⟨x5, h5, y, h6, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨([x0, x1, x2, x3, x4, x5].getD · []), y, fun i l => by interval_cases i; exacts [h0, h1, h2, h3, h4, h5], h6, rfl⟩
theorem coin_len {a x} : ∀ {i}, i < 6 → T.coin i a = some x → x.length = [20480, 16 * T.nv, 16, 16, 16, 32 + 2 * T.nO + 10240][i]!
  | 0, _, h | 1, _, h => Option.some.inj h ▸ out_len _ _ _
  | 2, _, h | 3, _, h | 4, _, h => first4_len (out_len _ _ _).ge h
  | 5, _, h => by
    obtain ⟨w, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [first4_len (by rw [out_len]; omega) e, out_len]; omega
theorem coins7 {a : ℕ → Ans} {co} (h0 : T.coins 0 ((List.range 7).map a) = some co) : (∀ i < 7, (T.coin i (a i)).isSome) ∧
    T.coins 0 ((List.range 6).map a) = some (co.take T.n6) ∧ placesOf 40 (co.drop T.n6) = places (a 6) := by
  rw [List.range_succ, List.map_append] at h0
  obtain ⟨x, y, h, e, rfl⟩ := coins6 h0
  have l : (x 0 ++ (x 1 ++ (x 2 ++ (x 3 ++ (x 4 ++ x 5))))).length = T.n6 := by
    simp only [List.length_append, fun i l => coin_len l (h i l), Nat.reduceLT, n6]; simp; omega
  rw [show x 0 ++ (x 1 ++ (x 2 ++ (x 3 ++ (x 4 ++ (x 5 ++ y))))) = x 0 ++ (x 1 ++ (x 2 ++ (x 3 ++ (x 4 ++ x 5)))) ++ y by simp,
    List.take_left' l, List.drop_left' l]
  refine ⟨fun i l => ?_, by simp [List.range_succ, coins, h], ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    exacts [by rw [h i l]; rfl, rfl]
  · obtain rfl : (places (a 6)).flatMap (le 4) ++ [] = y := Option.some.inj e
    rw [List.append_nil, ← places_len (a 6), placesOf_le _ (places_lt _)]
end Tables
end ByteValidator
