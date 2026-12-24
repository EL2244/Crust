import Validator.ValidatorParts.Proto
import Validator.ValidatorProofs.Base
import PolyMultipliers.ProductSpaces
import Extraction.Basic
/-! Slices of a uniform answer are uniform. -/
open Finset PolyMultLevels
open scoped Classical
set_option maxRecDepth 4000
namespace ByteValidator
instance (n : ℕ) : Fintype (Wd n) := inferInstanceAs (Fintype (List.Vector Byte n))
instance (n : ℕ) : Inhabited (Wd n) := ⟨⟨zero n, List.length_replicate⟩⟩
/-- The bytes of a word. -/
def wdE (n : ℕ) : Wd n ≃ (Fin n → Byte) where
  toFun s i := s.1[i.1]!
  invFun x := ⟨List.ofFn x, List.length_ofFn⟩
  left_inv s := Subtype.ext (List.ext_getElem (by simp [s.2]) fun i _ h => by simp [List.getElem?_eq_getElem h])
  right_inv x := funext fun i => by simp
theorem wd_card (n : ℕ) : Fintype.card (Wd n) = 256 ^ n := (Fintype.card_congr (wdE n)).trans (by simp)
theorem P_unif {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : (TapeTheorems.Law.uniform α).P E = Pr E := by
  simp only [TapeTheorems.Law.P, TapeTheorems.Law.E, TapeTheorems.Law.uniform, ← mul_sum, TapeTheorems.sum_ind, Pr]; ring
theorem Pr_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) : Pr (fun c : α × β => E c.1) = Pr E :=
  (Pr_swap _).trans (Pr_snd_eq E)
theorem Pr_inj {I ι B : Type} [Fintype I] [Fintype ι] [Fintype B] [Nonempty B] {σ : ι → I} (h : Function.Injective σ) (E : (ι → B) → Prop) :
    Pr (fun x : I → B => E (x ∘ σ)) = Pr E :=
  (Pr_equiv ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range σ) fun _ => B).trans (.prodCongr (.arrowCongr (Equiv.ofInjective σ h).symm (.refl _))
    (.refl _))) fun c => E c.1).trans (Pr_fst E)
/-- Byte i of block j. -/
def byt (a : Ans) (z : Fin 512 × Fin 64) : Byte := (a z.1).1[z.2.1]!
theorem Pr_inst {α : Type} (i j : Fintype α) (E : α → Prop) : @Pr α i E = @Pr α j E := by rw [Subsingleton.elim i j]
theorem Pr_slice {ι : Type} [Fintype ι] {σ : ι → Fin 512 × Fin 64} (h : Function.Injective σ) {i : Fintype (ι → Byte)} (E : (ι → Byte) → Prop) :
    Pr (fun a : Ans => E (byt a ∘ σ)) = Pr E := by
  rw [Pr_inst i, ← Pr_inj h E]
  convert Pr_equiv ((Equiv.piCongrRight fun _ : Fin 512 => wdE 64).trans (Equiv.curry _ _ _).symm) fun x => E (x ∘ σ)
  rfl
theorem slice_eq (s : Str) {o n : ℕ} (h : o + n ≤ s.length) : (s.drop o).take n = List.ofFn fun i : Fin n => s[o + i]! :=
  List.ext_getElem (by simp; omega) fun i x _ => by
    have : o + i < s.length := by simp at x; omega
    simp [List.getElem?_eq_getElem this]
/-- n bytes as a number. -/
noncomputable def valE (n : ℕ) : (Fin n → Byte) ≃ Fin (256 ^ n) := .ofBijective (fun x => ⟨val (List.ofFn x), by simpa using val_lt (List.ofFn x)⟩)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => List.ofFn_injective (val_inj (by simp) (congrArg Fin.val e)), by simp⟩)
/-- 16 bytes as a word. -/
def wordE : (Fin 16 → Byte) ≃ F := (wdE 16).symm.trans wordEquiv
theorem word_take (s : Str) (k : ℕ) : F.word s k = F.word ((s.drop (16 * k)).take 16) 0 := by
  simp only [F.word, lane, List.drop_take, List.take_take, List.drop_drop, Nat.mul_zero]
  congr 5 <;> omega
theorem word_bytes (s : Str) {k : ℕ} (h : 16 * k + 16 ≤ s.length) : F.word s k = wordE fun i => s[16 * k + i]! := by
  rw [word_take, slice_eq s h]; rfl
theorem Pr_mod {N m : ℕ} (d : m ∣ N) (h : 0 < N) : Pr (fun x : Fin N => x.1 % m = 0) ≤ 1 / m := by
  obtain ⟨c, rfl⟩ := d
  have m0 : 0 < m := Nat.pos_of_mul_pos_right h
  have c0 : 0 < c := Nat.pos_of_mul_pos_left h
  refine (Pr_le_of_card (n := c) ((card_le_card_of_injOn (fun x => x.1 / m) (t := range c) (fun x _ => by
    simpa using Nat.div_lt_of_lt_mul x.2) fun x a y b (e : _ / _ = _ / _) => Fin.ext ?_).trans_eq (card_range c))).trans_eq (by simp; field_simp)
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at a b
  rw [← Nat.div_add_mod x.1 m, ← Nat.div_add_mod y.1 m, e, a, b]
theorem Pr_low {n m : ℕ} (d : m ∣ 256 ^ n) : Pr (fun x : Fin n → Byte => val (List.ofFn x) % m = 0) ≤ 1 / m :=
  (Pr_equiv (valE n) fun x => x.1 % m = 0).trans_le (Pr_mod d (by positivity))
theorem Pr_str {n : ℕ} (k : Str) : Pr (fun x : Fin n → Byte => List.ofFn x = k) ≤ 1 / 256 ^ n :=
  (Pr_le_of_card (n := 1) (card_le_one.2 fun x a y b => List.ofFn_injective (by simp at a b; rw [a, b]))).trans_eq (by simp)
namespace SealLevels
/-- Ground bits and coins are independent and uniform. -/
theorem coin_law {b n : ℕ} (hb : b < 32) (hn : n < 1022) (E : (Fin n → F) → Prop) :
    Pr (fun a : Ans => ground a b ∧ E fun i => (coins a n)[i.1]!) ≤ 1 / 2 ^ b * Pr E := by
  let σ : Fin 8 ⊕ Fin n × Fin 16 → Fin 512 × Fin 64 := Sum.elim (fun t => (0, ⟨48 + t, by omega⟩)) fun z =>
    (⟨(z.1 + 3) / 4, by omega⟩, ⟨16 * (if z.1.1 = 0 then 2 else (z.1.1 + 3) % 4) + z.2, by split <;> omega⟩)
  have inj : Function.Injective σ := by
    rintro (x | ⟨x, y⟩) (x' | ⟨x', y'⟩) e <;> simp only [σ, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e ⊢ <;> (try split_ifs at e) <;> omega
  let e : (Fin 8 ⊕ Fin n × Fin 16 → Byte) ≃ (Fin 8 → Byte) × (Fin n → F) := (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (.prodCongr (.refl _) ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => wordE)))
  have := (Pr_slice inj fun x => val (List.ofFn (e x).1) % 2 ^ b = 0 ∧ E (e x).2).trans (Pr_equiv e fun c => val (List.ofFn c.1) % 2 ^ b = 0 ∧ E c.2)
  refine ((Pr_congr fun a => and_congr ?_ (iff_of_eq (congrArg E (funext fun i => ?_)))).trans this).trans_le ((Pr_both (E := fun x : Fin 8 → Byte => val (List.ofFn x) % 2 ^ b = 0)).trans
    (mul_le_mul_of_nonneg_right ((Pr_low ((pow_dvd_pow 2 (by omega : b ≤ 8 * 8)).trans (by rw [pow_mul]; rfl))).trans_eq (by simp)) (Pr_nonneg _)))
  · rw [ground, slice_eq _ (by rw [(a 0).2]; decide), beq_iff_eq]; rfl
  · have := i.2
    rw [coins, tab_get _ i.2, tab_get _ (by omega), word_bytes _ (by rw [(a _).2]; split <;> omega),
      show Fin.ofNat 512 ((i + 3) / 4) = ⟨(i + 3) / 4, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]; rfl
theorem coins_eq (a : Ans) (n) : coins a n = .ofFn fun i : Fin n => (coins a n)[i.1]! :=
  Array.ext (by simp [coins]) fun i h _ => by simp [getElem!_pos (coins a n) i h]
theorem lab_law (k : Str) : Pr (fun a : Ans => lab a = k) ≤ 1 / 2 ^ 256 := by
  have := Pr_slice (σ := fun t : Fin 32 => (0, ⟨0 + t, by omega⟩)) (fun x y e => by simpa [Fin.ext_iff] using e) (i := inferInstance) fun x => List.ofFn x = k
  refine ((Pr_congr fun a => ?_).trans this).trans_le ((Pr_str k).trans_eq (by norm_num))
  rw [lab, ← List.drop_zero (l := (a 0).1), slice_eq _ (by rw [(a 0).2]; decide)]; rfl
end SealLevels
end ByteValidator
