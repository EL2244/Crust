import EKEM.Costs.Symbols
import EKEM.Costs.Instance
import EKEM.Straight.Options
import EKEM.Hashing.Matrix
import EKEM.Scheme.KeyEncoding

/-! # The cost of turning hash values into a half and into a code -/

noncomputable section
namespace EKEM
open Complexity Finset Matrix

variable {α β : Type} [Bits α] [Bits β] {s m : ℕ}

/-! ## Halves -/

/-- Compare two numbers, from the least significant bit up. The condition `x.2` breaks a tie. -/
theorem straight_less (m : ℕ) : Straight (fun x : ((Fin m → Bool) × (Fin m → Bool)) × Prop =>
    number (.ofFn x.1.1) < number (.ofFn x.1.2) ∨ number (.ofFn x.1.1) = number (.ofFn x.1.2) ∧ x.2) (12 * m) := by
  induction m with
  | zero => exact (Straight.free Prod.snd).congr (by simp)
  | succ m ih =>
    have input := Straight.free fun x : ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) × Prop => x
    refine ((ih.comp ((input.then_free fun x => (fun i : Fin m => x.1.1 i.succ, fun i : Fin m => x.1.2 i.succ)).pair
      ((input.then_free fun x => (x.1.1 0, x.1.2 0, x.2)).small fun b =>
        b.1.toNat < b.2.1.toNat ∨ b.1.toNat = b.2.1.toNat ∧ b.2.2))).congr fun x => ?_).mono (by add_up)
    have := (x.1.1 0).toNat_le
    have := (x.1.2 0).toNat_le
    simp only [List.ofFn_succ, number_cons]
    by_cases h : x.2 <;> simp only [h, and_true, and_false, or_false, eq_iff_iff] <;> omega

theorem Straight.card_le {p : α → Fin m → Prop} [∀ x, DecidablePred (p x)] (hp : Straight p s) (k : ℕ)
    (hm : m < 2 ^ 14 := by add_up) (hk : k < 2 ^ 14 := by add_up) :
    Straight (fun x => #{j | p x j} ≤ k) (s + filterCost 14 1) := by
  refine (((hp.filter (const fun _ => False) True (k + 1) 14 hm hk).then_free (· (.last k))).congr fun x => ?_).mono
    (by rw [len_prop]; omega)
  have : #{j | p x j} = ((List.finRange m).filter (p x ·)).length := rfl
  rw [this, List.map_const', List.getD_eq_getElem?_getD, List.getElem?_replicate, Fin.val_last]
  split_ifs <;> simp <;> omega

theorem straight_readHalf :
    ∃ g : (Fin (8 * 46 * n) → Bool) → Finset (Fin n), Straight g (2 ^ 40) ∧ ∀ s, (g fun i => s i) = readHalf s := by
  refine ⟨fun v => readHalf (padded (.ofFn v)), ?_, fun s => ?_⟩
  · have value (i : Fin n) := (Straight.free fun v : Fin (8 * 46 * n) → Bool => v).ofFn.read
      fun b : Fin (8 * 46) => 8 * (46 * i + (45 - b.val / 8)) + b.val % 8
    refine (Straight.finset ((Straight.vector fun i => (Straight.vector fun j => (straight_less _).comp
      (((value i).pair (value j)).pair (.const (i < j)))).card_le (half - 1)).congr fun v => funext fun i => ?_)).mono
      (by add_up [filterCost.eq_1])
    simp only [readHalf, first_eq_ofFn, mem_filter, mem_univ, true_and,
      Nat.le_sub_one_iff_lt (half_eq ▸ Nat.succ_pos _ : 0 < half)]
  · have same (i : Fin n) :
        (first (8 * 46) fun b => padded (first (8 * 46 * n) s) (8 * (46 * i + (45 - b / 8)) + b % 8)) =
          first (8 * 46) fun b => s (8 * (46 * i + (45 - b / 8)) + b % 8) :=
      first_eq_first.2 fun b _ => by rw [padded_first, decide_eq_true (by omega), Bool.true_and]
    simp only [← first_eq_ofFn, readHalf, same]

/-! ## First codes -/

/-- The symbols that rejection sampling gives, as far as there are any. -/
theorem straight_readSymbols : Straight (fun (v : Fin (16 * samples) → Bool) (j : Fin (3 * samples)) =>
    (readSymbols (padded (.ofFn v)))[j.val]?) (2 ^ 39) := by
  have all := ((Straight.free fun v : Fin (16 * samples) → Bool => v).ofFn.read
    fun p : Fin samples × Fin 16 => 16 * p.1 + p.2).then_free fun v i b => v (i, b)
  let digits (x : ℕ) (d : Fin 3) : Option F := [(x : F), (x / 37 : ℕ), (x / 37 ^ 2 : ℕ)][d.val]?
  refine ((((all.map fun v => number (.ofFn v) < 37 ^ 3).filter (all.map fun v => digits (number (.ofFn v)))
    (fun _ => none)
    samples 25 (by add_up [samples_def]) (by add_up [samples_def])).then_free
    fun v (j : Fin (3 * samples)) => v ⟨j / 3, by omega⟩ ⟨j % 3, by omega⟩).congr fun v => funext fun j => ?_).mono
    (by add_up [samples_def, filterCost.eq_1])
  conv_rhs => rw [← Nat.div_add_mod j 3, readSymbols, getElem?_flatMap (a := 3) (fun _ => rfl) _ _ (by omega),
    ← List.map_coe_finRange_eq_range]
  simp only [List.map_map, List.filter_map, Function.comp_def, first_eq_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  generalize (List.filter _ (List.finRange samples))[j.val / 3]? = o
  cases o <;> rfl

theorem isProj_entry (p) : IsProj (entryOf · p) := by
  rcases p with ⟨i, j⟩ | i
  exacts [fun b => bit_mem_inputs (α := FirstCode) (Sum.inl ⟨i, j, b⟩), (IsProj.apply i).comp IsProj.id.snd]

open Classical in
/-- The first code with the given symbols. -/
def ofSymbols (σ : Fin freeEntries.length → F) : FirstCode :=
  let read p := if h : ∃ k, freeEntries.get k = p then σ h.choose else 0
  (.of fun i j => read (.inl (i, j)) - read (.inl (j, i)), fun i => read (.inr i))

theorem ofSymbols_entry {M : FirstCode} (h : Admissible M.1) :
    (ofSymbols fun k => entryOf M (freeEntries.get k)) = M := by
  classical
  have read (p) [Decidable (∃ k, freeEntries.get k = p)] :
      (if h : ∃ k, freeEntries.get k = p then entryOf M (freeEntries.get h.choose) else 0) =
        if p ∈ freeEntries then entryOf M p else 0 := by
    simp only [List.mem_iff_get]
    split_ifs with h
    exacts [congrArg _ h.choose_spec, rfl]
  have corner (i j : Fin R) (hi : ¬ i.val < half + w) (hj : ¬ j.val < half + w) : M.1 i j = 0 := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp_all [h.2]
  simp only [ofSymbols, read, inl_mem_freeEntries]
  refine Prod.ext (funext₂ fun i j => ?_) (funext fun i => ite_eq_left (inr_mem_freeEntries i))
  have := corner i j
  have := skew_apply h.1 i j
  have := skew_diagonal h.1 i
  simp only [of_apply, entryOf, Option.elim]
  grind

theorem straight_ofSymbols : Straight ofSymbols (2 ^ 32) := by
  classical
  have read := Straight.free (fun (σ : Fin freeEntries.length → F) p => if h : ∃ k, freeEntries.get k =
      p then σ h.choose else 0)
    (.pi fun p => by split_ifs <;> fun_prop)
  have T : Straight (β := Matrix (Fin R) (Fin R) F) _ _ :=
    ((read.then_free fun v (p : Fin R × Fin R) => (v (.inl (p.1, p.2)), v (.inl (p.2, p.1)))).map fun c =>
      c.1 - c.2).then_free
      (γ := Fin R → Fin R → F) fun v i j => v (i, j)
  exact ((T.pair (read.then_free fun v i => v (.inr i))).congr fun σ => by unfold ofSymbols; congr!).mono (by add_up)

theorem straight_admissible : Straight Admissible (2 ^ 34) := by
  have T := Straight.free fun T : Fin R → Fin R → F => T
  have skew := (T.then_free fun T i j => T j i).eq
    (((T.then_free fun T (p : Fin R × Fin R) => T p.1 p.2).map Neg.neg).then_free fun v i j => v (i, j))
  have corner := (T.then_free fun T (i j : Fin w) => T (i.natAdd _) (j.natAdd _)).eq (.const 0)
  exact ((skew.and corner).congr fun T => propext (and_congr Iff.rfl ⟨congrFun₂, funext₂⟩)).mono (by add_up)

theorem straight_readMatrix :
    ∃ g : (Fin (16 * samples) → Bool) → Option FirstCode, Straight g (2 ^ 42) ∧ ∀ s, (g fun i => s i) =
      readMatrix s := by
  refine ⟨fun v => readMatrix (padded (.ofFn v)), ?_, fun s => ?_⟩
  · have few : freeEntries.length ≤ 3 * samples := by rw [length_freeEntries, samples_def]; omega
    have iff (M : FirstCode) (l : List F) : matrixSymbols M <+: l ↔
        (fun k : Fin freeEntries.length => l[k.val]?) = fun k => some (entryOf M (freeEntries.get k)) := by
      simp [matrixSymbols_eq, List.prefix_iff_getElem?, funext_iff, Fin.forall_iff]
    have symbols := straight_readSymbols.then_free fun v (k : Fin freeEntries.length) => v (k.castLE few)
    have M := straight_ofSymbols.comp (symbols.map (·.getD 0))
    refine (M.solution (((straight_admissible.comp (M.then_free (·.1))).and (symbols.eq
      (M.then_free (fun M k => some (entryOf M (freeEntries.get k)))
        (.pi fun _ => isProj_some (isProj_entry _))))).congr
        fun v => propext (and_congr_right' (iff _ _).symm)) fun v M h => ?_).mono
      (by clear * -; add_up [length_freeEntries])
    exact (ofSymbols_entry h.1).symm.trans
      (congrArg _ (funext fun k => (congrArg (·.getD 0) (congrFun ((iff M _).1 h.2) k)).symm))
  · suffices readSymbols (padded (first (16 * samples) s)) =
      readSymbols s by simp only [← first_eq_ofFn, readMatrix, this]
    exact congrArg (fun l => List.flatMap _ (List.filter _ l)) <| List.map_congr_left fun i hi => congrArg _ <|
      first_eq_first.2 fun b _ => by
        rw [padded_first, decide_eq_true (by have := List.mem_range.1 hi; omega), Bool.true_and]

/-- Each bit of a planted hash value depends on three symbols. -/
theorem straight_plant (s : ℕ → Bool) : Straight (fun (M : FirstCode) (k : Fin maxQuery) => plant M s k) (2 ^ 54) := by
  have entries := Straight.pi fun p => (Straight.free _ (isProj_entry p)).small (· - entryOf ((readMatrix s).getD 0) p)
  have shifted : Straight (fun M : FirstCode => M - (readMatrix s).getD 0) _ :=
    entries.then_free (γ := (Fin R → Fin R → F) × (Fin R → F)) fun v =>
      (fun i j => v (.inl (i, j)), fun i => v (.inr i))
  have bit (k : ℕ) : Straight (fun M => addSymbols (matrixSymbols M) s k) _ :=
    ((Straight.free (fun M (d : Fin 3) => (freeEntries.map (entryOf M)).getD (3 * accepted s (k / 16) + d) 0)
      (.pi fun _ => (Laid.map freeEntries entryOf isProj_entry).isProj _)).small fun y =>
      (if k / 16 < samples ∧ sample s (k / 16) < 37 ^ 3 then
        ∑ d : Fin 3, 37 ^ d.val * (((sample s (k / 16) / 37 ^ d.val : ℕ) : F) + y d).val
      else sample s (k / 16)).testBit (k % 16)).congr fun M => by
      simp only [addSymbols, shiftedSample, sum_range, matrixSymbols_eq]
  exact ((Straight.vector fun k : Fin maxQuery => bit k).comp shifted).mono (by add_up [maxQuery_def, Fintype.card_sum])

end EKEM
