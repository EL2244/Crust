import QuantumSponge.Circuit.Cheap
import QuantumSponge.Circuit.Words
import Shared.Complexity.Circuit.Sorting

/-! # Arrays of numbers

Three things are cheap on an array of records: an operation on all of them at once, a pass from one end to the other, and sorting.
The paper's circuits come from Turing machines, by the theorem of Pippenger and Fischer. Here they are put together from these. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable {P : Type} [Scale P] {X α : P → Type} [∀ p, Bits (α p)]

/-- The numbers `a x 0, …, a x rows` are narrow, and their bits are cheap. -/
structure Arr (e : ∀ p, X p → α p) (a : ∀ p, X p → ℕ → ℕ) : Prop where
  narrow : ∃ w, Narrow w ∧ ∀ p x, ∀ i ≤ rows p, a p x i < 2 ^ w p
  words : ∀ w : P → ℕ, Cheap e fun p x (i : Fin (rows p + 1)) => bin (w p) (a p x i)

/-- In a sorted list that has each of the numbers below `m` once, each of them is in its own place. -/
theorem eq_of_sorted {n m : ℕ} {κ : Fin n → ℕ} (sorted : Monotone κ) (all : ∀ j < m, ∃ i, κ i = j)
    (once : ∀ i i', κ i < m → κ i = κ i' → i = i') : ∀ j < m, ∀ i, κ i = j → i.val = j := by
  have below (i : Fin n) {j} (le : j ≤ m) : i.val < j ↔ κ i < j := by
    rw [← Tuple.lt_card_lt_iff_apply_lt_of_monotone sorted,
      card_bij (t := range j) (fun i _ => κ i) (by simp) (by grind) fun k hk => (all k (by grind)).imp (by grind), card_range]
  intro j hj i hi
  have := below i hj.le
  have := below i hj
  omega

namespace Arr
variable {e : ∀ p, X p → α p} {a b c s : ∀ p, X p → ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ} {w : P → ℕ}

theorem intro (hw : Narrow w) (fits : ∀ p x, ∀ i ≤ rows p, a p x i < 2 ^ w p)
    (h : Cheap e fun p x (i : Fin (rows p + 1)) => bin (w p) (a p x i)) : Arr e a :=
  ⟨⟨w, hw, fits⟩, fun m => (h.wire (fun p y (i : Fin (rows p + 1)) (j : Fin (m p)) => Word.bit (y i) j)
    fun _ => .pi fun i => .pi fun j => (isProj_bit j).comp (.apply i)).congr
    fun p x => funext fun i => funext fun j => bit_bin (fits p x i i.is_le) j⟩

theorem congr (h : Arr e a) (eq : ∀ p x, ∀ i ≤ rows p, a p x i = b p x i) : Arr e b :=
  h.narrow.elim fun w hw => intro hw.1 (fun p x i hi => eq p x i hi ▸ hw.2 p x i hi)
    ((h.words w).congr fun p x => funext fun i => congrArg _ (eq p x i i.is_le))

theorem ofWords {f : ∀ p, X p → ℕ → Word (w p)} (hw : Narrow w) (h : Cheap e fun p x (i : Fin (rows p + 1)) => f p x i) :
    Arr e fun p x i => num (f p x i) := intro hw (fun _ _ _ _ => num_lt _) (by simpa only [bin_num] using h)

/-- A fixed table. -/
theorem const (T : P → ℕ → ℕ) (hw : Narrow w) (fits : ∀ p, ∀ i ≤ rows p, T p i < 2 ^ w p) : Arr e fun p _ i => T p i :=
  intro hw (fun p _ => fits p) (.const _)

theorem index : Arr e fun _ _ i => i := const (fun _ i => i) narrow_log fun p _ hi => hi.trans_lt (rows_lt_two_pow p)

theorem reindex (h : Arr e a) (σ : P → ℕ → ℕ) (hσ : ∀ p i, σ p i ≤ rows p) : Arr e fun p x i => a p x (σ p i) :=
  h.narrow.elim fun w hw => intro hw.1 (fun p x _ _ => hw.2 p x _ (hσ p _))
    ((h.words w).wire (fun p y (i : Fin (rows p + 1)) => y ⟨σ p i, Nat.lt_succ_of_le (hσ p i)⟩) fun _ => .pi fun _ => .apply _)

theorem common (ha : Arr e a) (hb : Arr e b) (hc : Arr e c) :
    ∃ w, Narrow w ∧ ∀ p x, ∀ i ≤ rows p, a p x i + b p x i + c p x i < 2 ^ w p := by
  obtain ⟨u, hu, ha⟩ := ha.narrow
  obtain ⟨v, hv, hb⟩ := hb.narrow
  obtain ⟨w, hw, hc⟩ := hc.narrow
  refine ⟨_, ((hu.add hv).add hw).add (narrow_const 2), fun p x i hi => ?_⟩
  have grow {n} (le : n ≤ u p + v p + w p) : 2 ^ n ≤ 2 ^ (u p + v p + w p) := Nat.pow_le_pow_right (by omega) le
  have := (ha p x i hi).trans_le (grow (by omega))
  have := (hb p x i hi).trans_le (grow (by omega))
  have := (hc p x i hi).trans_le (grow (by omega))
  rw [Nat.pow_add 2 _ 2]
  omega

/-- The same operation in every row. -/
theorem op (hg : WordOp g) (ha : Arr e a) (hb : Arr e b) (hc : Arr e c) : Arr e fun p x i => g (a p x i) (b p x i) (c p x i) := by
  obtain ⟨w, hw, fits⟩ := common ha hb hc
  obtain ⟨K, circuit⟩ := hg.circuit
  refine intro hw (fun p x i hi => (hg.le _ _ _).trans_lt (fits p x i hi))
    ((((ha.words w).pair ((hb.words w).pair (hc.words w))).map
      (u := fun p y (i : Fin (rows p + 1)) => bin (w p) (g (num (y.1 i)) (num (y.2.1 i)) (num (y.2.2 i))))
      (fun p => ?_) (hw.const_mul K).perRow).congr fun p x => funext fun i => ?_)
  · refine HasCirc.mono (HasCirc.pi_const (s := K * w p) fun i => ?_) (by rw [Fintype.card_fin])
    have row : IsProj fun y : (Fin (rows p + 1) → Word (w p)) × (Fin (rows p + 1) → Word (w p)) × (Fin (rows p + 1) → Word (w p)) =>
        (y.1 i, y.2.1 i, y.2.2 i) := by fun_prop
    have one := (circuit (w p)).comp_proj row
    dsimp only at one
    exact one
  · have := fits p x i i.is_le
    dsimp only
    rw [num_bin (by omega), num_bin (by omega), num_bin (by omega)]

/-- One pass through the rows. -/
theorem scan (hg : WordOp g) (hc : Arr e c) (ha : Arr e a) (hb : Arr e b) (start : ∀ p x, s p x 0 = c p x 0)
    (step : ∀ p x, ∀ i < rows p, s p x (i + 1) = g (s p x i) (a p x i) (b p x i)) : Arr e s := by
  obtain ⟨w, hw, fits⟩ : ∃ w, Narrow w ∧ ∀ p x, ∀ i ≤ rows p, s p x i + a p x i + b p x i < 2 ^ w p := by
    obtain ⟨w, hw, fits⟩ := common hc ha hb
    have slow (p x i) : i ≤ rows p → s p x i + a p x i + b p x i < (i + 1) * 2 ^ w p := by
      induction i with
      | zero => intro hi; simpa [start] using fits p x 0 hi
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have := fits p x _ hi
        have := hg.le (s p x i) (a p x i) (b p x i)
        rw [step p x i hi, Nat.succ_mul (i + 1)]
        omega
    refine ⟨_, narrow_log.add hw, fun p x i hi => (slow p x i hi).trans_le ?_⟩
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (hi.trans_lt (rows_lt_two_pow p))
  obtain ⟨K, circuit⟩ := hg.circuit
  choose u hu spec using fun p => hasCirc_scan (circuit (w p)) (rows p)
  have inputs := ((hc.words w).pair ((ha.words w).pair (hb.words w))).wire
    (fun p y => (y.1 0, fun i : Fin (rows p + 1) => (y.2.1 i, y.2.2 i))) fun _ => by fun_prop
  refine intro hw (fun p x i hi => by have := fits p x i hi; omega) ((inputs.map hu (hw.const_mul K).perRow).congr fun p x => ?_)
  refine Eq.trans ?_ (spec p (fun i => bin (w p) (s p x i)) (fun i => (bin (w p) (a p x i), bin (w p) (b p x i))) fun i hi => ?_)
  · simp only [start]; rfl
  · have := fits p x i hi.le
    dsimp only
    rw [num_bin (by omega), num_bin (by omega), num_bin (by omega), step p x i hi]

/-- If each address below `m` occurs once, then sorting moves the values to these addresses. -/
theorem scatter (ha : Arr e a) (hb : Arr e b) (m : ∀ p, X p → ℕ) (all : ∀ p x, ∀ j < m p x, ∃ i ≤ rows p, a p x i = j)
    (once : ∀ p x, ∀ i ≤ rows p, ∀ i' ≤ rows p, a p x i < m p x → a p x i = a p x i' → i = i') :
    ∃ c, Arr e c ∧ ∀ p x, ∀ i ≤ rows p, a p x i < m p x → c p x (a p x i) = b p x i := by
  obtain ⟨w, hw, fits⟩ := common ha hb hb
  let records p x (i : Fin (rows p + 1)) : Word (w p) × Word (w p) := (bin (w p) (a p x i), bin (w p) (b p x i))
  have unsorted : Cheap e records := ((ha.words w).pair (hb.words w)).wire (fun p y (i : Fin (rows p + 1)) => (y.1 i, y.2 i))
    fun _ => by fun_prop
  have sorted := unsorted.map (fun p => Batcher.hasCirc_sort (key := fun y : Word (w p) × Word (w p) => num y.1)
      ((hasCirc_num_lt (w p)).comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd.fst)) (rows p + 1))
    (((hw.const_mul 10).log_mul 2).perRow.mono fun p => le_of_le_of_eq (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.clog_le_of_le_pow (rows_lt_two_pow p)) 2)
      (Nat.mul_le_mul_left _ (by simp only [len_prod, len_fun, Fintype.card_fin, len_F2]; omega))) (Nat.mul_left_comm _ _ (10 * w p)))
  let out p x (i : ℕ) : Word (w p) := if h : i < rows p + 1 then (Batcher.sort (fun y => num y.1) (records p x) ⟨i, h⟩).2 else 0
  refine ⟨fun p x i => num (out p x i), ofWords hw ((sorted.wire (fun p y (i : Fin (rows p + 1)) => (y i).2)
    fun _ => .pi fun i => (IsProj.apply i).snd).congr fun p x => funext fun i => by simp only [out, dite_eq_left i.2]), fun p x i hi small => ?_⟩
  obtain ⟨σ, hσ⟩ := Batcher.sort_perm (fun y => num y.1) (records p x)
  have mono := Batcher.sort_monotone (fun y => num y.1) (records p x)
  have key (j : Fin (rows p + 1)) : num (records p x j).1 = a p x j := num_bin (by have := fits p x j j.is_le; omega)
  simp only [hσ, Function.comp, key] at mono
  have place := eq_of_sorted mono (m := m p x)
    (fun j hj => (all p x j hj).elim fun i h => ⟨σ.symm ⟨i, Nat.lt_succ_of_le h.1⟩, by simpa using h.2⟩)
    (fun j j' lt eq => σ.injective (Fin.ext (once p x _ (σ j).is_le _ (σ j').is_le lt eq))) _ small
    (σ.symm ⟨i, Nat.lt_succ_of_le hi⟩) (by simp)
  rw [← place]
  simp only [out, dite_eq_left (Fin.is_lt _), hσ, Function.comp, Fin.eta, Equiv.apply_symm_apply]
  exact num_bin (n := b p x i) (by have := fits p x i hi; omega)

end Arr

end QuantumSponge.Circuit
