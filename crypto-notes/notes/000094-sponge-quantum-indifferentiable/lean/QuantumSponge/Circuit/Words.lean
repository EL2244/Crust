import QuantumSponge.Definitions.Constructions
import Shared.Complexity.Circuit.Numbers

/-! # Operations on binary numbers with a linear number of gates -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity

theorem ofFn_getD {α : Type} {l : List α} {n : ℕ} (short : l.length ≤ n) (d : α) :
    (List.ofFn fun i : Fin n => l.getD i d) = l ++ List.replicate (n - l.length) d :=
  List.ext_getElem (by simp [short]) fun i _ _ => by by_cases h : i < l.length <;> simp [List.getElem_append, h]

theorem bit_bin {w n : ℕ} (h : n < 2 ^ w) (j : ℕ) : Word.bit (bin w n) j = binDigit n j := by
  by_cases hj : j < w
  · exact dite_eq_left hj
  · rw [Word.bit, dite_eq_right hj, binDigit, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl

theorem binDigit_num {w : ℕ} (s : Word w) (j : ℕ) : binDigit (num s) j = s.bit j := by rw [← bit_bin (num_lt s), bin_num]

theorem num_zero_word {w : ℕ} : num (0 : Word w) = 0 := by simp [num]

theorem bin_zero_word {w : ℕ} : bin w 0 = 0 := by simpa only [num_zero_word] using bin_num (0 : Word w)

theorem num_eq_zero_iff {w : ℕ} {s : Word w} : num s = 0 ↔ s = 0 :=
  ⟨fun h => num_injective (h.trans num_zero_word.symm), fun h => h ▸ num_zero_word⟩

theorem num_complement {w : ℕ} (s : Word w) : num (s + 1) + num s + 1 = 2 ^ w := by
  induction w with
  | zero => simp [num]
  | succ w ih =>
    have top : 2 ^ w * ((s + 1) (Fin.last w)).val + 2 ^ w * (s (Fin.last w)).val = 2 ^ w := by
      rw [← Nat.mul_add, Pi.add_apply, Pi.one_apply, (by decide : ∀ a : Bit, (a + 1).val + a.val = 1), Nat.mul_one]
    have rest : num (Fin.init (s + 1)) + num (Fin.init s) + 1 = 2 ^ w := ih (Fin.init s)
    rw [num_succ, num_succ s, Nat.pow_succ]
    omega

/-- An operation on three numbers that has circuits of linear size, and whose result is at most their sum. -/
structure WordOp (g : ℕ → ℕ → ℕ → ℕ) : Prop where
  le : ∀ a b c, g a b c ≤ a + b + c
  circuit : ∃ K, ∀ w, HasCirc (fun v : Word w × Word w × Word w => bin w (g (num v.1) (num v.2.1) (num v.2.2))) (K * w)

variable {α : Type} [Bits α] {w s t : ℕ} {f g : α → Word w}

theorem hasCirc_add (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun x => bin w (num (f x) + num (g x))) (5 * w + (s + t)) :=
  (IsProj.pi (f := fun (y : Word (w + 1)) (i : Fin w) => y i.castSucc) fun _ => IsProj.apply _).comp_circ
    ((hasCirc_num_add w).comp (hf.prodMk hg))

theorem hasCirc_lt (w : ℕ) : HasCirc (fun v : Word w × Word w × Word w => decide (num v.1 < num v.2.1)) (4 * w) :=
  (hasCirc_num_lt w).comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.fst)

theorem WordOp.add : WordOp fun a b _ => a + b :=
  ⟨fun _ _ _ => Nat.le_add_right _ _, 5, fun _ => hasCirc_add (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.fst.hasCirc⟩

/-- Keeps `a` if it is below `b`, and otherwise replaces it by `c`. -/
theorem WordOp.replace : WordOp fun a b c => if a < b then a else c :=
  ⟨fun _ _ _ => by split_ifs <;> omega, 7, fun w =>
    (((hasCirc_lt w).ifThenElse (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.snd.hasCirc).congr fun v => by
      split_ifs <;> exact bin_num _).mono (by simp only [len_fun, Fintype.card_fin, len_F2]; omega)⟩

/-- The difference is the complement of a sum with a complement. -/
theorem WordOp.sub : WordOp fun a b _ => a - b := by
  refine ⟨fun _ _ _ => by omega, 14, fun w => ?_⟩
  have const (c : Word w) : HasCirc (fun _ : Word w × Word w × Word w => c) 0 := (IsProj.const c).hasCirc
  refine (((hasCirc_lt w).ifThenElse (const 0) ((hasCirc_add ((IsProj.id.fst.hasCirc (s := 0)).add (const 1))
    (IsProj.id.snd.fst.hasCirc (s := 0))).add (const 1))).congr fun v => ?_).mono
    (by simp only [len_fun, Fintype.card_fin, len_F2]; omega)
  split_ifs with lt
  · rw [Nat.sub_eq_zero_of_le lt.le, bin_zero_word]
  · have first := num_complement v.1
    have second := num_complement (bin w (num (v.1 + 1) + num v.2.1))
    rw [num_bin (by omega)] at second
    exact (congrArg (bin w) (by omega)).trans (bin_num _)

/-- One pass over a list, with one copy of the circuit for each step. -/
theorem hasCirc_scan {β δ : Type} [Bits β] [Bits δ] {step : β × δ → β} (h : HasCirc step s) (n : ℕ) :
    ∃ g : β × (Fin (n + 1) → δ) → Fin (n + 1) → β, HasCirc g ((n + 1) * s) ∧
      ∀ (u : ℕ → β) (d : ℕ → δ), (∀ i < n, u (i + 1) = step (u i, d i)) → g (u 0, fun i => d i) = fun i : Fin (n + 1) => u i := by
  let run (x : β × (Fin (n + 1) → δ)) : Fin (n + 1) → β := Fin.induction x.1 fun i acc => step (acc, x.2 i.castSucc)
  let rule (i : Fin (n + 1)) (y : (β × (Fin (n + 1) → δ)) × (Fin (n + 1) → β)) : β :=
    Fin.cases y.1.1 (fun j => step (y.2 j.castSucc, y.1.2 j.castSucc)) i
  refine ⟨run, (HasCirc.rank (s := s) Fin.val (step := rule) (fun i => ?_) (fun i x v v' same => ?_) fun x i => ?_).mono (by simp),
    fun u d eq => funext fun i => ?_⟩
  · induction i using Fin.cases with
    | zero => exact IsProj.id.fst.fst.hasCirc
    | succ j => exact h.comp_proj (by fun_prop)
  · induction i using Fin.cases with
    | zero => rfl
    | succ j => simp only [rule, Fin.cases_succ, same j.castSucc (Nat.lt_succ_self _)]
  · induction i using Fin.cases <;> rfl
  · induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (congrArg (fun a => step (a, d j)) ih).trans (eq j j.2).symm

end QuantumSponge.Circuit
