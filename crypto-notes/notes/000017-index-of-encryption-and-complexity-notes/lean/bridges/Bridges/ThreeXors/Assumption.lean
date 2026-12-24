import Bridges.ThreeXors.Circuits
import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Cryptography.Definitions.Pseudorandomness

/-! # The assumption of Three XORs

Three XORs gives the inverter one long string, in which each position is written with its highest digit first. This string is a
rearrangement of the bits of the tuples, so the assumption is that Goldreich's function is one-way in the shared sense. -/

noncomputable section
namespace Bridges
open Complexity Cryptography Filter

/-- The last `w` binary digits of `v`, highest first. -/
def digits (w v : ℕ) : Str w := fun t => (v / 2 ^ (w - 1 - t) : ℕ)

theorem binaryValue_digits (w v : ℕ) : ThreeXors.binaryValue (n := w) (digits w v) = v % 2 ^ w := by
  induction w generalizing v with
  | zero => simp [ThreeXors.binaryValue, Nat.mod_one]
  | succ w ih =>
    have init : (fun t : Fin w => digits (w + 1) v t.castSucc) = digits w (v / 2) := funext fun t => by
      rw [digits, digits, Nat.div_div_eq_div_mul, ← pow_succ', Fin.val_castSucc, show w + 1 - 1 - t = w - 1 - t + 1 by omega]
    have last : (digits (w + 1) v (Fin.last w)).val = v % 2 := by simp [digits]
    refine (Fin.foldl_succ_last ..).trans ?_
    refine (congrArg₂ (2 * · + ·) ((congrArg (ThreeXors.binaryValue (n := w)) init).trans (ih _)) last).trans ?_
    rw [pow_succ', Nat.mod_mul, add_comm]

variable {n m k : ℕ}

/-- The tuples as one string. -/
def tupleString (G : Tuples n m k) : Str (m * (k * n.log2)) := fun z =>
  let c := finProdFinEquiv.symm z
  digits n.log2 (G c.1 (finProdFinEquiv.symm c.2).1) (finProdFinEquiv.symm c.2).2

theorem nth_block {a b : ℕ} (x : Fin (a * b) → Fin 2) (i : Fin a) (j : Fin b) :
    ThreeXors.nth x (i.val * b + j.val) = x (finProdFinEquiv (i, j)) := by
  have e : i.val * b + j.val = (finProdFinEquiv (i, j)).val := by simp [add_comm, mul_comm]
  rw [e]
  exact dite_eq_left (Fin.is_lt _)

theorem binaryValue_tupleString (hn : 2 ^ n.log2 = n) (G : Tuples n m k) (c : Fin m) (j : Fin k) :
    ThreeXors.binaryValue (fun t => tupleString G (finProdFinEquiv (c, finProdFinEquiv (j, t)))) = G c j := by
  refine Eq.trans (congrArg _ (funext fun t => ?_)) ((binaryValue_digits n.log2 (G c j)).trans ?_)
  · simp only [tupleString, Equiv.symm_apply_apply]
  · rw [hn, Nat.mod_eq_of_lt (G c j).2]

theorem listOutputs_tupleString (hn : 2 ^ n.log2 = n) (P : Str k → F2) (G : Tuples n m k) (x : Str n) :
    ThreeXors.listOutputs (p := k * n.log2) (n := n) (fun w K => P fun i => ThreeXors.keyBitAt w K i.val) m
      (Sum.elim (tupleString G) x) = localFunction P G x := by
  refine funext fun c => congrArg P (funext fun j => ?_)
  refine (congrArg (ThreeXors.nth (k := n) x) (Eq.trans (congrArg _ (funext fun t => ?_))
    (binaryValue_tupleString hn G c j))).trans (dite_eq_left (G c j).2)
  exact (nth_block _ j t).trans (nth_block _ c _)

theorem tupleString_bijective (hn : 2 ^ n.log2 = n) : Function.Bijective (tupleString : Tuples n m k → _) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun G G' h => funext₂ fun c j => Fin.ext ?_, ?_⟩
  · rw [← binaryValue_tupleString hn, ← binaryValue_tupleString hn, h]
  · simp [pow_mul', hn]

theorem isProj_tupleString (hn : 2 ^ n.log2 = n) : IsProj (tupleString : Tuples n m k → _) := fun z => by
  have width : Nat.clog 2 n = n.log2 := (congrArg _ hn.symm).trans (Nat.clog_pow 2 _ one_lt_two)
  let c := finProdFinEquiv.symm z.1
  have := (finProdFinEquiv.symm c.2).2.2
  exact .inl ⟨⟨c.1, (finProdFinEquiv.symm c.2).1, n.log2 - 1 - (finProdFinEquiv.symm c.2).2, by omega⟩, rfl⟩

/-- One-wayness of Goldreich's function, at the sizes `2 ^ j` that `L` allows, is the assumption of Three XORs. -/
theorem goldreichOneWay_of_oneWayFamily {P : Str k → F2} {d : ℕ} {L : ℕ → ℕ → Prop}
    (h : ∀ᶠ u in atTop, ∀ j, L u j →
      OneWayFamily (unif (Tuples (2 ^ u) (2 ^ (u + u / d)) k)) (localFunction P) (2 ^ j) (1 / 2)) :
    ThreeXors.GoldreichOneWay (k := k) P d L := by
  refine (eventually_atTop.1 h).imp fun N h u hu j hj A hA => ?_
  have hn : 2 ^ (2 ^ u).log2 = 2 ^ u := by rw [Nat.log2_two_pow]
  have hard := h u hu j hj (fun p => A (Sum.elim (tupleString p.1) p.2)) <|
    HasCirc.comp_proj (f := fun p : Tuples _ _ k × Str _ => Sum.elim (tupleString p.1) p.2) ((hasCircuit_iff A).1 hA) <|
      .pi fun | .inl z => (IsProj.apply z).comp ((isProj_tupleString hn).comp IsProj.id.fst)
              | .inr i => (IsProj.apply i).comp IsProj.id.snd
  refine (((describes_bits _).pairs (describes_bits _)).prob_le_iff _ _).2 ?_
  rw [← law_bijective (tupleString_bijective hn), show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
  refine le_of_eq_of_le (congrArg (unif (Tuples _ _ k)).ex (funext fun G => Law.pr_congr (unif (Str _)) fun x => ?_)) hard
  exact iff_of_eq (congrArg (fun f : Str _ → Str _ => f (A (Sum.elim (tupleString G) (f x))) = f x)
    (funext (listOutputs_tupleString hn P G)))

theorem isBalanced_iff (P : Str k → F2) : ThreeXors.IsBalanced (k := k) P ↔ (unif (Str k)).pr (P · = 1) = 1 / 2 := by
  rw [← (describes_bits k).prob_eq, show (1 / 2 : ℝ) = (1 / 2 : ℚ) by norm_num, Rat.cast_inj]
  rfl

end Bridges
