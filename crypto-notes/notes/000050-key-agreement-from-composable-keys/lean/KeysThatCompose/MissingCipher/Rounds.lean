import KeysThatCompose.Background.Groups
import KeysThatCompose.Statements.MissingCipher
import Shared.Algebra.Representations.Young.Coxeter

/-!
# A cipher whose keys compose is given by its rounds (Section 5)

The three rules are the standard presentation of the symmetric group. To encrypt under any key, sort it by swapping
neighbors, and apply the round of each swap to the block.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Equiv

namespace Rounds
variable {n : ℕ} {X : Type}

/-- The swap of the letters `i` and `i + 1`. -/
abbrev neighbors (i : Fin n) : Key (n + 1) := swap i.castSucc i.succ

theorem val_neighbors (i : Fin n) (k : Fin (n + 1)) :
    (neighbors i k).val = if k.val = i then i.val + 1 else if k.val = i + 1 then i.val else k.val := by
  simp only [swap_apply_def, apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

/-! ## The three rules -/

theorem braid {i j : Fin n} (next : i.val + 1 = j) :
    neighbors i * neighbors j * neighbors i = neighbors j * neighbors i * neighbors j := by
  ext k
  simp only [Perm.mul_apply, val_neighbors]
  grind

theorem commute {i j : Fin n} (distant : i.val + 2 ≤ j) : neighbors i * neighbors j = neighbors j * neighbors i := by
  ext k
  simp only [Perm.mul_apply, val_neighbors]
  grind

/-- An action is determined by its rounds. -/
theorem action_ext {first second : MulAction (Key (n + 1)) X}
    (same : ∀ i x, first.smul (neighbors i) x = second.smul (neighbors i) x) : first = second := by
  refine MulAction.ext (funext fun g => ?_)
  induction g using Submonoid.dense_induction _ (Perm.mclosure_swap_castSucc_succ n) with
  | one => exact funext fun x => (first.one_smul x).trans (second.one_smul x).symm
  | mem _ round =>
    obtain ⟨i, rfl⟩ := round
    exact funext (same i)
  | mul g h hg hh =>
    exact funext fun x => (first.mul_smul g h x).trans ((congr hg (congrFun hh x)).trans (second.mul_smul g h x).symm)

/-! ## Sorting a key -/

/-- Swapping neighbors that are out of order increases this number. -/
def order (g : Key (n + 1)) : ℕ := ∑ k : Fin (n + 1), k.val * (g k).val

theorem order_le (g : Key (n + 1)) : order g ≤ (n + 1) * (n * n) :=
  (Finset.sum_le_sum fun k _ => Nat.mul_le_mul k.is_le (g k).is_le).trans_eq (by simp)

theorem order_lt {g : Key (n + 1)} {i : Fin n} (descent : g i.succ < g i.castSucc) :
    order g < order (g * neighbors i) := by
  have swapped : order (g * neighbors i) = ∑ k, (neighbors i k).val * (g k).val := by
    rw [order, ← Equiv.sum_comp (neighbors i)]
    simp
  have term (k : Fin (n + 1)) : k.val * (g k).val + (if k = i.castSucc then (g k).val else 0) =
      (neighbors i k).val * (g k).val + if k = i.succ then (g k).val else 0 := by
    simp only [val_neighbors, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    grind
  have total := Finset.sum_congr (rfl (a := Finset.univ)) fun k _ => term k
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at total
  rw [swapped, order]
  omega

theorem eq_one_of_sorted {g : Key (n + 1)} (sorted : ∀ i : Fin n, ¬g i.succ < g i.castSucc) : g = 1 :=
  g.monotone_iff.1 (Fin.monotone_iff_le_succ.2 fun i => not_lt.1 (sorted i))

variable [MulAction (Key (n + 1)) X]

/-- Move one swap from the key to the block. -/
def step (p : Key (n + 1) × X) : Key (n + 1) × X :=
  ((allOf (Fin n)).find? fun i => p.1 i.succ < p.1 i.castSucc).elim p fun i => (p.1 * neighbors i, neighbors i • p.2)

theorem step_spec (p : Key (n + 1) × X) :
    (step p).1 • (step p).2 = p.1 • p.2 ∧ (p.1 = 1 ∧ step p = p ∨ p.1 ≠ 1 ∧ order p.1 < order (step p).1) := by
  rcases found : (allOf (Fin n)).find? fun i => p.1 i.succ < p.1 i.castSucc with _ | i
  · rw [show step p = p by simp only [step, found, Option.elim]]
    exact ⟨rfl, .inl ⟨eq_one_of_sorted fun i => by simpa using List.find?_eq_none.1 found i, rfl⟩⟩
  · have descent : p.1 i.succ < p.1 i.castSucc := by simpa using List.find?_some found
    rw [show step p = (p.1 * neighbors i, neighbors i • p.2) by simp only [step, found, Option.elim]]
    exact ⟨by simp [smul_smul], .inr ⟨fun one => Fin.castSucc_lt_succ.not_gt (one ▸ descent :), order_lt descent⟩⟩

theorem smul_eq_sort (g : Key (n + 1)) (x : X) : g • x = (step^[(n + 1) * (n * n) + 1] (g, x)).2 := by
  have after (k : ℕ) : (step^[k] (g, x)).1 • (step^[k] (g, x)).2 = g • x ∧
      ((step^[k] (g, x)).1 = 1 ∨ k ≤ order (step^[k] (g, x)).1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨same, ⟨one, stays⟩ | ⟨ne, better⟩⟩ := step_spec (step^[k] (g, x))
      · exact ⟨same.trans ih.1, .inl (by rwa [stays])⟩
      · exact ⟨same.trans ih.1, .inr ((ih.2.resolve_left ne).trans_lt better)⟩
  obtain ⟨same, done⟩ := after ((n + 1) * (n * n) + 1)
  rw [← same, done.resolve_right (Nat.lt_succ_of_le (order_le _)).not_ge, one_smul]

/-- With no letters there is nothing to compute. -/
theorem isEfficient_of_succ {C : ∀ n, Cipher (Key n)} (length : PolyTime fun n => (C n).length)
    (encrypt : PTime (ext enc fun n => Key (n + 1) × (C (n + 1)).Block) fun p => p.2.1 • p.2.2) :
    Cipher.IsEfficient C := by
  refine ⟨length, efficient_iff.2 (PDec.branch (c := fun p : Σ n, Key n × (C n).Block => p.1 = 0) (by ptime) ?_ ?_)⟩
  · refine PTree.congr PTime.var.snd.restrict ?_
    rintro ⟨⟨n, g, x⟩, rfl : n = 0⟩
    obtain rfl : g = 1 := Equiv.ext (·.elim0)
    exact congrArg enc (one_smul _ x)
  · have positive : ∀ p : {p : Σ n, Key n × (C n).Block // ¬p.1 = 0}, ∃ q : Σ n, Key (n + 1) × (C (n + 1)).Block,
        enc q = enc (p.1.1 - 1, p.1.2) ∧ enc (p.1.2.1 • p.1.2.2) = enc (q.2.1 • q.2.2)
      | ⟨⟨n + 1, input⟩, _⟩ => ⟨⟨n, input⟩, rfl, rfl⟩
    choose q input output using positive
    have fewer : PTime (ext enc fun n => Key n × (C n).Block) fun p => (p.1 - 1, p.2) := by ptime
    exact PTree.congr (encrypt.pull q (PTree.congr fewer.restrict input)) output

end Rounds

theorem three_rules : ThreeRules := fun n X r => by
  constructor
  · rintro ⟨_, rounds, -⟩
    simp only [funext_iff, Function.comp_apply, ← rounds, smul_smul, ← mul_assoc]
    exact ⟨by simp, fun _ _ next x => congrArg (· • x) (Rounds.braid next),
      fun _ _ distant x => congrArg (· • x) (Rounds.commute distant)⟩
  · rintro ⟨undo, braid, commute⟩
    let round (i _ : Fin (n + 1)) : Perm X :=
      if h : i.val < n then Function.Involutive.toPerm (r ⟨i, h⟩) (congrFun (undo _)) else 1
    have coe {i j : Fin (n + 1)} (next : i.val + 1 = j) : ⇑(round i j) = r ⟨i, by omega⟩ := by
      simp only [round, dite_eq_left (show i.val < n by omega)]
      rfl
    obtain ⟨f, rounds⟩ := Perm.exists_monoidHom_of_coxeter round
      (fun i j ij => DFunLike.coe_injective (by simpa only [Perm.coe_mul, Perm.coe_one, coe ij] using undo _))
      (fun i j k l ij jk kl => DFunLike.coe_injective <| by
        simpa only [Perm.coe_mul, coe ij, coe kl] using commute ⟨i, by omega⟩ ⟨k, by omega⟩ (by simp only; omega))
      fun i j k ij jk => DFunLike.coe_injective <| by
        simpa only [Perm.coe_mul, coe ij, coe jk, Function.comp_assoc] using braid ⟨i, by omega⟩ ⟨j, by omega⟩ ij
    have right (i : Fin n) (x : X) : f (Rounds.neighbors i) x = r i x := by
      rw [rounds i.castSucc i.succ rfl, coe (i := i.castSucc) (j := i.succ) rfl]
      rfl
    exact ⟨.compHom X f, right, fun _ same => Rounds.action_ext fun i x => (same i x).trans (right i x).symm⟩

theorem efficient_rounds_suffice : EfficientRoundsSuffice := fun C length rounds => by
  replace rounds := efficient_iff.1 rounds
  have round {α : Type} {e : α → Complexity.Tree} {n : α → ℕ} {i : ∀ a, Fin (n a)} {x : ∀ a, (C (n a + 1)).Block}
      (hn : PTime e n) (hi : PTime e i) (hx : PTime e x) : PTime e fun a => swap (i a).castSucc (i a).succ • x a :=
    rounds.pull (fun a => ⟨n a, i a, x a⟩) (PTree.node hn (hi.pair hx))
  have short : PTime enc fun n => (C (n + 1)).length := length.ptime.pull (· + 1) (show PTime enc (· + 1) by ptime)
  exact Rounds.isEfficient_of_succ length <|
    PTime.congr (by unfold Rounds.step Rounds.neighbors; ptime [round]) fun p => Rounds.smul_eq_sort p.2.1 p.2.2

end KeysThatCompose
