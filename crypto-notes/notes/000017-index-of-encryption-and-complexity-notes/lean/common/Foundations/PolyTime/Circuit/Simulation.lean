import Foundations.PolyTime.Circuit.ClassW
import Foundations.PolyTime.Circuit.Threshold
import Foundations.PolyTime.Program.Fold

/-! Proves that a threshold gate lies in the class W and that computed functions of the number of ones arise
from trees of adding gates. Also indexes threshold circuit gates by layer and position. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {X Y Z ι : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
  [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))] [∀ a, Coded (ι a)]
variable {d : ℕ} {m s : α → ℕ} {f : ∀ a, X a → Y a}

/-! ## Numbering the gates -/

/-- The gates are indexed by layer and position, and each has exactly `s a` inputs. -/
theorem UThr.exists_numbered (h : UThr e f d s) (hs : PTime e s) :
    ∃ (w : ∀ a, Fin d × Fin (s a) → Fin (s a) → (Idx (X a) ⊕ F2) ⊕ Fin d × Fin (s a))
      (neg : ∀ a, Fin d × Fin (s a) → Fin (s a) → F2) (θ : ∀ a, Fin d × Fin (s a) → ℕ)
      (out : ∀ a, Idx (Y a) → (Idx (X a) ⊕ F2) ⊕ Fin d × Fin (s a)) (g : ∀ a, Fin d × Fin (s a) → X a → F2),
      PTime e w ∧ PTime e neg ∧ PTime e θ ∧ (PTime (ext e fun a => Idx (Y a)) fun p => out p.1 p.2) ∧ ∀ a,
        (∀ p j q, w a p j = .inr q → q.1 < p.1) ∧
        (∀ p x, g a p x = threshold (neg a p) (θ a p) fun j => (w a p j).elim (wire · x) (g a · x)) ∧
        ∀ x j, bit j (f a x) = (out a j).elim (wire · x) (g a · x) := by
  classical
  obtain ⟨G, _, _, lay, ins, θ, out, val, hX, hlay, hins, hθ, hout, h⟩ := h
  have hG := hlay.listed
  -- the gates of a layer, ordered by their codes; the maps from gates to numbers and from numbers to gates
  let row (a) (l : Fin d) : List (G a) := sorted (Finset.univ.filter fun k => lay a k = l)
  have mem_row (a k) : k ∈ row a (lay a k) := by simp [row]
  have lt (a k) : (row a (lay a k)).idxOf k < s a :=
    (List.idxOf_lt_length_of_mem (mem_row a k)).trans_le ((length_sorted _).trans_le ((h a).1 _))
  let number (a) : (Idx (X a) ⊕ F2) ⊕ G a → (Idx (X a) ⊕ F2) ⊕ Fin d × Fin (s a) :=
    Sum.elim .inl fun k => .inr (lay a k, ⟨_, lt a k⟩)
  let gate (a) (p : Fin d × Fin (s a)) : Option (G a) := (row a p.1)[p.2.1]?
  let lits (a) (p : Fin d × Fin (s a)) := (gate a p).elim [] fun k => (ins a k).map fun c => (number a c.1, c.2)
  have hrow : PTime e row := by unfold row; ptime
  have hnumber : PTime e number := by unfold number; ptime
  have hgate : PTime e gate := by unfold gate; ptime
  have hlits : PTime e lits := by unfold lits; ptime
  refine ⟨fun a p j => ((lits a p).getD j (.inl (.inr 0), 0)).1, fun a p j => ((lits a p).getD j (.inl (.inr 0), 0)).2,
    fun a p => (gate a p).elim 0 (θ a), fun a j => number a (out a j), fun a p x => (gate a p).elim 1 (val a · x),
    by ptime, by ptime, by ptime, by ptime, fun a => ?_⟩
  obtain ⟨-, fan, lower, value, res⟩ := h a
  have val_number (x w) : (number a w).elim (wire · x) (fun p => (gate a p).elim 1 (val a · x)) =
      w.elim (wire · x) (val a · x) := by
    rcases w with w | k
    · rfl
    · simp [number, gate, List.getElem?_idxOf (mem_row a k)]
  refine ⟨fun p j q eq => ?_, fun p x => ?_, fun x j => (res x j).trans (val_number x _).symm⟩
  · beta_reduce at eq
    have mem : (lits a p).getD j (.inl (.inr 0), 0) ∈ lits a p := by
      by_contra h
      rw [List.getD_eq_default _ _ (not_lt.1 fun lt => h (List.getD_eq_getElem _ _ lt ▸ List.getElem_mem lt))] at eq
      cases eq
    generalize (lits a p).getD j _ = c at mem eq
    cases hk : gate a p with
    | none => simp [lits, hk] at mem
    | some k =>
      obtain ⟨⟨w | k', b⟩, hc, rfl⟩ : ∃ c' ∈ ins a k, (number a c'.1, c'.2) = c := by
        simpa only [lits, hk, Option.elim, List.mem_map] using mem
      · cases eq
      · cases eq
        have : lay a k = p.1 := by simpa [row] using List.mem_of_getElem? hk
        exact this ▸ lower k _ hc k' rfl
  · rw [← listThreshold_eq_threshold _ (v := Sum.elim (wire · x) fun p => (gate a p).elim 1 (val a · x))
      (by unfold lits; cases gate a p <;> simp [fan]) (by simp [wire])]
    unfold lits
    beta_reduce
    cases gate a p with
    | none => rfl
    | some k => exact (value k x).trans ((listThreshold_map ..).trans (congrArg _ (funext (val_number x)))).symm

/-! ## Simulation in other models -/

/-- Any computed function of the number of ones is obtained from a tree whose gates each add `k` binary
numbers of `b` digits. -/
theorem uW_count_tree {k b : α → ℕ} (hk : PTime e k) (hb : PTime e b) (bd : PBound e fun a => 2 ^ b a)
    (pos : ∀ a, 1 ≤ k a) (hm : ∀ a, k a * b a ≤ m a) (c : ℕ) (lt : ∀ a, k a ^ (c + 1) < 2 ^ b a) {φ : ∀ a, ℕ → Z a}
    (hZ : Listed e fun a => Idx (Z a)) (hφ : PTime (ext e fun a => Idx (Z a) × ℕ) fun p => bit p.2.1 (φ p.1 p.2.2))
    (le : ∀ a, len (Z a) ≤ b a) :
    UW e (fun a (y : (Fin (c + 1) → Fin (k a)) → F2) => φ a (∑ i, (y i).val)) (c + 1)
      (fun a => k a ^ (c + 1) * b a) m := by
  have paths (c : ℕ) : Listed e fun a => Fin c → Fin (k a) := .piConst _ (.fin hk)
  have step {c : ℕ} (lt : ∀ a, k a ^ c < 2 ^ b a) {Z : α → Type} [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]
      {φ : ∀ a, ℕ → Z a} (hZ : Listed e fun a => Idx (Z a))
      (hφ : PTime (ext e fun a => Idx (Z a) × ℕ) fun p => bit p.2.1 (φ p.1 p.2.2)) (le : ∀ a, len (Z a) ≤ b a)
      (ih : UW e (fun a (y : (Fin c → Fin (k a)) → F2) => bin (b a) (∑ i, (y i).val)) c (fun a => k a ^ c * b a) m) :
      UW e (fun a (y : (Fin (c + 1) → Fin (k a)) → F2) => φ a (∑ i, (y i).val)) (c + 1)
        (fun a => k a ^ (c + 1) * b a) m := by
    have := paths c
    have := paths (c + 1)
    have subtree : UAffine (ext e fun a => Fin (k a))
        fun p (y : (Fin (c + 1) → Fin (k p.1)) → F2) (i : Fin c → Fin (k p.1)) => y (Fin.cons p.2 i) := by ptime
    have inner := UW.pi (n := fun a => k a ^ c * b a)
      (f := fun a (y : (Fin (c + 1) → Fin (k a)) → F2) (j : Fin (k a)) => bin (b a) (∑ i, (y (Fin.cons j i)).val))
      (by ptime) (.fin hk) ((ih.pull Sigma.fst ptree_ext).comp_affine subtree (by ptime))
    have total : PTime (ext e fun a => Idx (Z a) × (Idx (Fin (k a) → Fin (b a) → F2) → F2)) fun p =>
        ∑ j, num fun i => p.2.2 ⟨j, i, ()⟩ := by ptime
    refine (((inner.mono le_rfl (fun a => ?_) fun _ => le_rfl).gate (φ := fun a z => φ a (∑ j, num (z j)))
      (ψ := fun a j v => bit j (φ a (∑ j, num fun i => v ⟨j, i, ()⟩))) (by ptime) hZ
      (by ptime) (fun _ _ _ => rfl) (by simpa using hm) fun a =>
      (le a).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (pos a)))).congr fun a y => congrArg (φ a) ?_)
    · rw [Fintype.card_fin, ← mul_assoc, ← pow_succ']
    · rw [← (Fin.consEquiv fun _ => Fin (k a)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => (num_bin (lt_of_le_of_lt ?_ (lt a))).symm
      exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ =>
        Nat.le_of_lt_succ (y (Fin.cons j i)).val_lt).trans_eq (by simp)
  have lower {c : ℕ} (lt : ∀ a, k a ^ (c + 1) < 2 ^ b a) (a) : k a ^ c < 2 ^ b a :=
    (Nat.pow_le_pow_right (pos a) c.le_succ).trans_lt (lt a)
  refine step (lower lt) hZ hφ le ?_
  replace lt := lower lt
  induction c with
  | zero =>
    have := paths 0
    have empty : IsEmpty (Σ _ : α, Fin 0) := ⟨fun p => p.2.elim0⟩
    have root : PTime e fun a => (default : Fin 0 → Fin (k a)) := .lam (.const _) .of_isEmpty
    refine (UAffine.uW (f := fun a (y : (Fin 0 → Fin (k a)) → F2) i => y default * bin (b a) 1 i) (by ptime)
      (by ptime)).congr fun a y => funext fun i => ?_
    rw [Fintype.sum_unique]
    rcases F2.eq_zero_or_one (y default) with h | h <;> simp [h, bin, binDigit, ZMod.val_one]
  | succ c ih =>
    refine step (lower lt) (by ptime) ?_ (by simp) (ih (lower lt))
    ptime

/-- A threshold gate lies in the class W. -/
theorem uW_threshold [∀ a, Fintype (ι a)] {k : α → ℕ} {c : ℕ} (hι : Listed e ι) (hkt : PTime e k)
    (hk : ∀ a, Fintype.card (ι a) ≤ k a ^ c) (pos : ∀ a, 0 < k a ^ c)
    (hm : ∀ a, k a * (Nat.log 2 (k a ^ c) + 1) ≤ m a) (hc : 1 ≤ c) {neg : ∀ a, ι a → F2} {θ : α → ℕ}
    (hneg : PTime e neg) (hθ : PTime e θ) :
    UW e (fun a => threshold (neg a) (θ a)) c (fun a => k a ^ c * (Nat.log 2 (k a ^ c) + 1)) m := by
  classical
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 hc)
  have paths : Listed e fun a => Fin (c + 1) → Fin (k a) :=
    .piConst _ (.fin hkt)
  obtain ⟨u, hu⟩ := hι.exists_embedding paths fun a => by simpa [Nat.card_fun] using hk a
  have pad : UAffine e fun a (y : ι a → F2) (p : Fin (c + 1) → Fin (k a)) =>
      ∑ i, (if u a i = p then 1 else 0) * (y i + neg a i) := by ptime
  have tree := uW_count_tree (m := m) hkt (b := fun a => Nat.log 2 (k a ^ (c + 1)) + 1) (by ptime)
    (((hkt.pbound.pow (c + 1)).mul (.const 2)).of_le fun a =>
      Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (pos a).ne'))
    (fun a => Nat.pos_of_mul_pos_left (pos a)) hm c (fun a => Nat.lt_pow_succ_log_self (by decide) _)
    (φ := fun a n => if θ a ≤ n then (1 : F2) else 0) (by ptime)
    (show PTime _ fun p : Σ a, Idx F2 × ℕ => if θ p.1 ≤ p.2.2 then (1 : F2) else 0 by ptime) (by simp)
  refine (tree.comp_affine pad (by ptime)).congr fun a y => ?_
  rw [threshold, Finset.card_filter]
  congr 2
  refine Finset.sum_of_injOn (u a) (u a).injective.injOn (by simp) (fun p _ hp => ?_) fun i _ => ?_
  · have : ∀ i, u a i ≠ p := fun i eq => hp ⟨i, by simp, eq⟩
    simp [this]
  · rcases F2.eq_zero_or_one (y i + neg a i) with h | h <;> simp [h, ZMod.val_one]

end Pke.Unif
