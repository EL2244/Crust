import Vrf.Ring.Statement.Heap
import Vrf.Vole.Complete.Main
import Vrf.Vole.Complete.Trials
import Vrf.Vole.Witness.Complete
import Vrf.Vole.Gadget.Depths
/-! # Completeness on the tree of ref.py

Eleven groups of 2^11 leaves in one heap, nine further bits, and openings of at most 106 seeds. -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Gadget Finset Vrf.Ring.Code

/-- Below a node of height D, the paths to k hidden leaves have at most this many inner nodes. -/
def inner (D k : ℕ) : ℕ := ∑ j ∈ range D, min (2 ^ j) k
theorem count_heap (hid : Leaf → Prop) (D p : ℕ) (h : 22528 ≤ p * 2 ^ D) :
    (heap p).count hid + (heap p).leaves.countP hid ≤ inner D ((heap p).leaves.countP hid) + 1 := by
  induction D generalizing p with
  | zero => rw [heap, if_neg (by omega)]; by_cases c : hid (leafAt p) <;> simp [Tr.count, Tr.leaves, c]
  | succ D ih =>
    rw [heap]
    split
    · have a := ih (2 * p) (by rw [pow_succ] at h; nlinarith)
      have b := ih (2 * p + 1) (by rw [pow_succ] at h; nlinarith [Nat.two_pow_pos D])
      rw [Tr.count]
      split
      · next n => rw [List.countP_eq_zero.2 fun x hx => by simpa using n x hx]; omega
      next n =>
      have k : 0 < (Tr.node p (heap (2 * p)) (heap (2 * p + 1))).leaves.countP hid :=
        List.countP_pos_iff.2 (by simpa using n)
      rw [Tr.leaves, List.countP_append] at k ⊢
      generalize List.countP _ _ = k₁ at a k ⊢
      generalize List.countP _ _ = k₂ at b k ⊢
      have : inner D k₁ + inner D k₂ + 1 ≤ inner (D + 1) (k₁ + k₂) := by
        rw [inner, inner, inner, sum_range_succ', ← sum_add_distrib]
        exact add_le_add (sum_le_sum fun j _ => by rw [pow_succ]; omega) (by omega)
      omega
    · by_cases c : hid (leafAt p) <;> simp [Tr.count, Tr.leaves, c]
abbrev G₁ := Crt.ofDepths fun _ : Fin 11 => 11
theorem exact₁ : G₁.Exact ∧ Nat.card G₁.Chal = 2 ^ 121 := Crt.exact_depths _ (by decide) (by decide) (by decide)
/-- If all hidden leaves lie below node 3, then at most 105 seeds open the tree, within the cap of 106. -/
theorem fits_of (c : G₁.Chal) (h : ∀ i, 187 ≤ num (part c i) ∧ num (part c i) < 930) : Fits G₁ (heap 2, heap 3) 106 c := by
  let hid (x : Leaf) : Prop := x.2 = part c x.1
  have a : (heap 2).count hid = 1 := by
    rw [heap_node (p := 2) (by omega) rfl rfl, Tr.count, ← heap_node (p := 2) (by omega) rfl rfl, if_pos]
    intro x m e
    have := h x.1; have := x.1.2
    exact Under.apart one_pos ((mem_leaves (by omega) (by omega) x).1 m) ⟨13, by rw [spotOf, e]; omega⟩
  have k : (heap 3).leaves.countP (fun x => @decide (hid x) (propDecidable _)) ≤ 11 := by
    rw [List.countP_eq_length_filter]
    refine (List.subperm_of_subset (l₂ := List.ofFn fun i => ⟨i, part c i⟩) ((nodup_heap (by omega) (by omega)).1.filter _)
      fun x m => List.mem_ofFn.2 ⟨x.1, ?_⟩).length_le.trans (by simp)
    rw [← show x.2 = part c x.1 from @of_decide_eq_true _ (propDecidable _) (List.mem_filter.1 m).2]
  have b := count_heap hid 13 3 (by norm_num)
  have : ∀ k ≤ 11, inner 13 k + 1 ≤ 104 + k := by decide
  have := this _ k
  show (heap 2).count hid + (heap 3).count hid ≤ 106
  omega
theorem many_fit : 743 ^ 11 ≤ Nat.card {c : G₁.Chal // c ≠ 0 ∧ Fits G₁ (heap 2, heap 3) 106 c} := by
  let f (j : Fin 11 → Fin 743) : G₁.Chal := fun p => idx (187 + j p.1.1) p.1.2
  have e (j i) : num (part (f j) i) = 187 + j i := by
    have := (j i).2
    rw [show part (f j) i = idx (187 + j i) from funext fun t => dif_pos trivial, num_idx]; omega
  have := Nat.card_le_card_of_injective (f := fun j => (⟨f j, fun z => ?_, fits_of _ fun i => by have := (j i).2; rw [e]; omega⟩ :
    {c : G₁.Chal // c ≠ 0 ∧ Fits G₁ (heap 2, heap 3) 106 c})) fun j j' q => funext fun i => Fin.ext ?_
  · simpa using this
  · have := e j 0
    rw [z, show part (0 : G₁.Chal) 0 = idx 0 from funext fun t => (dif_pos trivial).trans (by simp [idx, Math.bit]), num_idx] at this
    omega
  · have := e j i
    rw [show f j = f j' from congrArg Subtype.val q, e] at this; omega

/-- All bits are bits, and the first is 1. All constraints go into the degree check. -/
abbrev rel₁ : Rel G₁.K (Empty ⊕ Fin 832) Empty := plain (St := Unit) (NQ := Empty) (NH := Option (Empty ⊕ Fin 832)) (fun _ => nofun)
  fun _ k x => k.elim (x (.inr 0) + 1) fun k => x k * x k + x k
theorem graded₁ : rel₁.Graded (8 + 1) where
  quad _ _ := nofun
  high _ _ _
    | .none, w, v => ⟨.C (w (.inl (.inr 0))) + .X * .C (v (.inl (.inr 0))) + 1, by compute_degree!, fun t => by simp [rel₁, plain]; ring⟩
    | .some k, w, v => ⟨(.C (w (.inl k)) + .X * .C (v (.inl k))) ^ 2 + (.C (w (.inl k)) + .X * .C (v (.inl k))),
      by compute_degree!, fun t => by simp [rel₁, plain]; ring⟩
theorem holds₁ : rel₁.Holds ((), (), fun _ _ => ()) 1 := fun _ => ⟨nofun, fun _ _ k => by cases k <;> simp [rel₁, plain, up, add_self2]⟩
abbrev sizes₁ : Sizes :=
  { Salt := Bits (Fin 128), Sent := Unit, D := Bits (Fin 256), Key := Unit, counters := 2 ^ 32, num := 1, den := 2 ^ 9,
    covers := false, binds := true }
abbrev ops₁ := wholeOps (Seed := Bits (Fin 128)) (Com := Bits (Fin 256)) (dm := 8) (ln := 4) G₁ sizes₁ (heap 2, heap 3) 106
  (digests (S := G₁.whole _ _ _ _ _ _) rel₁ _) .hashed (.derived ())
/-- A counter is valid with chance above 2^-25.1. -/
theorem valid₁ : 743 ^ 11 / 2 ^ 130 ≤ valid G₁ sizes₁ (Fits G₁ (heap 2, heap 3) 106) := by
  have : (743 ^ 11 : ℝ) ≤ Nat.card {c : G₁.Chal // c ≠ 0 ∧ Fits G₁ (heap 2, heap 3) 106 c} := by exact_mod_cast many_fit
  rw [valid, exact₁.2]
  exact le_of_eq_of_le (by norm_num) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) (by positivity))
/-- The premises of WholeComplete hold together, and the bound is (q + 1)/2^173. -/
theorem complete_whole (F once t) : Tr.Formed (heap 2, heap 3) ∧
    (ops₁.system F (Outer.leak _) once t).Complete Pt.law fun q => (q + 1) / 2 ^ 173 := by
  refine ⟨formed, fun Q RQ E B q hB => (wholeComplete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F once t exact₁.1 graded₁ (.inl rfl)
    (honest _).1 (honest _).2 Q RQ E B q hB).trans ?_⟩
  have p := sub_nonneg.1 (invalid_nonneg (X := wholeSpace G₁ (Fin 832) Empty (Bits (Fin 128)) (Bits (Fin 256)) 8 4 sizes₁ ℕ)
    (Fits G₁ (heap 2, heap 3) 106))
  have := pow_le_of_rate (s := 173) (n := 2 ^ 32) (le_trans (by norm_num) (mul_le_mul_of_nonneg_left valid₁ (by positivity))) p
  exact (mul_le_mul (by exact_mod_cast min_le_left ..) this (pow_nonneg (sub_nonneg.2 p) _) (by positivity)).trans_eq (mul_one_div ..)
/-- On some tables the prover returns a proof, and it is accepted. -/
theorem returns_whole : ∃ g π, some π ∈ (fixed g (ops₁.prove ((), (), fun _ _ => ()) 1)).support ∧
    fixed g (ops₁.verify () π) = .pure true := by
  obtain ⟨c, hc, sc⟩ := (Nat.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) many_fit)).1
  let g : (z : Pt (S := G₁.whole _ _ _ _ _ _) rel₁ (wholeSpace G₁ (Fin 832) Empty (Bits (Fin 128)) (Bits (Fin 256)) 8 4 sizes₁ ℕ)) → z.Ans :=
    fun | .grind .. => 0 | .delta .. => c | _ => Classical.arbitrary _
  have := val_mem_fixed g (ops₁.prove ((), (), fun _ _ => ()) 1)
  cases h : val g (ops₁.prove ((), (), fun _ _ => ()) 1) with
  | some π => exact ⟨g, π, h ▸ this, wholeAccepts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exact₁.1 graded₁ (.inl rfl) g _ _ holds₁ π (h ▸ this)⟩
  | none =>
    simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_none_iff] at h
    exact ((Ops.stuck_of_none (O := ops₁) (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _) h ⟨0, by decide⟩
      (List.mem_finRange _) c rfl).elim hc (· sc)).elim
end Vrf.Vole.Witness
