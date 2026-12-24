import Shared.Complexity.Timed.Diagonal

/-!
# The time hierarchy theorem for powers of `n`

`DTIME(n ^ a)` is properly contained in `DTIME(n ^ b)` for all real numbers `1 ≤ a < b`. The usual proof needs the efficient
universal machine of Hennie and Stearns. This one uses padding: if the two classes were equal, then every exponent above `b`
could be lowered by `b - a`, so that all of polynomial time would fit into time `n ^ b`. A crude diagonal argument rules that out.
-/

namespace Complexity

open Shared

local notation "TIME " a:max => DTIME fun n : ℕ => ⌈(n : ℝ) ^ (a : ℝ)⌉₊

variable {L : Lang} {S T T' t : ℕ → ℕ} {a b c s : ℝ}

theorem DTIME_subset_of_bigO (h : BigO T T') : DTIME T ⊆ DTIME T' := fun _ hL =>
  InTime.mono (i := fun x => x) hL (h.comp List.length)

/-- Deciding `L` after a reduction that takes time `O(n ^ c)` and prints `n ^ (s + o(1))` bits. -/
theorem InTime.preimage_mem_DTIME {f : List Bool → List Bool} (hf : InTime (fun x => x) f fun x => ⌈(x.length : ℝ) ^ c⌉₊)
    (short : ∀ x, (f x).length ≤ S x.length) (hS : ExponentAtMost S s) (hs : 0 ≤ s) (hL : L ∈ TIME a) (ha : 0 < a)
    (lt : a * s < c) : f ⁻¹' L ∈ TIME c :=
  (hf.comp (InTime.pull (i := fun x => x) hL f)).mono <| BigO.rfl.add <|
    (((hS.ceil_rpow hs ha).bigO lt).comp List.length).mono_left fun x =>
      Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (short x)) ha.le)

namespace Padding

/-- The string `x`, cut or padded with zeros to the length `m`. -/
def resize (x : List Bool) (m : ℕ) : List Bool := (List.range m).map fun j => x[j]?.getD false

theorem length_resize (x : List Bool) (m : ℕ) : (resize x m).length = m := by simp [resize]

theorem resize_resize {x : List Bool} {m : ℕ} (h : x.length ≤ m) : resize (resize x m) x.length = x :=
  List.ext_getElem (length_resize ..) fun j _ hj => by simp [resize, hj, hj.trans_le h]

/-- Resizing the input to about `n ^ s` bits multiplies the exponent by `s`. -/
theorem resized_mem (ht : BTime enc fun n : Binary ℕ => t n.val) (hS : ExponentAtMost t s) (hs : 0 ≤ s) (hL : L ∈ TIME a)
    (ha : 1 ≤ a) (hc : 1 < c) (lt : a * s < c) : {x | resize x (t x.length) ∈ L} ∈ TIME c := by
  obtain ⟨k, prints⟩ := InTime.stream (i := fun x : List Bool => x) (e := fun x => enc (Binary.mk x.length))
    (piece := fun _ _ bit => [bit.getD false]) .length (ht.pull (fun x => ⟨x.length⟩) .self) (by polytime)
  have linear := ExponentAtMost.id.bigO hc
  have pieces := ((hS.add_const hs 1).mul_small (ExponentAtMost.id.size_binary.pow_small k)).bigO
    ((le_mul_of_one_le_left hs ha).trans_lt lt)
  exact InTime.preimage_mem_DTIME (f := fun x => resize x (t x.length))
    ((prints.mono (((linear.add linear).add pieces).comp List.length)).congr fun _ => List.map_eq_flatMap)
    (fun _ => (length_resize ..).le) hS hs hL (by linarith) lt

/-- An increasing function is inverted by binary search. -/
theorem exists_inverse (ht : BTime enc fun n : Binary ℕ => t n.val) (increasing : StrictMono t) (large : ∀ n, n ≤ t n) :
    ∃ u : ℕ → ℕ, (BTime enc fun m : Binary ℕ => u m.val) ∧ (∀ n, u (t n) = n) ∧ ∀ m, u m = 0 ∨ t (u m) ≤ m := by
  have (m : ℕ) : ∃ u, ∀ n, n ≤ u ↔ n = 0 ∨ t n ≤ m := by
    refine ⟨Nat.find (p := fun n => m < t (n + 1)) ⟨m, large _⟩, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.le_find_iff, not_lt, Nat.succ_ne_zero, false_or]
      exact ⟨fun h => h n n.lt_succ_self, fun h _ le => (increasing.monotone le).trans h⟩
  choose u le_iff using this
  have hm : BTime enc fun m : Binary ℕ => m.val := BTime.val PTime.self
  refine ⟨u, .of_pdec_le ?_ hm fun m => ?_, fun n => ?_, fun m => (le_iff m _).1 le_rfl⟩
  · have hn : BTime (ext (enc : Binary ℕ → Tree) fun _ => Binary ℕ) fun p => p.2.val := PTime.var
    have value := ht.pull (fun p : Σ _ : Binary ℕ, Binary ℕ => p.2) hn
    exact ((PDec.eqBinary hn (.const 0)).or (.leBinary value hm.weaken)).congr fun _ => le_iff ..
  · have := (le_iff m.val _).1 le_rfl
    have := large (u m.val)
    omega
  · have le := (le_iff (t n) _).1 le_rfl
    have := (le_iff (t n) n).2 (.inr le_rfl)
    rw [increasing.le_iff_le] at le
    omega

/-- Padding to about `n ^ s` bits, and the way back. -/
theorem exists_padding {s' : ℝ} (hs : 1 ≤ s) (lt : s < s') : ∃ t u : ℕ → ℕ,
    (BTime enc fun n : Binary ℕ => t n.val) ∧ (BTime enc fun m : Binary ℕ => u m.val) ∧
    ExponentAtMost t s' ∧ ExponentAtMost u s⁻¹ ∧ ∀ n, n ≤ t n ∧ u (t n) = n := by
  have pos : 0 < s := by linarith
  obtain ⟨t, monotone, quick, above, below⟩ := exists_monotone_between_powers pos.le lt
  have ht : BTime enc fun n : Binary ℕ => t n.val + n.val := quick.addNat PTime.self
  obtain ⟨u, hu, inverse, le⟩ := exists_inverse (t := fun n => t n + n) ht
    (fun m n h => Nat.add_lt_add_of_le_of_lt (monotone h.le) h) fun n => Nat.le_add_left ..
  refine ⟨fun n => t n + n, u, ht, hu, below.add (ExponentAtMost.id.mono (by linarith)),
    (exponentAtMost_ceil_rpow (inv_pos.2 pos)).of_le fun m => ?_, fun n => ⟨Nat.le_add_left .., inverse n⟩⟩
  rcases le m with zero | le
  · omega
  have power : (u m : ℝ) ^ s ≤ m := Nat.ceil_le.1 (by have := above (u m); omega)
  have root := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) power (inv_pos.2 pos).le
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ pos.ne', Real.rpow_one] at root
  exact Nat.cast_le.1 (root.trans (Nat.le_ceil _))

/-- If the exponent `b` can be lowered to `a`, then every larger exponent can be lowered by as much. -/
theorem translate (ha : 1 ≤ a) (lt : a < b) (collapse : (TIME b) ⊆ TIME a) (hc : b ≤ c) :
    (TIME (c + (b - a))) ⊆ TIME c := fun L hL => by
  have posa : 0 < a := by linarith
  have posb : 0 < b := by linarith
  obtain ⟨s, above, below⟩ := exists_between (show (c + (b - a)) / b < c / a by rw [div_lt_div_iff₀ posb posa]; nlinarith)
  obtain ⟨s', gap, below⟩ := exists_between below
  rw [div_lt_iff₀ posb] at above
  rw [lt_div_iff₀ posa] at below
  have hs : 1 ≤ s := by nlinarith
  obtain ⟨t, u, ht, hu, pads, cuts, inverse⟩ := exists_padding hs gap
  have padded : {y | resize y (u y.length) ∈ L} ∈ TIME b :=
    resized_mem hu cuts (inv_nonneg.2 (by linarith)) hL (by linarith) (by linarith)
      (by rw [← div_eq_mul_inv, div_lt_iff₀] <;> linarith)
  have := resized_mem (c := c) ht pads (by linarith) (collapse padded) ha (by linarith) (by linarith)
  simpa [length_resize, (inverse _).2, resize_resize (inverse _).1] using this

end Padding

/-- No single exponent is enough for all of polynomial time. -/
theorem exists_not_DTIME_subset (k : ℕ) : ∃ m : ℕ, ¬(DTIME fun n => n ^ m) ⊆ DTIME fun n => n ^ k := by
  classical
  obtain ⟨U, hU, agrees⟩ := exists_diagonal k
  obtain ⟨m, mem⟩ : {x | U x = [false]} ∈ P := mem_P_iff.2 (PDec.eq hU.ptime (.const [false])).polyDecidable
  refine ⟨m, fun subset => ?_⟩
  obtain ⟨x, same⟩ := agrees _ (subset mem)
  by_cases h : U x = [false]
  · simp [h] at same
  · exact h (by simpa [h] using same)

/-- **The time hierarchy theorem** for multitape machines and real exponents. -/
theorem time_hierarchy_rpow (ha : 1 ≤ a) (lt : a < b) :
    (DTIME fun n => ⌈(n : ℝ) ^ a⌉₊) ⊂ DTIME fun n => ⌈(n : ℝ) ^ b⌉₊ := by
  refine ⟨DTIME_subset_of_bigO ((exponentAtMost_ceil_rpow (by linarith)).bigO lt), fun collapse => ?_⟩
  have all (j : ℕ) : (TIME (b + j * (b - a))) ⊆ TIME b := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      exact (Padding.translate ha lt collapse
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (sub_pos.2 lt).le))).trans ih
  obtain ⟨k, hk⟩ := exists_nat_gt b
  obtain ⟨m, escapes⟩ := exists_not_DTIME_subset k
  obtain ⟨j, hj⟩ := exists_nat_gt (m / (b - a))
  rw [div_lt_iff₀ (sub_pos.2 lt)] at hj
  refine escapes (((DTIME_subset_of_bigO ((ExponentAtMost.id.pow m).bigO (by linarith))).trans (all j)).trans
    (DTIME_subset_of_bigO (((exponentAtMost_ceil_rpow (by linarith)).bigO hk).mono_right fun n => ?_)))
  rw [Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

end Complexity
