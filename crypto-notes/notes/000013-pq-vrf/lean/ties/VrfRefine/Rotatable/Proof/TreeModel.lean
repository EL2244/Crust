import VrfRefine.Rotatable.Proof.Gadget
/-! # The model's tree, by node numbers -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Vrf.Vole.Gadget Classical

theorem gn (i : Fin 11) : G.n i = 10 := by simp [Crt.depth]
theorem index_bits (i : Fin 11) (x : ℕ) : index (bits Fin.val x : Idx (G.n i)) = x % 2048 :=
  numb_bits (n := 11) Fin.val_injective (fun k h => ⟨⟨k, by rw [gn]; exact h⟩, rfl⟩) fun k => k.2.trans_eq (by rw [gn])
theorem bits_index {n : ℕ} (j : Idx n) : bits Fin.val (index j) = j := funext fun t => bit_numb Fin.val_injective j t
theorem index_lt (i : Fin 11) (j : Idx (G.n i)) : index j < 2048 := by
  rw [← bits_index j, index_bits]; omega
theorem index_inj {n : ℕ} {j j' : Idx n} (h : index j = index j') : j = j' := by rw [← bits_index j, h, bits_index]
def nameOf (q : ℕ) : Σ i, Idx (G.n i) := ⟨.ofNat 11 (q - 22528), bits Fin.val ((q - 22528) / 11)⟩
def nodeAt (x : Σ i, Idx (G.n i)) : ℕ := leafNode x.1 (index x.2)
theorem nodeAt_range (x) : 22528 ≤ nodeAt x ∧ nodeAt x < 45056 := by
  have := index_lt x.1 x.2; have : x.1.val < 11 := x.1.2; simp only [nodeAt, leafNode]; omega
theorem nodeAt_nameOf {q : ℕ} (h : 22528 ≤ q) (h' : q < 45056) : nodeAt (nameOf q) = q := by
  simp only [nodeAt, nameOf, index_bits, leafNode, Fin.val_ofNat]; omega
theorem nodeAt_injective : Function.Injective nodeAt := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have := i.2; have := i'.2
  simp only [nodeAt, leafNode] at h
  obtain rfl : i = i' := Fin.ext (by omega)
  obtain rfl : j = j' := index_inj (by omega)
  rfl
theorem nameOf_nodeAt (x) : nameOf (nodeAt x) = x := nodeAt_injective (nodeAt_nameOf (nodeAt_range x).1 (nodeAt_range x).2)
theorem part_chal (c : G.Chal) (i : Fin 11) : part c i = fun t => c ⟨⟨i, t⟩, trivial⟩ := by
  funext t; simp [part, cutAt, spot, join]
theorem index_part (x : ℕ) (i : Fin 11) : index (part (bits spotNo x : G.Chal) i) = x / 2 ^ (11 * i.val) % 2048 := by
  rw [← index_bits i]; congr 1; rw [part_chal]; funext t
  simp [bits, spotNo, bit, Nat.testBit_div_two_pow, add_comm]

/-- The leaves under a node. -/
def leavesOf (p : ℕ) : List ℕ := if 0 < p ∧ p < 22528 then leavesOf (2 * p) ++ leavesOf (2 * p + 1) else [p]
termination_by 22528 - p
theorem leaves_heap (p : ℕ) : (heap p).leaves = (leavesOf p).map nameOf := by
  induction p using leavesOf.induct with
  | case1 p h a b => rw [heap, leavesOf, if_pos h, if_pos h, Tr.leaves, a, b, List.map_append]
  | case2 p h => rw [heap, leavesOf, if_neg h, if_neg h]; rfl
theorem div_step {q p : ℕ} (_ : 0 < p) (n : q ≠ p) : (∃ k, q / 2 ^ k = p) ↔ (∃ k, q / 2 ^ k = 2 * p) ∨ ∃ k, q / 2 ^ k = 2 * p + 1 := by
  constructor
  · rintro ⟨_ | k, h⟩
    · simp at h; omega
    · rw [pow_succ, ← Nat.div_div_eq_div_mul] at h
      rcases (by omega : q / 2 ^ k = 2 * p ∨ q / 2 ^ k = 2 * p + 1) with e | e
      exacts [.inl ⟨k, e⟩, .inr ⟨k, e⟩]
  · rintro (⟨k, h⟩ | ⟨k, h⟩) <;> exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega⟩
theorem div_leaf {q p : ℕ} (h : 22528 ≤ p) (hq : q < 45056) : (∃ k, q / 2 ^ k = p) ↔ q = p := by
  refine ⟨?_, fun e => ⟨0, by simpa using e⟩⟩
  rintro ⟨_ | k, e⟩
  · simpa using e
  · rw [pow_succ', ← Nat.div_div_eq_div_mul] at e
    have := Nat.div_le_self (q / 2) (2 ^ k); omega
theorem mem_leavesOf {p : ℕ} (h0 : 0 < p) (h : p < 45056) (q : ℕ) : q ∈ leavesOf p ↔ (22528 ≤ q ∧ q < 45056) ∧ ∃ k, q / 2 ^ k = p := by
  induction p using leavesOf.induct with
  | case1 p hp a b =>
    rw [leavesOf, if_pos hp, List.mem_append, a (by omega) (by omega), b (by omega) (by omega), ← and_or_left]
    exact and_congr_right fun hq => (div_step h0 (by omega)).symm
  | case2 p hp =>
    rw [leavesOf, if_neg hp, List.mem_singleton]
    exact ⟨fun e => ⟨by omega, 0, by simpa using e⟩, fun e => (div_leaf (by omega) e.1.2).1 e.2⟩
variable (c : G.Chal)
def Hid (x : Σ i, Idx (G.n i)) : Prop := x.2 = part c x.1
theorem onPath_iff {p : ℕ} (h0 : 0 < p) (h : p < 45056) : OnPath c p ↔ ∃ x ∈ (heap p).leaves, Hid c x := by
  rw [leaves_heap]; simp only [List.mem_map, mem_leavesOf h0 h]
  constructor
  · rintro ⟨i, k, e⟩
    exact ⟨⟨i, part c i⟩, ⟨_, ⟨nodeAt_range ⟨i, part c i⟩, k, e⟩, nameOf_nodeAt _⟩, rfl⟩
  · rintro ⟨x, ⟨q, ⟨r, k, e⟩, rfl⟩, hx⟩
    exact ⟨(nameOf q).1, k, by rw [← hx, ← e]; exact congrArg (· / 2 ^ k) (nodeAt_nameOf r.1 r.2)⟩
theorem onPath_half {p : ℕ} (h : OnPath c p) : OnPath c (p / 2) :=
  let ⟨i, k, e⟩ := h; ⟨i, k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]⟩
theorem onPath_one : OnPath c 1 := (onPath_iff c one_pos (by omega)).2 ⟨⟨(0 : Fin 11), part c (0 : Fin 11)⟩, by
  rw [leaves_heap, ← nameOf_nodeAt ⟨(0 : Fin 11), _⟩]
  have r := nodeAt_range ⟨(0 : Fin 11), part c (0 : Fin 11)⟩
  refine List.mem_map_of_mem ((mem_leavesOf one_pos (by omega) _).2 ⟨r, ?_⟩)
  by_cases h : nodeAt ⟨(0 : Fin 11), part c (0 : Fin 11)⟩ < 32768
  exacts [⟨14, by omega⟩, ⟨15, by omega⟩], rfl⟩
theorem mem_copath (q : ℕ) : q ∈ copath c ↔ 2 ≤ q ∧ q < 45056 ∧ OnPath c (q / 2) ∧ ¬ OnPath c q := by
  simp only [copath, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]; tauto
theorem tops_one : tops c 1 = tops c 2 ++ tops c 3 := by rw [tops, if_neg (not_not.2 (onPath_one c)), if_pos (by omega)]
theorem mem_tops {p : ℕ} (h0 : 2 ≤ p) (h : p < 45056) (hp : OnPath c (p / 2)) (q : ℕ) :
    q ∈ tops c p ↔ q ∈ copath c ∧ ∃ k, q / 2 ^ k = p := by
  induction p using tops.induct c with
  | case1 p n =>
    rw [tops, if_pos n, List.mem_singleton, mem_copath]
    refine ⟨fun e => ⟨e ▸ ⟨h0, h, hp, n⟩, 0, by simpa using e⟩, ?_⟩
    rintro ⟨⟨-, -, ⟨i, l, e'⟩, -⟩, _ | k, e⟩
    · simpa using e
    · exact absurd ⟨i, l + k, by rw [pow_add, ← Nat.div_div_eq_div_mul, e', Nat.div_div_eq_div_mul, ← pow_succ', e]⟩ n
  | case2 p n hp' a b =>
    rw [not_not] at n
    rw [tops, if_neg (not_not.2 n), if_pos hp', List.mem_append, a (by omega) (by omega) (by simpa using n),
      b (by omega) (by omega) (by rwa [show (2 * p + 1) / 2 = p by omega]), ← and_or_left]
    exact and_congr_right fun hq => (div_step hp'.1 fun e => ((mem_copath c q).1 hq).2.2.2 (by rw [e]; exact n)).symm
  | case3 p n hp' =>
    rw [tops, if_neg n, if_neg hp']
    simp only [List.not_mem_nil, false_iff, not_and (a := q ∈ copath c)]
    intro hq
    rw [mem_copath] at hq
    exact fun e => n (by rw [← (div_leaf (by omega) hq.2.1).1 e]; exact hq.2.2.2)
theorem nodup_tops {p : ℕ} (h0 : 2 ≤ p) (h : p < 45056) (hp : OnPath c (p / 2)) : (tops c p).Nodup := by
  induction p using tops.induct c with
  | case1 p n => rw [tops, if_pos n]; simp
  | case2 p n hp' a b =>
    rw [not_not] at n
    have n1 : OnPath c (2 * p / 2) := by simpa using n
    have n2 : OnPath c ((2 * p + 1) / 2) := by rwa [show (2 * p + 1) / 2 = p by omega]
    rw [tops, if_neg (not_not.2 n), if_pos hp']
    refine (a (by omega) (by omega) n1).append (b (by omega) (by omega) n2) fun q h1 h2 => ?_
    obtain ⟨-, k, e⟩ := (mem_tops c (by omega) (by omega) n1 q).1 h1
    obtain ⟨-, l, e'⟩ := (mem_tops c (by omega) (by omega) n2 q).1 h2
    rcases lt_trichotomy k l with d | rfl | d
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
      rw [add_assoc, pow_add, ← Nat.div_div_eq_div_mul, e] at e'
      have := Nat.div_le_self (2 * p) (2 ^ (m + 1)); omega
    · omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
      rw [add_assoc, pow_add, ← Nat.div_div_eq_div_mul, e', pow_succ', ← Nat.div_div_eq_div_mul] at e
      have := Nat.div_le_self ((2 * p + 1) / 2) (2 ^ m); omega
  | case3 p n hp' => rw [tops, if_neg n, if_neg hp']; simp
theorem tops_perm : (tops c 1).Perm (copath c) := by
  have o2 : OnPath c (2 / 2) := onPath_one c
  have o3 : OnPath c (3 / 2) := onPath_one c
  have m : ∀ q, q ∈ tops c 1 ↔ q ∈ copath c := fun q => by
    rw [tops_one, List.mem_append, mem_tops c le_rfl (by omega) o2, mem_tops c (by omega) (by omega) o3, ← and_or_left,
      and_iff_left_iff_imp]
    intro hq
    have r := (mem_copath c q).1 hq
    refine (div_step one_pos (by omega)).1 ⟨q.log2, ?_⟩
    have := Nat.log2_self_le (show q ≠ 0 by omega); have := Nat.lt_log2_self (n := q)
    exact (Nat.div_eq_iff (by positivity)).2 ⟨by omega, by rw [pow_succ] at *; omega⟩
  refine (List.perm_ext_iff_of_nodup ?_ ((List.nodup_range' ..).filter _)).2 m
  rw [tops_one]
  refine (nodup_tops c le_rfl (by omega) o2).append (nodup_tops c (by omega) (by omega) o3) fun q h1 h2 => ?_
  obtain ⟨-, k, e⟩ := (mem_tops c le_rfl (by omega) o2 q).1 h1
  obtain ⟨-, l, e'⟩ := (mem_tops c (by omega) (by omega) o3 q).1 h2
  rcases lt_trichotomy k l with d | rfl | d
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
    rw [add_assoc, pow_add, ← Nat.div_div_eq_div_mul, e] at e'
    have := Nat.div_le_self 2 (2 ^ (m + 1)); omega
  · omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
    rw [add_assoc, pow_add, ← Nat.div_div_eq_div_mul, e', pow_succ', ← Nat.div_div_eq_div_mul] at e
    have := Nat.div_le_self (3 / 2) (2 ^ m); omega
theorem count_heap {p : ℕ} (h0 : 0 < p) (h : p < 45056) : (heap p).count (Hid c) = (tops c p).length := by
  induction p using tops.induct c with
  | case1 p n =>
    have n' := (onPath_iff c h0 h).not.1 n
    rw [tops, if_pos n]; push Not at n'
    revert n'; cases heap p with
    | leaf x => intro n'; simp [Tr.count, n' x (by simp [Tr.leaves])]
    | node a l r => intro n'; rw [Tr.count, if_pos n']; rfl
  | case2 p n hp' a b =>
    have n' := (onPath_iff c h0 h).1 (not_not.1 n)
    rw [tops, if_neg n, if_pos hp', List.length_append, ← a (by omega) (by omega), ← b (by omega) (by omega)]
    rw [heap, if_pos hp'] at n' ⊢
    rw [Tr.count, if_neg (by push Not; exact n')]
  | case3 p n hp' =>
    have n' := (onPath_iff c h0 h).1 (not_not.1 n)
    rw [tops, if_neg n, if_neg hp']
    rw [heap, if_neg hp'] at n' ⊢
    simpa [Tr.count, Tr.leaves] using n'
end VrfRefine.Rotatable
