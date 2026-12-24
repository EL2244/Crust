import OneKey.Events.Chains
import OneKey.Events.Probes

/-!
# Few chains join two given entries

A word may use the same permutation twice, and then a chain may pass through the same entry twice. We count first the
chains that do not. Whatever two values are given, only a few keys join them in this way. A shortest chain that does repeat
an entry joins that entry to itself, so only a few keys have such a chain among the known entries, and we give those keys
up.

The paper uses this argument for one permutation, and a simpler one for words with distinct letters. Here it serves for both.
-/

noncomputable section
namespace OneKey.Events
open Equiv Finset

variable {ι K X : Type} (w : Word ι K X)

/-- The second entry is the first, read in either direction. -/
def Repeats (e e' : X × X) : Prop := e' = e ∨ e' = e.swap

/-- Where the chain starts whose output at position `s` is `a`. -/
def through (s : ℕ) (a : X) (k : K) (ω : World ι X) : X := (w.carry ω k (s + 1)).symm (w.link s k a)

/-- Each key follows its chain from the output `a` at position `s`, and hopes that the entry at position `t` leads to `b`. -/
def probes {r s t : ℕ} (lt : s < t) (short : t ≤ s + r) (a b : X) : Probes ι K X r where
  letter := w.letter t
  seen k ω := (List.range' (s + 1) (t - (s + 1))).map fun i =>
    ⟨w.letter i, (w.entry ω k (through w s a k ω) i).1, (w.entry ω k (through w s a k ω) i).2⟩
  query k ω := w.carry ω k t (through w s a k ω)
  target k := (w.link t k).symm b
  real _ _ := List.forall_mem_map.2 fun _ _ => rfl
  short _ _ := by rw [List.length_map, List.length_range']; omega
  settles k ω ω' c := by
    have present (i : ℕ) (lo : s + 1 ≤ i) (hi : i < t) := List.forall_mem_map.1 c i (List.mem_range'_1.2 (by omega))
    have same (i : ℕ) (lo : s + 1 ≤ i) (hi : i ≤ t) :
        w.carry ω' k i (through w s a k ω') = w.carry ω k i (through w s a k ω) :=
      (w.carry_eq_iff _ lo fun j lo' hi' => present j lo' (by omega)).2 (by simp only [through, apply_symm_apply])
    refine ⟨List.map_congr_left fun i hi => ?_, same t lt le_rfl⟩
    obtain ⟨lo, hi⟩ := List.mem_range'_1.1 hi
    have input := same i lo (by omega)
    exact Step.ext rfl input ((congrArg (ω'.perm _) input).trans (present i lo (by omega)))

variable [Fintype K]

open Classical in
/-- The keys whose chain leads from the output `a` at position `s` to the input `b` at position `t`, and repeats no entry in
between. -/
def joining (ω : World ι X) (s t : ℕ) (a b : X) : Finset K :=
  {k | ∃ x, (w.entry ω k x s).2 = a ∧ (w.entry ω k x t).1 = b ∧
    ∀ i j, s < i → i < j → j < t → ¬Repeats (w.entry ω k x i) (w.entry ω k x j)}

variable {w} {ω : World ι X} {r n s t first last q bound : ℕ} {a b : X} {k : K}

theorem mem_joining : k ∈ joining w ω s t a b ↔ ∃ x, (w.entry ω k x s).2 = a ∧ (w.entry ω k x t).1 = b ∧
    ∀ i j, s < i → i < j → j < t → ¬Repeats (w.entry ω k x i) (w.entry ω k x j) := by
  simp only [joining, mem_filter, mem_univ, true_and]

variable [DecidableEq X]

theorem card_joining_succ_le (hw : Multiplicity (w.link s) n) : #(joining w ω s (s + 1) a b) ≤ n :=
  le_trans (card_le_card fun k hk => by
    obtain ⟨x, rfl, rfl, -⟩ := mem_joining.1 hk
    exact mem_filter.2 ⟨mem_univ k, rfl⟩) (hw a b)

variable [DecidableEq ι]

theorem hits_of_joining (lt : s < t) (short : t ≤ s + r) (hk : k ∈ joining w ω s (t + 1) a b) :
    (probes w lt short a b).Hits [] ω k := by
  obtain ⟨x, rfl, rfl, simple⟩ := mem_joining.1 hk
  have start : through w s (w.entry ω k x s).2 k ω = x := (w.carry ω k (s + 1)).symm_apply_apply x
  have target : (w.link t k).symm (w.entry ω k x (t + 1)).1 = (w.entry ω k x t).2 := (w.link t k).symm_apply_apply _
  simp only [Probes.Hits, probes, start, target, List.append_nil, mem_outputs, mem_table, List.mem_map, List.mem_range'_1,
    Step.mk.injEq]
  refine ⟨?_, rfl⟩
  rintro ⟨u, ⟨i, hi, letter, -, eq⟩ | ⟨i, hi, letter, eq, -⟩⟩ <;> refine simple i t hi.1 (by omega) t.lt_succ_self ?_
  · exact .inl (Prod.ext (by simpa [Word.entry, letter] using eq.symm) eq.symm)
  · refine .inr (Prod.ext ?_ eq.symm)
    simp only [Word.entry] at eq
    simp [Word.entry, letter, eq]

theorem pr_many_joining [Fintype ι] [Fintype X] (hr : 1 ≤ r) (hn : 1 ≤ n) (hK : Fintype.card K ≤ Fintype.card X)
    (room : 2 * (r * n) ≤ Fintype.card X) (hw : ∀ t, Multiplicity (w.link t) n) (lt : s < t) (short : t ≤ s + r) (a b : X) :
    ((unif (World ι X)).pr fun ω => r * n ^ 2 < #(joining w ω s t a b)) ≤ (2 / (r * n)) ^ n := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
  · have short : t ≤ s + r := by omega
    refine le_trans (Law.pr_mono _ fun ω many => ?_) ((probes w lt short a b).pr_many_hits hr hn hK room ((hw t).symm b))
    exact many.le.trans (card_le_card fun k hk => mem_filter.2 ⟨mem_univ k, hits_of_joining lt short hk⟩)
  · have : n ≤ r * n ^ 2 := (Nat.le_self_pow two_ne_zero n).trans (Nat.le_mul_of_pos_left _ hr)
    exact (Law.pr_eq_zero _ fun ω => not_lt.2 ((card_joining_succ_le (hw s)).trans this)).trans_le (by positivity)

variable [DecidableEq K] {h : History ι X}

/-- The keys that we give up: those that join a known entry to itself, between two of the positions in `I`. -/
def tangled (w : Word ι K X) (ω : World ι X) (h : History ι X) (I : Finset ℕ) : Finset K :=
  I.biUnion fun s => {t ∈ I | s < t}.biUnion fun t => (table h (w.letter s)).biUnion fun e =>
    joining w ω s t e.2 e.1 ∪ joining w ω s t e.2 e.2

theorem card_tangled_le {I : Finset ℕ} (known : ∀ σ, #(table h σ) ≤ q)
    (few : ∀ s ∈ I, ∀ t ∈ I, s < t → ∀ a b, #(joining w ω s t a b) ≤ bound) :
    #(tangled w ω h I) ≤ #I * (#I * (q * (bound + bound))) := by
  refine card_biUnion_le_card_mul _ _ _ fun s hs => ?_
  refine (card_biUnion_le_card_mul _ _ _ fun t ht => ?_).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  refine (card_biUnion_le_card_mul _ _ _ fun e _ => ?_).trans (Nat.mul_le_mul_right _ (known _))
  have := few s hs t (mem_filter.1 ht).1 (mem_filter.1 ht).2
  exact (card_union_le _ _).trans (Nat.add_le_add (this _ _) (this _ _))

/-- The known chains of the other keys repeat no entry. -/
theorem not_repeats (hk : k ∉ tangled w ω h (Icc first last)) (x : X) (hs : first ≤ s) (lt : s < t) (ht : t ≤ last)
    (known : ∀ i ∈ Icc s t, w.entry ω k x i ∈ table h (w.letter i)) : ¬Repeats (w.entry ω k x s) (w.entry ω k x t) := by
  induction t using Nat.strong_induction_on generalizing s with
  | _ t ih =>
    have joins : k ∈ joining w ω s t (w.entry ω k x s).2 (w.entry ω k x t).1 :=
      mem_joining.2 ⟨x, rfl, rfl, fun i j lo ij hi =>
        ih j hi (by omega) ij (by omega) fun l hl => known l (Icc_subset_Icc lo.le hi.le hl)⟩
    refine fun again => hk (mem_biUnion.2 ⟨s, mem_Icc.2 (by omega), mem_biUnion.2
      ⟨t, mem_filter.2 ⟨mem_Icc.2 (by omega), lt⟩, mem_biUnion.2 ⟨_, known s (mem_Icc.2 (by omega)), ?_⟩⟩⟩)
    rcases again with eq | eq <;> rw [eq] at joins
    exacts [mem_union_left _ joins, mem_union_right _ joins]

/-- **Codegree** holds for the keys that remain. -/
theorem codegree_of_joining [Fintype X] (hs : first ≤ s) (ht : t ≤ last) (few : ∀ a b, #(joining w ω s t a b) ≤ bound) :
    (w.system ω h).Codegree (tangled w ω h (Icc first last))ᶜ s t bound := fun e e' => by
  refine le_trans (card_le_card_of_injOn (w.system ω h).key (fun f hf => ?_) fun f hf g hg eq => ?_) (few e.2 e'.1)
  · obtain ⟨hk, rfl, rfl, known⟩ := (mem_filter.1 (mem_coe.1 hf)).2
    exact mem_coe.2 (mem_joining.2 ⟨f.2, rfl, rfl, fun i j lo ij hi =>
      not_repeats (mem_compl.1 hk) f.2 (by omega) ij (by omega) fun l hl => known l (Icc_subset_Icc lo.le hi.le hl)⟩)
  · exact (w.system ω h).eq_of_key_of_entry s f g eq
      ((mem_filter.1 (mem_coe.1 hf)).2.2.1.trans (mem_filter.1 (mem_coe.1 hg)).2.2.1.symm)

end OneKey.Events
