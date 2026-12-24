import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Descent systems and the rank conditions (D2), (D3) of Section E.1. In this file ranks are 0..L-1; rank k is bit k. -/
set_option linter.deprecated false
open Finset
namespace RankedRecords.RankDescent

/-- The two rank conditions for a parent with rank set P and a child with rank set P'; r is min P: r is not in P', and every rank of P' above r lies in P. -/
def Adm (P P' : Finset ℕ) : Prop :=
  ∃ r ∈ P, (∀ k ∈ P, r ≤ k) ∧ r ∉ P' ∧ ∀ k ∈ P', r < k → k ∈ P

instance (P P' : Finset ℕ) : Decidable (Adm P P') := by unfold Adm; infer_instance

/-- Adm is literally the two rank conditions with r(y) = min P(y). -/
theorem adm_iff {P P' : Finset ℕ} (h : P.Nonempty) :
    Adm P P' ↔ P.min' h ∉ P' ∧ P'.filter (fun k => P.min' h < k) ⊆ P := by
  constructor
  · rintro ⟨r, hr, hmin, h2, h3⟩
    have : P.min' h = r := le_antisymm (min'_le _ _ hr) (hmin _ (min'_mem _ _))
    rw [this]
    exact ⟨h2, fun k hk => h3 k (mem_filter.1 hk).1 (mem_filter.1 hk).2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨_, min'_mem _ h, fun k hk => min'_le _ _ hk, h2,
      fun k hk hlt => h3 (mem_filter.2 ⟨hk, hlt⟩)⟩

/-- A rank set read as an integer. -/
def val (P : Finset ℕ) : ℕ := ∑ k ∈ P, 2 ^ k

theorem val_range (n : ℕ) : val (range n) + 1 = 2 ^ n := by
  unfold val
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem val_mono {P Q : Finset ℕ} (h : P ⊆ Q) : val P ≤ val Q :=
  sum_le_sum_of_subset h

theorem val_lt {P : Finset ℕ} {L : ℕ} (h : P ⊆ range L) : val P < 2 ^ L := by
  have := val_mono h; have := val_range L; omega

theorem val_pos {P : Finset ℕ} (h : P.Nonempty) : 1 ≤ val P := by
  obtain ⟨k, hk⟩ := h
  have h1 : val {k} ≤ val P := val_mono (by simpa using hk)
  have h2 : val {k} = 2 ^ k := by simp [val]
  have : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

/-- The two rank conditions make the rank set rise as an integer from child to parent. -/
theorem rise {P P' : Finset ℕ} (h : Adm P P') : val P' < val P := by
  obtain ⟨r, hr, -, h2, h3⟩ := h
  have hsub : P' ⊆ range r ∪ P.erase r := by
    intro k hk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact mem_union_left _ (mem_range.2 hlt)
    · exact absurd (heq ▸ hk) h2
    · exact mem_union_right _ (mem_erase.2 ⟨ne_of_gt hgt, h3 k hk hgt⟩)
  have h1 : val P' ≤ val (range r ∪ P.erase r) := val_mono hsub
  have h4 : val (range r ∪ P.erase r) ≤ val (range r) + val (P.erase r) := by
    unfold val
    rw [← sum_union_inter]; omega
  have h5 : 2 ^ r + val (P.erase r) = val P := add_sum_erase P (fun k => 2 ^ k) hr
  have := val_range r
  omega

/-- A descent system at a fixed trapdoor td, without its rank map. -/
structure Pre (Y W : Type) (K : ℕ) where
  Mrg : Y → (Fin K → Y) → W → Prop
  Bad : Y → Prop
  J : Y → (Fin K → Y) → W → Fin K
  le : Y → Y → Prop

/-- A descent system with a rank map into nonempty subsets of [L]. -/
structure Desc (Y W : Type) (K L : ℕ) extends Pre Y W K where
  P : Y → Finset ℕ
  P_ne : ∀ y, (P y).Nonempty
  P_sub : ∀ y, P y ⊆ range L

variable {Y W : Type} {K L : ℕ}

def Pre.ChildBelow (S : Pre Y W K) (y : Y) (ys : Fin K → Y) (w : W) : Prop :=
  S.Bad (ys (S.J y ys w)) ∧ S.le (ys (S.J y ys w)) y

/-- The event counted by e_C. -/
def Desc.Err (S : Desc Y W K L) (y : Y) (ys : Fin K → Y) (w : W) : Prop :=
  S.Mrg y ys w ∧ S.Bad y ∧ ¬ (S.toPre.ChildBelow y ys w ∧ Adm (S.P y) (S.P (ys (S.J y ys w))))

/-- One step of the trapdoor-chosen path: a Bad merge without closure error, to its J-child. -/
def Desc.Step (S : Desc Y W K L) (y y' : Y) : Prop :=
  ∃ ys w, S.Mrg y ys w ∧ S.Bad y ∧ ¬ S.Err y ys w ∧ y' = ys (S.J y ys w)

theorem Desc.step_spec (S : Desc Y W K L) {y y' : Y} (h : S.Step y y') :
    S.Bad y' ∧ S.le y' y ∧ val (S.P y') < val (S.P y) := by
  obtain ⟨ys, w, hm, hb, he, rfl⟩ := h
  have : S.toPre.ChildBelow y ys w ∧ Adm (S.P y) (S.P (ys (S.J y ys w))) := by
    by_contra hc; exact he ⟨hm, hb, hc⟩
  exact ⟨this.1.1, this.1.2, rise this.2⟩

/-- A Bad path has at most 2^L-2 merges (2^L-1 objects). -/
theorem Desc.path_len (S : Desc Y W K L) (f : ℕ → Y) (n : ℕ)
    (h : ∀ i < n, S.Step (f i) (f (i + 1))) : n + 2 ≤ 2 ^ L := by
  have key : ∀ m ≤ n, val (S.P (f m)) + m ≤ val (S.P (f 0)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have := (S.step_spec (h m (by omega))).2.2
      have := ih (by omega)
      omega
  have h1 := key n le_rfl
  have h2 := val_pos (S.P_ne (f n))
  have h3 := val_lt (S.P_sub (f 0))
  omega

/-! ### A public counter: the statement shows its depth t (its level), and its ranks are the set bits of t -/

def bits (L t : ℕ) : Finset ℕ := (range L).filter (fun k => t.testBit k = true)

/-- P(t) = set bits, P(0) = [L]. -/
def Pt (L t : ℕ) : Finset ℕ := if t = 0 then range L else bits L t

theorem val_bits_mod (L t : ℕ) : val (bits L t) = t % 2 ^ L := by
  unfold val bits
  rw [sum_filter]
  induction L with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have : t / 2 ^ n % 2 = 0 ∨ t / 2 ^ n % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]

theorem val_Pt {L t : ℕ} (h1 : 1 ≤ t) (h2 : t < 2 ^ L) : val (Pt L t) = t := by
  unfold Pt
  rw [if_neg (by omega), val_bits_mod, Nat.mod_eq_of_lt h2]

theorem lt_of_bit {L t k : ℕ} (h2 : t < 2 ^ L) (hk : t.testBit k = true) : k < L := by
  by_contra hc
  have : t < 2 ^ k := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_lt_two_pow this] at hk
  exact absurd hk (by simp)

theorem mem_Pt {L t k : ℕ} (h1 : 1 ≤ t) (h2 : t < 2 ^ L) : k ∈ Pt L t ↔ t.testBit k = true := by
  unfold Pt bits
  rw [if_neg (by omega), mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_of_bit h2 h, h⟩⟩

theorem Pt_sub (L t : ℕ) : Pt L t ⊆ range L := by
  unfold Pt bits; split
  · exact Subset.refl _
  · exact filter_subset _ _

theorem Pt_ne {L t : ℕ} (hL : 1 ≤ L) (h2 : t < 2 ^ L) : (Pt L t).Nonempty := by
  by_cases h : t = 0
  · unfold Pt; rw [if_pos h]; exact ⟨0, mem_range.2 hL⟩
  · rw [nonempty_iff_ne_empty]
    intro he
    have := val_Pt (Nat.pos_of_ne_zero h) h2
    rw [he] at this
    simp [val] at this
    omega

/-- The rank conditions force t' < t. -/
theorem adm_lt {L t t' : ℕ} (h1 : 1 ≤ t) (h2 : t < 2 ^ L) (h1' : 1 ≤ t') (h2' : t' < 2 ^ L)
    (h : Adm (Pt L t) (Pt L t')) : t' < t := by
  have := rise h
  rwa [val_Pt h1 h2, val_Pt h1' h2'] at this

/-- One merge from level a (child) to a level b that Check accepts. -/
def Hop (L a b : ℕ) : Prop := 1 ≤ b ∧ b < 2 ^ L ∧ Adm (Pt L b) (Pt L a)

instance (L a b : ℕ) : Decidable (Hop L a b) := by unfold Hop; infer_instance

theorem hop_of_bits {L a b r : ℕ} (ha1 : 1 ≤ a) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hr : b.testBit r = true) (hmin : ∀ k, b.testBit k = true → r ≤ k)
    (h2 : a.testBit r = false) (h3 : ∀ k, r < k → a.testBit k = true → b.testBit k = true) :
    Hop L a b := by
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hr
    · exact h
  refine ⟨hb1, hb, r, (mem_Pt hb1 hb).2 hr, fun k hk => hmin k ((mem_Pt hb1 hb).1 hk), ?_, ?_⟩
  · intro h; rw [mem_Pt ha1 ha, h2] at h; exact absurd h (by simp)
  · intro k hk hlt; exact (mem_Pt hb1 hb).2 (h3 k hlt ((mem_Pt ha1 ha).1 hk))

/-- t with the bits below d cleared. -/
def cut (t d : ℕ) : ℕ := (t >>> d) <<< d

theorem cut_bit (t d k : ℕ) : (cut t d).testBit k = (decide (d ≤ k) && t.testBit k) := by
  unfold cut
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : d ≤ k
  · have : d + (k - d) = k := by omega
    simp [h, this]
  · simp [h]

theorem cut_le (t d : ℕ) : cut t d ≤ t := by
  unfold cut
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.div_mul_le_self _ _

/-- d is the top bit where t' and t differ, and t holds it. -/
def Top (t' t d : ℕ) : Prop :=
  t'.testBit d = false ∧ t.testBit d = true ∧ ∀ k, d < k → t'.testBit k = t.testBit k

theorem exists_top {t' t : ℕ} (h : t' < t) : ∃ d, Top t' t d := by
  have hne : t' ^^^ t ≠ 0 := by
    intro h0; have := Nat.xor_eq_zero_iff.1 h0; omega
  obtain ⟨d, hd, hd'⟩ := Nat.exists_most_significant_bit hne
  have hhi : ∀ k, d < k → t'.testBit k = t.testBit k := by
    intro k hk
    have := hd' k hk
    rw [Nat.testBit_xor] at this
    revert this; cases t'.testBit k <;> cases t.testBit k <;> simp
  rw [Nat.testBit_xor] at hd
  cases h1 : t'.testBit d <;> cases h2 : t.testBit d <;> simp [h1, h2] at hd
  · exact ⟨d, h1, h2, hhi⟩
  · exact absurd (Nat.lt_of_testBit d h2 h1 (fun k hk => (hhi k hk).symm)) (by omega)

/-- First hop: to t cut below the top differing bit. -/
theorem hop_cut {L t' t d : ℕ} (h1 : 1 ≤ t') (hlt : t' < t) (h2 : t < 2 ^ L) (hd : Top t' t d) :
    Hop L t' (cut t d) := by
  refine hop_of_bits (r := d) h1 (by omega) (lt_of_le_of_lt (cut_le t d) h2) ?_ ?_ hd.1 ?_
  · rw [cut_bit]; simp [hd.2.1]
  · intro k hk; rw [cut_bit] at hk; simp at hk; exact hk.1
  · intro k hk ha; rw [cut_bit, ← hd.2.2 k hk, ha]; simp; omega

theorem cut_pos {t d e : ℕ} (hd : t.testBit d = true) (he : e ≤ d) : 1 ≤ cut t e := by
  rcases Nat.eq_zero_or_pos (cut t e) with h | h
  · have := cut_bit t e d; rw [h, hd] at this; simp [he] at this
  · exact h

/-- From t cut at any d (nonzero) to t cut at a set bit e < d: one admissible hop. -/
theorem hop_cut_cut {L t d e : ℕ} (h2 : t < 2 ^ L) (hp : 1 ≤ cut t d) (he : t.testBit e = true)
    (hlt : e < d) : Hop L (cut t d) (cut t e) := by
  refine hop_of_bits (r := e) hp (lt_of_le_of_lt (cut_le t d) h2)
    (lt_of_le_of_lt (cut_le t e) h2) ?_ ?_ ?_ ?_
  · rw [cut_bit]; simp [he]
  · intro k hk; rw [cut_bit] at hk; simp at hk; exact hk.1
  · rw [cut_bit]; simp; omega
  · intro k hk ha; rw [cut_bit] at ha ⊢; simp at ha ⊢; exact ⟨by omega, ha.2⟩

theorem exists_low {t d : ℕ} (hd : t.testBit d = true) :
    ∃ r, r ≤ d ∧ t.testBit r = true ∧ (∀ k, t.testBit k = true → r ≤ k) ∧ cut t r = t := by
  have hex : ∃ r, t.testBit r = true := ⟨d, hd⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hd, Nat.find_spec hex,
    fun k hk => Nat.find_min' hex hk, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [cut_bit]
  cases hk : t.testBit k
  · simp
  · simp [Nat.find_min' hex hk]

/-- Any 1 <= t' < t reaches t in one or two admissible hops. -/
theorem lift_one {L t' t : ℕ} (h1 : 1 ≤ t') (hlt : t' < t) (h2 : t < 2 ^ L) :
    Hop L t' t ∨ ∃ d, Top t' t d ∧ Hop L t' (cut t d) ∧ Hop L (cut t d) t := by
  obtain ⟨d, hd⟩ := exists_top hlt
  obtain ⟨r, hrd, hr, -, hc⟩ := exists_low hd.2.1
  have h := hop_cut h1 hlt h2 hd
  rcases Nat.lt_or_eq_of_le hrd with h' | h'
  · right
    have := hop_cut_cut h2 (cut_pos hd.2.1 le_rfl) hr h'
    rw [hc] at this
    exact ⟨d, hd, h, this⟩
  · left; subst h'; rwa [hc] at h

theorem hop_lt {L a b : ℕ} (h1 : 1 ≤ a) (h2 : a < 2 ^ L) (h : Hop L a b) : a < b :=
  adm_lt h.1 h.2.1 h1 h2 h.2.2

/-- t -> t+1 is admissible. -/
theorem hop_succ {L t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 < 2 ^ L) : Hop L t (t + 1) := by
  rcases lift_one h1 (Nat.lt_succ_self t) h2 with h | ⟨d, -, ha, hb⟩
  · exact h
  · have := hop_lt h1 (by omega) ha
    have := hop_lt ha.1 ha.2.1 hb
    omega

/-- The public-level system: y carries t as L bits, Mrg tests the rank conditions for all K slots. -/
def Pre.pub (S : Pre Y W K) (L : ℕ) (hL : 1 ≤ L) : Desc (Y × Fin (2 ^ L)) W K L where
  Mrg y ys w := S.Mrg y.1 (fun j => (ys j).1) w ∧ ∀ j, Adm (Pt L y.2) (Pt L (ys j).2)
  Bad y := S.Bad y.1
  J y ys w := S.J y.1 (fun j => (ys j).1) w
  le a b := S.le a.1 b.1
  P y := Pt L y.2
  P_ne y := Pt_ne hL y.2.2
  P_sub y := Pt_sub L y.2

/-- e_C does not grow: a closure error of the levelled system is a failure, in the original one, of the condition that the child is Bad and below the parent. -/
theorem Pre.pub_err (S : Pre Y W K) (hL : 1 ≤ L) (y : Y × Fin (2 ^ L))
    (ys : Fin K → Y × Fin (2 ^ L)) (w : W) (h : (S.pub L hL).Err y ys w) :
    S.Mrg y.1 (fun j => (ys j).1) w ∧ S.Bad y.1 ∧ ¬ S.ChildBelow y.1 (fun j => (ys j).1) w :=
  ⟨h.1.1, h.2.1, fun hd => h.2.2 ⟨hd, h.1.2 _⟩⟩

/-! ### Non-vacuity and tightness -/

/-- Everything is Bad, every merge passes. -/
def triv : Pre Unit Unit 1 := ⟨fun _ _ _ => True, fun _ => True, fun _ _ _ => 0, fun _ _ => True⟩

/-- path_len is tight for every L >= 1: a Bad path of 2^L-2 merges, levels 2^L-1, ..., 1. -/
theorem path_len_tight (L : ℕ) (hL : 1 ≤ L) :
    ∃ f : ℕ → Unit × Fin (2 ^ L), ∀ i < 2 ^ L - 2, (triv.pub L hL).Step (f i) (f (i + 1)) := by
  have hp : 0 < 2 ^ L := Nat.two_pow_pos L
  refine ⟨fun i => ((), ⟨2 ^ L - 1 - i, by omega⟩), fun i hi => ?_⟩
  have h := hop_succ (L := L) (t := 2 ^ L - 1 - (i + 1)) (by omega) (by omega)
  have e : 2 ^ L - 1 - (i + 1) + 1 = 2 ^ L - 1 - i := by omega
  rw [e] at h
  refine ⟨fun _ => ((), ⟨2 ^ L - 1 - (i + 1), by omega⟩), (), ⟨trivial, fun _ => h.2.2⟩,
    trivial, ?_, rfl⟩
  intro he
  exact (triv.pub_err hL _ _ _ he).2.2 ⟨trivial, trivial⟩

/-- Controls: the upper-rank condition alone passes 5 -> 5, the least-rank condition alone passes 6 -> 5 (r(5) = 0); both are needed for rise. -/
theorem controls : (Pt 3 5).min' (by decide) = 0 ∧ (∀ k ∈ Pt 3 5, 0 < k → k ∈ Pt 3 5) ∧
    0 ∉ Pt 3 6 ∧ ¬ val (Pt 3 5) < val (Pt 3 5) ∧ ¬ val (Pt 3 6) < val (Pt 3 5) := by decide

end RankedRecords.RankDescent

#print axioms RankedRecords.RankDescent.adm_iff
#print axioms RankedRecords.RankDescent.rise
#print axioms RankedRecords.RankDescent.Desc.step_spec
#print axioms RankedRecords.RankDescent.Desc.path_len
#print axioms RankedRecords.RankDescent.path_len_tight
#print axioms RankedRecords.RankDescent.val_Pt
#print axioms RankedRecords.RankDescent.Pt_ne
#print axioms RankedRecords.RankDescent.adm_lt
#print axioms RankedRecords.RankDescent.lift_one
#print axioms RankedRecords.RankDescent.hop_succ
#print axioms RankedRecords.RankDescent.Pre.pub_err
#print axioms RankedRecords.RankDescent.controls
