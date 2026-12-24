import SixRounds.Six.Invariant

/-!
# The values that are still free

A perturbation may not change a value in the table, nor the ciphertext of a queried chain. There is one basic perturbation
for each point that has not been used, and one for each interior word of a queried chain. The latter are dual to the boundary
and interior variables of Definition 13.1, and the lemmas on them correspond to Lemma 14.2.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] (F : Point K W → W) (T : Set (Point K W)) (C : Set (Side K W))

/-- The perturbation `δ` changes nothing that is known: no value in the table, and neither word at the far side of a queried
chain. -/
structure Perturbs (δ : Point K W → F2) : Prop where
  table : ∀ {p}, p ∈ T → δ p = 0
  odd : ∀ {c}, c ∈ C → δ (c.point F 1) + δ (c.point F 3) + δ (c.point F 5) = 0
  even : ∀ {c}, c ∈ C → δ (c.point F 2) + δ (c.point F 4) + δ (c.point F 6) = 0

/-- The change of the word `xⱼ` of a chain whose first side is held fixed. -/
def Side.drift (δ : Point K W → F2) (c : Side K W) : ℕ → F2
  | 0 | 1 => 0
  | j + 2 => c.drift δ j + δ (c.point F (j + 1))

open Classical in
/-- The perturbation of one value. -/
def only (p : Point K W) : Point K W → F2 := Pi.single p 1

omit [AddCommGroup W] in
@[simp] theorem only_self (p : Point K W) : only p p = 1 := by simp [only]

omit [AddCommGroup W] in
@[simp] theorem only_of_ne {p q : Point K W} (h : q ≠ p) : only p q = 0 := by simp [only, h]

/-- The two chains share a neighbour of the word `xᵢ₊₁`. -/
def Linked (c : Side K W) (i : ℕ) (c' : Side K W) : Prop :=
  c'.point F i = c.point F i ∨ c'.point F (i + 2) = c.point F (i + 2)

open Classical in
/-- The perturbation that changes the word `xᵢ₊₁` of `c`, and with it that word of every linked chain. -/
def variableAt (c : Side K W) (i : ℕ) : Point K W → F2 := fun p =>
  if ∃ c' ∈ C, Linked F c i c' ∧ (p = c'.point F i ∨ p = c'.point F (i + 2)) then 1 else 0

variable {F T C} {c c' : Side K W} {i j : ℕ} {δ : Point K W → F2} {p : Point K W}

theorem Perturbs.anti {T' C'} (h : Perturbs F T' C' δ) (hT : T ⊆ T') (hC : C ⊆ C') : Perturbs F T C δ :=
  ⟨fun m => h.table (hT m), fun m => h.odd (hC m), fun m => h.even (hC m)⟩

theorem only_eq_zero {q : Point K W} (hp : p ∉ used F T C) (hq : q ∈ used F T C) : only p q = 0 :=
  only_of_ne (ne_of_mem_of_not_mem hq hp)

/-- A value that has not been used can be changed by itself. -/
theorem perturbs_only (hp : p ∉ used F T C) : Perturbs F T C (only p) := by
  have zero {c} (hc : c ∈ C) (j hj) := only_eq_zero hp (point_mem_used hc j hj)
  exact ⟨fun h => only_eq_zero hp (.inl h), fun hc => by simp [zero hc], fun hc => by simp [zero hc]⟩

theorem Side.drift_eq_zero : ∀ {j}, (∀ i, 1 ≤ i → i < j → δ (c.point F i) = 0) → c.drift F δ j = 0
  | 0, _ | 1, _ => rfl
  | j + 2, h => by rw [drift, drift_eq_zero fun i _ _ => h i ‹_› (by omega), h _ (by omega) (by omega), add_zero]

theorem variableAt_ne_zero (h : variableAt F C c i p ≠ 0) :
    ∃ c' ∈ C, Linked F c i c' ∧ (p = c'.point F i ∨ p = c'.point F (i + 2)) :=
  by_contra fun n => h (ite_eq_right n)

theorem Linked.forward_eq (h : Linked F c i c') (hi : 1 ≤ i ∧ i ≤ 4 := by omega) : c'.forward = c.forward :=
  h.elim (Side.forward_eq ·) (Side.forward_eq ·)

variable [Module F2 W]

/-- A word of a queried chain changes in the same way from whichever side it is computed. -/
theorem Perturbs.drift_rev (h : Perturbs F T C δ) (hc : c ∈ C) (hij : i + j = 7) :
    (c.rev F).drift F δ i = c.drift F δ j := by
  obtain rfl : j = 7 - i := by omega
  have : i ≤ 7 := by omega
  interval_cases i <;>
    simp only [Side.drift, Nat.reduceAdd, Nat.reduceSub, c.point_rev F 1 6, c.point_rev F 2 5, c.point_rev F 3 4,
      c.point_rev F 4 3, c.point_rev F 5 2, c.point_rev F 6 1] <;>
    first | (xor [h.odd hc]; done) | xor [h.even hc]

/-- On a queried chain, only the interior words can change. -/
theorem Perturbs.drift_eq_zero (h : Perturbs F T C δ) (hc : c ∈ C) (hj : j ≤ 7) (n : ¬ Interior F T c j) :
    c.drift F δ j = 0 := by
  rcases not_and_or.1 n with n | n <;> push Not at n
  · exact Side.drift_eq_zero fun i _ _ => h.table (n i ‹_› ‹_›)
  · rw [← h.drift_rev hc (i := 7 - j) (by omega)]
    exact Side.drift_eq_zero fun i _ _ => by rw [c.point_rev F i (7 - i)]; exact h.table (n _ (by omega) (by omega))

namespace Separated
variable (sep : Separated F T C) (chk : Checked F T C)
include sep chk

/-- Both neighbours of an interior word are missing from the table. -/
theorem neighbours (hc : c ∈ C) (h : Interior F T c (i + 1)) : c.point F i ∉ T ∧ c.point F (i + 2) ∉ T := by
  obtain ⟨a, b, _, _, _, mem, interior⟩ := sep.gap chk hc h.not_liesIn
  rw [interior] at h
  rw [mem i (by omega), mem (i + 2) (by omega)]
  omega

/-- A missing point that two chains share is the same end of both gaps. -/
theorem linked (hc : c ∈ C) (hc' : c' ∈ C) (h : Interior F T c (i + 1)) (l : Linked F c i c') (ne : c' ≠ c) :
    Interior F T c' (i + 1) ∧ (c'.point F i = c.point F i ∧ Interior F T c' (i + 2) ∨
      c'.point F (i + 2) = c.point F (i + 2) ∧ Interior F T c' i) := by
  have := h.bounds
  obtain ⟨k, hk, shared⟩ : ∃ k, (k = i ∨ k = i + 2) ∧ c'.point F k = c.point F k :=
    l.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have missing : c'.point F k ∉ T := by have := sep.neighbours chk hc h; grind
  have n : ¬ Interior F T c k := fun h => ne (sep.own hc h hc' shared)
  have n' : ¬ Interior F T c' k := fun h => ne (sep.own hc' h hc shared.symm).symm
  obtain ⟨a, b, _, _, _, -, interior⟩ := sep.gap chk hc h.not_liesIn
  obtain ⟨a', b', _, _, _, mem', interior'⟩ := sep.gap chk hc' fun l => missing (l k (by omega))
  rw [mem' k (by omega)] at missing
  simp only [interior, interior'] at h n n' ⊢
  rcases hk with rfl | rfl
  · exact ⟨by omega, .inl ⟨shared, by omega⟩⟩
  · exact ⟨by omega, .inr ⟨shared, by omega⟩⟩

open Classical in
/-- On the queried chains, `variableAt` changes the two neighbours of the word on each linked chain, and nothing else. -/
theorem variableAt_point (hc : c ∈ C) (h : Interior F T c (i + 1)) (hc' : c' ∈ C) (hd : c'.forward = c.forward) (k : ℕ)
    (hk : 1 ≤ k ∧ k ≤ 6 := by omega) :
    variableAt F C c i (c'.point F k) = if Linked F c i c' ∧ (k = i ∨ k = i + 2) then 1 else 0 := by
  have := h.bounds
  refine if_congr ⟨?_, fun ⟨l, e⟩ => ⟨c', hc', l, e.imp (congrArg _) (congrArg _)⟩⟩ rfl rfl
  rintro ⟨b, hb, l, on⟩
  obtain ⟨m, hm, e⟩ : ∃ m, (m = i ∨ m = i + 2) ∧ c'.point F k = b.point F m := on.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  obtain rfl : k = m := by simpa [hd, l.forward_eq] using Side.position_eq e
  refine ⟨?_, hm⟩
  by_cases ne : b = c
  · unfold Linked; grind
  rcases (sep.linked chk hc hb h l ne).2 with ⟨shared, own⟩ | ⟨shared, own⟩ <;> rcases hm with rfl | rfl
  · exact .inl (e.trans shared)
  · exact sep.own hb own hc' e ▸ l
  · exact sep.own hb own hc' e ▸ l
  · exact .inr (e.trans shared)

theorem variableAt_self (hc : c ∈ C) (h : Interior F T c (i + 1)) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 6 := by omega) :
    variableAt F C c i (c.point F k) = if k = i ∨ k = i + 2 then 1 else 0 := by
  simp [sep.variableAt_point chk hc h hc rfl k hk, Linked]

/-- An interior word can be changed without changing anything that is known. -/
theorem perturbs_variableAt (hc : c ∈ C) (h : Interior F T c (i + 1)) : Perturbs F T C (variableAt F C c i) := by
  have ⟨_, _⟩ : 1 ≤ i ∧ i ≤ 4 := by have := h.bounds; omega
  set δ := variableAt F C c i with hδ
  have along {c'} (hc' : c' ∈ C) (hd : c'.forward = c.forward) :
      δ (c'.point F 1) + δ (c'.point F 3) + δ (c'.point F 5) = 0 ∧
        δ (c'.point F 2) + δ (c'.point F 4) + δ (c'.point F 6) = 0 := by
    have at_point k hk := sep.variableAt_point chk hc h hc' hd k hk
    simp (disch := omega) only [hδ, at_point]
    by_cases l : Linked F c i c' <;> simp only [l] <;> interval_cases i <;> simp [ZModModule.add_self]
  have all {c'} (hc' : c' ∈ C) :
      δ (c'.point F 1) + δ (c'.point F 3) + δ (c'.point F 5) = 0 ∧
        δ (c'.point F 2) + δ (c'.point F 4) + δ (c'.point F 6) = 0 := by
    by_cases hd : c'.forward = c.forward
    · exact along hc' hd
    have := along (sep.rev_mem hc') (by simpa [Side.rev, Bool.eq_not] using hd)
    simp only [c'.point_rev F 1 6, c'.point_rev F 2 5, c'.point_rev F 3 4, c'.point_rev F 4 3, c'.point_rev F 5 2,
      c'.point_rev F 6 1] at this
    exact ⟨by xor [this.2], by xor [this.1]⟩
  refine ⟨fun {p} hp => by_contra fun n => ?_, fun h => (all h).1, fun h => (all h).2⟩
  obtain ⟨b, hb, l, e⟩ := variableAt_ne_zero n
  have := sep.neighbours chk hb (i := i) (by by_cases ne : b = c; exacts [ne ▸ h, (sep.linked chk hc hb h l ne).1])
  grind

theorem drift_variableAt (hc : c ∈ C) (h : Interior F T c (i + 1)) : c.drift F (variableAt F C c i) (i + 1) = 1 := by
  have := h.bounds
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Side.drift, Side.drift_eq_zero fun k _ _ => by rw [sep.variableAt_self chk hc h k, ite_eq_right (by omega)],
    sep.variableAt_self chk hc h (i + 1)]
  simp

/-- Every value outside the table is still free. -/
theorem exists_perturbs (hp : p ∉ T) : ∃ δ, Perturbs F T C δ ∧ δ p = 1 := by
  by_cases hu : p ∈ used F T C
  swap; · exact ⟨only p, perturbs_only hu, only_self p⟩
  obtain ⟨c, hc, j, hj, rfl⟩ := hu.resolve_left hp
  obtain ⟨a, b, _, _, _, mem, interior⟩ := sep.gap chk hc fun l => hp (l j hj)
  rw [mem j hj] at hp
  obtain ⟨i, hi, h⟩ : ∃ i, (j = i ∨ j = i + 2) ∧ Interior F T c (i + 1) := by
    simp only [interior]
    by_cases j + 2 ≤ b
    exacts [⟨j, by omega⟩, ⟨j - 2, by omega⟩]
  exact ⟨_, sep.perturbs_variableAt chk hc h, by rw [sep.variableAt_self chk hc h j, ite_eq_left hi]⟩

end Separated

end SixRounds.Six
