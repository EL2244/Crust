import Superlinear.Gates.Numbers

/-! # Sort and scan (Sections 9.2 and 10.2)

Senders offer words under keys, and receivers ask for keys. To serve the receivers, line everyone up and sort by key,
with the senders of each key in front. One scan then copies each sender's word to the places behind it, and a second
sort, by the original places, brings the answers back. This file has everything except the two sorts, which may be done
in any way. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {α State κ ω J I : Type} {n b k s : ℕ}

/-! ## Scans, padding, and undoing a sort -/

/-- The state of a scan after the first `p` items. -/
def scan (step : State × α → State) (start : State) (x : Fin n → α) : ℕ → State
  | 0 => start
  | p + 1 => if h : p < n then step (scan step start x p, x ⟨p, h⟩) else start

/-- A scan takes one copy of its step for each item. -/
theorem hasCirc_scan [Bits α] [Bits State] {step : State × α → State} (circuit : HasCirc step s) (start : State) :
    HasCirc (fun (x : Fin n → α) (p : Fin n) => scan step start x p) (n * s) := by
  let before (p : Fin n) : Fin n := ⟨p - 1, Nat.sub_lt_of_lt p.2⟩
  have each (p : Fin n) : HasCirc (fun z : (Fin n → α) × (Fin n → State) =>
    if p.val = 0 then start else step (z.2 (before p), z.1 (before p))) s := by gates
  refine (HasCirc.rank (δ := fun _ => State) Fin.val each (fun p x w w' same => ?_) ?_).mono (by simp)
  · by_cases zero : p.val = 0
    · simp only [ite_eq_left zero]
    · simp only [same (before p) (Nat.sub_one_lt zero)]
  · rintro x ⟨_ | p, h⟩
    · rfl
    · simp [scan, before, Nat.lt_of_succ_lt h]

/-- Items are put at fixed places of a longer array without any gates. -/
theorem hasCirc_extend [Finite J] [Finite I] [Bits α] (place : J → I) (idle : α) :
    HasCirc (fun x : J → α => extend place x fun _ => idle) 0 :=
  (IsProj.extend place IsProj.id (IsProj.const _)).hasCirc

/-- Sorting by the original places undoes a permutation. -/
theorem undo_of_sorted {σ τ : Equiv.Perm (Fin (2 ^ b))} (sorted : Monotone fun p => num (bin b (σ (τ p))))
    (p : Fin (2 ^ b)) : σ (τ p) = p :=
  have monotone : Monotone (τ.trans σ) := fun p q le => by
    have := sorted le
    simp only [num_bin (Fin.isLt _)] at this
    exact this
  Equiv.congr_fun ((Equiv.Perm.monotone_iff _).1 monotone) p

/-! ## Copying the senders forward -/

section
variable [Strings α]

/-- The last flagged item in front of the place `p`. -/
def lastSender (y : Fin n → Bool × α) : ℕ → Bool × α := scan (fun z => if z.2.1 then z.2 else z.1) (false, blank α) y

theorem lastSender_succ (y : Fin n → Bool × α) {p : ℕ} (h : p < n) :
    lastSender y (p + 1) = if (y ⟨p, h⟩).1 then y ⟨p, h⟩ else lastSender y p := dite_eq_left h

/-- The scan does not invent a sender. -/
theorem exists_eq_lastSender {y : Fin n → Bool × α} {p : ℕ} (le : p ≤ n) (found : (lastSender y p).1) :
    ∃ j, y j = lastSender y p := by
  induction p with
  | zero => exact absurd found Bool.false_ne_true
  | succ p ih =>
    rw [lastSender_succ y le] at found ⊢
    split_ifs at found ⊢
    exacts [⟨_, rfl⟩, ih (by omega) found]

/-- Once the scan has passed a sender, it holds that sender or a later one. -/
theorem lastSender_between {y : Fin n → Bool × α} {j : Fin n} {p : ℕ} (sender : (y j).1) (lt : j < p) (le : p ≤ n) :
    ∃ q, j ≤ q ∧ q.val < p ∧ (y q).1 ∧ lastSender y p = y q := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [lastSender_succ y le]
    split_ifs with here
    · exact ⟨⟨p, le⟩, Nat.le_of_lt_succ lt, p.lt_succ_self, here, rfl⟩
    · have other : j.val ≠ p := by rintro rfl; exact here sender
      obtain ⟨q, after, before, rest⟩ := ih (by omega) (by omega)
      exact ⟨q, after, by omega, rest⟩

end

variable [Strings κ] [Strings ω]

/-- Items are sorted by their keys, and among equal keys the senders come first. -/
def senderFirst (a : Bool × κ × ω) : Word (len κ + 1) := Fin.cons (if a.1 then 0 else 1) (recode (Word (len κ)) a.2.1)

/-- In a sorted array, the last sender in front of a receiver has its key, if any sender does. -/
theorem lastSender_of_sorted {y : Fin n → Bool × κ × ω} (sorted : Monotone fun p => num (senderFirst (y p)))
    {j p : Fin n} (sender : (y j).1) (receiver : (y p).1 = false) (same : (y j).2.1 = (y p).2.1) :
    (lastSender y p).1 ∧ (lastSender y p).2.1 = (y p).2.1 := by
  have value (a : Bool × κ × ω) :
      num (senderFirst a) = (if a.1 then 0 else 1) + 2 * num (recode (Word (len κ)) a.2.1) := by
    rw [num_eq_head_add]
    simp only [senderFirst, Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> rfl
  have lt : j < p := sorted.reflect_lt (by simp [value, sender, receiver, same])
  obtain ⟨q, after, before, flag, last⟩ := lastSender_between sender lt p.2.le
  have low := sorted after
  have high := sorted (show q ≤ p from before.le)
  simp only [value, sender, receiver, flag, same, Bool.false_eq_true, ite_true, ite_false] at low high
  rw [last]
  exact ⟨flag, recode_injective (len_word _).ge (num_injective (by omega))⟩

/-! ## The whole method -/

variable (place : J ⊕ I ↪ Fin (2 ^ b)) (x : (J → Bool × κ × ω) × (I → κ))

/-- The senders and the receivers in one array. Only senders are flagged. -/
def everyone : Fin (2 ^ b) → Bool × κ × ω :=
  extend place (Sum.elim x.1 fun i => (false, x.2 i, blank ω)) fun _ => (false, blank _)

/-- The input of the first sort. Each item remembers its place. -/
def lineUp (p : Fin (2 ^ b)) : Word (len κ + 1) × Word b × Bool × κ × ω :=
  (senderFirst (everyone place x p), bin b p, everyone place x p)

open Classical in
/-- The input of the second sort. Each item has learned whether the last sender has its key, and what that sender's word
is. -/
def copyForward (y : Fin n → Word k × Word b × Bool × κ × ω) : Fin n → Word b × Bool × ω :=
  let last (p : Fin n) := lastSender (fun q => (y q).2.2) p
  fun p => ((y p).2.1, decide ((last p).1 ∧ (last p).2.1 = (y p).2.2.2.1), (last p).2.2)

theorem hasCirc_lineUp [Fintype J] [Fintype I] :
    HasCirc (fun x : (J → Bool × κ × ω) × (I → κ) => lineUp place x) (3 * 2 ^ b) := by
  have tag : HasCirc (fun (y : Fin (2 ^ b) → Bool × κ × ω) p => (senderFirst (y p), bin b p, y p)) (3 * 2 ^ b) := by
    unfold senderFirst
    gates
  have merge : HasCirc (fun x : (J → Bool × κ × ω) × (I → κ) => Sum.elim x.1 fun i => (false, x.2 i, blank ω)) 0 := by
    gates
  exact tag.comp ((hasCirc_extend place _).comp merge)

theorem hasCirc_copyForward :
    HasCirc (fun y : Fin n → Word k × Word b × Bool × κ × ω => copyForward y) (n * (5 * (len κ + len ω + 1))) := by
  have last : HasCirc (fun (y : Fin n → Bool × κ × ω) (p : Fin n) => lastSender y p)
    (n * (3 * (1 + (len κ + len ω)))) := hasCirc_scan (by gates) _
  unfold copyForward
  gates
  linarith [Nat.zero_le (n * len ω), Nat.zero_le n]

/-- **Sort, scan and sort back.** Whatever permutations `σ` and `τ` the two sorts choose, the place of the receiver `i`
ends up with a word that is offered under its key, or with the news that there is none. -/
theorem sort_scan_sort {σ τ : Equiv.Perm (Fin (2 ^ b))} (sorted : Monotone fun p => num (lineUp place x (σ p)).1)
    (back : Monotone fun p => num (copyForward (lineUp place x ∘ σ) (τ p)).1) (i : I) :
    let answer := (copyForward (lineUp place x ∘ σ) (τ (place (.inr i)))).2
    if answer.1 then ∃ j, x.1 j = (true, x.2 i, answer.2) else ∀ j v, x.1 j ≠ (true, x.2 i, v) := by
  let y (p : Fin (2 ^ b)) := everyone place x (σ p)
  have item (a : J ⊕ I) : y (τ (place a)) = Sum.elim x.1 (fun i => (false, x.2 i, blank ω)) a :=
    (congrArg _ (undo_of_sorted (σ := σ) back _)).trans (place.injective.extend_apply _ _ a)
  have senders (p : Fin (2 ^ b)) (flag : (everyone place x p).1) : ∃ j, x.1 j = everyone place x p := by
    by_cases used : ∃ a, place a = p
    · obtain ⟨j | i, rfl⟩ := used <;> rw [everyone, place.injective.extend_apply] at flag ⊢
      exacts [⟨j, rfl⟩, absurd flag Bool.false_ne_true]
    · rw [everyone, extend_apply' _ _ _ used] at flag
      exact absurd flag Bool.false_ne_true
  intro answer
  let p := τ (place (.inr i))
  have key : (y p).2.1 = x.2 i := by rw [item]; rfl
  have found : answer.1 ↔ (lastSender y p).1 ∧ (lastSender y p).2.1 = (y p).2.1 := @decide_eq_true_iff _ (_)
  split_ifs with h
  · obtain ⟨flag, same⟩ := found.1 h
    obtain ⟨q, hq⟩ := exists_eq_lastSender p.2.le flag
    obtain ⟨j, hj⟩ := senders (σ q) ((congrArg Prod.fst hq).trans flag)
    exact ⟨j, (hj.trans hq).trans (Prod.ext flag (Prod.ext (same.trans key) rfl))⟩
  · intro j v offered
    have sender : y (τ (place (.inl j))) = (true, x.2 i, v) := (item _).trans offered
    exact h (found.2 (lastSender_of_sorted (y := y) (j := τ (place (.inl j))) sorted (by rw [sender])
      (by rw [item]; rfl) (by rw [sender, key])))

end ArbitraryGates
