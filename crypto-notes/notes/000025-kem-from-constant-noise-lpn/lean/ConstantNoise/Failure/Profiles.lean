import Mathlib

/-!
# Profiles, and the sum over sorted levels

A *profile* is a list of lower bounds on the classes of the blocks. Every tuple that the decoder's rule rejects shows
one of a few dozen profiles. This file has the check of that fact, and the recursion that evaluates the paper's sum
Ω one block at a time. That the recursion bounds a probability is proved in `SortedBlocks.lean`.
-/

noncomputable section
namespace ConstantNoise.Failure

abbrev Profiles : Type := List (List ℕ)

/-- The classes are at least those of one of the profiles. -/
def Shows (ps : Profiles) (classes : List ℕ) : Prop := ∃ p ∈ ps, List.Forall₂ (· ≤ ·) p classes

variable {ps : Profiles} {p cs cs' : List ℕ} {c h : ℕ}

theorem forall₂_le_trans (h : List.Forall₂ (· ≤ ·) p cs) (h' : List.Forall₂ (· ≤ ·) cs cs') :
    List.Forall₂ (· ≤ ·) p cs' := by
  induction h generalizing cs' with
  | nil => exact h'
  | cons le _ ih => cases h' with | cons le' rest => exact .cons (le.trans le') (ih rest)

theorem Shows.mono (h : Shows ps cs) (le : List.Forall₂ (· ≤ ·) cs cs') : Shows ps cs' :=
  h.imp fun _ hp => ⟨hp.1, forall₂_le_trans hp.2 le⟩

/-- The comparison of two tuples, entry by entry. -/
def isBelow : List ℕ → List ℕ → Bool := List.all₂ Nat.ble

theorem isBelow_iff : isBelow p cs = true ↔ List.Forall₂ (· ≤ ·) p cs := by simp [isBelow]

/-- Keep only the minimal profiles. -/
def prune : Profiles → Profiles
  | [] => []
  | p :: ps => bif (prune ps).any (isBelow · p) then prune ps else p :: (prune ps).filter fun q => !isBelow p q

theorem prune_subset : prune ps ⊆ ps := by
  induction ps with
  | nil => exact fun _ => id
  | cons p ps ih =>
    rw [prune]
    cases (prune ps).any (isBelow · p)
    · exact List.cons_subset_cons _ fun q hq => ih (List.mem_filter.1 hq).1
    · exact List.subset_cons_of_subset _ ih

theorem shows_prune : Shows (prune ps) cs ↔ Shows ps cs := by
  refine ⟨fun ⟨p, hp, le⟩ => ⟨p, prune_subset hp, le⟩, ?_⟩
  induction ps with
  | nil => exact id
  | cons p ps ih =>
    rintro ⟨q, hq, le⟩
    have either : List.Forall₂ (· ≤ ·) p cs ∨ Shows (prune ps) cs :=
      (List.mem_cons.1 hq).imp (fun e : q = p => e ▸ le) fun hq => ih ⟨q, hq, le⟩
    rw [prune]
    cases test : (prune ps).any (isBelow · p)
    · by_cases first : List.Forall₂ (· ≤ ·) p cs
      · exact ⟨p, List.mem_cons_self, first⟩
      obtain ⟨q, hq, le⟩ := either.resolve_left first
      have keep : ¬ isBelow p q = true := fun h => first (forall₂_le_trans (isBelow_iff.1 h) le)
      exact ⟨q, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hq, by simpa using keep⟩), le⟩
    · obtain ⟨q, hq, below⟩ := List.any_eq_true.1 test
      exact either.elim (Shows.mono ⟨q, hq, isBelow_iff.1 below⟩) id

/-- What the other blocks must show if the first one has a class below `h`. -/
def remaining (ps : Profiles) (h : ℕ) : Profiles :=
  prune (ps.filterMap fun | [] => none | a :: p => if a < h then some p else none)

theorem shows_remaining : Shows (remaining ps h) cs ↔ ∃ c < h, Shows ps (c :: cs) := by
  rw [remaining, shows_prune]
  constructor
  · rintro ⟨p, hp, le⟩
    obtain ⟨_ | ⟨a, q⟩, hq, e⟩ := List.mem_filterMap.1 hp
    · cases e
    · obtain ⟨lt, rfl⟩ : a < h ∧ q = p := by simpa using e
      exact ⟨a, lt, _, hq, .cons le_rfl le⟩
  · rintro ⟨c, lt, _, hp, _ | ⟨le, rest⟩⟩
    exact ⟨_, List.mem_filterMap.2 ⟨_, hp, ite_eq_left (lt_of_le_of_lt le lt)⟩, rest⟩

/-- Go through the `r`-tuples of classes up to 32 that show no profile, and check that each is accepted. -/
def covers : (r : ℕ) → Profiles → (accepted : List ℕ → Bool) → Bool
  | 0, _, accepted => accepted []
  | r + 1, ps, accepted =>
    ((List.range 33).takeWhile fun c => !ps.contains (c :: List.replicate r 0)).all fun c =>
      covers r (remaining ps (c + 1)) fun cs => accepted (c :: cs)

theorem mem_takeWhile_range {test : ℕ → Bool} {n : ℕ} (lt : c < n) (h : ∀ a ≤ c, test a = true) :
    c ∈ (List.range n).takeWhile test := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [List.range_add, List.takeWhile_append_of_pos fun a ha => h a (Nat.le_of_lt_succ (List.mem_range.1 ha))]
  exact List.mem_append_left _ List.self_mem_range_succ

/-- If the check passes, every rejected tuple shows a profile. -/
theorem shows_of_covers {accepted : List ℕ → Bool} (h : covers cs.length ps accepted = true) (small : ∀ c ∈ cs, c < 33)
    (rejected : accepted cs = false) : Shows ps cs := by
  induction cs generalizing ps accepted with
  | nil => simp [covers, rejected] at h
  | cons c cs ih =>
    by_cases alone : ∃ a ≤ c, (a :: List.replicate cs.length 0) ∈ ps
    · obtain ⟨a, le, mem⟩ := alone
      exact ⟨_, mem, .cons le (List.forall₂_iff_get.2 (by simp))⟩
    have next := List.all_eq_true.1 h c (mem_takeWhile_range (small c List.mem_cons_self) fun a le => by
      simpa using fun mem => alone ⟨a, le, mem⟩)
    obtain ⟨a, lt, shows⟩ := shows_remaining.1 (ih next (fun c hc => small c (List.mem_cons_of_mem _ hc)) rejected)
    exact shows.mono (.cons (Nat.le_of_lt_succ lt) (List.forall₂_same.2 fun _ _ => le_rfl))

/-- The decoder may ignore either of the last two blocks. So both must reach the last entry of a profile. -/
def repeatLast (ps : Profiles) : Profiles := ps.map fun p => p ++ [p.getLastD 0]

theorem Shows.repeatLast {x y : ℕ} (h : Shows ps (cs ++ [min x y])) : Shows (repeatLast ps) (cs ++ [x, y]) := by
  obtain ⟨p, hp, le⟩ := h
  refine ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩
  clear hp
  generalize (0 : ℕ) = other
  induction cs generalizing p other with
  | nil =>
    obtain _ | ⟨le, ⟨⟩⟩ := le
    exact .cons (le.trans (min_le_left _ _)) (.cons (le.trans (min_le_right _ _)) .nil)
  | cons c cs ih =>
    obtain _ | ⟨le, rest⟩ := le
    rw [List.getLastD_cons]
    exact .cons le (ih _ rest _)

/-! ## Vectors

The levels are grouped into ranges, which are numbered from the top. A vector has one entry for each range, and
missing entries are zero. The operations use bare recursors, for the sake of the kernel. -/

def entry (v : List ℕ) : (j : ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun a _ later j => Nat.rec a (fun j _ => later j) j) v

def plus (u : List ℕ) : (v : List ℕ) → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun v => v)
    (fun a u later v => List.rec (a :: u) (fun b v _ => Nat.add a b :: later v) v) u

/-- Differences are cut off at zero. -/
def minus (u : List ℕ) : (v : List ℕ) → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a u later v => List.rec (a :: u) (fun b v _ => Nat.sub a b :: later v) v) u

/-- The product, entry by entry. -/
def product (u : List ℕ) : (v : List ℕ) → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a _ later v => List.rec [] (fun b v _ => Nat.mul a b :: later v) v) u

/-- Entry `j` is the sum of the entries from `j` on. -/
def suffixSums (v : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ sums => Nat.add a (entry sums 0) :: sums) v

@[simp] theorem entry_nil (j : ℕ) : entry [] j = 0 := rfl
@[simp] theorem entry_zero (a : ℕ) (v : List ℕ) : entry (a :: v) 0 = a := rfl
@[simp] theorem entry_succ (a j : ℕ) (v : List ℕ) : entry (a :: v) (j + 1) = entry v j := rfl

theorem entry_eq (v : List ℕ) (j : ℕ) : entry v j = v.getD j 0 := by
  induction v generalizing j with
  | nil => rfl
  | cons a v ih => cases j <;> simp [ih]

theorem entry_plus : ∀ (u v : List ℕ) (j : ℕ), entry (plus u v) j = entry u j + entry v j
  | [], _, _ => (Nat.zero_add _).symm
  | _ :: _, [], _ | _ :: _, _ :: _, 0 => rfl
  | _ :: u, _ :: v, j + 1 => entry_plus u v j

theorem entry_minus : ∀ (u v : List ℕ) (j : ℕ), entry (minus u v) j = entry u j - entry v j
  | [], _, _ => (Nat.zero_sub _).symm
  | _ :: _, [], _ | _ :: _, _ :: _, 0 => rfl
  | _ :: u, _ :: v, j + 1 => entry_minus u v j

theorem entry_product : ∀ (u v : List ℕ) (j : ℕ), entry (product u v) j = entry u j * entry v j
  | [], _, _ => (Nat.zero_mul _).symm
  | _ :: _, [], _ | _ :: _, _ :: _, 0 => rfl
  | _ :: u, _ :: v, j + 1 => entry_product u v j

theorem entry_suffixSums : ∀ (v : List ℕ) (j : ℕ), entry (suffixSums v) j = entry v j + entry (suffixSums v) (j + 1)
  | [], _ | _ :: _, 0 => rfl
  | _ :: v, j + 1 => entry_suffixSums v j

theorem entry_map_range (f : ℕ → ℕ) {j N : ℕ} (h : j < N) : entry ((List.range N).map f) j = f j := by
  simp [entry_eq, h]

/-! ## Sharing

The kernel evaluates lazily and remembers the terms that it has evaluated. If the arguments of a call are evaluated
first, it recognizes a call that it has made before. -/

def withNumber {β : Type} (a : ℕ) (next : ℕ → β) : β := Nat.rec (next 0) (fun a _ => next a.succ) a

def withList {α β γ : Type} (each : α → (γ → β) → β) : List α → (next : List γ → β) → β
  | [], next => next []
  | a :: l, next => each a fun a => withList each l fun l => next (a :: l)

theorem withList_eq {α β γ : Type} {each : α → (γ → β) → β} (f : α → γ) (h : ∀ a next, each a next = next (f a)) (l : List α)
    (next : List γ → β) : withList each l next = next (l.map f) := by
  induction l generalizing next with
  | nil => rfl
  | cons a l ih => rw [withList, h, ih, List.map_cons]

theorem withProfiles_eq {β : Type} (ps : Profiles) (next : Profiles → β) : withList (withList withNumber) ps next = next ps := by
  rw [withList_eq id fun p next => ?_, List.map_id]
  rw [withList_eq id fun a next => by cases a <;> rfl, List.map_id, id]

/-! ## The recursion

A table gives for each class c a vector: the weight of the blocks that lie in a range and have a class of at least c. -/

abbrev Table : Type := ℕ → List ℕ

/-- Cut the classes from `lo` on into intervals. A block with a class below `h` is worth `value h`. -/
def overClasses (table : Table) (value : ℕ → List ℕ) : (lo : ℕ) → (cuts : List ℕ) → List ℕ
  | lo, [] => product (value 33) (table lo)
  | lo, h :: cuts => plus (product (value h) (minus (table lo) (table h))) (overClasses table value h cuts)

/-- The weight of showing a profile, by the range of the first block. The other blocks have the weights `rest`. -/
def byFirstBlock (table : Table) (rest : Profiles → List ℕ) (ps : Profiles) : List ℕ :=
  overClasses table (fun h => withList (withList withNumber) (remaining ps h) rest) 0
    ((List.range 33).filter fun h => ps.any fun p => Nat.beq (p.headD 0) h)

/-- The weight of showing a profile with sorted blocks, none of which is above the given range. -/
def sortedWeight (N : ℕ) : List Table → Profiles → List ℕ
  | [], ps => bif ps.isEmpty then [] else List.replicate N 1
  | table :: tables, ps => bif ps.isEmpty then [] else suffixSums (byFirstBlock table (sortedWeight N tables) ps)

end ConstantNoise.Failure
