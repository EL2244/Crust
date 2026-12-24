import UniqueSink.Construction.Phase

/-!
# Decoys within decoys

Section 3 of the paper: an instance lists all the secrets that any vertex could encounter, and it is unrolled into a script.
Scripts and their runs are defined in `Construction/Runs.lean`, and a single phase in `Construction/Phase.lean`.

An instance of level `ℓ` runs on a set `W` of coordinates that it cuts into `k` blocks of length `16 ^ ℓ * h`. Coordinates keep
their names in the big cube throughout. So a secret comes with a bit for every coordinate and a random order for every set
of coordinates, of which a phase uses one. Coordinates outside the top-level `W` are never written, and their edges point
toward zero, which is the padding in the proof of Theorem 6.1.
-/

noncomputable section
namespace UniqueSink
open Finset

variable {n : ℕ}

/-! ## Secrets -/

/-- A permutation of each set of coordinates. -/
abbrev Shuffle (n : ℕ) := ∀ W : Finset (Fin n), Equiv.Perm W

/-- The coordinates that stand in the given places once `W` has been shuffled. -/
def Shuffle.pick (π : Shuffle n) (W : Finset (Fin n)) (places : Finset ℕ) : Finset (Fin n) :=
  ({x | (W.equivFin x : ℕ) ∈ places} : Finset W).map ⟨fun x => π W x, Subtype.val_injective.comp (π W).injective⟩

namespace Shuffle
variable (π : Shuffle n) (W : Finset (Fin n)) {places : Finset ℕ}

theorem mem_pick {i : Fin n} : i ∈ π.pick W places ↔ ∃ hi : i ∈ W, (W.equivFin ((π W).symm ⟨i, hi⟩) : ℕ) ∈ places := by
  refine mem_map.trans ⟨?_, fun ⟨hi, place⟩ => ⟨(π W).symm ⟨i, hi⟩, by simpa using place, by simp⟩⟩
  rintro ⟨x, place, rfl⟩
  exact ⟨(π W x).2, by simpa using place⟩

theorem pick_subset : π.pick W places ⊆ W := fun _ hi => ((π.mem_pick W).1 hi).1

theorem card_places (inside : ∀ m ∈ places, m < #W) : #({x | (W.equivFin x : ℕ) ∈ places} : Finset W) = #places :=
  card_bij (fun x _ => W.equivFin x) (fun _ hx => (mem_filter.1 hx).2) (fun _ _ _ _ same => W.equivFin.injective (Fin.ext same))
    fun m hm => ⟨W.equivFin.symm ⟨m, inside m hm⟩, by simpa using hm, by simp⟩

end Shuffle

/-- The secret of a phase: its string, and the shuffle that gives its partition. -/
abbrev Secret (n : ℕ) := Vertex n × Shuffle n

/-- Shuffle `W` and cut it into blocks of length `b`. -/
def Secret.phase (x : Secret n) (W : Finset (Fin n)) (b : ℕ) : Phase n where
  string := x.1
  rest j := x.2.pick W (range (j * b))
  rest_zero := by simp [Shuffle.pick]
  rest_mono _ _ le i := by
    simp only [Shuffle.mem_pick, mem_range]
    exact fun ⟨hi, place⟩ => ⟨hi, place.trans_le (Nat.mul_le_mul_right b le)⟩

namespace Secret
variable (x : Secret n) {W : Finset (Fin n)} {b j k : ℕ}

theorem rest_subset (j : ℕ) : (x.phase W b).rest j ⊆ W := x.2.pick_subset W

theorem card_rest (size : #W = k * b) (le : j ≤ k) : #((x.phase W b).rest j) = j * b := by
  rw [phase]
  dsimp only
  rw [Shuffle.pick, card_map, Shuffle.card_places, card_range]
  exact fun m hm => size ▸ (mem_range.1 hm).trans_le (Nat.mul_le_mul_right b le)

theorem rest_eq (size : #W = k * b) : (x.phase W b).rest k = W :=
  eq_of_subset_of_card_le (x.rest_subset k) (by rw [x.card_rest size le_rfl, size])

theorem block_coords : ((x.phase W b).block j).coords = x.2.pick W (range ((j + 1) * b) \ range (j * b)) := by
  ext i
  by_cases hi : i ∈ W <;> simp [Phase.block, phase, Shuffle.mem_pick, hi]

end Secret

/-! ## The phases of one level -/

/-- Write `y` on `W` and halt. (Like every write, this one is tested. The outcome enters the history, but does not affect
the target.) -/
def finish (W : Finset (Fin n)) (y : Vertex n) : Script n := .block ⟨W, y⟩ fun _ => .halt

/-- A phase is named by the sets of coordinates that its predecessors left. Their number is the number of phases passed. -/
abbrev Name (n : ℕ) := Finset (Finset (Fin n))

section Phases
variable (b total : ℕ) (secret : Name n → Secret n) (decoy : Name n → Finset (Fin n) → ℕ → Script n)

/-- Steps R2 to R4, from the phase `a` on, when the coordinates `W` are left, which make `k` blocks out of the `total`. -/
def phases (a : Name n) (W : Finset (Fin n)) (k : ℕ) : Script n :=
  if 2 * k ≤ total then finish W fun _ => false
  else
    let φ := (secret a).phase W b
    φ.script (fun j => if _ : j < k then phases (insert (φ.rest j) a) (φ.rest j) j else .halt) (decoy a W k) k
termination_by k

variable {b total secret decoy} {a : Name n} {W : Finset (Fin n)} {k : ℕ}

theorem phases_of_le (half : 2 * k ≤ total) : phases b total secret decoy a W k = finish W fun _ => false := by
  rw [phases, ite_eq_left half]

theorem phases_of_lt (half : total < 2 * k) {φ : Phase n} (hφ : (secret a).phase W b = φ) :
    phases b total secret decoy a W k =
      φ.script (fun j => phases b total secret decoy (insert (φ.rest j) a) (φ.rest j) j) (decoy a W k) k := by
  rw [phases, ite_eq_right half.not_ge, ← hφ]
  exact Phase.script_congr _ fun j hj => dite_eq_left hj

theorem finish_within {y : Vertex n} : (finish W y).Within W := ⟨Subset.rfl, fun _ => trivial⟩

variable (within : ∀ a W k, (decoy a W k).Within W)
include within

theorem phases_within : (phases b total secret decoy a W k).Within W := by
  induction k using Nat.strong_induction_on generalizing a W with | _ k ih
  rcases le_or_gt (2 * k) total with half | half
  · rw [phases_of_le half]
    exact finish_within
  · rw [phases_of_lt half rfl]
    exact Phase.script_within _ (Secret.rest_subset _) (fun j hj => ih j hj) (within a W k)

/-- To prove something of a whole level, prove it of the last write, and of a phase whose successors have it. -/
theorem phases_induction (motive : Finset (Fin n) → ℕ → Script n → Prop) (last : ∀ W k y, motive W k (finish W y))
    (phase : ∀ a W k (x : Secret n) (pass : ℕ → Script n), 0 < k → (∀ j < k, (pass j).Within ((x.phase W b).rest j)) →
      (∀ j < k, motive ((x.phase W b).rest j) j (pass j)) → motive W k ((x.phase W b).script pass (decoy a W k) k)) :
    motive W k (phases b total secret decoy a W k) := by
  induction k using Nat.strong_induction_on generalizing a W with | _ k ih
  rcases le_or_gt (2 * k) total with half | half
  · rw [phases_of_le half]
    exact last ..
  · rw [phases_of_lt half rfl]
    exact phase _ _ _ _ _ (by omega) (fun _ _ => phases_within within) fun j hj => ih j hj

end Phases

/-! ## Instances -/

/-- **Definition 3.1.** An instance of level 0 has one component. At a higher level each phase `a` has its own secret,
`(a, none)`, and the components `(a, some c)` of its decoy. -/
def Component (n : ℕ) : (level : ℕ) → Type
  | 0 => Unit
  | ℓ + 1 => Name n × Option (Component n ℓ)

instance Component.fintype : ∀ ℓ, Fintype (Component n ℓ)
  | 0 => inferInstanceAs (Fintype Unit)
  | ℓ + 1 => letI := Component.fintype ℓ; inferInstanceAs (Fintype (Name n × Option (Component n ℓ)))

/-- An instance gives a value to each component. A random instance is a uniform element of this type. -/
abbrev Instance (n ℓ : ℕ) := Component n ℓ → Secret n

namespace Instance

def secret {ℓ : ℕ} (I : Instance n (ℓ + 1)) (a : Name n) : Secret n := I (a, none)

def decoy {ℓ : ℕ} (I : Instance n (ℓ + 1)) (a : Name n) : Instance n ℓ := fun c => I (a, some c)

/-- **Construction 3.2.** The script of an instance on the coordinates `W`, which make `k` blocks. A decoy cuts the same
coordinates into sixteen times as many blocks. -/
def script (h : ℕ) : {ℓ : ℕ} → Instance n ℓ → (W : Finset (Fin n)) → (k : ℕ) → Script n
  | 0, I, W, _ => finish W (I ()).1
  | ℓ + 1, I, W, k => phases (16 ^ (ℓ + 1) * h) k I.secret (fun a W k => script h (I.decoy a) W (16 * k)) ∅ W k

variable {h ℓ k : ℕ} {W : Finset (Fin n)}

theorem script_within (I : Instance n ℓ) : (I.script h W k).Within W := by
  induction ℓ generalizing W k with
  | zero => exact finish_within
  | succ ℓ ih => exact phases_within fun _ _ _ => ih _

theorem keepsLightBlocks (I : Instance n ℓ) : (I.script h W k).KeepsLightBlocks := by
  have last (W : Finset (Fin n)) (y) : (finish W y).KeepsLightBlocks := ⟨trivial, fun _ => trivial⟩
  induction ℓ generalizing W k with
  | zero => exact last ..
  | succ ℓ ih =>
    exact phases_induction (fun _ _ _ => script_within _) (fun _ _ s => s.KeepsLightBlocks) (fun _ _ _ => last ..)
      fun _ _ _ _ _ _ within later => Phase.script_keepsLightBlocks _ within later (ih _)

/-- A run enters one instance of each level, so it is short. -/
theorem depth_le (I : Instance n ℓ) : (I.script h W k).depth ≤ k * (16 ^ ℓ - 1) + 1 := by
  induction ℓ generalizing W k with
  | zero => exact Nat.le_add_left 1 _
  | succ ℓ ih =>
    have bound : (I.script h W k).depth ≤ k + (16 * k * (16 ^ ℓ - 1) + 1) :=
      phases_induction (fun _ _ _ => script_within _) (fun _ k s => s.depth ≤ k + (16 * k * (16 ^ ℓ - 1) + 1))
        (fun _ _ _ => Nat.le_add_left 1 (_ + _))
        fun a W k x pass _ _ later => Phase.depth_script_le _ (fun j hj => (later j hj).trans (by gcongr)) (ih _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Nat.pow_pos (n := ℓ) (by decide : 0 < 16))
    rw [pow_succ, hm, show (m + 1) * 16 - 1 = 16 * m + 15 by omega]
    rw [hm, Nat.add_sub_cancel] at bound
    linarith [Nat.zero_le k]

/-- **Lemma 5.2.** The run of an instance writes all of its coordinates. -/
theorem writes (I : Instance n ℓ) (size : #W = k * (16 ^ ℓ * h)) (v : Vertex n) :
    ∀ i ∈ W, Writes (run h v (I.script h W k) []) i := by
  have last (W : Finset (Fin n)) (y) (i) (hi : i ∈ W) : Writes (run h v (finish W y) []) i := by
    rw [finish, run_of_allowed allowed_nil rfl, writes_cons]
    exact .inl hi
  cases ℓ with
  | zero => exact last _ _
  | succ ℓ =>
    refine phases_induction (fun _ _ _ => script_within _)
      (fun W k s => #W = k * (16 ^ (ℓ + 1) * h) → ∀ i ∈ W, Writes (run h v s []) i) (fun _ _ _ _ => last _ _)
      (fun a W k x pass _ within later size i hi => ?_) size
    rw [← x.rest_eq size] at hi
    rcases (x.phase W (16 ^ (ℓ + 1) * h)).fails_or_passes h v k with fails | ⟨j, f, rfl, passes⟩
    · rw [fails.run_eq, writes_append, Phase.writes_failing]
      exact .inl hi
    · rw [passes.run_eq (within j (by omega)), writes_append, Phase.writes_passing]
      exact (em' _).imp (⟨hi, ·⟩) (later j (by omega) (x.card_rest size (by omega)) i)

end Instance
end UniqueSink
