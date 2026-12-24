import QuantumIdealCipher.Convert.Stage

/-! # The stages reach the strong closure

No program occurs in this file. Every cycle that a stage chooses belongs to the strong closure. Each of the last `s`
stages finds a new one unless there is none, and the closure has at most `s` cycles. So in the end the log has them all
(`Progress.result`). -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Closure Function Database
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K : Submodule F2 V} {A : Database net V}

/-! ## The strong closure -/

/-- The round entries of the strong closure, in which every chain with a cipher entry or a window is complete. -/
def strong (F : Oracle net.roundShape V) (A : Database net V) : Set (net.Round V) :=
  generated F (A.rounds ∪ roundsOf {Z : Cycle F | Z.cipher ∈ A.ciphers})

theorem complete_of_cipher {Z : Cycle F} (mem : Z.cipher ∈ A.ciphers) : Z ∈ cycles F (strong F A) :=
  fun i => subset_generated (.inr ⟨Z, mem, i, rfl⟩)

/-- A presentation of the kind that one of the worlds keeps, whose strong closure fits in `s` cells. -/
structure Fits (F : Oracle net.roundShape V) (K : Submodule F2 V) (A : Database net V) (s : ℕ) : Prop where
  admissible : A.Admissible F
  /-- The ideal database is closed, and the real one has no cipher entries. -/
  world : A.Closed F ∨ A.ciphers = ∅
  le : K ≤ A.space
  few_rounds : (strong F A).ncard ≤ s
  few_cycles : (cycles F (strong F A)).ncard ≤ s

theorem Fits.growsTo (h : Fits F K A s) : A.GrowsTo F (strong F A) :=
  (h.admissible.growsTo.union fun _ => h.admissible.anchors_of_cipher).generated

/-- The presentation stays admissible while cycles of the strong closure are added to it. -/
theorem Fits.admissible_stage (h : Fits F K A s) {𝒵 : Set (Cycle F)} (sub : 𝒵 ⊆ cycles F (strong F A)) :
    (A.add (A.rounds ∪ roundsOf 𝒵) ∅).Admissible F := by
  have grows := h.admissible.growsTo.union fun Z mem => h.growsTo.anchors (sub mem)
  rcases h.world with closed | noCiphers
  · exact grows.admissible_add (fun Z window j => .inl (closed.saturated Z window j)) fun _ he => he.elim
  · refine ⟨h.admissible.toPresents.add grows.base grows.mem grows.derived fun _ he => he.elim, fun Z mem => ?_⟩
    simp [noCiphers] at mem

/-! ## The invariant -/

/-- Every cycle with a window that does not pass through the cipher is among `𝒵`. -/
def Finished (A : Database net V) (𝒵 : Set (Cycle F)) : Prop := ∀ Z i, Straight (A.rounds ∪ roundsOf 𝒵) Z i → Z ∈ 𝒵

/-- The log after `n` stages, if the cells of the cipher's table hold `cipher`. -/
structure Progress (A : Database net V) (cipher : Fin s → Option (net.Cipher V)) (n : ℕ)
    (log : Fin (s + s) → Option (Cycle F)) : Prop where
  empty : ∀ k : Fin (s + s), n ≤ k → log k = none
  sound : contents log ⊆ cycles F (strong F A)
  /-- It has the cycles of the first `n` cipher entries. -/
  ciphers : ∀ k < n, ∀ Z : Cycle F, cellAt cipher k = some Z.cipher → Z ∈ contents log
  /-- Each stage after the first `s` has added a cycle, unless there was none to add. -/
  count : n ≤ s + (contents log).ncard ∨ Finished A (contents log)

theorem contents_update {α ι : Type} [DecidableEq ι] {slot : ι → Option α} {j : ι} (vacant : slot j = none) (a : α) :
    contents (update slot j (some a)) = insert a (contents slot) := by
  ext b
  constructor
  · rintro ⟨k, holds⟩
    by_cases same : k = j
    · exact .inl (by simpa [same, eq_comm] using holds)
    · exact .inr ⟨k, by simpa [same] using holds⟩
  · rintro (rfl | ⟨k, holds⟩)
    · exact ⟨j, by simp⟩
    · exact ⟨k, (update_of_ne (fun same => by simp [same, vacant] at holds) _ _).trans holds⟩

namespace Progress
variable {cipher : Fin s → Option (net.Cipher V)} {log : Fin (s + s) → Option (Cycle F)} {j : Fin (s + s)}

theorem start : Progress A cipher 0 fun _ => (none : Option (Cycle F)) :=
  ⟨fun _ _ => rfl, fun _ ⟨_, h⟩ => (nomatch h), by simp, .inl (Nat.zero_le _)⟩

/-- A stage that finds nothing. -/
theorem idle (p : Progress A cipher j log) (vacant : cellAt cipher j = none)
    (finished : s ≤ j → Finished A (contents log)) : Progress A cipher (j + 1) log where
  empty k later := p.empty k (by omega)
  sound := p.sound
  ciphers k lt Z cell := by
    obtain rfl | earlier := (Nat.le_of_lt_succ lt).eq_or_lt
    · exact nomatch vacant.symm.trans cell
    · exact p.ciphers k earlier Z cell
  count := (Nat.lt_or_ge j s).imp (by omega) finished

/-- A stage that logs `Z`. -/
theorem add (p : Progress A cipher j log) (h : Fits F K A s) {Z : Cycle F} (complete : Z ∈ cycles F (strong F A))
    (early : j < s → cellAt cipher j = some Z.cipher) (late : s ≤ j → Z ∉ contents log ∧ ¬ Finished A (contents log)) :
    Progress A cipher (j + 1) (update log j (some Z)) := by
  have more := contents_update (p.empty j le_rfl) Z
  refine ⟨fun k later => ?_, more ▸ Set.insert_subset complete p.sound, fun k lt Y cell => more ▸ ?_, .inl ?_⟩
  · exact (update_of_ne (Fin.ne_of_val_ne (by omega)) _ _).trans (p.empty k (by omega))
  · obtain rfl | earlier := (Nat.le_of_lt_succ lt).eq_or_lt
    · have inTable : j < s := by_contra fun beyond => nomatch (dite_eq_right beyond).symm.trans cell
      exact .inl (Cycle.eq_of_cipher (Option.some.inj (cell.symm.trans (early inTable))))
    · exact .inr (p.ciphers k earlier Y cell)
  · rcases Nat.lt_or_ge j s with inTable | beyond
    · omega
    obtain ⟨new, unfinished⟩ := late beyond
    have count := p.count.resolve_right unfinished
    rw [more, Set.ncard_insert_of_notMem new ((cycles_finite h.growsTo.finite).subset p.sound)]
    omega

/-- After the first `s` stages, the log has every cycle with a cipher entry. -/
theorem of_cipher {n : ℕ} (p : Progress A cipher n log) (late : s ≤ n) {Z : Cycle F}
    (mem : Z.cipher ∈ contents cipher) : Z ∈ contents log := by
  obtain ⟨k, cell⟩ := mem
  exact p.ciphers k (k.2.trans_le late) Z ((dite_eq_left k.2).trans cell)

/-- After all the stages, the old entries and the log make up the strong closure. -/
theorem result (p : Progress A cipher (s + s) log) (h : Fits F K A s) (all : contents cipher = A.ciphers) :
    A.rounds ∪ roundsOf (contents log) = strong F A := by
  have sub : A.rounds ∪ roundsOf (contents log) ⊆ strong F A :=
    Set.union_subset h.growsTo.base (roundsOf_subset.2 p.sound)
  have ciphers {Z : Cycle F} (mem : Z.cipher ∈ A.ciphers) : Z ∈ contents log := p.of_cipher (by omega) (all.ge mem)
  refine Set.Subset.antisymm sub (generated_subset ?_ fun Z window j => .inr ⟨Z, ?_, j, rfl⟩)
  · exact fun w => Or.imp_right fun ⟨Z, mem, lies⟩ => ⟨Z, ciphers mem, lies⟩
  rcases p.count with full | finished
  · by_contra new
    have fewer : (contents log).ncard < (cycles F (strong F A)).ncard :=
      Set.ncard_lt_ncard ⟨p.sound, fun all => new (all (saturated_generated Z (window.mono sub)))⟩
        (cycles_finite h.growsTo.finite)
    have few := h.few_cycles
    omega
  rcases (h.admissible_stage p.sound).window_cases window with cipher | ⟨i, fits, straight⟩
  · exact ciphers (cipher.resolve_right id)
  · exact finished Z i ⟨fits, straight⟩

end Progress

/-! ## What a stage chooses -/

/-- The tables of the ideal world hold `A`, and that of the real world is empty. -/
structure Memory.Has (m : Memory net s V) (A : Database net V) : Prop where
  real : m.real.Holds ∅
  rounds : m.rounds.Holds A.rounds
  ciphers : m.ciphers.Holds A.ciphers

/-- Stage `j` chooses the cycle `Z`, and can complete it. -/
structure Chooses (A : Database net V) (m : Memory net s V) (log : Fin (s + s) → Option (Cycle F)) (j : Fin (s + s))
    (Z : Cycle F) (seed : Option (Fin net.r × Slot net s × Slot net s)) : Prop where
  choice : chosen m log j = some (Z.key, seed)
  complete : Z ∈ cycles F (strong F A)
  origin_eq : origin (rounds m.rounds.cell log) (cellAt m.ciphers.cell j) seed = Z.coordsIn (given net (levelOf seed))
  starts : StartsAt (A.add (A.rounds ∪ roundsOf (contents log)) ∅) Z (levelOf seed)
  progress : Progress A m.ciphers.cell (j + 1) (update log j (some Z))

variable {m : Memory net s V} {log : Fin (s + s) → Option (Cycle F)} {j : Fin (s + s)}

theorem Memory.Has.contents_rounds (has : m.Has A) (log : Fin (s + s) → Option (Cycle F)) :
    contents (Closure.rounds m.rounds.cell log) = A.rounds ∪ roundsOf (contents log) := by
  rw [Closure.contents_rounds, Table.contents_cell has.rounds]

/-- One of the first `s` stages takes the cycle of a cipher entry. -/
theorem Progress.early (p : Progress A m.ciphers.cell j log) (h : Fits F K A s) (has : m.Has A) (lt : j < s) :
    chosen m log j = none ∧ Progress A m.ciphers.cell (j + 1) log ∨ ∃ Z seed, Chooses A m log j Z seed := by
  have choice : chosen m log j = (cellAt m.ciphers.cell j).map (·.tag, none) := by
    simp only [chosen, choose, cellAt, lt, ite_true, dite_eq_left, Table.cell, Option.map_map]
    rfl
  rcases cell : cellAt m.ciphers.cell j with _ | e <;> rw [cell] at choice
  · exact .inl ⟨choice, p.idle cell (by omega)⟩
  have mem : e ∈ A.ciphers := (Table.contents_cell has.ciphers).le ⟨_, (dite_eq_left lt).symm.trans cell⟩
  obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.admissible.ciphers_mem mem)
  exact .inr ⟨Z, none,
    { choice
      complete := complete_of_cipher mem
      origin_eq := cell ▸ origin_cipher _ Z
      starts := Or.inl mem
      progress := p.add h (complete_of_cipher mem) (fun _ => cell) (by omega) }⟩

/-- One of the last `s` stages takes a new cycle with a window. -/
theorem Progress.late (p : Progress A m.ciphers.cell j log) (h : Fits F K A s) (has : m.Has A) (le : s ≤ j) :
    chosen m log j = none ∧ Progress A m.ciphers.cell (j + 1) log ∨ ∃ Z seed, Chooses A m log j Z seed := by
  by_cases found : ∃ seed, SeedOf (rounds m.rounds.cell log) seed
  swap
  · refine .inl ⟨(ite_eq_right le.not_gt).trans (dite_eq_right found), p.idle (dite_eq_right le.not_gt) fun _ Z i straight => ?_⟩
    rw [← has.contents_rounds] at straight
    exact by_contra fun new => found (straight.exists_seed new)
  obtain ⟨⟨key, i, a, b⟩, seed, choice⟩ :
      ∃ seed, SeedOf (rounds m.rounds.cell log) seed ∧ chosen m log j = some (seed.1, some seed.2) :=
    ⟨found.choose, found.choose_spec, (ite_eq_right le.not_gt).trans (dite_eq_left found)⟩
  obtain ⟨Z, rfl, new, straight, origin_eq⟩ :=
    seed.exists_cycle ((Table.contents_cell has.rounds).le.trans h.admissible.rounds_mem) (cellAt m.ciphers.cell j)
  rw [has.contents_rounds] at straight
  have fits := straight.fits
  have complete : Z ∈ cycles F (strong F A) := saturated_generated Z ⟨i, fun k _ =>
    Set.union_subset h.growsTo.base (roundsOf_subset.2 p.sound) (straight.mem k (by omega) (by omega))⟩
  have current := h.admissible_stage p.sound
  have vertex := Cycle.vertexIn_of_rounds (i := i) (j := ⟨i + 1, by omega⟩) rfl
    (current.rounds_in _ (straight.mem i le_rfl (by omega)))
    (current.rounds_in _ (straight.mem _ (Nat.le_succ _) (show i.val + 1 < _ by omega)))
  have noCipher : Z.cipher ∉ A.ciphers ∪ ∅ :=
    fun mem => new (p.of_cipher le ((Table.contents_cell has.ciphers).ge (mem.resolve_right id)))
  exact .inr ⟨Z, _,
    { choice, complete, origin_eq
      starts := ⟨vertex, noCipher⟩
      progress := p.add h complete (by omega) fun _ => ⟨new, fun finished => new (finished Z i straight)⟩ }⟩

end QuantumIdealCipher.Convert
