import ConstantNoise.RunCost.Setup

/-! # The cost of the simulation

The attacker runs in its own time T, and its queries are answered by subroutines. Only three of these are long. There is
a short one for each other form of hash query in the attacker's text. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {α : Type} [Bits α] {U c T qD N t : ℕ}

theorem Strategy.spends {A : Strategy Query} (decaps : A.AsksAtMost (fun q => ∃ ν ct, q = .decaps ν ct) qD)
    (challenges : A.AsksAtMost (fun q => ∃ ν t, q = .challenge ν t) N) {B : ℕ} (le : 125000000 * qD + 200000000 * N ≤ B) :
    A.Spends Query.extra B := by
  induction A generalizing qD N B with
  | output => trivial
  | draw l next ih => exact fun x => ih x (decaps x) (challenges x) le
  | ask q next ih =>
    rw [AsksAtMost] at decaps challenges
    cases q with
    | hash =>
      rw [ite_eq_right (by simp)] at decaps challenges
      exact ⟨Nat.zero_le _, fun x => ih x (decaps x) (challenges x) le⟩
    | decaps ν ct =>
      rw [ite_eq_left ⟨ν, ct, rfl⟩] at decaps
      rw [ite_eq_right (by simp)] at challenges
      rw [Spends, Query.extra]
      exact ⟨by omega, fun x => ih x (decaps.2 x) (challenges x) (by omega)⟩
    | challenge ν t =>
      rw [ite_eq_right (by simp)] at decaps
      rw [ite_eq_left ⟨ν, t, rfl⟩] at challenges
      rw [Spends, Query.extra]
      exact ⟨by omega, fun x => ih x (decaps x) (challenges.2 x) (by omega)⟩

/-! ## The subroutines -/

open Classical in
/-- The length of the subroutine for the queries of a name. -/
def subroutineLength (name : QueryName) : ℕ :=
  if name ∈ ({.hash .shake256 1024 0, .decaps, .challenge} : Finset QueryName) then 2 ^ 108 else 2 ^ 13

theorem affordable {hash : α → Fin U → Str 256} (wiring : IsProj hash) (few : U ≤ 2 ^ 7) (name : QueryName) :
    Affordable hash name (subroutineLength name) := by
  classical
  rw [subroutineLength]
  split_ifs with long <;> simp only [Finset.mem_insert, Finset.mem_singleton] at long
  · rcases long with rfl | rfl | rfl
    exacts [affordable_chain, affordable_decaps wiring few, affordable_challenge]
  · cases name with
    | hash => exact affordable_hash fun e => long (.inl e)
    | _ => simp at long

theorem sum_subroutineLength (names : Finset QueryName) :
    ∑ name ∈ names, subroutineLength name ≤ 2 ^ 13 * names.card + 3 * 2 ^ 108 := by
  classical
  have bound (long : Finset QueryName) (three : long.card ≤ 3) :
      ∑ name ∈ names, (if name ∈ long then 2 ^ 108 else 2 ^ 13) ≤ 2 ^ 13 * names.card + 3 * 2 ^ 108 := by
    have rare : (names.filter (· ∈ long)).card ≤ long.card := Finset.card_le_card fun _ h => (Finset.mem_filter.1 h).2
    have others := Finset.card_filter_le names (· ∉ long)
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    omega
  exact bound _ Finset.card_le_three

/-! ## The run -/

variable {A : Attacker U}

/-- Run the attacker on empty books, and then a routine that looks at the books. -/
theorem routine_attacker (within : A.Within T qD N) (few : U ≤ 2 ^ 7) {watch : α → Books → Law Bool}
    (test : Performs (fun (b : Books) a => (watch a b).map (b, ·)) t) :
    let time := T + 125000000 * qD + 2 * 10 ^ 8 * (N + U) + t + 8
    Routine (fun (s : Prepared) (p : (Fin U → PublicKey) × (Fin U → Str 256) × α) =>
        ((A p.1).runWith (respond p.2.1) (Books.empty, s)).bind fun s' => (watch p.2.2 s'.1).map (s'.2, ·))
      ⟨time, 2 ^ 14 * T + 2 ^ 110 + 2 ^ 66 * t, 2 ^ 42 + t, time⟩ := by
  obtain ⟨memory, program⟩ := within.program
  have keys : bitLength (Fin U → PublicKey) = U * (8 * 10450984) := by rw [bitLength_array, sizes.1]
  have input := IsProj.id (α := (Fin U → PublicKey) × (Fin U → Str 256) × α)
  have run := program.routine (τ := Books) (σ := Prepared) (total := 2 ^ 13 * T + 3 * 2 ^ 108)
    (spends := fun pk => Strategy.spends (within.decaps pk) (within.challenges pk) le_rfl)
    (wiring := input.fst)
    (answerable := affordable input.snd.fst few)
    (enough := by omega)
    (short := fun names _ => (sum_subroutineLength names).trans (by omega))
    (zero := fun _ => Books.savings_empty)
    (last := (test.zoom .fst).comp_proj input.snd.snd)
  refine .of_program run ?_
  rw [keys, show Blank.count Books = 3 from rfl]
  unfold_costs
  omega

/-- What a test of the outcome sees beside the books: the hashes of the keys and the salts of the challenges. -/
abbrev Labels (U c : ℕ) : Type := (Fin U → Str 256) × (Fin U × Fin c → Salt)

/-- A test of the outcome may spend 30000 operations on each challenge. -/
def CheapWatch (watch : α → Outcome U c → Law Bool) : Prop :=
  Performs (fun (b : Books) (p : α × Labels U c) => (watch p.1 ⟨p.2.1, p.2.2, b⟩).map (b, ·)) (30000 * (U * c) + 200)

/-- **The simulation**, and then a test of its outcome. -/
theorem procedure_simulate (within : A.Within T qD (U * c)) (hU : U ≤ 2 ^ 7) (hc : c ≤ 2 ^ 64)
    {watch : α → Outcome U c → Law Bool} (test : CheapWatch watch) :
    let own := 32 * 10 ^ 9 * U + 17 * 10 ^ 9 * (U * c) + 300
    Procedure (fun p : SimulationInput U c × α => (simulate A p.1.1 p.1.2.1 p.1.2.2).bind (watch p.2))
      ⟨T + 125000000 * qD + own, 2 ^ 14 * T + 2 ^ 110 + 2 ^ 66 * own, 2 ^ 42 + own, T + 125000000 * qD + own⟩ := by
  have attacker := routine_attacker (watch := fun (p : α × Labels U c) b => watch p.1 ⟨p.2.1, p.2.2, b⟩) within hU test
  refine .of_program (Routine.onBlankTables (τ := Prepared) (program% ((M, Z, m), a) =>
    let (pk, hashes, challenges) ← Performs.zoom hashes_publish .fst at (M, Z, m)
    let _ ← updates_enter (by omega) hc at (hashes, M, fun t => some (challenges t))
    let outcome ← attacker at (pk, hashes, a, hashes, fun t => (challenges t).1.1)
    return outcome)) ?_ fun ((M, Z, m), a) => ?_
  · rw [show Blank.count Prepared = 3 from rfl]
    unfold_costs
    omega
  · dsimp only
    rw [simulate_eq_publish, Law.bind_bind, Law.map_bind, Law.bind_map]
    refine Law.bind_congr (publish M Z m blank) fun (table, pk, hashes, challenges) => ?_
    have same := runWith_respond (by omega) hc ⟨hashes, M, fun t => some (challenges t)⟩ (A pk) (table, Books.empty)
    exact (congrArg (Law.bind · fun s => watch a ⟨hashes, fun t => (challenges t).1.1, s.1⟩) same).symm

end ConstantNoise
