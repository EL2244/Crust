import ConstantNoise.RunCost.HashTable

/-! # The simulation's own hashing

The simulation does not evaluate Keccak. It looks a block up in its table, or draws it, at a cost of a few thousand
operations. -/

noncomputable section
namespace ConstantNoise
open Complexity Parameters
variable {α β γ I : Type} [Bits α] [Bits β] [Bits γ] {j t : ℕ}

/-- A computation on the table of hash blocks takes this time. -/
abbrev Hashes (x : α → Lazy β) (time : ℕ) : Prop := Performs (fun table a => x a table) time

theorem length_listOf [Fintype I] : (listOf I).length = Fintype.card I := by
  rw [listOf, Finset.length_toList]
  exact congrArg (@Fintype.card I) (Subsingleton.elim _ _)

theorem hashes_each [Fintype I] [Zero β] {x : α → I → Lazy β} (h : ∀ i, Hashes (fun a => x a i) t) :
    Hashes (fun a => Lazy.each (x a)) (Fintype.card I * t) := by
  classical
  simp only [Lazy.each, ← length_listOf]
  induction listOf I with
  | nil => exact .of_program (program% _ => return 0) (Nat.zero_le _)
  | cons i list earlier =>
    exact .of_program (program% a =>
      let values ← earlier at a
      let value ← h i at a
      return Function.update values i value) (by rw [List.length_cons, Nat.succ_mul, Nat.add_zero])

/-! ## The first four blocks of an output -/

theorem exists_digits (lt : j < 4) : ∃ d ≤ 2, ∃ digits : Str d, ∀ f x, (f, x, j) = hashKey f x digits := by
  interval_cases j
  exacts [⟨0, by omega, 0, fun _ _ => rfl⟩, ⟨1, by omega, 0, fun _ _ => rfl⟩, ⟨1, by omega, 1, fun _ _ => rfl⟩,
    ⟨2, le_rfl, 0, fun _ _ => rfl⟩]

theorem isPart_whole {σ : Type} [Store σ] : IsPart (fun s : σ => s) fun _ s => s :=
  ⟨id, Function.injective_id, fun _ _ _ => id, fun _ _ _ now => ⟨now, fun _ _ _ => id⟩⟩

variable [Format γ] [Wired γ] [Format β] [Wired β]

theorem hashKey_toBits_hasForm (f : Shake) {d : ℕ} (q : γ × Str d) :
    (hashKey f (toBits q.1) q.2).HasForm f d (List.ofFn ((tape q).take (bitLength (γ × Str d)))) := by
  rw [← toBits_eq_ofFn, toBits_prod q.1 q.2, toBits_str q.2]
  exact hashKey_hasForm ..

theorem hashes_block (f : Shake) (lt : j < 4) (l : ℕ) :
    Hashes (fun x : γ => (Lazy.block (f, toBits x, j)).map (·.take l)) (4 * bitLength γ + 6740) := by
  obtain ⟨d, small, digits, key⟩ := exists_digits lt
  obtain ⟨order, shows⟩ := exists_shows_string HashTable (γ × Str d)
  have block := routine_block isPart_whole shows (fun _ => hashKey_toBits_hasForm f) (fun _ => rfl) l
  have length : bitLength (γ × Str d) = bitLength γ + d := by simp
  rw [Place.cost] at block
  simp only [key]
  exact Routine.of_program (program% x =>
    let bits ← block at (x, digits)
    return Clipped.visible bits) (by unfold_costs; omega)

theorem updates_setBlock (f : Shake) (lt : j < 4) :
    Updates (fun (table : HashTable) (q : γ × β) => (Function.update table (f, toBits q.1, j) (some (f.block (tape q.2) j)), ()))
      (2 * bitLength γ + 2700) := by
  obtain ⟨d, small, digits, key⟩ := exists_digits lt
  obtain ⟨order, shows⟩ := exists_shows_string HashTable (γ × Str d)
  have write := routine_writeEntry isPart_whole shows fun _ => hashKey_toBits_hasForm f
  have length : bitLength (γ × Str d) = bitLength γ + d := by simp
  have block := ((IsProj.id (α := γ × β)).snd.wiredTape.drop (j * f.blockLength)).take f.blockLength
  rw [Place.cost] at write
  simp only [key]
  exact Routine.of_program (write.comp_proj ((IsProj.of fun q : γ × β => (q.1, digits)).prodMk block)) (by unfold_costs; omega)

/-! ## Reading and setting the output for a use -/

/-- Read the output for a `use`, which is the hash function `f` on a wired `input`. -/
theorem hashes_get (β : Type) [Bits β] [Format β] [Wired β] (use : α → Use) (f : Shake) (input : α → γ)
    (wiring : IsProj input := by fun_prop) (short : bitLength β ≤ 1344 := by simp)
    (spec : ∀ a, (use a).shake = f ∧ (use a).input = toBits (input a) := by exact fun _ => ⟨rfl, rfl⟩) :
    Hashes (fun a => Lazy.get (β := β) (use a)) (4 * bitLength γ + 6740) := by
  have read : (ofBits : Tape → β) = fun s => reread (s.take 1344) :=
    funext fun s => by rw [← ofBits_str, reread_ofBits (by simpa using short)]
  simp only [Lazy.get, spec]
  rw [read]
  exact .of_program (program% a =>
    let block ← hashes_block f (j := 0) (by omega) 1344 at input a
    return reread block) le_rfl

theorem HashTable.set_eq_foldl {β : Type} [Format β] (table : HashTable) (u : Use) (v : β) {blocks : ℕ}
    (length : bitLength β = blocks * u.shake.blockLength) :
    table.set u v = (List.range blocks).foldl
      (fun table j => Function.update table (u.shake, u.input, j) (some (u.shake.block (tape v) j))) table := by
  have positive : 0 < u.shake.blockLength := by cases u.shake <;> decide
  funext ⟨f, x, j⟩
  simp only [HashTable.set, length, Nat.mul_lt_mul_right positive]
  clear length
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [List.range_succ, List.foldl_append, List.foldl, List.foldl, Function.update_apply, ← ih]
    grind

/-- Set the outputs for a family of uses to values of a few `blocks` each. -/
theorem updates_program [Fintype I] (use : α → I → Use) (value : α → I → β) (f : Shake) (input : α → I → γ) (blocks : ℕ)
    (length : blocks ≤ 4 ∧ bitLength β = blocks * f.blockLength)
    (wiring : ∀ i, IsProj fun a => (input a i, value a i) := by fun_prop)
    (spec : ∀ a i, (use a i).shake = f ∧ (use a i).input = toBits (input a i) := by exact fun _ _ => ⟨rfl, rfl⟩) :
    Updates (fun (table : HashTable) a => (table.program (use a) (value a), ()))
      (Fintype.card I * (blocks * (2 * bitLength γ + 2700))) := by
  have one (i : I) : Updates (fun (table : HashTable) a => (table.set (use a i) (value a i), ()))
      (blocks * (2 * bitLength γ + 2700)) := by
    have eachBlock := Updates.foldl (List.range blocks) fun j mem =>
      updates_setBlock (γ := γ) (β := β) f ((List.mem_range.1 mem).trans_le length.1)
    refine .of_program (eachBlock.comp_proj (wiring i)) (by simp) fun table a => ?_
    rw [table.set_eq_foldl (blocks := blocks) _ _ (by rw [(spec a i).1, length.2]), (spec a i).1, (spec a i).2]
  refine .of_program (Updates.foldl (listOf I).reverse fun i _ => one i) (by simp [length_listOf]) fun _ _ => ?_
  rw [List.foldl_reverse, HashTable.program]

/-! ## The randomness of an encryption -/

@[fun_prop] theorem isProj_innerCodeOf {blocks : α → CodeBlocks} (h : IsProj blocks) : IsProj fun a => innerCodeOf (blocks a) :=
  .pi fun _ => .pi fun _ => isProj_reread ((h.at _).at _)

theorem hashes_codeBlocks :
    Hashes (fun r₀ : Str 384 => (Lazy.each fun p : Fin 6 × Fin 5267 => Lazy.get (.code r₀ p.1 p.2) : Lazy CodeBlocks))
      (3 * 10 ^ 8) :=
  (hashes_each fun p : Fin 6 × Fin 5267 =>
    hashes_get (Fin 42 → Str 32) (fun r₀ => .code r₀ p.1 p.2) .shake128 fun r₀ => (r₀, word (2 ^ 32 * p.1 + p.2))).mono
    (by count_bits; simp)

theorem hashes_column (r : Fin 64) : Hashes (fun p : Str 256 × Str 256 => Lazy.column (.secret p.1 p.2 r)) 37200 :=
  .of_program (program% (σ, rnd) =>
    let blocks ← hashes_each fun j : Fin 4 => hashes_block .shake256 j.2 1088 at (σ, rnd, word 3, word r)
    return reread blocks) (by simp)

/-- Step 2 of Enc uses twelve and a half million hash blocks. -/
theorem hashes_randomness : Hashes (fun p : Str 384 × Str 256 => Lazy.randomness p.1 p.2) (117 * 10 ^ 9) := by
  have bandBlock (i : Fin 1040) := hashes_get (Str 1344) (fun σ => .band σ i) .shake128 fun σ => (σ, word 8, word i)
  have offsetBlock (i : Fin 25816) := hashes_get (Str 1344) (fun σ => .offset σ i) .shake128 fun σ => (σ, word 2, word i)
  have coinBlock (i : Fin 12463056) :=
    hashes_get (Str 1088) (fun p : Str 256 × Str 256 => .coin p.1 p.2 i) .shake256 fun p => (p.1, p.2, word 5, word i)
  exact .of_program (program% (r₀, rnd) =>
    let code ← hashes_codeBlocks at r₀
    let S ← hashes_each hashes_column at (reread r₀, rnd)
    let band ← hashes_each bandBlock at reread r₀
    let offsets ← hashes_each offsetBlock at reread r₀
    let coins ← hashes_each coinBlock at (reread r₀, rnd)
    return (innerCodeOf code, S, (band, offsets), coins)) (by count_bits; simp)

end ConstantNoise
