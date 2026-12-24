import ConstantNoise.Simulation.Books
import ConstantNoise.Simulation.QueryBounds

/-!
# Sampling the oracle lazily or in advance

The blocks that the table does not have yet may be taken from a random oracle that lies underneath it. This changes
nothing, so the simulation can be analysed with a fixed oracle.
-/

noncomputable section
namespace ConstantNoise
open Function Parameters
variable {α β I : Type} [Finite I] {μ : Law Hash} {B U c : ℕ}

/-- The oracle that answers from the table if it can, and from `H` otherwise. -/
def HashTable.overlay (table : HashTable) (H : Hash) : Hash := fun f x i =>
  (table (f, x, i / f.blockLength)).elim (H f x i) fun block => block (i % f.blockLength)

theorem Shake.blockLength_eq (f : Shake) : f.blockLength = 1344 ∨ f.blockLength = 1088 := by cases f <;> simp [blockLength]

theorem Shake.block_apply (f : Shake) (s : Tape) (j i : ℕ) :
    f.block s j i = if i < f.blockLength then s (j * f.blockLength + i) else 0 := tape_take _ _ _

theorem HashTable.block_overlay (table : HashTable) (H : Hash) {f x j block} (h : table (f, x, j) = some block) :
    f.block (table.overlay H f x) j = tape (Tape.take block f.blockLength) := by
  refine congrArg tape (funext fun i => ?_)
  have place : (j * f.blockLength + i) / f.blockLength = j ∧ (j * f.blockLength + i) % f.blockLength = i := by
    have := i.2
    generalize i.val = i at this
    rcases f.blockLength_eq with e | e <;> rw [e] at this ⊢ <;> omega
  simp only [Tape.take_apply, Tape.drop_apply, overlay, place, h, Option.elim_some]

/-- A new entry of the table acts like a change of the oracle underneath it. -/
theorem HashTable.update_overlay (table : HashTable) (H : Hash) {f x j} (h : table (f, x, j) = none) (s : Tape) :
    overlay (update table (f, x, j) (some s)) H = table.overlay (H.write f x (j * f.blockLength) f.blockLength s) := by
  funext f' x' i
  have place : i / f.blockLength = j ↔ j * f.blockLength ≤ i ∧ i < j * f.blockLength + f.blockLength := by
    rcases f.blockLength_eq with e | e <;> rw [e] <;> omega
  simp only [overlay, Hash.write, ← place]
  split_ifs with hit
  · obtain ⟨rfl, rfl, rfl⟩ := hit
    rw [update_self, h, Option.elim_some, Option.elim_none, Nat.mod_def, Nat.mul_comm]
  · rw [update_of_ne fun e => hit (by cases e; exact ⟨rfl, rfl, rfl⟩)]

theorem HashTable.program_overlay [Format β] (table : HashTable) (H : Hash) (u : I → Use) (v : I → β)
    (whole : ∀ i, bitLength β % (u i).shake.blockLength = 0) : (table.program u v).overlay H = (table.overlay H).program u v := by
  unfold HashTable.program Hash.program
  induction listOf I with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    funext f x i
    simp only [overlay, HashTable.set, Hash.set, Hash.write]
    by_cases same : f = (u a).shake
    swap
    · simp only [same, false_and, ite_false]
    have place : (i / f.blockLength * f.blockLength < bitLength β ↔ i < bitLength β) ∧ i % f.blockLength < f.blockLength := by
      have := same ▸ whole a
      rcases f.blockLength_eq with e | e <;> rw [e] at this ⊢ <;> omega
    simp only [← same, place, Nat.zero_le, Nat.zero_add, true_and]
    split_ifs
    · rw [Option.elim_some, Shake.block_apply, ite_eq_left place.2, Nat.div_add_mod', Nat.sub_zero]
    · rfl

/-! ## Lazy computations and their meaning -/

/-- The lazy computation `x` acts like `eager H` for the whole oracle `H`, and leaves the law of this oracle as it was. -/
def ActsLike (μ : Law Hash) (x : Lazy α) (eager : Hash → Law α) : Prop :=
  ∀ (table : HashTable) (φ : Hash → α → ℝ), ((x table).ex fun r => μ.ex fun H => φ (r.1.overlay H) r.2) =
    μ.ex fun H => (eager (table.overlay H)).ex (φ (table.overlay H))

/-- It gives a function of the oracle. -/
abbrev Reveals (μ : Law Hash) (x : Lazy α) (g : Hash → α) : Prop := ActsLike μ x fun H => .pure (g H)

theorem Reveals.pure (a : α) : Reveals μ (.pure a) fun _ => a := fun _ _ => rfl

theorem ActsLike.bind {x : Lazy α} {f : α → Lazy β} {eager : Hash → Law α} {next : α → Hash → Law β} (hx : ActsLike μ x eager)
    (hf : ∀ a, ActsLike μ (f a) (next a)) : ActsLike μ (x.bind f) fun H => (eager H).bind (next · H) := fun table φ =>
  ((x table).ex_congr fun r => hf r.2 r.1 φ).trans (hx table fun H a => (next a H).ex (φ H))

theorem Reveals.map {x : Lazy α} {g : Hash → α} (h : Reveals μ x g) (f : α → β) : Reveals μ (x.map f) fun H => f (g H) :=
  ActsLike.bind h fun a => Reveals.pure (f a)

theorem Reveals.each [Zero β] {f : I → Lazy β} {g : I → Hash → β} (h : ∀ i, Reveals μ (f i) (g i)) :
    Reveals μ (Lazy.each f) fun H i => g i H := by
  classical
  suffices ∀ l : List I, Reveals μ (l.foldr (fun i earlier => earlier.bind fun v => (f i).map (update v i)) (.pure 0))
      fun H i => if i ∈ l then g i H else 0 by simpa only [mem_listOf, ite_true, Lazy.each] using this (listOf I)
  intro l
  induction l with
  | nil => simp only [List.not_mem_nil, ite_false]; exact Reveals.pure 0
  | cons a l ih =>
    have step : (fun H i => if i ∈ a :: l then g i H else 0) =
        fun H => update (fun i => if i ∈ l then g i H else 0) a (g a H) := by
      funext H i
      by_cases e : i = a <;> simp [e]
    rw [step]
    exact ActsLike.bind ih fun v => (h a).map (update v a)

/-! ## The parts of the simulation -/

namespace IsRandom
variable (random : IsRandom μ B)
include random

/-- **Sampling a block is the same as reading it from the oracle.** All the rest is composition. -/
theorem lazy_block {f x j} (short : x.length < B) (early : (j + 1) * 1344 ≤ B) :
    Reveals μ (.block (f, x, j)) fun H => f.block (H f x) j := fun table φ => by
  rw [Lazy.block]
  cases h : table (f, x, j) with
  | some block => simp only [Law.ex_pure, table.block_overlay _ h]
  | none =>
    rw [random.redraw f x (j * f.blockLength) f.blockLength short (by rcases f.blockLength_eq with e | e <;> rw [e] <;> omega)]
    simp only [Law.ex_map, Law.ex_pure, ← table.update_overlay _ h, HashTable.block_overlay _ _ (update_self _ _ _), take_tape]

theorem lazy_use (u : Use) {j : ℕ} (lt : j < 4) :
    Reveals μ (.block (u.shake, u.input, j)) fun H => u.shake.block (H.output u) j :=
  random.lazy_block (random.input_lt u) (le_trans (by omega) random.large)

theorem lazy_get [Format β] [LawfulFormat β] (u : Use) (short : bitLength β ≤ u.shake.blockLength) :
    Reveals μ (Lazy.get u) fun H => (H.get u : β) := by
  have first (H : Hash) : (ofBits (u.shake.block (H.output u) 0) : β) = H.get u :=
    ofBits_congr fun i lt => by rw [Shake.block_apply, ite_eq_left (by omega), Nat.zero_mul, Nat.zero_add]
  simpa only [first, Lazy.get] using (random.lazy_use u (j := 0) (by omega)).map (ofBits (α := β))

theorem lazy_column (σ rnd r) : Reveals μ (.column (.secret σ rnd r)) fun H => H.get (.secret σ rnd r) := by
  have joined (s : Tape) : (reread fun j : Fin 4 => (Shake.shake256.block s j).take 1088 : Str k) = ofBits s := by
    refine ofBits_congr fun i lt => ?_
    replace lt : i < 4032 := by simpa [k_eq] using lt
    have entry := tape_array (fun j : Fin 4 => (Shake.shake256.block s j).take 1088) ⟨i / 1088, by omega⟩ (j := i % 1088)
      (by simp; omega)
    simpa [Nat.div_add_mod', tape_take, Shake.block_apply, Shake.blockLength, Nat.mod_lt] using entry
  have blocks := Reveals.each fun j : Fin 4 => (random.lazy_use (.secret σ rnd r) j.2).map (·.take 1088)
  simpa only [Use.shake, joined, Lazy.column] using blocks.map (reread (β := Str k))

theorem lazy_code (r₀ : Str 384) : Reveals μ (Lazy.each fun p : Fin 6 × Fin 5267 => Lazy.get (.code r₀ p.1 p.2))
    fun H => (fun p => H.get (.code r₀ p.1 p.2) : CodeBlocks) :=
  .each fun _ => random.lazy_get _ (by simp [Use.shake, Shake.blockLength])

theorem lazy_randomness (r₀ rnd) : Reveals μ (.randomness r₀ rnd) fun H => randomness H r₀ rnd := by
  simp only [randomness, innerCode_eq, senderSecrets_eq, publicString_eq, senderCoins_eq]
  have secrets := Reveals.each (random.lazy_column (reread r₀) rnd)
  have band := Reveals.each fun i => random.lazy_get (β := Str 1344) (.band (reread r₀) i) (Nat.mul_one _).le
  have offsets := Reveals.each fun i => random.lazy_get (β := Str 1344) (.offset (reread r₀) i) (Nat.mul_one _).le
  have coins := Reveals.each fun i => random.lazy_get (β := Str 1088) (.coin (reread r₀) rnd i) (Nat.mul_one _).le
  have := ActsLike.bind (random.lazy_code r₀) fun code => ActsLike.bind secrets fun S => ActsLike.bind band fun band =>
    ActsLike.bind offsets fun offsets => coins.map fun coins => (innerCodeOf code, S, (band, offsets), coins)
  simpa only [Law.pure_bind, Lazy.randomness] using this

/-- One query gets the answer of the simulation with a fixed oracle, and leaves the same books. -/
theorem lazy_handle (setup : Setup U c) (earlier : List Query) {q : Query} (fits : q.Fits B) (b : Books) :
    ∃ g : Hash → Books × Tape, Reveals μ (fun table => (handle setup (table, b) q).map fun r => (r.1.1, r.1.2, r.2)) g ∧
      ∀ H, booksAfter H setup.matrixOf earlier = b →
        g H = (booksAfter H setup.matrixOf (q :: earlier), simulatedAnswer H setup earlier q) := by
  classical
  cases q with
  | decaps ν ct =>
    refine ⟨fun _ => (b, if h : ν < U then flagged (b.lookup (setup.hash ⟨ν, h⟩) ct) else 0), fun _ _ => ?_, fun H e => ?_⟩
    · simp only [handle, Law.ex_map, Law.ex_pure]
    · simp only [booksAfter, Query.chainInput, Option.elim_none, simulatedAnswer, e]
  | challenge ν t =>
    refine ⟨fun _ => (b, simulatedAnswer 0 setup [] (.challenge ν t)), fun _ _ => ?_, fun H e => ?_⟩
    · simp only [handle, Law.ex_map, Law.ex_pure, simulatedAnswer]
    · simp only [booksAfter, Query.chainInput, Option.elim_none, simulatedAnswer, e]
  | hash f x j =>
    have first := random.lazy_block (f := f) (j := j - 1) fits.1 (le_trans (by omega) fits.2)
    simp only [handle, booksAfter, simulatedAnswer]
    cases form : (Query.hash f x j).chainInput with
    | none => exact ⟨_, first.map (Prod.mk b), fun H e => by rw [e]; rfl⟩
    | some y =>
      let after (block : Tape) (H : Hash) : Books :=
        if b.IsNext y then
          let b := b.advance y.chain (block.take 1088)
          if b.Evaluated y.1 then b.store setup.matrixOf y.1 (randomness H (b.slow y.1).1 (b.slow y.1).2.2.1) else b
        else b
      have second (block : Tape) : Reveals μ (observe setup.matrixOf b y (block.take 1088)) (after block) := by
        simp only [observe, after]
        split_ifs
        exacts [(random.lazy_randomness _ _).map _, Reveals.pure _, Reveals.pure _]
      refine ⟨fun H => (after (f.block (H f x) (j - 1)) H, f.block (H f x) (j - 1)),
        ActsLike.bind first fun block => (second block).map (·, block), fun H e => ?_⟩
      obtain ⟨j', le, same⟩ := of_chainInput form
      obtain ⟨hf, hx, hj⟩ := Query.hash.inj same
      have block : (f.block (H f x) (j - 1)).take 1088 = H.get (.chain y) := by
        rw [hf, hx, Hash.get, ofBits_str, show j - 1 = 0 by omega]
        funext i
        simp only [Tape.take_apply, Shake.block_apply, Shake.blockLength, Fin.is_lt, ite_true, Nat.zero_mul, Nat.zero_add,
          Hash.output, Use.shake, Use.input]
      simp only [after, block, e, Option.elim_some, Books.step]

/-- So does a whole run. -/
theorem lazy_run (setup : Setup U c) {A : Strategy Query} (fits : A.AsksOnly (Query.Fits B)) (earlier : List Query) (b : Books) :
    ∃ eager : Hash → Law Books, ActsLike μ (fun table => A.runWith (handle setup) (table, b)) eager ∧
      ∀ H, booksAfter H setup.matrixOf earlier = b →
        eager H = (A.trace (simulatedAnswer H setup) earlier).map fun r => booksAfter H setup.matrixOf r.2 := by
  induction A generalizing earlier b with
  | output y => exact ⟨_, Reveals.pure b, fun H e => by subst e; rfl⟩
  | draw l next ih =>
    choose eager acts same using fun x => ih x (fits x) earlier b
    refine ⟨fun H => (unif _).bind (eager · H), fun table φ => ?_, fun H e => ?_⟩
    · simp only [Strategy.runWith, Law.ex_bind]
      exact (Law.ex_congr _ fun x => acts x table φ).trans (Law.ex_comm _ _ _)
    · simp only [same _ H e, Strategy.trace, Law.bind_map]
  | ask q next ih =>
    obtain ⟨g, reveals, step⟩ := random.lazy_handle setup earlier fits.1 b
    choose eager acts same using fun r : Books × Tape => ih r.2 (fits.2 _) (q :: earlier) r.1
    refine ⟨fun H => eager (g H) H, ActsLike.bind reveals acts, fun H e => ?_⟩
    dsimp only
    rw [step H e, same _ H rfl, Strategy.trace]

end IsRandom
end ConstantNoise
