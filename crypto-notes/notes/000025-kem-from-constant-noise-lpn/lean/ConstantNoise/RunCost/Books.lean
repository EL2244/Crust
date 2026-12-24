import ConstantNoise.RunCost.Archive
import ConstantNoise.RunCost.Encryption

/-! # Keeping the books

The simulation spends far less on a step of a chain than the attacker is charged for it. The savings from the 2^24 steps
of one input pay for its encryption. -/

noncomputable section
namespace ConstantNoise
open Complexity
open scoped Classical
variable {α : Type} [Bits α]

/-- The third of the books. -/
abbrev Ciphertexts : Type := Archive (Str 256 × Salt × Str 384) Ciphertext SharedKey

instance (priority := high) : Store Ciphertexts := Archive.asStrings

instance (priority := high) : Blank Ciphertexts :=
  ⟨fun _ => none, 1, ⟨fun _ => 0, fun _ _ _ => rfl, fun _ => Nat.one_pos⟩, fun _ _ _ _ => rfl⟩

theorem bitLength_ciphertext : bitLength Ciphertext = 61750688 := sizes.2

theorem len_challenge : len (Ciphertext × SharedKey) = 61750944 := by
  rw [len_eq_bitLength, bitLength_prod, bitLength_ciphertext]
  simp

theorem len_nine : len (Fin 9) = 4 := Cryptography.len_fin.trans (by decide +kernel)

@[fun_prop] theorem isProj_messageParts {ξ : α → Str 704} (h : IsProj ξ) : IsProj fun a => messageParts (ξ a) := by
  unfold messageParts messageOf
  fun_prop

@[fun_prop] theorem isProj_attach {header : α → Header} {y : α → Compressed} (h : IsProj header) (hy : IsProj y) :
    IsProj fun a => (header a).attach (y a) := by
  dsimp only [Header.attach, Header.salt, Header.τ, Header.r₀, Header.r₁, Header.K]
  fun_prop

theorem computes_chain : Computes ChainInput.chain 71 :=
  .of_program (program% (ξ, step, _) =>
    let i ← Computes.table (fun step : Str 64 => Fin.ofNat 9 (num step / 2 ^ 32)) 64 4 ⟨by count_bits; rfl, le_rfl, len_nine.le⟩
      at step
    return (ξ, i)) le_rfl

namespace Books

/-! ## A step of a chain -/

theorem updates_progress : Updates (fun (b : Books) ch => (b, b.1 ch)) 2540 :=
  .of_program (Updates.lookup.zoom .fst) (by count_bits; rw [len_nine]; norm_num)

/-- A property of the number of a chain and of its counter. -/
theorem tests_count (P : Fin 9 → ℕ → Prop) : Tests (fun (b : Books) (ch : Chain) => P ch.2 (b.count ch)) 2580 := by
  have := len_nine
  exact .of_program (program% ch =>
    let (count, _) ← updates_progress at ch
    let holds ← (Tests.small (fun p : Fin 9 × Str 32 => P p.1 (num p.2)) (by count_bits; omega)).updates at (ch.2, count)
    return holds) (by count_bits; omega) (by simp [count])

theorem tests_complete (i : Fin 9) : Tests (fun (b : Books) ξ => b.Complete (ξ, i)) 2580 :=
  (tests_count fun i count => count = chainLength i).comp_proj (.of fun ξ => (ξ, i))

theorem tests_isNext : Tests IsNext 4900 := by
  have := len_nine
  have nextStep := Computes.table (fun p : Fin 9 × Str 32 => word (2 ^ 32 * p.1 + (num p.2 + 1))) 36 64 (by count_bits; omega)
  have unfinished := Tests.small (σ := Books) (fun p : Fin 9 × Str 32 => num p.2 < chainLength p.1) (by count_bits; omega)
  have both := (unfinished.comp_proj (IsProj.id (α := _ × ChainInput × ChainInput)).fst).and
    (.eq IsProj.id.snd.fst IsProj.id.snd.snd)
  refine .of_program (program% x =>
    let ch ← computes_chain.updates at x
    let (count, last) ← updates_progress at ch
    let step ← nextStep.updates at (ch.2, count)
    let isNext ← both.updates at ((ch.2, count), x, (ch.1, step, reread last))
    return isNext) (by count_bits; rw [len_nine]; norm_num) fun b x => ?_
  simp only [IsNext, Chain.input, count, last, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

/-- If this is the last step of the chain, add one to the tally of its salt. -/
theorem updates_tally :
    Updates (fun (b : Books) (p : Chain × Salt) =>
      ((b.1, if b.count p.1 + 1 = chainLength p.1.2 then Function.update b.2.1 p.2 (bin 128 (b.tally p.2 + 1)) else b.2.1,
        b.2.2), ())) 4500 := by
  have isLast := tests_count fun i count => count + 1 = chainLength i
  refine .of_program ((isLast.comp_proj IsProj.id.fst).branch
    (program% (_, salt) =>
      let tally ← Updates.lookup.zoom (IsPart.snd.trans .fst) at salt
      let tally' ← (computes_succ (l := 128) (by omega)).updates at tally
      let _ ← Updates.store.zoom (IsPart.snd.trans .fst) at (salt, tally')
      return ())
    (.result (.const ()))) (by count_bits; norm_num) fun b _ => ?_
  exact apply_ite (fun tallies => ((b.1, tallies, b.2.2), ())) _ _ _

theorem updates_advance : Updates (fun (b : Books) (p : Chain × Str 1088) => (b.advance p.1 p.2, ())) 11300 :=
  .of_program (program% (ch, block) =>
    let (count, _) ← updates_progress at ch
    let count' ← (computes_succ (l := 32) (by omega)).updates at count
    let _ ← updates_tally at (ch, (messageParts ch.1).2.1)
    let _ ← Updates.store.zoom .fst at (ch, count', block)
    return ()) (by count_bits; rw [len_nine]; norm_num) fun (_, _, _) _ => by dsimp only [advance, count]

/-- Follow one query along its chain, and report whether its input has become evaluated. -/
def track (b : Books) (x : ChainInput) (block : Str 1088) : Books × F2 :=
  if b.IsNext x then (b.advance x.chain block, if (b.advance x.chain block).Evaluated x.1 then 1 else 0) else (b, 0)

theorem updates_track : Updates (fun (b : Books) (p : ChainInput × Str 1088) => b.track p.1 p.2) 39600 := by
  have evaluated : Tests Evaluated _ := Tests.all tests_complete
  exact .of_program ((tests_isNext.comp_proj IsProj.id.fst).branch
    (program% (x, block) =>
      let ch ← computes_chain.updates at x
      let _ ← updates_advance at (ch, block)
      let done ← evaluated.updates at x.1
      return done)
    (.result (.const 0))) (by count_bits; omega)

/-! ## An evaluated input -/

theorem updates_last (i : Fin 9) : Updates (fun (b : Books) ξ => (b, b.last (ξ, i))) 2540 :=
  .of_program (program% ξ =>
    let (_, last) ← updates_progress at (ξ, i)
    return last) le_rfl

theorem updates_slow : Updates (fun (b : Books) ξ => (b, b.slow ξ)) 30000 :=
  .of_program (program% ξ =>
    let ends ← Updates.reads fun i : Fin 8 => updates_last i.castSucc at ξ
    let sum ← computes_total.updates at ends
    return reread sum) (by count_bits; omega)

theorem updates_store :
    Updates (fun (b : Books) (p : Str 704 × KeyMatrix × Randomness) => (b.store (fun _ => p.2.1) p.1 p.2.2, ()))
      (1583 * 10 ^ 9) := by
  have attach := (Updates.result (σ := Books) (.of fun p : Header × Compressed => some (p.1.attach p.2))).ifSome
  have archive := (Archive.updates_store (K := Str 256 × Salt × Str 384) (C := Ciphertext) (S := SharedKey)).zoom
    (τ := Books) (IsPart.snd.trans .snd)
  have storeIfEqual := (Tests.eq (IsProj.id (α := (Str 704 × Str 704) × _)).fst.fst IsProj.id.fst.snd).branch
    (archive.comp_proj IsProj.id.snd) (.result (.const ()))
  refine .of_program (program% (ξ, M, ρ) =>
    let (h, salt, m) ← .result (isProj_messageParts .id) at ξ
    let last ← updates_last 8 at ξ
    let (r₀, K, _, r₁) ← updates_slow at ξ
    let y ← computes_compressedBody.updates at (M, m, ρ)
    let result ← attach at ((salt, reread last, r₀, r₁, K), y)
    let ξ' ← computes_messageInput.updates at (h, salt, m)
    let _ ← storeIfEqual at ((ξ, ξ'), (h, salt, reread last), result)
    return ()) ?_ fun b p => ?_
  · rw [bitLength_prod (α := Ciphertext), bitLength_ciphertext, len_challenge]
    count_bits
    simp
  · dsimp only [store]
    rw [Option.map_eq_bind]
    split <;> rfl

/-! ## The savings -/

/-- The steps that the attacker has made on the chains of an input that is not yet evaluated. -/
def pending (b : Books) (ξ : Str 704) : ℕ := if b.Evaluated ξ then 0 else ∑ i, b.count (ξ, i)

theorem pending_congr {b b' : Books} {ξ : Str 704} (same : ∀ i, b'.count (ξ, i) = b.count (ξ, i)) : b'.pending ξ = b.pending ξ :=
  if_congr (by simp only [Evaluated, Complete, same]) rfl (Finset.sum_congr rfl fun i _ => same i)

/-- Of the 153600 operations that the attacker is charged for a step, the simulation puts 101700 aside. -/
def savings (b : Books) : ℕ := 101700 * ∑ ξ ∈ (listOf (Str 704)).toFinset, b.pending ξ

theorem savings_empty : empty.savings = 0 := by simp [savings, pending, count, empty, num]

theorem savings_store (b : Books) (matrixOf ξ ρ) : (b.store matrixOf ξ ρ).savings = b.savings := by
  obtain ⟨progress, tallies, archive⟩ := b
  exact congrArg (101700 * ·) (Finset.sum_congr rfl fun _ _ => pending_congr fun _ => by dsimp only [store, count])

/-- When an input becomes evaluated, the savings from at least 2^24 steps are set free. -/
theorem savings_track (b : Books) (x : ChainInput) (block : Str 1088) :
    (if (b.track x block).2 = 1 then 101700 * 2 ^ 24 else 0) + (b.track x block).1.savings ≤ 101700 + b.savings := by
  by_cases next : b.IsNext x
  swap
  · simp [track, next]
  have short : b.count x.chain + 1 < 2 ^ 32 := by
    have unfinished := next.1
    unfold chainLength at unfinished
    split at unfinished <;> omega
  have counts (ch) : (b.advance x.chain block).count ch = b.count ch + if ch = x.chain then 1 else 0 := by
    by_cases same : ch = x.chain
    · simpa [count, advance, same] using num_bin short
    · simp [count, advance, same]
  simp only [track, ite_eq_left next]
  generalize b.advance x.chain block = b' at counts
  have others (ξ) (ne : ξ ≠ x.1) : b'.pending ξ = b.pending ξ := pending_congr (by simp [counts, ChainInput.chain, ne])
  have before : b.pending x.1 = ∑ i, b.count (x.1, i) := ite_eq_right fun h => next.1.ne (h _)
  have after : ∑ i, b'.count (x.1, i) = ∑ i, b.count (x.1, i) + 1 := by simp [counts, Finset.sum_add_distrib, ChainInput.chain]
  have mem : x.1 ∈ (listOf (Str 704)).toFinset := by simp [listOf]
  rw [savings, savings, ← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ _ mem,
    Finset.sum_congr rfl fun ξ h => others ξ (Finset.ne_of_mem_erase h), before, pending]
  generalize ∑ ξ ∈ (listOf (Str 704)).toFinset.erase x.1, b.pending ξ = rest
  by_cases evaluated : b'.Evaluated x.1
  · have total : ∑ i, b'.count (x.1, i) = 2 ^ 24 + 128 :=
      (Finset.sum_congr rfl fun i _ => evaluated i).trans (by dsimp only; decide +kernel)
    simp only [evaluated, ite_true]
    omega
  · simp only [evaluated, ite_false, zero_ne_one]
    omega

end Books
end ConstantNoise
