import QuantumMerkle.Time.Puzzles

/-!
# The cost of Construction 3.2

Alice makes `k m` puzzles and solves one, with `k m (k + 2) + k m + 1` queries. Bob solves `k` puzzles and makes one, with
`k (2 k m + 1) + 2` queries. Neither multiplies one large cost by another.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity.WordRAM

/-- Alice reads `k` entries of each inner table and makes a puzzle of them. -/
theorem batched_alice : Batched (fun p => p.limit * (leaves p.ℓ + 2)) (fun p => 2 ^ p.ℓ) fun p => p.setup.alice := by
  have entries := (Batched.query (X := fun p => p.setup.Point)).leaves.on (γ := fun p => p.Position × p.Tuple)
    (fun _ (i, z) j => .table i (j, z j))
    ⟨fun hp hx => .lam hp.k.quick (hp.weaken.tablePoint hx.fst.weaken (.pair (.scalar .var) hx.snd.entry))⟩
  have puzzle := entries.bind (batched_make.on (fun _ ((i, z), entries) => (some i, fun j => (z j, entries j)))
    ⟨fun hp hz => hz.fst.fst.some.pair (.lam hp.k.quick (hz.fst.snd.entry.pair hz.snd.entry))⟩)
  have puzzles := puzzle.table.on (fun p (z : p.Position → p.Tuple) i => (i, z i))
    ⟨fun hp hz => hp.table hp.k.quick (.pair .position (hz.weaken.app₂ .position))⟩
  have result := puzzles.finish (fun _ (_, made) => (fun i => (made i).1, fun i => (made i).2))
    ⟨fun hp hz => .pair (hp.table hp.k.quick (hz.snd.weaken.app₂ .position).fst)
      (hp.table hp.k.quick (hz.snd.weaken.app₂ .position).snd)⟩
  exact result.mono (by simp) .refl

/-- Bob reads `k` inner tables, solves their puzzles, and makes a puzzle of the keys. -/
theorem batched_bob : Batched (fun p => leaves p.ℓ * (2 * p.limit + 1) + 2) (fun p => 2 ^ p.ℓ)
    fun p H (x : (p.Position → p.setup.Puzzle) × p.Tuple × Entry p.ℓ) => p.setup.bob H x.1 x.2.1 x.2.2 := by
  have table := (Batched.query (X := fun p => p.setup.Point)).table.on (γ := fun p => p.Position × p.setup.Puzzle)
    (fun _ (i, _) q => .table i q) ⟨fun hp hx => hp.table hp.k.quick (hp.weaken.tablePoint hx.fst.weaken .position)⟩
  have key := table.bind (batched_solve.on (fun _ ((i, puzzle), F) => (some i, F, puzzle))
    ⟨fun _ hz => hz.fst.fst.some.pair (hz.snd.pair hz.fst.snd)⟩)
  have keys := key.leaves.on (γ := fun p => (p.Position → p.setup.Puzzle) × p.Tuple × Entry p.ℓ)
    (fun _ (puzzles, z, _) j => ((j, z j), puzzles (j, z j)))
    ⟨fun hp hx =>
      have chosen := (Accessible.scalar quick_var).pair hx.snd.fst.entry
      .lam hp.k.quick (chosen.pair (hx.fst.weaken.app₂ chosen))⟩
  have reply := keys.bind (((batched_make.slower (.of_le fun _ => Nat.two_pow_pos _)).on
    (fun _ ((_, z, _), keys) => (none, fun j => (z j, (keys j).getD 0)))
    ⟨fun hp hz => .pair .none (.lam hp.k.quick (hz.fst.snd.fst.entry.pair (hz.snd.entry.getD hp.weaken.zeros)))⟩).finish
    (fun _ (((_, _, fresh), keys), puzzle, key) => if ∃ j, keys j = none then (none, fresh) else (some puzzle, key))
    ⟨fun hp hz => .ite (hp.k.any hz.fst.snd.entry.eq_none) (.pair .none hz.fst.fst.snd.snd)
      (hz.snd.fst.some.pair hz.snd.snd)⟩)
  exact reply.mono (fun _ => le_of_eq (by ring)) .refl

/-- Alice solves Bob's puzzle on the table in her memory. -/
theorem batched_aliceKey : Batched (fun p => p.limit + 1) (fun p => 2 ^ p.ℓ) fun p H
    (x : p.setup.Table (depth p.ℓ) × Option p.setup.Puzzle) => (x.2.bind (p.setup.solve H none x.1)).getD 0 := by
  have solved := batched_solve.on (γ := fun p => p.setup.Table (depth p.ℓ) × Option p.setup.Puzzle)
    (fun _ (keys, reply) => (none, keys, reply.getD (targetsBelow (fun _ _ => 0) _ 0, 0)))
    ⟨fun hp hx => .pair .none (hx.fst.pair (hx.snd.getD ((hp.targetsBelow hp.weaken.weaken.zero).pair hp.zeros)))⟩
  refine (solved.finish (fun _ ((_, reply), key) => if reply = none then 0 else key.getD 0)
    ⟨fun hp hz => .ite hz.fst.snd.eq_none hp.zeros (hz.snd.getD hp.zeros)⟩).mono (fun _ => le_rfl) .refl ?_
  rintro p H ⟨keys, _ | puzzle⟩ <;> rfl

/-- **Each party makes at most `3 k² m` queries and takes time about `m`.** -/
theorem efficient_protocol :
    Efficient (fun p => p.setup.protocol) (fun p => 3 * leaves p.ℓ ^ 2 * 2 ^ p.ℓ) fun p => 2 ^ p.ℓ := by
  have hp := Known.self
  have pos (p : Size) : 0 < 2 ^ p.ℓ := Nat.two_pow_pos _
  have tuple := Writable.label.array hp.k.quick
  have counts {k m : ℕ} (hk : 32 ≤ k) (hm : 0 < m) :
      k * m * (k + 2) + (k * m + 1) ≤ 3 * k ^ 2 * m ∧ k * (2 * (k * m) + 1) + 2 ≤ 3 * k ^ 2 * m := by
    have := Nat.mul_le_mul_right (k * m) hk
    have := Nat.le_mul_of_pos_right k hm
    constructor <;> linarith
  obtain ⟨n, puzzle, short⟩ := Writable.puzzle
  exact {
    pos
    query := Writable.point
    first := ⟨_, puzzle.table, about_limit.mul_few short⟩
    memory := ⟨_, Writable.entry.table, about_limit.mul_few hp.entryBits⟩
    second := ⟨_, puzzle.option, .of_few ((Few.const 1).add short) pos⟩
    alice := ⟨_, _, fun p => (counts (le_leaves p.large) (pos p)).1,
      .of_coins (batched_alice.on (fun _ z => z.2) ⟨fun _ hz => hz.snd⟩) tuple.table
        (fun p => by simp [p.setup.card_label, ← pow_mul]; ring) (about_limit.mul_few (hp.k.mul hp.ℓ)) fun _ _ _ => rfl,
      batched_aliceKey⟩
    bob := .of_coins (batched_bob.mono (fun p => (counts (le_leaves p.large) (pos p)).2) .refl fun _ _ _ => rfl)
      (tuple.prod .entry) (fun p => by simp [p.setup.card_label, pow_add, pow_mul'])
      (.of_few ((hp.k.mul hp.ℓ).add hp.entryBits) pos) fun _ _ _ => rfl
    outputs := fun _ _ _ _ => rfl }

end QuantumMerkle.Time
