import ThreeXors.IndependentFactors.Shifts.Reduction.CountingByPass

/-! # Counting the valid objects (Lemma 27.18)

In a small setting, the numbers of valid leaves, wires, batches, bins, terminals, roots and unknown terms are at most
constant powers of 2^u. Most bounds carry over from the rough objects. Leaves and wires are counted again, since the
rough ones belong only to trees. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift.Ledger

open Pke.Keys Noise Setting

variable {S : Ledger} {k u a b c : ℕ} (h : S.Small k u a b c)
include h

theorem cardLe_items : CardLe (2 ^ u) {i // S.IsItem i} (11 * c) := (h.items _).of_imp fun _ => IsItem.rough

/-- The leaves of all three kinds. Those of the noise factors contribute the exponent `a`. -/
theorem cardLe_leaves : CardLe (2 ^ u) {l // S.IsLeaf l} (2 * unit c + a) := by
  have inner := (h.A.allNodes.subtype fun ν => S.σ.depth ν < S.σ.mid).prod (h.of_card h.J)
  refine ((((cardLe_items h).prod h.paths).sum ((h.roughJuntas.prod (h.A.frames.prod (h.A.contents S.me))).sum
    ((h.B.factorContents h.nLegB).prod ((h.of_card h.V).prod ((inner.prod inner).prod h.A.bool))))).of_range
    (Sum.elim (fun x => .tree x.1 x.2) (Sum.elim (fun x => .fin x.1 x.2.1 x.2.2)
      fun x => .lane x.1 x.2.1 x.2.2.1 x.2.2.2)) ?_).mono (by have := h.le; have := h.le_unit; have := h.Q; omega)
  rintro (⟨i, β⟩ | ⟨s, g, x⟩ | ⟨x, v, lam, z⟩) hl
  exacts [⟨.inl (⟨i, hl.1⟩, ⟨β, hl.2.trans_le S.d₀_le⟩), rfl⟩, ⟨.inr (.inl (⟨s, hl.1⟩, g, ⟨x, _, _, hl.2⟩)), rfl⟩,
    ⟨.inr (.inr (⟨x, hl⟩, v, lam, z)), rfl⟩]

theorem cardLe_wires : CardLe (2 ^ u) {g // S.IsWire g} (3 * unit c + a) := by
  refine ((((cardLe_items h).prod h.paths).sum ((cardLe_leaves h).sum (((cardLe_leaves h).prod
    h.vecs).prod (h.levels.prod h.slotWires)))).of_range (Sum.elim (fun x => .node x.1 x.2)
      (Sum.elim (fun l => .leaf l) fun x => .slot x.1.1 x.1.2 x.2.1 x.2.2)) ?_).mono
    (by have := h.le; have := h.le_unit; omega)
  rintro (⟨i, β⟩ | l | ⟨l, b, e, w⟩) hg
  exacts [⟨.inl (⟨i, hg.1⟩, ⟨β, hg.2.le.trans S.d₀_le⟩), rfl⟩, ⟨.inr (.inl ⟨l, hg⟩), rfl⟩,
    ⟨.inr (.inr ((⟨l, hg.1⟩, b), ⟨e, hg.2.2.trans S.E_le⟩, w)), rfl⟩]

theorem cardLe_batches : CardLe (2 ^ u) {x // S.IsUse x} 6 := h.uses.of_imp fun _ hx => hx.rough h.toBounded

/-- The bins of all batches together. -/
theorem cardLe_allBins : CardLe (2 ^ u) {y // ∃ x, S.IsUse x ∧ S.IsTg x y} (7 * unit c) :=
  (h.targets _).of_imp fun _ ⟨_, hx, hy⟩ => hy.rough (hx.pass.trans (Nat.le_succ _))

theorem cardLe_terminals : CardLe (2 ^ u) {φ // S.IsFinal φ} (7 * unit c) :=
  ((h.A.tracks.prod (h.levels.prod ((h.roughUnknowns S.juntaIndex).prod
    (h.A.frames.prod (h.A.contents S.me))))).of_range
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩) fun φ hφ =>
      ⟨(φ.chain, ⟨_, hφ.stage.le⟩, ⟨_, hφ.pay.rough le_rfl⟩, φ.g, ⟨_, _, _, hφ.content.1⟩), rfl⟩).mono
    (by have := h.le; have := h.le_unit; have := h.Q; unfold expUnknown; omega)

/-- The roots that exist when pass `n` begins. -/
theorem cardLe_before (n : ℕ) : CardLe (2 ^ u) {r // S.Before n r} (expRoot c a b n) :=
  (h.roots _ n).of_imp fun _ => Before.rough h.toBounded

theorem cardLe_roots : CardLe (2 ^ u) {r // S.IsRoot r} (expRoot c a b (S.R + 1)) := cardLe_before h _

/-- The unknown terms of all passes together. -/
theorem cardLe_allUnknownTerms : CardLe (2 ^ u) {d // S.IsDebt d} (expDebt c a b S.R) :=
  (h.debts _ _).of_imp fun _ hd => DebtIn.rough h.toBounded hd fun _ hr =>
    (hr.mono hd.head.use.pass).rough h.toBounded

theorem cardLe_heads : CardLe (2 ^ u) {d // S.IsHead d} (10 * unit c) :=
  (h.heads _).of_imp fun _ hd => hd.rough h.toBounded

theorem cardLe_named : CardLe (2 ^ u) {ν // S.IsNamed ν} (expRoot c a b (S.R + 1) + unit c) :=
  (h.nodes (h.roots _ _)).of_imp fun _ hν => hν.rough h.toBounded

end Pke.IndependentFactors.Shift.Ledger
