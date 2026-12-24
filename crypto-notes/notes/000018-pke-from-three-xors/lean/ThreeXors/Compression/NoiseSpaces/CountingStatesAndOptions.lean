import ThreeXors.Compression.NoiseSpaces.FeasibilityOfParts
import ThreeXors.Compression.NoiseSpaces.SetsOfMoves
import Foundations.Math.CardMaps

/-! # Counting states and options

The first counts of Lemma 24.57(c), with other constants. Zone terms, helper tags, options and states are tuples of a
few feasible sets, helpers and chunks. So their exponents are linear in the exponents of those three. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A]

/-- There are at most U^q feasible sets, and at most U^a helpers and chunks. -/
structure Ground.Counted (w : Ground Nd C X A) (U q a : ℕ) : Prop where
  feasible : CardLe U {θ // w.Feasible θ} q
  helpers : CardLe U Helper a
  chunks : CardLe U C.Chunk a

namespace Ground.Counted

variable {w : Ground Nd C X A} {U q a : ℕ} (h : w.Counted U q a)
include h

/-- The number of feasible zone terms. -/
theorem terms : CardLe U {t : ZTerm A // w.Feasible t.2} (q + 1) :=
  (h.feasible.prod (.bool h.chunks.two_le)).of_range (fun x => (x.2, x.1.1)) fun t ht => ⟨(⟨t.2, ht⟩, t.1), rfl⟩

/-- The number of output grids of both sheets. -/
theorem cardLe_terminal : CardLe U {φ // ∃ c, w.Terminal c φ} q :=
  h.feasible.of_injective (f := fun φ => ⟨{φ.1}, let ⟨_, e⟩ := φ.2; Terminal.feasible e⟩)
    fun _ _ e => Subtype.ext (singleton_injective (congrArg Subtype.val e))

/-- The number of factor cores. -/
theorem cardLe_isLaneCore (c : Bool) : CardLe U {lam // ∃ k, w.IsLaneCore c k lam} q :=
  h.feasible.of_imp fun _ ⟨_, hlam⟩ => hlam.feasible

/-- The number of helper tags. -/
theorem cardLe_isHTag (c : Bool) : CardLe U {t // ∃ k g, w.IsHTag c k g t} (q + 2 * a + 4) := by
  have pair := (h.cardLe_isLaneCore c).prod h.chunks
  refine ((h.cardLe_terminal.sum ((h.helpers.prod pair).sum
    ((CardLe.bool pair.two_le).prod (h.chunks.prod pair)))).option.of_range
      (fun o => o.elim HTag.none (Sum.elim (fun φ => .final φ.1) (Sum.elim (fun x => .coarse x.1 x.2.1 x.2.2)
        fun x => .half x.1 x.2.1 x.2.2.1 x.2.2.2))) ?_).mono
  rintro (_ | φ | ⟨k, lam, a⟩ | ⟨s, a, lam, a'⟩) ⟨_, _, ht⟩
  exacts [⟨none, rfl⟩, ⟨some (.inl ⟨φ, _, ht.2⟩), rfl⟩, ⟨some (.inr (.inl (k, ⟨lam, _, ht.2.2⟩, a))), rfl⟩,
    ⟨some (.inr (.inr (s, a, ⟨lam, _, ht.2⟩, a'))), rfl⟩]

/-- The number of options, for all frames. -/
theorem cardLe_isOpt (p : Base w) : CardLe U {ς // ∃ g, p.IsOpt g ς} (2 * q + 2 * a + 3) := by
  refine ((h.cardLe_terminal.sum (h.feasible.sum (h.helpers.prod (h.terms.prod
    ((h.cardLe_isLaneCore p.me).prod h.chunks))))).of_range
      (Sum.elim (fun φ => Opt.final φ.1)
        (Sum.elim (fun θ => .extra θ) fun x => .helper x.1 x.2.1 x.2.2.1 x.2.2.2)) ?_).mono
  rintro (φ | K | ⟨k, om, lam, a⟩) ⟨g, hg⟩
  exacts [⟨.inl ⟨φ, _, hg⟩, rfl⟩, ⟨.inr (.inl ⟨K, p.feasible_of_mem_KK hg.2⟩), rfl⟩,
    ⟨.inr (.inr (k, ⟨om, hg.2.1⟩, ⟨lam, _, hg.2.2⟩, a)), rfl⟩]

/-- The number of states, of all frame pairs. The atoms of a binding are feasible because they occur in its residues. -/
theorem cardLe_isState (p : Datum w) : CardLe U {Y // ∃ g, p.IsState g Y} (5 * q + 2 * a + 5) := by
  -- A state is a feasible zone term and two sides.
  have side := (h.helpers.prod (h.terms.prod h.feasible)).option
  let f (b : Helper × {t : ZTerm A // w.Feasible t.2} × {θ // w.Feasible θ}) : Binding A := ⟨b.1, b.2.1, b.2.2⟩
  refine ((h.terms.prod (side.prod side)).of_range
    (fun x => Triple.mk x.1 fun a => (bif a then x.2.2 else x.2.1).map f) ?_).mono
  rintro ⟨O, F⟩ ⟨g, hY⟩
  -- Each side is free, or is given by a helper, a feasible zone term and a feasible set.
  have key (a) : ∃ o : Option _, o.map f = F a := by
    cases hb : F a with
    | none => exact ⟨none, rfl⟩
    | some b =>
      obtain ⟨φ, hφ⟩ := w.exists_terminal !p.me
      obtain ⟨_, hW⟩ := Base.exists_isWin (b := p.toBase) (g !a)
      exact ⟨some (b.h, ⟨_, (hY.nesting a b hb).2.2.1⟩, ⟨_, (hY.feasible_residue hb (.final φ hφ) hW).mono
        (subset_union_right.trans subset_union_left)⟩), rfl⟩
  choose o ho using key
  exact ⟨(⟨O, hY.feasible⟩, o false, o true), congrArg (Triple.mk O) (funext fun a => by cases a <;> exact ho _)⟩

end Ground.Counted

end Pke.IndependentFactors.Noise
