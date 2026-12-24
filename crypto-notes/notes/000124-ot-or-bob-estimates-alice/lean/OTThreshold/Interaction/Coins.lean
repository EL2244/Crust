import OTThreshold.Interaction.Knowledge

/-! # Private coins

A protocol has one tape of fair coins for each party. A proof would rather have pairs and tables of coins, one part for each
step. These come to the same. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

variable {α γ : Type} {e : α → Tree} {c : γ → Tree} {U V ι : α → Type} [∀ a, Coded (U a)] [∀ a, Coded (V a)]
  [∀ a, Coded (ι a)]

/-- An element of `U a` is a string of bits, written in another way. -/
def IsTape (e : α → Tree) (U : α → Type) [∀ a, Coded (U a)] : Prop :=
  ∃ (n : α → ℕ) (φ : ∀ a, U a ≃ Str (n a)), PTime e n ∧ PTime (ext e U) (fun p => φ p.1 p.2) ∧
    PTime (ext e fun a => Str (n a)) fun p => (φ p.1).symm p.2

namespace IsTape

theorem str {n : α → ℕ} (hn : PTime e n) : IsTape e fun a => Str (n a) := ⟨n, fun _ => .refl _, hn, PTime.var, PTime.var⟩

theorem of_equiv (h : IsTape e V) (ψ : ∀ a, U a ≃ V a) (forth : PTime (ext e U) fun p => ψ p.1 p.2)
    (back : PTime (ext e V) fun p => (ψ p.1).symm p.2) : IsTape e U :=
  let ⟨n, φ, hn, write, read⟩ := h
  ⟨n, fun a => (ψ a).trans (φ a), hn, ptime_on write Sigma.fst ptree_ext forth, ptime_on back Sigma.fst ptree_ext read⟩

theorem pull (h : IsTape e U) (a : γ → α) (ha : PTree c fun x => e (a x)) : IsTape c fun x => U (a x) :=
  let ⟨n, φ, hn, write, read⟩ := h
  ⟨_, fun x => φ (a x), hn.pull a ha, write.pull _ (ha.ext_map U), read.pull _ (ha.ext_map fun a => Str (n a))⟩

theorem unit : IsTape e fun _ => Unit :=
  (str (.const 0)).of_equiv (fun _ => .ofUnique Unit (Str 0)) (PTime.const (Equiv.ofUnique Unit (Str 0) ())) (PTime.const ())

theorem of_pspace [∀ a, Bits (U a)] [∀ a, Coded (Idx (U a))] [∀ a, AddCommGroup (U a)] [∀ a, LinearBits (U a)]
    (h : PSpace e U) : IsTape e U := by
  obtain ⟨φ, number, index⟩ := h.idx.exists_equivFin
  have idx := h.idx
  have count : PTime e fun a => Fintype.card (Idx (U a)) := by ptime
  have table : IsTape e fun a => Idx (U a) → F2 :=
    (str count).of_equiv (fun a => (φ a).arrowCongr (.refl F2)) (ptime_reindex index) (ptime_reindex number)
  refine table.of_equiv (fun a => (bitsEquiv (U a)).toEquiv) (.lam (idx.pull _ ptree_ext) ?_) h.ofTable
  exact ptime_on h.read (fun q : Σ p : Σ a, U a, Idx (U p.1) => q.1.1) (ptree_ext.pull _ ptree_ext)
    (PTime.var.weaken.pair PTime.var)

theorem prod (h : IsTape e U) (h' : IsTape e V) : IsTape e fun a => U a × V a := by
  obtain ⟨n, φ, hn, write, read⟩ := h
  obtain ⟨n', φ', hn', write', read'⟩ := h'
  exact (of_pspace ((PSpace.cube hn).prod (.cube hn'))).of_equiv (fun a => (φ a).prodCongr (φ' a))
    ((ptime_on write Sigma.fst ptree_ext PTime.var.fst).pair (ptime_on write' Sigma.fst ptree_ext PTime.var.snd))
    ((ptime_on read Sigma.fst ptree_ext PTime.var.fst).pair (ptime_on read' Sigma.fst ptree_ext PTime.var.snd))

theorem pi [∀ a, Finite (ι a)] {C : (Σ a, ι a) → Type} [∀ p, Coded (C p)] (hι : Listed e ι) (h : IsTape (ext e ι) C) :
    IsTape e fun a => ∀ i, C ⟨a, i⟩ := by
  obtain ⟨n, φ, hn, write, read⟩ := h
  refine (of_pspace (PSpace.pi (δ := fun a i => Str (n ⟨a, i⟩)) hι (.cube hn))).of_equiv
    (fun a => .piCongrRight fun i => φ ⟨a, i⟩) (.lam (hι.pull _ ptree_ext) ?_) (.lam (hι.pull _ ptree_ext) ?_)
  · exact ptime_on write (fun q : Σ p : Σ a, ∀ i, C ⟨a, i⟩, ι p.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map ι) (by ptime)
  · exact ptime_on read (fun q : Σ p : Σ a, ∀ i, Str (n ⟨a, i⟩), ι p.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map ι) (by ptime)

theorem bounded (h : IsTape e U) : Bounded e U :=
  let ⟨_, φ, hn, _, read⟩ := h
  (PSpace.cube hn).bounded.of_surjective (f := fun a => (φ a).symm) read fun a => (φ a).symm.surjective

theorem psample [∀ a, Finite (U a)] [∀ a, Nonempty (U a)] (h : IsTape e U) : PSample e fun a => unif (U a) :=
  let ⟨n, φ, hn, _, read⟩ := h
  ⟨n, fun a => (φ a).symm, hn, read, fun a => (law_bijective (φ a).symm.bijective).symm⟩

/-- A uniform element is the same information as a random tape. -/
theorem exists_tape {C : ℕ → Type} [∀ κ, Coded (C κ)] [∀ κ, Finite (C κ)] [∀ κ, Nonempty (C κ)] (h : IsTape enc C) :
    ∃ (n : ℕ → ℕ) (tape : ∀ κ, C κ → Tape), PolyTime n ∧ Efficient tape ∧ Readable tape ∧
      ∀ κ, randomTape (n κ) = law (tape κ) := by
  obtain ⟨n, φ, hn, write, read⟩ := h
  refine ⟨n, fun κ r => .ofFn (φ κ r), hn.polyTime, efficient_iff.2 (.ofFn hn.weaken write.unlam), fun _ _ p hκ tape => ?_,
    fun κ => (law_equiv (φ κ) List.ofFn).symm⟩
  exact (ptime_on read (fun x => (p x).1) hκ (ptime_of_ofFn tape)).congr fun _ => (Equiv.symm_apply_apply ..).symm

end IsTape
end OTThreshold
