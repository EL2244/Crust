import EquivalenceEncryption.Computers.QuantumAttackers

/-! # What classical and quantum polynomial time have in common

The paper remarks that its reductions also work for a quantum attacker, because the attacker is started anew in each run and all
messages are classical. The rules below are what that remark rests on, and the security proof uses nothing else about the two kinds
of computer.

For a classical computer they are in the library. For a quantum one most are proved in `Computers/`. A quantum computer can apply
computed phases (`Phases`), and therefore a circuit that is chosen by some of its qubits (`UniversalCircuit`). So it can put off its
measurements to the end (`Measurement`), even the one after which an attacker waits for the challenge (`QuantumAttackers`). -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Circuits
variable {α β : Type} [Coded α] [Coded β] {ι X Y Z C : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (Z a)] [∀ a, Coded (C a)] {μ : ∀ a, Law (Y a)} {S : ∀ a, Strategy (C a)}

/-- The possible outputs of a polynomial-time sampler are short, by any measure that can be computed in polynomial time. -/
theorem exists_bound_on_support {size : ∀ a, Y a → ℕ} (h : Samplable μ) (fast : Efficient size) :
    ∃ N : α → ℕ, PTime enc N ∧ ∀ a, ∀ y ∈ (μ a).support, size a y ≤ N a := by
  obtain ⟨r, g, hr, hg, eq⟩ := samplable_iff.1 h
  obtain ⟨N, hN, le⟩ := exists_common_bound (fast.call PTime.self.weaken hg) (by ptime)
  refine ⟨N, hN, fun a y possible => ?_⟩
  obtain ⟨ρ, rfl⟩ := mem_support_law.1 (eq a ▸ possible)
  exact le ⟨a, ρ⟩

namespace Computer
variable {c : Computer}

/-! ## Algorithms -/

/-- Either computer can run a classical algorithm. -/
theorem Samples.of_samplable (h : Samplable μ) : c.Samples μ := by
  cases c
  exacts [h, h.qSamplable]

/-- The input may be computed first. -/
theorem Samples.comp (h : c.Samples μ) (f : β → α) (hf : PolyTime f) : c.Samples fun b => μ (f b) := by
  cases c
  · exact samplable_iff.2 ((samplable_iff.1 h).pull f hf.ptime)
  · exact Shared.Quantum.QSamplable.comp h hf

/-- One algorithm may be run on the output of another. -/
theorem Samples.bind (h : c.Samples μ) {f : ∀ a, Y a → Law (Z a)} (hf : c.Samples fun x : Σ a, Y a => f x.1 x.2) :
    c.Samples fun a => (μ a).bind (f a) := by
  cases c
  · exact samplable_iff.2 ((samplable_iff.1 h).bind (samplable_iff.1 hf))
  · exact qSamplable_iff.2 ((qSamplable_iff.1 h).bind (qSamplable_iff.1 hf))

theorem Samples.map (h : c.Samples μ) {g : ∀ a, Y a → Z a} (hg : Efficient g) : c.Samples fun a => (μ a).map (g a) :=
  h.bind (f := fun a y => .pure (g a y)) (.of_samplable (samplable_iff.2 (.pure (efficient_iff.1 hg))))

/-- An algorithm may be run polynomially many times, independently. -/
theorem Samples.pi [∀ a, Finite (ι a)] {f : ∀ a, ι a → Law (Y a)} (hι : Listed enc ι)
    (hf : c.Samples fun x : Σ a, ι a => f x.1 x.2) : c.Samples fun a => Law.pi (f a) := by
  cases c
  · exact samplable_iff.2 (.pi hι (samplable_iff.1 hf))
  · classical
    have := fun a => Fintype.ofFinite (ι a)
    exact qSamplable_iff.2 (.pi hι (qSamplable_iff.1 hf))

/-! ## From an attacker to an algorithm -/

/-- An attacker's input may be computed first. -/
theorem Plays.comp (h : c.Plays S) (f : β → α) (hf : PolyTime f) : c.Plays fun b => S (f b) := by
  have first {W : α → Type} [∀ a, Coded (W a)] : PTree (ext enc fun b => W (f b)) fun x => ext enc W ⟨f x.1, x.2⟩ :=
    PTree.ext_map (e := enc) hf.ptime W
  cases c
  · obtain ⟨choose, guess, hchoose, hguess, eq⟩ := h
    exact ⟨fun b => choose (f b), fun b => guess (f b), samplable_iff.2 (hchoose.call hf.ptime),
      ppt_iff.2 ((ppt_iff.1 hguess).pull _ first), fun b => eq (f b)⟩
  · obtain ⟨P, fast, plays⟩ := h
    exact ⟨⟨fun b => P.kept (f b), fun b => P.measured (f b), fun b => P.first (f b), fun b => P.messages (f b),
        fun b => P.second (f b), fun b => P.guess (f b)⟩,
      ⟨(fast.kept.call hf.ptime).polyTime, (fast.measured.call hf.ptime).polyTime, (fast.first.call hf.ptime).polyTime,
        efficient_iff.2 ((efficient_iff.1 fast.messages).pull _ first),
        efficient_iff.2 ((efficient_iff.1 fast.second).pull _ first),
        efficient_iff.2 ((efficient_iff.1 fast.guess).pull _ first)⟩,
      fun b => plays (f b)⟩

/-- An efficient attacker chooses messages of polynomial length. -/
theorem Plays.short_messages [∀ a, Nonempty (C a)] (h : c.Plays S) :
    ∃ N : α → ℕ, PBound enc N ∧ ∀ a, ∀ x ∈ (S a).support, x.1.val.1.length ≤ N a := by
  cases c
  · obtain ⟨choose, guess, hchoose, -, eq⟩ := h
    obtain ⟨N, hN, le⟩ := exists_bound_on_support (size := fun _ y => y.1.val.1.length) hchoose (by efficient)
    refine ⟨N, hN.pbound, fun a x possible => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 (eq a ▸ possible)
    exact le a y hy
  · obtain ⟨P, fast, plays⟩ := h
    have measured := fast.measured.ptime
    obtain ⟨N, hN, le⟩ := exists_common_bound (e := enc)
      (r := fun x : Σ a, Fin (P.measured a) → Bool => (P.messages x.1 (.ofFn x.2)).val.1.length)
      (by ptime [fast.messages.call]) (by ptime)
    refine ⟨N, hN.pbound, fun a x possible => ?_⟩
    obtain ⟨u, chosen⟩ := plays.exists_outcome possible
    exact chosen ▸ le ⟨a, u⟩

/-- **A computer that can run the attacker can run the whole IND-CPA experiment.** -/
theorem Plays.samples_wins (h : c.Plays S) {encrypt : ∀ a, List Bool → Law (C a)} (fast : PPT encrypt) :
    c.Samples fun a => wins (S a) (encrypt a) := by
  cases c
  · obtain ⟨choose, guess, hchoose, hguess, eq⟩ := h
    simp only [Samples, eq, wins, Law.map_bind]
    efficient [hchoose.call, hguess.call, fast.call, pSample_fairBool]
  · obtain ⟨P, hP, plays⟩ := h
    exact qSamplable_iff.2 (plays.qSample_wins hP fast)

/-! ## From an algorithm to an attacker -/

/-- An attacker can choose fixed messages, run an algorithm on a short part of the challenge, and compute its guess. -/
theorem Samples.plays_on_part {f : ∀ a, X a → Law (Y a)} (h : c.Samples fun x : Σ a, X a => f x.1 x.2) (short : Bounded enc X)
    (m : Messages) {part : ∀ a, C a → X a} {guess : ∀ a, Y a × C a → Bool} (hpart : Efficient part) (hguess : Efficient guess) :
    c.Plays fun a => Law.pure (m, fun challenge => (f a (part a challenge)).map fun y => guess a (y, challenge)) := by
  cases c
  · exact ⟨fun _ => .pure (m, []), fun a x => (f a (part a x.2)).map fun y => guess a (y, x.2), by efficient,
      by efficient [PPT.call (f := f) h, hpart.call, hguess.call], fun _ => rfl⟩
  · exact QuantumAttacker.exists_of_qSample (qSamplable_iff.1 h) short m hpart hguess

/-- In particular, the algorithm may ignore the challenge. -/
theorem Samples.plays (h : c.Samples μ) (m : Messages) {guess : ∀ a, Y a × C a → Bool} (fast : Efficient guess) :
    c.Plays fun a => Law.pure (m, fun challenge => (μ a).map fun y => guess a (y, challenge)) :=
  plays_on_part (f := fun a (_ : Unit) => μ a) (part := fun _ _ => ()) (h.comp Sigma.fst (by polytime)) (.const Unit) m
    (by efficient) fast

end Computer
end EquivalenceEncryption
