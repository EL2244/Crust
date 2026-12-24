import Bridges.ThreeXors.Circuits
import ThreeXors.PostQuantum.PuncturedKeys
import Shared.Cryptography.ExtraGates.Indist

/-! # Two definitions of circuits with extra gates

The classical proof writes such a circuit as a list of gates. The shared library describes it by the functions on its
wires. The two notions of cost are equal, and so are the two notions of indistinguishability. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Complexity Cryptography Bridges

variable {G : GateSet} {ι κ : Type} [_root_.Finite ι] [_root_.Finite κ] {s c S : ℕ}

/-- The functions on the wires of a list of gates form a circuit of the same cost in the sense of the library. -/
theorem exists_addGatesWith (C : ExtraGates.Circuit G ι Empty Empty s c) (O : (Empty → Fin 2) → Empty → Fin 2) :
    ∃ T, AddGatesWith G (inputs (ι → F2)) c T ∧
      ∀ w : Wire ι s, (fun x : ι → F2 => (w.val x (C.gates O x) : F2)) ∈ T := by
  -- The wires of a list with one more gate are the old wires and that gate.
  have extend {s : ℕ} {T : Set ((ι → F2) → F2)} {g : (ι → F2) → Fin s → Fin 2} (b : (ι → F2) → F2)
      (h : ∀ w : Wire ι s, (fun x : ι → F2 => (w.val x (g x) : F2)) ∈ T) (w : Wire ι (s + 1)) :
      (fun x : ι → F2 => (w.val x (ThreeXors.snoc (g x) (b x)) : F2)) ∈ insert b T := by
    rcases w with i | c | j
    · exact .inr (h (.inl i))
    · exact .inr (h (.inr (.inl c)))
    · induction j using Fin.lastCases with
      | last => exact .inl (funext fun x => val_last x _ _)
      | cast j => exact .inr (Set.mem_of_eq_of_mem (funext fun x => val_snoc (.inr (.inr j)) x _ _) (h _))
  induction C with
  | nil =>
    refine ⟨_, .start, ?_⟩
    rintro (i | c | g)
    exacts [.inl ⟨⟨i, ()⟩, rfl⟩, .inr ⟨c, rfl⟩, g.elim0]
  | gate C op a b ih =>
    obtain ⟨T, hT, h⟩ := ih
    exact ⟨_, hT.gate op (h a) (h b), extend _ h⟩
  | query C q j => exact j.elim
  | extra C w k g hg a neg ih =>
    obtain ⟨T, hT, h⟩ := ih
    exact ⟨_, hT.extra w k g _ neg hg fun i => h (a i), extend _ h⟩

/-- Conversely, a circuit in the sense of the library can be written as a list of gates of the same cost. -/
theorem exists_circuitWith {T : Set ((ι → F2) → F2)} (h : AddGatesWith G (inputs (ι → F2)) c T) :
    ∃ (s : ℕ) (C : ExtraGates.Circuit G ι Empty Empty s c),
      ∀ u ∈ T, ∃ w : Wire ι s, ∀ O x, u x = w.val x (C.gates O x) := by
  induction h with
  | start =>
    refine ⟨0, .nil, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨.inl i.1, fun _ _ => rfl⟩, ⟨.inr (.inl c), fun _ _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨s, C, h⟩ := ih
    obtain ⟨wa, ea⟩ := h _ ha
    obtain ⟨wb, eb⟩ := h _ hb
    refine ⟨_, C.gate op wa wb, ?_⟩
    rintro u (rfl | hu)
    · exact ⟨_, fun O x => (congrArg₂ op (ea O x) (eb O x)).trans (val_last x _ _).symm⟩
    · obtain ⟨w, e⟩ := h u hu
      exact ⟨_, fun O x => (e O x).trans (val_snoc w x _ _).symm⟩
  | extra w k g a neg _ hg ha ih =>
    obtain ⟨s, C, h⟩ := ih
    choose wa ea using fun i => h _ (ha i)
    refine ⟨_, C.extra w k g hg wa neg, ?_⟩
    rintro u (rfl | hu)
    · exact ⟨_, fun O x => (congrArg g (funext fun i => congrArg (· + neg i) (ea i O x))).trans (val_last x _ _).symm⟩
    · obtain ⟨w, e⟩ := h u hu
      exact ⟨_, fun O x => (e O x).trans (val_snoc w x _ _).symm⟩

/-- So a map has the same cost under both definitions. -/
theorem hasCircuit_iff_hasCircWith (f : (ι → F2) → κ → F2) :
    ExtraGates.HasCircuit G (ι := ι) (κ := κ) f S ↔ HasCircWith G f S := by
  constructor
  · rintro ⟨s, c, hc, C, out, e⟩
    obtain ⟨T, hT, h⟩ := exists_addGatesWith C id
    exact ⟨c, hc, T, hT, fun j => Set.mem_of_eq_of_mem (funext fun x => e id x j.1) (h (out j.1))⟩
  · rintro ⟨c, hc, T, hT, h⟩
    obtain ⟨s, C, hC⟩ := exists_circuitWith hT
    choose out e using fun k => hC _ (h ⟨k, ()⟩)
    exact ⟨s, c, hc, C, out, fun O x k => e k O x⟩

/-- The same for a map with one output bit. -/
theorem hasCircuit_unit_iff_hasCircWith (f : (ι → F2) → F2) :
    ExtraGates.HasCircuit G (ι := ι) (fun x (_ : Unit) => f x) S ↔ HasCircWith G f S :=
  (hasCircuit_iff_hasCircWith fun x _ => f x).trans
    ⟨fun h => h.proj_comp (IsProj.apply ()), fun h => (HasCircWith.pi_const fun _ => h).mono (by simp)⟩

/-- The two notions of indistinguishability agree, if the lists of outcomes describe the distributions. -/
theorem fools_iff {Ω Ω' : Type} {l : List Ω} {l' : List Ω'} {μ : Law Ω} {ν : Law Ω'} {e : ℕ} (h : Describes l μ)
    (h' : Describes l' ν) (X : Ω → κ → F2) (Y : Ω' → κ → F2) :
    AgainstGates.Fools G (κ := κ) l X l' Y S e ↔ IndistWith G S (1 / e) (μ.map X) (ν.map Y) := by
  have same (E : Ω → Prop) (F : Ω' → Prop) : ThreeXors.Close (prob l E) (prob l' F) e ↔ |μ.pr E - ν.pr F| ≤ 1 / e := by
    rw [Bridges.close_iff, h.prob_eq, h'.prob_eq]
  constructor
  · intro fools D small
    exact (same _ _).1 (fools (fun x _ => D x) ((hasCircuit_unit_iff_hasCircWith D).2 small))
  · intro indist A small
    exact (same _ _).2 (indist (fun x => A x ()) ((hasCircuit_unit_iff_hasCircWith fun x => A x ()).1 small))

end ThreeXors.PostQuantum
