import Bridges.ThreeXors.Probability
import Shared.Complexity.Circuit.Boolean

/-! # The circuits of Three XORs

Three XORs writes a circuit as a list of gates, and the shared library describes it by the functions on its wires. The two
notions of size are equal. -/

namespace Bridges
open Complexity Cryptography
open ThreeXors (Wire OracleCircuit HasCircuit HasOracleCircuit)

variable {ι κ : Type} {s S : ℕ}

theorem val_last (x : ι → Fin 2) (g : Fin s → Fin 2) (b : Fin 2) :
    Wire.val x (ThreeXors.snoc g b) (.inr (.inr (Fin.last s))) = b := by simp [Wire.val, ThreeXors.snoc]

theorem val_snoc (w : Wire ι s) (x : ι → Fin 2) (g : Fin s → Fin 2) (b : Fin 2) :
    Wire.val x (ThreeXors.snoc g b) (w.map id (Sum.map id Fin.castSucc)) = w.val x g := by
  rcases w with i | c | j <;> simp [Wire.val, ThreeXors.snoc]

section Plain
variable [Finite ι] [Finite κ]

theorem exists_addGates (C : ThreeXors.Circuit ι s) :
    ∃ T, AddGates (inputs (ι → F2)) s T ∧ ∀ w : Wire ι s, (fun x : ι → F2 => (w.val x (C.gates x) : F2)) ∈ T := by
  induction C with
  | nil =>
    refine ⟨_, .start, ?_⟩
    rintro (i | c | g)
    exacts [.inl ⟨⟨i, ()⟩, rfl⟩, .inr ⟨c, rfl⟩, g.elim0]
  | gate C op a b ih =>
    obtain ⟨T, hT, h⟩ := ih
    refine ⟨_, hT.gate op (h a) (h b), ?_⟩
    rintro (i | c | g)
    · exact .inr (h (.inl i))
    · exact .inr (h (.inr (.inl c)))
    · induction g using Fin.lastCases with
      | last => exact .inl (funext fun x => val_last x _ _)
      | cast g => exact .inr (Set.mem_of_eq_of_mem (funext fun x => val_snoc (.inr (.inr g)) x _ _) (h _))

theorem exists_circuit {T : Set ((ι → F2) → F2)} (h : AddGates (inputs (ι → F2)) s T) :
    ∃ C : ThreeXors.Circuit ι s, ∀ u ∈ T, ∃ w : Wire ι s, ∀ x, u x = w.val x (C.gates x) := by
  induction h with
  | start =>
    refine ⟨.nil, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨.inl i.1, fun _ => rfl⟩, ⟨.inr (.inl c), fun _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨C, h⟩ := ih
    obtain ⟨wa, ea⟩ := h _ ha
    obtain ⟨wb, eb⟩ := h _ hb
    refine ⟨C.gate op wa wb, ?_⟩
    rintro u (rfl | hu)
    · exact ⟨_, fun x => (congrArg₂ op (ea x) (eb x)).trans (val_last x _ _).symm⟩
    · obtain ⟨w, e⟩ := h u hu
      exact ⟨_, fun x => (e x).trans (val_snoc w x _ _).symm⟩

theorem hasCircuit_iff (f : (ι → F2) → κ → F2) : HasCircuit (ι := ι) (κ := κ) f S ↔ HasCirc f S := by
  constructor
  · rintro ⟨s, hs, C, out, e⟩
    obtain ⟨T, hT, h⟩ := exists_addGates C
    exact ⟨s, hs, T, hT, fun j => Set.mem_of_eq_of_mem (funext fun x => e x j.1) (h (out j.1))⟩
  · rintro ⟨s, hs, T, hT, h⟩
    obtain ⟨C, hC⟩ := exists_circuit hT
    choose out e using fun k => hC _ (h ⟨k, ()⟩)
    exact ⟨s, hs, C, out, fun x k => e k x⟩

theorem hasCircuit_unit_iff (f : (ι → F2) → F2) : HasCircuit (ι := ι) (fun x (_ : Unit) => f x) S ↔ HasCirc f S :=
  (hasCircuit_iff fun x _ => f x).trans
    ⟨(IsProj.apply ()).comp_circ, fun h => (HasCirc.pi_const fun _ => h).mono (by simp)⟩

theorem indistinguishable_iff {Ω Ω' : Type} {l : List Ω} {l' : List Ω'} {μ : Law Ω} {ν : Law Ω'} (h : Describes l μ)
    (h' : Describes l' ν) (X : Ω → κ → F2) (Y : Ω' → κ → F2) :
    ThreeXors.Indistinguishable (κ := κ) l X l' Y S ↔ μ.map X ≈[S, 1 / S] ν.map Y := by
  have same (E : Ω → Prop) (F : Ω' → Prop) :
      ThreeXors.Close (ThreeXors.prob l E) (ThreeXors.prob l' F) S ↔ |μ.pr E - ν.pr F| ≤ 1 / S := by
    rw [close_iff, h.prob_eq, h'.prob_eq]
  refine ⟨fun H D hD => ?_, fun H (A : (κ → F2) → Unit → F2) hA => ?_⟩
  · exact (same (fun ω => D (X ω) = 1) fun ω => D (Y ω) = 1).1 (H (fun x _ => D x) ((hasCircuit_unit_iff D).2 hD))
  · exact (same (fun ω => A (X ω) () = 1) fun ω => A (Y ω) () = 1).2
      (H (fun x => A x ()) ((hasCircuit_unit_iff fun x => A x ()).1 hA))

end Plain

/-! ## Oracle gates -/

section Oracle
variable {ρ : Type}

/-- Some wire of `C` carries the function `u` of the oracle and the input. -/
def HasWire (C : OracleCircuit ι κ ρ s) (u : ((κ → F2) → ρ → F2) → (ι → F2) → F2) : Prop :=
  ∃ w : Wire ι s, ∀ O x, u O x = w.val x (C.gates O x)

theorem HasWire.gate {C : OracleCircuit ι κ ρ s} {a b} (ha : HasWire C a) (hb : HasWire C b) (op : F2 → F2 → F2) :
    ∃ C' : OracleCircuit ι κ ρ (s + 1), (∀ {u}, HasWire C u → HasWire C' u) ∧
      HasWire C' fun O x => op (a O x) (b O x) := by
  obtain ⟨wa, ea⟩ := ha
  obtain ⟨wb, eb⟩ := hb
  exact ⟨C.gate op wa wb, fun ⟨w, e⟩ => ⟨_, fun O x => (e O x).trans (val_snoc w x _ _).symm⟩,
    _, fun O x => (congrArg₂ op (ea O x) (eb O x)).trans (val_last x _ _).symm⟩

theorem HasWire.query {C : OracleCircuit ι κ ρ s} {q : _ → _ → κ → F2} (hq : ∀ i, HasWire C fun O x => q O x i) (j : ρ) :
    ∃ C' : OracleCircuit ι κ ρ (s + 1), (∀ {u}, HasWire C u → HasWire C' u) ∧ HasWire C' fun O x => O (q O x) j := by
  choose wq eq using hq
  exact ⟨C.query wq j, fun ⟨w, e⟩ => ⟨_, fun O x => (e O x).trans (val_snoc w x _ _).symm⟩,
    _, fun O x => (congrArg (O · j) (funext fun i => eq i O x)).trans (val_last x _ _).symm⟩

variable [Finite ι] [Finite κ] {X Y R : Type} [Bits X] [Bits Y] [Bits R] {input : (ι → F2) → X} {answer : (ρ → F2) → R}

/-- If each bit of an answer depends on two bits of the string that the oracle returns, then a query costs three gates. -/
theorem exists_oracleCircuit (hin : IsProj input)
    (han : ∀ j, ∃ (op : F2 → F2 → F2) (a b : ρ), ∀ y, bit j (answer y) = op (y a) (y b))
    {W : Set (((κ → F2) → R) → X → F2)} (h : OracleWires s W) :
    ∃ t ≤ 3 * s, ∃ C : OracleCircuit ι κ ρ t, ∀ u ∈ W, HasWire C fun O x => u (fun q => answer (O q)) (input x) := by
  induction h with
  | start =>
    refine ⟨0, le_rfl, .nil, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩ | ⟨c, rfl⟩, rfl⟩
    · rcases hin j with ⟨i, e⟩ | ⟨c, e⟩
      exacts [⟨.inl i.1, fun _ x => (congrFun e x).symm⟩, ⟨.inr (.inl c), fun _ x => (congrFun e x).symm⟩]
    · exact ⟨.inr (.inl c), fun _ _ => rfl⟩
  | gate op _ ha hb ih =>
    obtain ⟨t, ht, C, h⟩ := ih
    obtain ⟨C', old, new⟩ := (h _ ha).gate (h _ hb) op
    refine ⟨_, by omega, C', ?_⟩
    rintro u (rfl | hu)
    exacts [new, old (h u hu)]
  | query q j _ hq ih =>
    obtain ⟨t, ht, C, h⟩ := ih
    obtain ⟨op, a, b, e⟩ := han j
    let q' (O : (κ → F2) → ρ → F2) (x : ι → F2) := q (fun q => answer (O q)) (input x)
    obtain ⟨C₁, old₁, new₁⟩ := HasWire.query (q := q') (fun i => h _ (hq ⟨i, ()⟩)) a
    obtain ⟨C₂, old₂, new₂⟩ := HasWire.query (q := q') (fun i => old₁ (h _ (hq ⟨i, ()⟩))) b
    obtain ⟨C₃, old₃, w, new₃⟩ := (old₂ new₁).gate new₂ op
    refine ⟨_, by omega, C₃, ?_⟩
    rintro u (rfl | hu)
    exacts [⟨w, fun O x => (e _).trans (new₃ O x)⟩, old₃ (old₂ (old₁ (h u hu)))]

theorem hasOracleCircuit {τ : Type} [Finite τ] {A : ((κ → F2) → R) → X → Y} {output : Y → τ → F2} (h : HasOracleCirc A S)
    (hin : IsProj input) (hout : IsProj output)
    (han : ∀ j, ∃ (op : F2 → F2 → F2) (a b : ρ), ∀ y, bit j (answer y) = op (y a) (y b)) {T : ℕ} (hT : 3 * S ≤ T) :
    HasOracleCircuit (ι := ι) (κ := τ) (Q := κ) (R := ρ) (fun O x => output (A (fun q => answer (O q)) (input x))) T := by
  obtain ⟨s, hs, W, hW, h⟩ := h
  obtain ⟨t, ht, C, hC⟩ := exists_oracleCircuit hin han hW
  have wire (k : τ) : HasWire C fun O x => output (A (fun q => answer (O q)) (input x)) k := by
    rcases hout ⟨k, ()⟩ with ⟨j, e⟩ | ⟨c, e⟩
    · exact (hC _ (h j)).imp fun w hw O x => (congrFun e _).symm.trans (hw O x)
    · exact ⟨.inr (.inl c), fun _ _ => (congrFun e _).symm⟩
  choose out e using wire
  exact ⟨t, by omega, C, out, fun O x k => e k O x⟩

end Oracle
end Bridges
