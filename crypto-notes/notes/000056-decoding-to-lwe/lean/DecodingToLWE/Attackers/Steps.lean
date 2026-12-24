import DecodingToLWE.Attackers.Calls
import DecodingToLWE.Attackers.Cells
import DecodingToLWE.Preliminaries.Programs.Rules

/-! # One step of a program as a circuit

The circuit for a program only ever adds wires. Each step reads some cells, which are there in unary, and adds its result in the
same form. A randomized gate becomes a table with one sample for each input, which is given to the circuit as random advice. -/

noncomputable section
namespace DecodingToLWE
open Classical Complexity Cryptography
variable {𝒜 : Attackers} {D : Alphabet} {Z T X Y : Type} [Bits Z] [Bits T] {s t c d N : ℕ}

/-- At cost `c`, a circuit adds new wires to `z` so that a sample of `f z` is there in unary. -/
def Yields (𝒜 : Attackers) (D : Alphabet) [Layout Y] (f : Z → Law Y) (c : ℕ) : Prop :=
  ∃ (T : Type) (_ : Bits T) (k : Z → Law T) (u : Z × T → Y),
    𝒜.Runs k c ∧ Unary D 0 u ∧ ∀ z, f z = (k z).map fun t => u (z, t)

/-- The cost of one step of a program whose alphabet and tables have at most `N` entries. -/
def stepCost (N : ℕ) : ℕ := N * (N * (4 * N + 2) + 2) + 1

namespace Yields
section
variable [Layout X] [Layout Y] {f g : Z → Law Y}

theorem mono (h : Yields 𝒜 D f c) (le : c ≤ d) : Yields 𝒜 D f d :=
  let ⟨T, _, k, u, runs, rest⟩ := h; ⟨T, _, k, u, runs.mono le, rest⟩

theorem congr (h : Yields 𝒜 D f c) (same : ∀ z, g z = f z) : Yields 𝒜 D g c := funext same ▸ h

/-- A value that is already there costs nothing. -/
theorem wires {v : Z → Y} (h : Unary D 0 v) : Yields 𝒜 D (fun z => .pure (v z)) c :=
  ⟨Unit, inferInstance, _, _, .wires (.const ()), h.comp_proj IsProj.id.fst, fun _ => rfl⟩

/-- Some of the new wires may be computed first. -/
theorem after {k : Z → Law T} (first : 𝒜.Runs k c) {g : Z × T → Law Y} (second : Yields 𝒜 D g d) :
    Yields 𝒜 D (fun z => (k z).bind fun t => g (z, t)) (c + d) := by
  obtain ⟨T', _, k', u, runs, unary, law⟩ := second
  refine ⟨T × T', inferInstance, _, _, first.bind (runs.map_proj (IsProj.id.fst.snd.prodMk IsProj.id.snd)),
    unary.comp_proj ((IsProj.id.fst.prodMk IsProj.id.snd.fst).prodMk IsProj.id.snd.snd), fun z => ?_⟩
  simp only [law]; rfl

/-- Two independent samples. -/
theorem pair {g : Z → Law X} (hf : Yields 𝒜 D f c) (hg : Yields 𝒜 D g d) :
    Yields 𝒜 D (fun z => (f z).prod (g z)) (c + d) := by
  obtain ⟨T, _, k, u, runs, unary, law⟩ := hf
  obtain ⟨T', _, k', u', runs', unary', law'⟩ := hg
  refine ⟨T × T', inferInstance, _, fun p => (u (p.1, p.2.1), u' (p.1, p.2.2)), runs.prod runs',
    ⟨unary.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.fst), unary'.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.snd)⟩,
    fun z => ?_⟩
  simp only [law, law']; rfl

/-- An array of independent samples. -/
theorem array [Nonempty Z] {ι : Type} [Fintype ι] {f : ι → Z → Law Y} {c : ι → ℕ} (h : ∀ i, Yields 𝒜 D (f i) (c i)) :
    Yields 𝒜 D (fun z => Law.pi fun i => f i z) (∑ i, c i) := by
  choose T _ k u runs unary law using h
  refine ⟨∀ i, T i, inferInstance, _, fun p i => u i (p.1, p.2 i), .pi runs,
    fun i => (unary i).comp_proj (IsProj.id.fst.prodMk ((IsProj.apply i).comp IsProj.id.snd)), fun z => ?_⟩
  simp only [law, Law.pi_map]

end

/-- Computing a value in unary costs one step for each of its cells. -/
theorem of_unary [Nonempty Z] [l : Layout Y] {v : Z → Y} (h : Unary D s v) (few : D.card ≤ N) (small : s ≤ N * (4 * N + 2)) :
    Yields 𝒜 D (fun z => .pure (v z)) (cells Y * stepCost N) := by
  induction l with
  | atom A =>
    -- The new wires are one for each value in `S`, and exactly one of them is on.
    obtain ⟨S, le, mem⟩ := D.exists_values A
    let code (z : Z) : Hot S := (⟨v z, (mem _).2 (h.1 z)⟩ : S)
    let value (a : Hot S) : A := Subtype.val a
    have wire (j : S) (a : Hot S) : value a = j ↔ Bits.bit (α := Hot S) j a = 1 := by
      refine Subtype.ext_iff.symm.trans ⟨fun e => ite_eq_left e, fun e => by_contra fun ne => ?_⟩
      exact absurd ((ite_eq_right ne).symm.trans e) (by decide : (0 : F2) ≠ 1)
    have circuit : HasCirc code (len (Hot S) * s) :=
      .of_bits fun (j : S) => ((h.2 j).congr fun z => (wire j (code z)).symm).hasCirc
    refine ⟨Hot S, inferInstance, _, fun p => value p.2, (Attackers.Runs.of_circ circuit).mono ?_,
      ⟨fun p => (mem _).1 (Subtype.prop p.2), fun a => ?_⟩, fun _ => rfl⟩
    · have : S.card * (s + 2) ≤ N * (N * (4 * N + 2) + 2) := Nat.mul_le_mul (le.trans few) (by omega)
      rw [len_hot, Fintype.card_coe, cells_atom, stepCost]
      linarith
    · by_cases m : a ∈ S
      · exact ⟨_, (IsProj.bit (β := Hot S) (⟨a, m⟩ : S) IsProj.id.snd).hasCirc, fun p => wire ⟨a, m⟩ p.2⟩
      · exact (Decides.const False).congr fun p => iff_false_intro fun e => m (e ▸ Subtype.prop p.2)
  | prod _ _ a b => exact ((a h.1).pair (b h.2)).mono (Nat.add_mul _ _ _).ge
  | array ι A a =>
    have := Fintype.ofFinite ι
    exact ((array fun i => a (h i)).congr fun z => (Law.pi_pure _).symm).mono (by simp [mul_assoc])

/-- A randomized gate is a look-up in a random table. -/
theorem gate [Nonempty Z] [Layout X] [Layout Y] [Fintype X] [Fintype Y] (f : X → Law Y) {v : Z → X} (h : Unary D 0 v)
    (spelt : ∀ y : Y, Spelt D y) (few : D.card ≤ N) (inputs : Fintype.card X ≤ N) (outputs : Fintype.card Y ≤ N)
    (narrow : cells X ≤ 2) : Yields 𝒜 D (fun z => f (v z)) (cells Y * stepCost N) := by
  let answer (p : Z × (X → Hot Y)) (x : X) : Y := p.2 x
  have entry (x : X) (y : Y) : Decides (answer · x = y) 0 :=
    ⟨_, (IsProj.bit (β := Hot Y) y ((IsProj.apply x).comp IsProj.id.snd)).hasCirc, fun _ =>
      ⟨fun e => ite_eq_left e, fun e => by_contra fun ne => absurd ((ite_eq_right ne).symm.trans e) (by decide : (0 : F2) ≠ 1)⟩⟩
  have found (y : Y) : Decides (fun p => answer p (v p.1) = y) (4 * N) :=
    ((Decides.any Finset.univ fun x => (h.comp_proj IsProj.id.fst).and_eq x (entry x y)).congr (by simp)).mono
      ((Nat.mul_le_mul inputs (show _ ≤ 4 by omega)).trans (Nat.mul_comm _ _).le)
  have : Nonempty Y := (f (v (Classical.arbitrary Z))).nonempty
  have look := of_unary (𝒜 := 𝒜) (Unary.table found spelt) few (Nat.mul_le_mul outputs (by omega))
  refine ((after (.draw (Y := X → Hot Y) (Law.pi f)) look).mono (Nat.zero_add _).le).congr fun z => ?_
  exact (Law.pi_map_apply f (v z)).symm

end Yields

end DecodingToLWE
