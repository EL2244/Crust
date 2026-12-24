import LpnToLwe.Circuits.Programming
import LpnToLwe.Circuits.Running
import LpnToLwe.Shares.OneShare
import LpnToLwe.Shares.SharedRelation

/-!
# A system of parties gives a shared instance

Lemma 15.3. A party first builds the reader's encoding of its view from the input wires that it sees. That part differs
from one application to the next. With this frame it runs one program for each input wire, seed and symbol of a key,
which decodes the seed and expands it with the generator.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {D Y Y' : Type} {d b space time : ℕ}

/-- A party's memory: its view, followed by `w` zeros that serve as work space. -/
def memory (w : ℕ) (H : Set D) (y : D → F2) : D ⊕ Fin w → F2 := Sum.elim (blank H y) 0

variable (D) in
/-- The registers of the work space. -/
def workSpace (w : ℕ) : Finset (D ⊕ Fin w) := univ.map .inr

@[simp] theorem card_workSpace (w : ℕ) : #(workSpace D w) = w := by simp [workSpace]

theorem inl_notMem_workSpace {w : ℕ} (r : D) : .inl r ∉ workSpace D w := by simp [workSpace]

/-- Run a program on bits that are available. -/
theorem Computes.call {A : Set (Y → F2)} {A' : Set (Y' → F2)} {S τ : ℕ} {f : Y → F2} (h : Computes A S τ {f})
    (g : Y' → Y) (available : ∀ a ∈ A, (fun y => a (g y)) ∈ A') : Computes A' S τ {fun y => f (g y)} :=
  (h.comp g).mono (Set.image_subset_iff.2 available) le_rfl le_rfl (Set.singleton_subset_iff.2 ⟨f, rfl, rfl⟩)

variable [Fintype D]

/-- The program that computes the wire `ν` and the seed `a` from a view, and from the seed the symbol `l` of the key. -/
theorem Parties.computes_key (sys : Parties D space) (G : Generator (sys.Wire × Fin d) b space time)
    (symbol : b ≤ space) (long : 16 ≤ space) (i ν a l) : Computes
      (sys.publicBits G.Pub ∪ contents (fun x => memory (5 * space) (sys.hidden i) x.1) (↑(workSpace D (5 * space)))ᶜ)
      (5 * space) ((space + 1) * (9 * (Fintype.card D + 1)) + (b + 1) * time)
      (Set.range fun (t : Option (Fin b)) (x : sys.Input G.Pub) =>
        t.elim 𝟙[sys.wire ν (sys.view i x.1)] (G.out (x.2 a, sys.decode a *ᵥ sys.view i x.1) (ν, l))) := by
  have decoded (k : Option (Fin space)) : Computes (Set.range fun r (y : D → F2) => y r) 16 (9 * (Fintype.card D + 1))
      {fun y => k.elim 𝟙[sys.wire ν y] (sys.decode a *ᵥ y)} := by
    obtain _ | k := k
    · exact sys.computes ν
    · exact (Computes.longSum univ fun r => Computes.op (a := fun y : D → F2 => y r) (fun x _ => sys.decode a k r * x)
        (.inr (Set.mem_range_self r)) (.inl rfl)).le (by omega) (by rw [card_univ]; omega)
  refine (Computes.trans (.family fun k => (decoded k).call (fun x : sys.Input G.Pub => sys.view i x.1) ?_)
    (.family (S := space) (τ := time) ?_)).le (by simp; omega) (by simp)
  · exact Set.forall_mem_range.2 fun r => .inr ⟨.inl r, inl_notMem_workSpace r, rfl⟩
  rintro (_ | t)
  · exact .of_mem (.inr ⟨none, rfl⟩)
  · refine (G.computes (ν, l) t).call (fun x : sys.Input G.Pub => (x.2 a, sys.decode a *ᵥ sys.view i x.1)) ?_
    rintro _ (⟨p, rfl⟩ | ⟨k, rfl⟩)
    exacts [.inl (.inl ⟨(a, p), rfl⟩), .inr ⟨some k, rfl⟩]

namespace Kit
variable [DecidableEq D] {Q : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {S price N : ℕ} {ε : ℝ} (K : Kit Q ι S ε)
  (sys : Parties D K.space) (ρ : Reader (ZMod Q) (D ⊕ Fin (5 * K.space)))

/-- The circuit `Cᵢ`: at the given price, party `i` turns the input wires that it sees into a frame for its view. -/
def BuildsFrame (i : sys.Party) (price : ℕ) : Prop :=
  K.pricing.Builds (sys.seenForms (ZMod Q) i) price (ρ.IsFrame · (fun _ => True) (memory _ (sys.hidden i)))

variable {K sys ρ}

/-- The garbled circuit of one party, if each of its programs takes `n` rounds. -/
theorem BuildsFrame.garbling {i : sys.Party} (builds : K.BuildsFrame sys ρ i price) (fits : ρ.Fits K.h K.j)
    (G : Generator (sys.Wire × Fin K.d) K.b K.space K.time) {n total : ℕ}
    (hn : n = 3 * ((K.space + 1) * (9 * (Fintype.card D + 1)) + (K.b + 1) * K.time) + K.b + 2)
    (le : price + 16 * (Fintype.card sys.Wire * Fintype.card sys.Copy * n) * ρ.size ≤ total) :
    ∃ C : Garbling Q ι S ((total • K.unit).1 * ε) (sys.publicBits G.Pub) (sys.seenWire i) (sys.removal G i),
      C.Within (total • K.unit) := by
  obtain ⟨gs, m, hm, circuit, costs, frame⟩ := builds
  have inputs : sys.seenForms (ZMod Q) i ≤
      (forms _ (Set.range (sys.seenWire (Pub := G.Pub) i))).comap (guarded (fun _ => True) Prod.fst) :=
    forms_le.2 <| Set.forall_mem_image.2 fun ν (sees : sys.Sees i ν) => by
      simpa only [Submodule.mem_comap, guarded_ind, Parties.seenWire, sees]
        using mem_forms (R := ZMod Q) (Set.mem_range_self (f := sys.seenWire (Pub := G.Pub) i) ν)
  obtain ⟨gs', circuit', rounds, known⟩ := Reader.run (σ := fun x : sys.Input G.Pub => memory _ (sys.hidden i) x.1) fits
    (V := extend (forms _ (Set.range (sys.seenWire i))) (gs.map (.copy (fun _ => True) Prod.fst)))
    (fun k => by simpa only [Submodule.mem_comap, guarded_ind, true_and] using extend_copy inputs (frame _ le_rfl k))
    (workSpace D _) fun t : sys.Wire × sys.Copy × Fin K.d =>
      (sys.computes_key G K.symbol_le K.long i t.1 t.2.1 t.2.2).le (card_workSpace _).ge le_rfl
  refine K.garble (ρ := ρ) (isCircuit_append.2 ⟨circuit.copy inputs, circuit'⟩) (fun o => ?_) (costs_copy costs _ _) ?_
    ((Nat.add_le_add_right hm _).trans le)
  · rw [extend_append]
    convert sum_mem (t := univ) fun a _ => sum_mem (t := univ) fun ν _ =>
      (known (ν, a, o.1)).mem fun ξ => 𝟙[(sys.assigned ν a = i ∧ ξ none = 1) ∧ (fun t => ξ (some t)) = o.2] using 1
    have one (p : Prop) : (𝟙[p] : F2) = 1 ↔ p := by by_cases h : p <;> simp [h]
    exact funext fun x => by simp only [Parties.removal, Finset.sum_apply, Option.elim_none, Option.elim_some, one]
  · convert rounds using 1 <;> simp only [hn, Fintype.card_option, Fintype.card_prod, Fintype.card_fin] <;> ring

omit [DecidableEq D] in
/-- The parties' garbled circuits together are a shared instance. The input wires and their pads cost `N²` more. -/
theorem has_of_garblings {G : Generator (sys.Wire × Fin K.d) K.b K.space K.time} (secure : G.Secure S ε)
    {C : ∀ i, Garbling Q ι S ((price • K.unit).1 * ε) (sys.publicBits G.Pub) (sys.seenWire i) (sys.removal G i)}
    (within : ∀ i, (C i).Within (price • K.unit)) (wires : Fintype.card sys.Wire ≤ N)
    (copies : Fintype.card sys.Copy ≤ N) (large : 2 ≤ N) :
    K.Has (Fintype.card sys.Party) 1 (N * N + Fintype.card sys.Party * price) := by
  obtain ⟨pad, padSecure, padNoise⟩ := K.pad
  obtain ⟨ν, constant⟩ := sys.constant
  have one := le_self_nsmul (nsmul_nonneg K.unit_nonneg price) (Fintype.card_ne_zero (α := sys.Party))
  have few : 1 + Fintype.card sys.Wire ≤ N * N := le_trans (by omega) (Nat.mul_le_mul_left N large)
  have short : 1 + Fintype.card sys.Wire ≤ N * N * K.unit.1 := few.trans (Nat.le_mul_of_pos_right _ K.wire_le_unit.1)
  refine HasInstance.of_sharedSolution (Parties.joint pad C) (.inl ν) (Parties.joint_solves pad C constant)
    (fun i => AffIndist.le (Parties.joint_hides C secure padSecure i) ?advantage)
    (fun i => (Parties.joint_noise (within i) padNoise K.padNoise_nonneg).mono ?noise)
    (fun i p hp => (Parties.joint_weight (within i) p hp).trans ?weight) (nsmul_nonneg K.unit_nonneg _).2.1 ?length
  all_goals rw [add_nsmul _ (N * N), mul_nsmul' _ (Fintype.card sys.Party)]
  case advantage =>
    have := mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Nat.add_le_add_right short (Fintype.card sys.Party * (price • K.unit).1))) K.ε_nonneg
    exact le_trans (by push_cast; linarith) this
  case noise =>
    refine add_le_add ?_ one.2.1
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.mul_le_mul copies wires))
      (le_add_of_nonneg_left (mul_nonneg K.d.cast_nonneg K.η_nonneg)) K.padNoise_nonneg (Nat.cast_nonneg _)).trans
      (nsmul_eq_mul (N * N) K.unit.2.1).ge
  case weight =>
    exact add_le_add (((Nat.cast_le.2 (by omega)).trans (le_mul_of_one_le_right' K.wire_le_unit.2.2)).trans
      (nsmul_eq_mul (N * N) K.unit.2.2).ge) one.2.2
  case length =>
    rw [Fintype.card_sum, Fintype.card_sigma]
    exact add_le_add ((Nat.le_add_left _ 1).trans short) (sum_le_card_nsmul univ _ _ fun i _ => (within i).length)

/-- **Lemma 15.3.** A system of `h` parties gives an `(h, 1)`-shared instance. Each party contributes the price of its
frame, and a fixed polynomial in a bound `N` on all other sizes. -/
theorem has_of_parties (fits : ρ.Fits K.h K.j) (frames : ∀ i, K.BuildsFrame sys ρ i price)
    (wires : Fintype.card sys.Wire ≤ N) (copies : Fintype.card sys.Copy ≤ N) (bits : Fintype.card D ≤ N)
    (size : ρ.size ≤ N) (space : K.space ≤ N) (time : K.time ≤ N) (outputs : N * K.d ≤ K.outputs) :
    K.Has (Fintype.card sys.Party) 1 (Fintype.card sys.Party * (price + 1024 * N ^ 5)) := by
  have large : 16 ≤ N := K.long.trans space
  have symbol : K.b ≤ N := K.symbol_le.trans space
  obtain ⟨G, secure⟩ := K.generator (sys.Wire × Fin K.d) (by simpa using (Nat.mul_le_mul_right _ wires).trans outputs)
  have rounds : 3 * ((K.space + 1) * (9 * (Fintype.card D + 1)) + (K.b + 1) * K.time) + K.b + 2 ≤ 63 * N ^ 2 :=
    calc _ ≤ 3 * ((N + 1) * (9 * (N + 1)) + (N + 1) * N) + N + 2 := by gcongr
      _ ≤ _ := by nlinarith only [large]
  choose C within using fun i => (frames i).garbling (total := price + 1008 * N ^ 5) fits G rfl <|
    calc _ ≤ price + 16 * (N * N * (63 * N ^ 2)) * N := by gcongr
      _ = _ := by ring
  refine (has_of_garblings secure within wires copies (by omega)).mono le_rfl ?_
  have : N ^ 2 ≤ Fintype.card sys.Party * N ^ 5 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_left (N ^ 5) Fintype.card_pos)
  linarith only [this, Nat.zero_le (N ^ 2)]

end Kit
end LpnToLwe
