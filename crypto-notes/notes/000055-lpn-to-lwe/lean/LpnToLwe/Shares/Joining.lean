import LpnToLwe.Garbling.Garble
import LpnToLwe.Shares.MissingSeed
import LpnToLwe.Shares.Parties

/-!
# Joining the parties' garbled circuits

The construction of Lemma 15.3. The column of every input wire gets one pad from each seed, and each party has a garbled
circuit that removes the pads assigned to it. Together the circuits form one system, whose solution is a sum of one
share for each party.
-/

noncomputable section
namespace LpnToLwe.Parties
open Complexity Cryptography Matrix Finset Function

variable {Q : ℕ} {ι D Pub : Type} [Fintype D] {S d b space time : ℕ} {δ : ℝ} (sys : Parties D space)

/-! ## The task of a party -/

/-- A party's circuit has as its input a view and the public strings of the generators. -/
abbrev Input (Pub : Type) : Type := (D → F2) × (sys.Copy → Pub → F2)

/-- The bits of these public strings. -/
def publicBits (Pub : Type) : Set (sys.Input Pub → F2) := Set.range fun (p : sys.Copy × Pub) x => x.2 p.1 p.2

/-- The circuit of party `i` uses only the input wires that it sees. -/
def seenWire (i : sys.Party) (ν : sys.Wire) (x : sys.Input Pub) : Prop := sys.Sees i ν ∧ sys.wire ν x.1

/-- Party `i` runs its circuit without the public string of its missing copy. -/
def input (i : sys.Party) (view : D → F2) (pub : sys.Copy → Pub → F2) : sys.Input Pub :=
  (view, update pub (sys.missing i) 0)

/-- The outputs of the circuit: how often the vector `P l v` occurs in the pads that party `i` has to remove, for
`o = (l, v)`. -/
def removal (G : Generator (sys.Wire × Fin d) b space time) (i : sys.Party) (o : Fin d × Str b) (x : sys.Input G.Pub) :
    ZMod Q :=
  ∑ a, ∑ ν, 𝟙[(sys.assigned ν a = i ∧ sys.wire ν (sys.view i x.1)) ∧
    G.out (x.2 a, sys.decode a *ᵥ sys.view i x.1) (ν, o.1) = o.2]

theorem assigned_and_wire (i ν a y) :
    sys.assigned ν a = i ∧ sys.wire ν (sys.view i y) ↔ sys.assigned ν a = i ∧ sys.wire ν y :=
  and_congr_right fun h => h ▸ sys.sees_assigned ν a y

/-- Each pad on a wire whose value is 1 is removed by exactly one party. -/
theorem sum_assigned (ν a y) :
    ∑ i, (𝟙[sys.assigned ν a = i ∧ sys.wire ν (sys.view i y)] : ZMod Q) = 𝟙[sys.wire ν y] := by
  simp only [assigned_and_wire]
  rw [sum_eq_single (sys.assigned ν a) (fun i _ ne => by simp [ne.symm]) (by simp)]
  simp

/-! ## The joint system -/

variable {sys} [NeZero Q] [Fintype ι] {G : Generator (sys.Wire × Fin d) b space time} (pad : Pad Q ι d b)
  (C : ∀ i, Garbling Q ι S δ (sys.publicBits G.Pub) (sys.seenWire i) (sys.removal G i))

/-- The parties have the columns of the input wires in common, and each has some columns of its own. -/
abbrev Column : Type := sys.Wire ⊕ Σ i, (C i).Col

/-- The columns of the input wires, before they are padded, and the parties' own matrices. -/
def garbled (ω : ∀ i, (C i).Coins) (pub : sys.Copy → G.Pub → F2) (P : Fin d → Str b → ι → ZMod Q) :
    (sys.Wire → ι → ZMod Q) × ∀ i, Matrix ι (C i).Col (ZMod Q) :=
  (fun ν => ∑ i, (𝟙[sys.Sees i ν] : ZMod Q) • (C i).inputColumn (ω i) (sys.input i 0 pub) (uncurry P) ν,
    fun i => (C i).matrix (ω i) (sys.input i 0 pub) (uncurry P))

/-- All these columns, side by side. -/
def flatten (U : (sys.Wire → ι → ZMod Q) × ∀ i, Matrix ι (C i).Col (ZMod Q)) : Column C → ι → ZMod Q :=
  Sum.elim U.1 fun c r => U.2 c.1 r c.2

/-- The secret and the error of the garbled circuit of party `i`. -/
def run (i : sys.Party) (x : sys.Input G.Pub) (ω : ∀ i, (C i).Coins) : ((C i).Col → ZMod Q) × (ι → ZMod Q) :=
  ((C i).secret (ω i) x, (C i).error (ω i) x)

/-- The share of party `i` also has the noise of the pads that it removes, and the values of some input wires. -/
def share (i : sys.Party) (view : D → F2) (e : sys.Copy → sys.Wire → ι → ZMod Q)
    (own : ((C i).Col → ZMod Q) × (ι → ZMod Q)) : (Column C → ZMod Q) × (ι → ZMod Q) :=
  (Sum.elim (fun ν => 𝟙[sys.assigned ν default = i ∧ sys.wire ν view])
      fun c => (Pi.single i own.1 : ∀ i, (C i).Col → ZMod Q) c.1 c.2,
    ∑ a, ∑ ν, (𝟙[sys.assigned ν a = i ∧ sys.wire ν view] : ZMod Q) • e a ν + own.2)

/-- The shares and the columns of the joint system. We draw the copies `z` of the generator, an encoding `y` of their
seeds, the noises `e` of the pads, the coins `ω` of the garblings and the family `P`. -/
def joint : Law ((sys.Party → (Column C → ZMod Q) × (ι → ZMod Q)) × (Column C → ι → ZMod Q)) :=
  (G.law.iid sys.Copy).bind fun z =>
  (sys.encode fun a => (z a).2).bind fun y =>
  ((pad.noise.iid sys.Wire).iid sys.Copy).bind fun e =>
  (Law.pi fun i => (C i).coins).bind fun ω =>
  pad.family.map fun P =>
    (fun i => share C i (sys.view i y) e (run C i (sys.input i (sys.view i y) (Prod.fst ∘ z)) ω),
      flatten C (garbled C ω (Prod.fst ∘ z) P - (∑ a, G.pads (z a) P (e a), 0)))

/-! ## The shares add up to a solution -/

/-- The columns of a party do not depend on its view. -/
theorem columns_eq (i : sys.Party) (ω P) (view : D → F2) (pub : sys.Copy → G.Pub → F2) :
    (C i).inputColumn ω (sys.input i 0 pub) P = (C i).inputColumn ω (sys.input i view pub) P ∧
      (C i).matrix ω (sys.input i 0 pub) P = (C i).matrix ω (sys.input i view pub) P :=
  Prod.mk.inj <| affineIn.eq_of_bits ((C i).isPublic ω P) (ω := sys.input i 0 pub) (ω' := sys.input i view pub)
    (Set.forall_mem_range.2 fun _ => rfl)

theorem sum_smul_flatten (x : Column C → ZMod Q) (U) :
    ∑ c, x c • flatten C U c = ∑ ν, x (.inl ν) • U.1 ν + ∑ i, U.2 i *ᵥ fun c => x (.inr ⟨i, c⟩) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  exact congrArg₂ _ rfl (sum_congr rfl fun i _ => funext fun r => by simp [flatten, mulVec, dotProduct, mul_comm])

/-- A party's part of the system adds up to the pads assigned to it. -/
theorem party_solves {z : sys.Copy → (G.Pub → F2) × Str space} {y : D → F2} (seeds : ∀ a, sys.decode a *ᵥ y = (z a).2)
    (e : sys.Copy → sys.Wire → ι → ZMod Q) (ω : ∀ i, (C i).Coins) (P : Fin d → Str b → ι → ZMod Q) (i : sys.Party) :
    ∑ ν, (𝟙[sys.wire ν y] : ZMod Q) • (𝟙[sys.Sees i ν] : ZMod Q) •
        (C i).inputColumn (ω i) (sys.input i 0 (Prod.fst ∘ z)) (uncurry P) ν +
      (garbled C ω (Prod.fst ∘ z) P).2 i *ᵥ (run C i (sys.input i (sys.view i y) (Prod.fst ∘ z)) ω).1 +
      (share C i (sys.view i y) e (run C i (sys.input i (sys.view i y) (Prod.fst ∘ z)) ω)).2 =
    ∑ a, ∑ ν, (𝟙[sys.assigned ν a = i ∧ sys.wire ν (sys.view i y)] : ZMod Q) • G.pads (z a) P (e a) ν := by
  have same := columns_eq C i (ω i) (uncurry P) (sys.view i y) (Prod.fst ∘ z)
  set x := sys.input i (sys.view i y) (Prod.fst ∘ z)
  have seen (ν) : sys.wire ν y ∧ sys.Sees i ν ↔ sys.seenWire i ν x :=
    and_comm.trans (and_congr_right fun h => (h y).symm)
  have removed : ∑ o, sys.removal (Q := Q) G i o x • uncurry P o =
      ∑ a, ∑ ν, (𝟙[sys.assigned ν a = i ∧ sys.wire ν (sys.view i y)] : ZMod Q) • ∑ l, P l (G.out (z a) (ν, l)) := by
    simp only [removal, sum_smul, sum_comm (s := (univ : Finset (Fin d × Str b))), x, input, view,
      blank_blank subset_rfl]
    refine sum_congr rfl fun a _ => sum_congr rfl fun ν _ => ?_
    by_cases mine : sys.assigned ν a = i ∧ sys.wire ν (blank (sys.hidden i) y)
    · have ne : sys.missing i ≠ a := mine.1 ▸ sys.missing_assigned ν a
      simp [mine, update_of_ne ne.symm, sys.sees_seed i a ne, seeds, ind_eq, Fintype.sum_prod_type]
    · simp [mine]
  simp only [garbled, same.1, same.2, smul_smul, ← ind_and, seen, share, run]
  rw [add_left_comm, (C i).solves, removed, add_comm]
  simp only [Generator.pads, smul_add, sum_add_distrib]

/-- The shares add up to a solution, which holds the values of the input wires. -/
theorem joint_solves {one : sys.Wire} (constant : ∀ y, sys.wire one y) (p) (hp : p ∈ (joint pad C).support) :
    (∑ i, p.1 i).1 (.inl one) = 1 ∧ ∑ c, (∑ i, p.1 i).1 c • p.2 c + (∑ i, p.1 i).2 = 0 := by
  simp only [joint, Law.mem_support_bind, Law.mem_support_map] at hp
  obtain ⟨z, -, y, hy, e, -, ω, -, P, -, rfl⟩ := hp
  have wires (own : ∀ i, ((C i).Col → ZMod Q) × (ι → ZMod Q)) (ν) :
      (∑ i, share C i (sys.view i y) e (own i)).1 (.inl ν) = 𝟙[sys.wire ν y] := by
    simp only [Prod.fst_sum, Finset.sum_apply, share, Sum.elim_inl, sum_assigned]
  have rest (own : ∀ i, ((C i).Col → ZMod Q) × (ι → ZMod Q)) (k c) :
      (∑ i, share C i (sys.view i y) e (own i)).1 (.inr ⟨k, c⟩) = (own k).1 c := by
    simpa only [Prod.fst_sum, Finset.sum_apply, share, Sum.elim_inr]
      using congrFun₂ (univ_sum_single fun i => (own i).1) k c
  refine ⟨by simp only [wires, constant, ind_true], ?_⟩
  -- Add up the parties' equations. Together they remove every pad.
  have total := sum_congr (s₁ := univ) rfl fun i _ => party_solves C (sys.decode_encode hy) e ω P i
  simp only [sum_add_distrib, sum_comm (s := (univ : Finset sys.Party)), ← sum_smul, sum_assigned, ← smul_sum] at total
  rw [sum_comm (s := (univ : Finset sys.Copy)), ← sub_eq_zero] at total
  refine Eq.trans ?_ total
  simp only [sum_smul_flatten, wires, rest, Prod.fst_sub, Prod.snd_sub, sub_zero]
  simp only [Pi.sub_apply, smul_sub, sum_sub_distrib, Prod.snd_sum, Finset.sum_apply, ← smul_sum, garbled]
  abel

end LpnToLwe.Parties
