import WorstCaseLpn.Blocks.Packing
import Shared.Complexity.PermGroups.LocalSearch
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Search.Numbering

/-! # Many bases of one subspace (Lemma 7.1)

Run the search of `Packing` until it stops, and find a level up to which all blocks span the same subspace. The rows of a block up
to that level are its basis, and the unused rows are the spare ones. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Submodule

section
variable {ι G : Type} {N c : ℕ}

/-- The conclusion of Lemma 7.1 for the rows `v`. The paper's set `I_g` consists of the rows `I (g, i)`, and `J` lists `c` spare
rows. No row is chosen twice, and all the chosen rows lie in one subspace `U`. Each `I_g` spans `U`, and it is independent because
it is part of an invertible matrix `R g`. -/
structure ManyBases (v : ι → Str N) (I : G × Fin N → Option ι) (J : Fin c → ι) (R : G → Matrix (Fin N) (Fin N) F2) : Prop where
  disjoint : NoRepeats (Sum.elim I fun t => some (J t))
  same_span : ∃ U, (∀ g, span F2 (Set.range fun i => (I (g, i)).elim 0 v) = U) ∧ ∀ t, v (J t) ∈ U
  part_of {g i a} : I (g, i) = some a → R g i = v a
  isUnit (g) : IsUnit (R g)

namespace Packing
variable {v : ι → Str N} {s : Packing ι G N}

/-- The rows in the blocks up to the level `j`. -/
def upTo (s : Packing ι G N) (j : ℕ) (p : G × Fin N) : Option ι := if s.height p ≤ j then s.row p else none

theorem row_of_upTo {j : ℕ} {p : G × Fin N} {a : ι} (held : s.upTo j p = some a) : s.row p = some a :=
  (Option.ite_none_right_eq_some.1 held).2

theorem span_upTo (j : Fin (N + 1)) (g : G) : span F2 (Set.range fun i => (s.upTo j (g, i)).elim 0 v) = s.below v g j := by
  refine congrArg (fun u => span F2 (Set.range u)) (funext fun i => ?_)
  unfold upTo
  split_ifs with low
  · cases row : s.row (g, i)
    · simp only [height, row, Option.elim_none] at low
      exact absurd j.2 (not_lt.2 low)
    · simp [vector, row]
  · rfl

/-- The unit vectors are above all rows, so they add nothing to these spans. -/
theorem below_le_span (j : Fin (N + 1)) (g : G) : s.below v g j ≤ span F2 (v '' {a | (s.level a : ℕ) ≤ j}) := by
  refine below_le_iff.2 fun i => ?_
  unfold height vector
  cases s.row (g, i) with
  | none => exact fun low => absurd j.2 (not_lt.2 low)
  | some a => exact fun low => subset_span ⟨a, low, rfl⟩

/-- The subspace `U` is the span of the rows up to the level `j`. -/
theorem Valid.manyBases (valid : s.Valid v) {j : Fin (N + 1)} (closed : ∀ g a, (s.level a : ℕ) ≤ j → v a ∈ s.below v g j)
    (bottom : ∀ a, s.Unused a → (s.level a : ℕ) = 0) (J : Fin c ↪ {a // s.Unused a}) :
    ManyBases v (s.upTo j) (fun t => J t) (s.block v) where
  disjoint := by
    rintro (p | t) (q | t') a first second
    · exact congrArg _ (valid.1 p q a (row_of_upTo first) (row_of_upTo second))
    · exact absurd ((row_of_upTo first).trans second.symm) ((J t').2 p)
    · exact absurd ((row_of_upTo second).trans first.symm) ((J t).2 q)
    · exact congrArg _ (J.injective (Subtype.ext (Option.some.inj (first.trans second.symm))))
  same_span := by
    refine ⟨span F2 (v '' {a | (s.level a : ℕ) ≤ j}), fun g => ?_, fun t => ?_⟩
    · rw [span_upTo]
      exact le_antisymm (below_le_span j g) (span_le.2 fun _ ⟨a, low, eq⟩ => eq ▸ closed g a low)
    · exact subset_span ⟨J t, (bottom _ (J t).2).trans_le (Nat.zero_le _), rfl⟩
  part_of held := congrArg (Option.elim · _ v) (row_of_upTo held)
  isUnit g := (valid.2 g).1

/-- The blocks have room for only `N` rows each. -/
theorem card_le_unused [Finite ι] [Finite G] (s : Packing ι G N) : Nat.card ι ≤ Nat.card G * N + Nat.card {a // s.Unused a} := by
  let row : {p // (s.row p).isSome} ⊕ {a // s.Unused a} → ι := Sum.elim (fun p => (s.row p).get p.2) Subtype.val
  have onto : Function.Surjective row := fun a => by
    by_cases unused : s.Unused a
    · exact ⟨.inr ⟨a, unused⟩, rfl⟩
    · obtain ⟨p, held⟩ := not_forall_not.1 unused
      exact ⟨.inl ⟨p, by simp [held]⟩, by simp [row, held]⟩
  have slots := Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun p => (s.row p).isSome))
  have all := Nat.card_le_card_of_surjective _ onto
  rw [Nat.card_prod, Nat.card_fin] at slots
  rw [Nat.card_sum] at all
  omega

instance [Coded ι] [Finite ι] [Coded G] [Finite G] : Coded (Packing ι G N) :=
  .comap (fun s => (s.row, s.level)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

end Packing

end

/-! ## Polynomial time

Everything now depends on an input `a` with the code `e a`, and `PTime e f` says that `f a` is computed from this code in
polynomial time. -/

variable {α : Type} {e : α → Complexity.Tree} {ι G : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (G a)]
  [∀ a, Fintype (G a)] {N c : α → ℕ} {v : ∀ a, ι a → Str (N a)}

@[local ptime] theorem Packing.pdec_mem_below {s : ∀ a, Packing (ι a) (G a) (N a)} {g : ∀ a, G a} {j : α → ℕ} {x : ∀ a, Str (N a)}
    (hN : PTime e N) (hv : PTime e v) (hs : PTime e s) (hg : PTime e g) (hj : PTime e j) (hx : PTime e x) :
    PDec e fun a => x a ∈ (s a).below (v a) (g a) (j a) := by
  unfold below
  polytime

/-- The search takes polynomial time, since the potential starts at a polynomial value. -/
theorem Packing.search (hv : PTime e v) (hG : Listed e G) (hN : PTime e N) : ∃ s : ∀ a, Packing (ι a) (G a) (N a),
    PTime e s ∧ ∀ a, (s a).Valid (v a) ∧ ∀ row, (s a).Unused row → ((s a).level row : ℕ) = 0 := by
  classical
  have hι := hv.listed
  have short : Bounded e fun a => Packing (ι a) (G a) (N a) :=
    .of_codes (by ptime : Bounded e fun a => (G a × Fin (N a) → Option (ι a)) × (ι a → Fin (N a + 1)))
      (fun _ s => (s.row, s.level)) fun _ _ => rfl
  obtain ⟨s, hs, stops⟩ := (SmallIf.of_bounded (P := fun a s => s.Valid (v a)) short).local_search (fun _ => start)
    (fun a s => s.moves (v a)) (fun _ s => s.potential) (by polytime) (by polytime) (PTime.pbound (by polytime))
    (fun _ => valid_start) fun _ _ _ _ move => (Finset.mem_filter.1 move).2
  exact ⟨s, hs, fun a => ⟨(stops a).1, fun _ => (stops a).1.level_eq_zero (stops a).2⟩⟩

/-- **Lemma 7.1.** Among any `B * N + c` rows, one finds in polynomial time `B` disjoint bases of one subspace, and `c` more rows
in that subspace. Here `B` is the number of elements of `G`. -/
theorem many_bases (hv : PTime e v) (hG : Listed e G) (hN : PTime e N) (hc : PTime e c)
    (enough : ∀ a, Nat.card (G a) * N a + c a ≤ Nat.card (ι a)) :
    ∃ (I : ∀ a, G a × Fin (N a) → Option (ι a)) (J : ∀ a, Fin (c a) → ι a) (R : ∀ a, G a → Matrix (Fin (N a)) (Fin (N a)) F2),
      PTime e I ∧ PTime e J ∧ PTime e R ∧ ∀ a, ManyBases (v a) (I a) (J a) (R a) := by
  have hι := hv.listed
  obtain ⟨s, hs, stops⟩ := Packing.search hv hG hN
  obtain ⟨j, hj, closed⟩ := PDec.exists_ptime (e := e) (by polytime) (by polytime) fun a => (stops a).1.exists_level
  obtain ⟨J, hJ⟩ := (Listed.fin hc).exists_embedding (κ := fun a => {row // (s a).Unused row}) (by polytime) fun a => by
    have := (enough a).trans (s a).card_le_unused
    rw [Nat.card_fin]
    omega
  exact ⟨fun a => (s a).upTo (j a), fun a t => J a t, fun a => (s a).block (v a), by polytime,
    .lam (.fin hc) hJ.unlam.subtypeVal, by polytime, fun a => (stops a).1.manyBases (closed a) (stops a).2 (J a)⟩

end WorstCaseLpn
