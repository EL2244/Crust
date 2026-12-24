import LpnToLwe.Circuits.Monomial
import LpnToLwe.Shares.PartyCircuit

/-!
# From about `Q` shares to about `log Q`

There are `T` seeds and `T` parties, each of which misses one seed. The input wires are the matching reader's encodings
of the seeds with two of them left out, so two parties see each input wire, and one of the two knows any given seed.

A party needs the encoding with only its own seed left out. Each symbol of it is a sum of `T - 1` parts, one from each
seed. Any `T - 2` of the parts can be computed together from one of the given encodings. A product gate of arity `T - 1`
then combines all the parts, and it has `2 ^ (T - 2)` checks.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

/-- A counter modulo 3 runs in constant space. -/
theorem Computes.counter {Y ι : Type} [Fintype ι] {A : Set (Y → F2)} (bit : ι → Y → F2) (available : ∀ i, bit i ∈ A)
    (term : ι → F2 → ZMod 3) (v : ZMod 3) :
    Computes A 16 (9 * (Fintype.card ι + 1)) {fun y => 𝟙[∑ i, term i (bit i y) = v]} := by
  classical
  suffices ∀ s : Finset ι, Computes A 16 (9 * (#s + 1)) (bitsOf fun y v => 𝟙[∑ i ∈ s, term i (bit i y) = v]) from
    (this univ).subset (Set.singleton_subset_iff.2 ⟨v, rfl⟩)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (family fun v : ZMod 3 => const 𝟙[0 = v]).le (by simp) (by simp)
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    refine ih.thenUse (S' := 3 + 3) (τ' := 3 * 3) (family (ι := ZMod 3) (S := 3) (τ := 3) fun v => ?_) (by simp)
    have case (β : F2) := op (A := A ∪ bitsOf fun y v => 𝟙[∑ i ∈ s, term i (bit i y) = v]) (fun x old => 𝟙[x = β] * old)
      (.inr (.inl (available i))) (.inr (.inr (Set.mem_range_self (v - term i β))))
    refine (((case 0).le (by omega) le_rfl).running (· + ·) (case 1)).congr fun y => ?_
    rcases F2.eq_zero_or_one (bit i y) with h | h <;> simp [sum_insert hi, h, eq_sub_iff_add_eq']

variable {R : Type} [CommRing R] {T space w : ℕ}

/-- The bits of a set of seeds. -/
def seedBits (seeds : Finset (Fin T)) : Set (Fin T × Fin space) := {p | p.1 ∈ seeds}

/-- The part of a linear map that involves the seed `a`. -/
def seedPart (f : Fin T × Fin space ⊕ Fin w → ZMod 3) (y : Fin T × Fin space → F2) (a : Fin T) : ZMod 3 :=
  ∑ k, (y (a, k)).val • f (.inl (a, k))

theorem linearMap_memory (f : Fin T × Fin space ⊕ Fin w → ZMod 3) (H y) :
    linearMap f (memory w H y) = ∑ a, seedPart f (blank H y) a := by
  simp only [linearMap, Fintype.sum_sum_type, memory, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ZMod.val_zero,
    zero_nsmul, sum_const_zero, add_zero, Fintype.sum_prod_type, seedPart]

theorem seedPart_blank (f : Fin T × Fin space ⊕ Fin w → ZMod 3) (gone : Finset (Fin T)) (y a) :
    seedPart f (blank (seedBits gone) y) a = if a ∈ gone then 0 else seedPart f y a := by
  split_ifs with h <;> simp [seedPart, blank, seedBits, h]

/-- An encoding that leaves out the seed `i` can be seen without that seed. -/
theorem memory_blank {i : Fin T} {gone : Finset (Fin T)} (mem : i ∈ gone) (y : Fin T × Fin space → F2) :
    memory w (seedBits gone) (blank (seedBits {i}) y) = memory w (seedBits gone) y := by
  have sub : seedBits (space := space) {i} ⊆ seedBits gone := fun p (hp : p.1 ∈ _) => singleton_subset_iff.2 mem hp
  rw [memory, blank_blank sub, memory]

/-- A symbol of an encoding is computed with a counter. -/
theorem computes_symbol (f : Fin T × Fin space ⊕ Fin w → ZMod 3) (H : Set (Fin T × Fin space)) (v : ZMod 3) :
    Computes (Set.range fun r y => y r) 16 (9 * (Fintype.card (Fin T × Fin space) + 1))
      {fun y => 𝟙[linearMap f (memory w H y) = v]} :=
  (Computes.counter (fun r (y : Fin T × Fin space → F2) => y r) Set.mem_range_self
    (fun p x => (blank H (fun _ => x) p).val • f (.inl p)) v).congr fun y => by
      rw [linearMap_memory, Fintype.sum_prod_type]; rfl

/-- The parties of Proposition 17.1. -/
@[reducible] def manySeeds (ρ : LinearReader R (Fin (T + 2) × Fin space ⊕ Fin w) (ZMod 3)) :
    Parties (Fin (T + 2) × Fin space) space where
  Copy := Fin (T + 2)
  Party := Fin (T + 2)
  Wire := Option ((univ : Finset (Fin (T + 2))).powersetCard 2 × ρ.Map × ZMod 3)
  decode a k := Pi.single (a, k) 1
  wire ν y := ν.elim True fun ν => linearMap (ρ.map ν.2.1) (memory w (seedBits ν.1.1) y) = ν.2.2
  constant := ⟨none, fun _ => trivial⟩
  computes
    | none => (Computes.const (𝟙[True] : F2)).le (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _))
    | some _ => computes_symbol _ _ _
  hidden i := seedBits {i}
  missing := id
  missing_onto := Function.surjective_id
  independent i s := ⟨fun p => if p.1 = i then s p.2 else 0,
    funext fun p => by by_cases h : p.1 = i <;> simp [blank, seedBits, h],
    funext fun k => (single_dotProduct _ _ _).trans (by simp)⟩
  sees_seed i a ne y := funext fun k => (single_dotProduct _ _ _).trans <| by
    rw [blank_of_notMem (by simpa [seedBits] using ne.symm)]
    exact (single_dotProduct _ _ _).symm
  covering := by
    rintro (_ | ⟨gone, f, v⟩) a
    · exact (exists_ne a).imp fun i ne => ⟨ne, fun _ => .rfl⟩
    obtain ⟨i, mem, ne⟩ := exists_mem_ne (s := gone.1) (by simp [(mem_powersetCard.1 gone.2).2]) a
    exact ⟨i, ne, fun y => by simp only [Option.elim_some, memory_blank mem]⟩

namespace Kit
variable {Q : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {S N : ℕ} {ε : ℝ} {K : Kit Q ι S ε}

/-- There are enough seeds for the given instance to fit a product gate, and `N` bounds all sizes. -/
structure LogarithmicSizes (K : Kit Q ι S ε)
    (ρ : LinearReader (ZMod Q) (Fin (T + 2) × Fin K.space ⊕ Fin (5 * K.space)) (ZMod 3)) (N : ℕ) : Prop where
  fits : ρ.toReader.Fits K.h K.j
  shares : K.h ≤ 2 ^ T
  order : 1 ≤ K.j
  size : ρ.toReader.size ≤ N
  seeds : T + 2 ≤ K.space
  subsets : 2 ^ (T + 2) ≤ N
  space : K.space ≤ N
  time : K.time ≤ N
  outputs : N ^ 3 * K.d ≤ K.outputs

namespace LogarithmicSizes
variable {ρ : LinearReader (ZMod Q) (Fin (T + 2) × Fin K.space ⊕ Fin (5 * K.space)) (ZMod 3)}
  {V : Submodule (ZMod Q) ((Fin (T + 2) × Fin K.space → F2) → ZMod Q)} (sizes : K.LogarithmicSizes ρ N)
include sizes

theorem inputs_le : Fintype.card ρ.Map * 3 ≤ N :=
  le_trans (by simp) ((Nat.le_add_right _ _).trans sizes.size)

/-- From a frame, one program computes all the parts of a linear map together. -/
theorem builds_parts {H} (frame : ρ.toReader.IsFrame V (fun _ => True) (memory _ H)) (f : ρ.Map) :
    K.pricing.Builds V (1200 * N ^ 6) (Known · fun y => seedPart (ρ.map f) (blank H y)) := by
  have short := sizes.seeds
  have few := sizes.subsets
  have long := K.long
  have space := sizes.space
  obtain ⟨gs, circuit, rounds, known⟩ := Reader.run (pub := ∅) (T := Unit) sizes.fits frame (workSpace _ _)
    (ξ := fun _ y (p : Fin (T + 2) × ZMod 3) => 𝟙[seedPart (ρ.map f) (blank H y) p.1 = p.2]) fun _ =>
    (Computes.family fun p : Fin (T + 2) × ZMod 3 => .counter (fun k y => blank H y (p.1, k))
      (fun k => .inr ⟨.inl (p.1, k), inl_notMem_workSpace _, rfl⟩) (fun k x => x.val • ρ.map f (.inl (p.1, k))) p.2).le
      (by simp; omega) le_rfl
  refine ⟨gs, _, ?_, circuit, K.has_base.costs rounds.fits, fun V' le v => le ?_⟩
  · have length := rounds.length
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_unit, one_mul, pow_mul] at length
    have steps : 3 * ((T + 2) * 3 * (9 * (K.space + 1))) + ((T + 2) * 3 + 1) ≤ 100 * N ^ 2 :=
      calc _ ≤ 3 * (N * 3 * (9 * (N + 1))) + (N * 3 + 1) := by gcongr <;> omega
        _ ≤ _ := by nlinarith
    have size := sizes.size
    calc _ ≤ 100 * N ^ 2 * (4 * N ^ 3 * N) * (1 + 2) := Nat.mul_le_mul_right _ (length.trans (by gcongr))
      _ = _ := by ring
  · have one (p : Prop) : (𝟙[p] : F2) = 1 ↔ p := by by_cases h : p <;> simp [h]
    simpa only [one, funext_iff] using (known ()).mem fun ξ => 𝟙[∀ a, ξ (a, v a) = 1]

/-- If the parts of a linear map are known together whenever a second seed is left out, then product gates make them
known together. -/
theorem builds_product {f : Fin (T + 2) × Fin K.space ⊕ Fin w → ZMod 3} (i : Fin (T + 2))
    (known : ∀ a ∈ univ.erase i, Known V fun y => seedPart f (blank (seedBits {i, a}) y)) :
    K.pricing.Builds V (3 * N ^ 2) (Known · fun y => seedPart f (blank (seedBits {i}) y)) := by
  have gate (v : Fin (T + 2) → ZMod 3) := Pricing.Builds.product (V := V) (P := K.pricing) (n := 3)
    (π := fun _ => 0 = v i) (p := fun a y => seedPart f y a = v a) (s := univ.erase i)
    (fun g fits => K.has_base.costs (gs := [g])
      (List.forall_mem_singleton.2 (fits.mono (by simpa using sizes.shares) sizes.order)))
    (card_pos.1 (by simp)) fun u proper => by
      obtain ⟨a, ha, omitted⟩ := exists_of_ssubset proper
      convert (known a ha).mem fun parts => 𝟙[0 = v i ∧ ∀ r ∈ u, parts r = v r] using 7 with y r hr
      rw [seedPart_blank, ite_eq_right (by simp [ne_of_mem_erase (proper.1 hr), ne_of_mem_of_not_mem hr omitted])]
  refine ((Pricing.Builds.all gate).le ?_).imp fun V' _ products v => ?_
  · calc _ = 3 * 3 ^ (T + 2) := by simp [mul_comm]
      _ ≤ 3 * (2 ^ (T + 2)) ^ 2 := by rw [pow_right_comm]; gcongr; omega
      _ ≤ _ := by gcongr; exact sizes.subsets
  · convert products v using 3 with y
    simp only [funext_iff, seedPart_blank, mem_singleton, mem_erase, mem_univ, and_true]
    grind

/-- A party gets from the encodings without two seeds to the encoding without its own. -/
theorem buildsFrame (i : Fin (T + 2)) :
    K.BuildsFrame (manySeeds ρ) ρ.toReader i (N * (N * (1200 * N ^ 6) + 3 * N ^ 2)) := by
  have frames (a) (ha : a ∈ univ.erase i) :
      ρ.toReader.IsFrame ((manySeeds ρ).seenForms _ i) (fun _ => True) (memory _ (seedBits {i, a})) := fun k =>
    mem_forms ⟨some (⟨{i, a}, mem_powersetCard.2 ⟨subset_univ _, card_pair (ne_of_mem_erase ha).symm⟩⟩, k),
      fun y => by simp only [Option.elim_some, memory_blank (mem_insert_self i {a})], by simp⟩
  have each (f : ρ.Map) := ((Pricing.Builds.all_mem _ fun a ha => sizes.builds_parts (frames a ha) f).le
    (n := N * (1200 * N ^ 6)) ((sum_const _).trans_le (Nat.mul_le_mul_right _ <|
      (card_le_univ _).trans (by simpa using sizes.seeds.trans sizes.space)))).andThen
    fun _ _ => sizes.builds_product i
  refine ((Pricing.Builds.all each).le (Nat.mul_le_mul_right _ (by linarith [sizes.inputs_le]))).imp
    fun V _ known k => ?_
  simpa only [true_and, linearMap_memory] using (known k.1).mem fun parts => 𝟙[∑ a, parts a = k.2]

/-- **Proposition 17.1.** An instance with `2 ^ T` shares gives one with `T + 2` shares. -/
theorem has : K.Has (T + 2) 1 (N ^ 19) := by
  have large : 16 ≤ N := K.long.trans sizes.space
  have seeds : T + 2 ≤ N := sizes.seeds.trans sizes.space
  have square : N * N < N ^ 3 := by rw [← pow_two]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have cube : N ≤ N ^ 3 := Nat.le_self_pow (by omega) N
  have wires : Fintype.card (manySeeds ρ).Wire ≤ N ^ 3 := by
    refine Fintype.card_option.trans_le (lt_of_le_of_lt ?_ square)
    rw [Fintype.card_prod, Fintype.card_coe]
    simpa using Nat.mul_le_mul ((Nat.choose_le_two_pow (T + 2) 2).trans sizes.subsets) sizes.inputs_le
  refine (has_of_parties sizes.fits sizes.buildsFrame wires (by simpa using seeds.trans cube)
    (by simpa using (Nat.mul_le_mul seeds sizes.space).trans square.le) (sizes.size.trans cube)
    (sizes.space.trans cube) (sizes.time.trans cube) sizes.outputs).mono (Fintype.card_fin _).le ?_
  calc _ ≤ N * _ := Nat.mul_le_mul_right _ ((Fintype.card_fin _).trans_le seeds)
    _ = 1200 * N ^ 9 + 3 * N ^ 4 + 1024 * N ^ 16 := by ring
    _ ≤ 1200 * N ^ 16 + 3 * N ^ 16 + 1024 * N ^ 16 := by gcongr <;> omega
    _ ≤ 16 ^ 3 * N ^ 16 := by omega
    _ ≤ N ^ 3 * N ^ 16 := by gcongr
    _ = _ := by ring

end LogarithmicSizes
end Kit
end LpnToLwe
