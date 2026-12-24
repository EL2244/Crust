import ShannonKEM.Quantum.Simulation.Changes
import ShannonKEM.Quantum.Simulation.Decapsulation
import ShannonKEM.Quantum.Simulation.FrozenValues
import ShannonKEM.Quantum.Simulation.HashQuery
/-!
# The table, with the instance in its rows

A run answers a hash query from the entry at the query's address (`HashQuery.lean`). The entries for the
rows depend on the input of the test, and all others are constants.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params HashQuery
variable {Ω Y : Type} {L : QuantumLevel} {S n u c : ℕ} {R : Ω → RandomFunction} {K : Set (Item Ω)}

abbrev Address : Type := Bits (Fin 43)

/-- An address names a group of 128 entries, and a place in that group. -/
def groupAndPlace : Fin 36 ⊕ Fin 7 ≃ Fin 43 := (Equiv.sumComm _ _).trans (finSumFinEquiv (m := 7) (n := 36))

/-- Compute the entries of a table, and keep them both on wires and in a memory. -/
theorem Prepares.entries [Fintype Y] {K₀} (h : Prepares R K₀ c K) {T : Ω → Address → Bits Y}
    (known : ∀ a, Known R K (2 ^ 33) (T · a)) {D : Finset Address} (support : ∀ ω, ∀ a ∉ D, T ω a = 0)
    (small : D.card ≤ 2 ^ 26 ∧ Fintype.card Y ≤ 1500) :
    ∃ K', K ⊆ K' ∧ (∀ a, bitsOf (T · a) ⊆ K') ∧ tableOf T ∈ K' ∧ Prepares R K₀ (c + 2 ^ 60) K' := by
  have count : Fintype.card {a // a ∈ D} ≤ 2 ^ 26 := (Fintype.card_coe D).trans_le small.1
  obtain ⟨K₁, sub₁, all, h⟩ := h.bits (u := fun ω (p : Address × Y) => T ω p.1 p.2) <|
    ((Known.family fun a : {a // a ∈ D} => known a).append (.const fun _ : Unit => 0)).select
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _) fun p =>
      if member : p.1 ∈ D then ⟨inl (⟨_, member⟩, p.2), fun _ => rfl⟩
      else ⟨inr (), fun ω => (congrFun (support ω _ member) p.2).symm⟩
  have wires (a) : bitsOf (T · a) ⊆ K₁ := bitsOf_subset.2 fun o => all ⟨(a, o), rfl⟩
  obtain ⟨K₂, sub₂, memory, h⟩ := h.table T (fun (a : {a // a ∈ D}) _ => a.1)
    (fun _ => (Known.const _).append (.given (wires _)))
    fun ω a other => support ω a fun member => other ⟨a, member⟩ rfl
  exact ⟨K₂, fun _ hi => sub₂ (sub₁ hi), fun a _ hi => sub₂ (wires a hi), memory,
    h.le ((Nat.add_le_add_left (Nat.mul_le_mul count (by count_positions : _ ≤ 2000)) _).trans (by omega))⟩

/-- The constants of a solver, with the table that `exists_table` makes of them. -/
structure Advice (L : QuantumLevel) (S : ℕ) where
  seed : Seed
  ζ : Seed
  points : Fin S → L.params.Point
  /-- The point whose stream and masks are stored. -/
  x₀ : L.params.Point
  H₀ : L.params.Hash
  focus : Focus S
  address : Bits L.params.HashInput → Address
  table : Address → Bits Entry
  isTable : IsTable seed points x₀ H₀ focus address table
  chain : 0 < L.params.κ ∧ L.params.κ ≤ 2 ^ 13

namespace Advice
variable (C : Advice L S) {p : Bits L.params.HashInput → Prop} {Δ : Changes L.params}

/-- The whole answer to the query is in the table. -/
abbrev Has (q : Bits L.params.HashInput) : Prop := IsBlock C.seed C.x₀ C.H₀ q

/-- The table `old`, with the entry `new q` for each query `q` that satisfies `p`. -/
def override (p : Bits L.params.HashInput → Prop) (new : Bits L.params.HashInput → Y) (old : Address → Y)
    (a : Address) : Y := if h : ∃ q, p q ∧ C.address q = a then new h.choose else old a

theorem override_address (blocks : ∀ q, p q → C.Has q) (new old q) :
    C.override (Y := Y) p new old (C.address q) = if p q then new q else old (C.address q) := by
  have unique {q₀} (h : p q₀ ∧ C.address q₀ = C.address q) : q₀ = q :=
    (C.isTable.unique (blocks _ h.1) h.2.symm).symm
  by_cases hq : p q
  · have found : ∃ q₀, p q₀ ∧ C.address q₀ = C.address q := ⟨q, hq, rfl⟩
    rw [override, dite_eq_left found, ite_eq_left hq, unique found.choose_spec]
  · rw [override, dite_eq_right fun ⟨_, h⟩ => hq (unique h ▸ h.1), ite_eq_right hq]

theorem override_other {a : Address} (other : ∀ q, p q → C.address q ≠ a) (new old) :
    C.override (Y := Y) p new old a = old a := dite_eq_right fun ⟨q, h⟩ => other q h.1 h.2

theorem known_override {new : Ω → _ → Bits Y} {old : Ω → _ → Bits Y}
    (hnew : ∀ q, p q → Known R K c (new · q)) (hold : ∀ a, Known R K c (old · a)) (a) :
    Known R K c fun ω => C.override p (new ω) (old ω) a := by
  by_cases found : ∃ q, p q ∧ C.address q = a
  · simpa only [override, dite_eq_left found] using hnew _ found.choose_spec.1
  · simpa only [override, dite_eq_right found] using hold a

/-- The table after the changes `Δ` to the rows. -/
def entry (Δ : Changes L.params) : Address → Bits Entry :=
  C.override (IsRowInput C.seed) (fun q => blockEntry (C.H₀ q + addToRows 0 C.seed Δ q)) C.table

theorem known_entry {Δ : Ω → Changes L.params} (known : ∀ i r, KnownBit R K (2 ^ 20) (Δ · i r)) (a) :
    Known R K (2 ^ 31) fun ω => C.entry (Δ ω) a := by
  refine C.known_override (new := fun ω q => blockEntry (C.H₀ q + addToRows 0 C.seed (Δ ω) q))
    (old := fun _ => C.table) (fun q _ => ?_) (fun _ => (Known.const _).le (by omega)) a
  have change : Known R K (1088 * 2 ^ 20) fun ω => addToRows 0 C.seed (Δ ω) q :=
    .bitwise (Fintype.card_fin _).le fun o => by
      obtain zero | ⟨-, -, r, bit⟩ := addToRows_bit C.seed q o
      · exact (Known.const fun _ => 0).congr (by omega) fun _ _ => (zero _).symm
      · exact Known.congr (known _ r) le_rfl fun _ _ => (bit _).symm
  exact (((Known.const (C.H₀ q)).add change).append (.const (blockEntry 0 ∘ inr))).le (by count_positions)

/-! ## The answers are right -/

variable (split : Fin u ⊕ Fin L.params.m ≃ Fin 1088) (hash final : L.params.Hash) (pads : Pads L.params u)

/-- The stage of a run with the public key `seed ⧺ y`, which adds `Δ` to the rows. -/
def stage (y : Bits (Fin L.params.ℓA × Fin L.params.k)) (Δ : Changes L.params) : L.params.Stage S :=
  simulatedStage
    (addToRows (changeTags split C.seed (freeze C.seed C.points C.x₀ C.H₀ hash) pads) C.seed Δ)
    (C.seed ⧺ y) C.ζ C.points

/-- The answer of a run to a query, given an entry. -/
abbrev reply := answer split C.seed C.points C.focus hash final pads

theorem reply_entry (confined : Confined Δ) (q) : C.reply split hash final pads q (C.entry Δ (C.address q)) =
    C.reply split hash final pads q (C.table (C.address q)) + (addToRows 0 C.seed Δ q ⧺ 0) := by
  rw [entry, C.override_address fun _ => Or.inl]
  split_ifs with row
  · have parts (v) := answer_blockEntry split C.seed C.points C.focus hash final pads row.1.1 v 0
    rw [C.isTable.stored (.inl row), reply, parts, parts (C.H₀ q)]
    funext o
    cases o <;> simp only [Pi.add_apply, elim_inl, elim_inr, Pi.zero_apply, add_zero]
  · rw [confined.no_change row]
    funext o
    cases o <;> simp only [Pi.add_apply, elim_inl, elim_inr, Pi.zero_apply, add_zero]

/-- **The reply from the changed table is the hash oracle of the stage**, with its flags. -/
theorem reply_eq (X : L.params.Implementation) (y) (confined : Confined Δ) (q) :
    C.reply split hash final pads q (C.entry Δ (C.address q)) =
      (if useOf q = 20 then final q else (C.stage split hash pads y Δ).hash q) ⧺
        fun i => truth ((C.stage split hash pads y Δ).flags X C.focus i .hash q) := by
  have salt (H : L.params.Hash) (pk x) : saltOf (encrypt H pk x) = x ∘ inl := rfl
  rw [C.reply_entry _ _ _ _ confined, reply, C.isTable.correct X (st := C.stage split hash pads y Δ)
    (fun s => by simp only [stage, simulatedStage]; rw [preKey_frozen C.chain, preKey, Sum.elim_comp_inl])
    fun s => by simp only [stage, simulatedStage, salt]]
  funext o
  cases o <;> simp only [Pi.add_apply, elim_inl, elim_inr, Pi.zero_apply, add_zero]
  split_ifs with use
  · rw [addToRows_of_use _ _ _ (by omega), Pi.zero_apply, Pi.zero_apply, add_zero]
  · simp only [stage, simulatedStage]
    rw [addToRows_eq (changeTags _ _ _ _), Pi.add_apply]

/-! ## The size of the table -/

/-- The rows fill `128 n` groups, and the stream and the masks another 1024. -/
theorem exists_groups (fits : Fits L n) : ∃ groups : Finset (Bits (Fin 36)), groups.card ≤ (n + 8) * 128 ∧
    ∀ q, C.Has q → (fun i => C.address q (groupAndPlace (inl i))) ∈ groups := by
  obtain ⟨sizes, -, room⟩ := fits
  obtain ⟨code, coded⟩ : ∃ code : ℕ → ℕ → ℕ → ℕ, ∀ use b g, code use b g = 2 ^ 27 * use + 2 ^ 12 * b + g :=
    ⟨_, fun _ _ _ => rfl⟩
  let number : Fin ((L.params.k + L.params.slots + 127) / 128) ×
      Fin ((L.params.k + L.params.ℓA + 1087) / 1088) ⊕ Fin 512 × Fin 2 → ℕ :=
    (fun p => code 1 p.2 p.1) ⧺ fun p => code (2 + 3 * p.2.1) 0 p.1
  refine ⟨Finset.univ.image fun g => HashQuery.digits (number g), Finset.card_image_le.trans (by
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega),
    fun q has => ?_⟩
  suffices ∃ g, number g = blockAddress q / 2 ^ 7 from
    Finset.mem_image.2 (this.imp fun g same => ⟨Finset.mem_univ _, funext fun i => by
      rw [same, C.isTable.block has, HashQuery.digits, Nat.testBit_div_two_pow, Nat.add_comm]; rfl⟩)
  rcases has with ⟨⟨use, -⟩, row, block⟩ | ⟨b, small, ⟨-, rfl⟩ | rfl⟩
  · refine ⟨inl (⟨blockOf q % 2 ^ 32 / 128, by omega⟩, ⟨blockOf q / 2 ^ 32, by omega⟩), ?_⟩
    simp only [number, elim_inl]
    rw [coded, blockAddress, use]
    omega
  on_goal 1 => refine ⟨inr (⟨b / 128, by omega⟩, 1), ?_⟩
  on_goal 2 => refine ⟨inr (⟨b / 128, by omega⟩, 0), ?_⟩
  all_goals
    simp only [number, elim_inr, coinsInput, masksInput, Fin.val_zero, Fin.val_one]
    rw [coded, blockAddress, useOf_hashInput, blockOf_hashInput (by decide) (by omega)]
    omega

theorem exists_support (fits : Fits L n) : ∃ D : Finset Address, D.card ≤ (n + 8) * 16384 + 2 * S ∧
    ∀ a ∉ D, (∀ q, C.Has q → C.address q ≠ a) ∧ ∀ Δ, C.entry Δ a = 0 := by
  obtain ⟨groups, room, member⟩ := C.exists_groups fits
  obtain ⟨dictionary, support⟩ := C.isTable.support
  let used : {u // u ∈ groups} × Bits (Fin 7) ⊕ Fin S ⊕ Fin S → Address :=
    (fun p i => (p.1.1 ⧺ p.2) (groupAndPlace.symm i)) ⧺ dictionary
  refine ⟨Finset.univ.image used, Finset.card_image_le.trans ?_, fun a unused => ?_⟩
  · rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_coe,
      ZMod.card]
    count_positions
  replace unused (e) : used e ≠ a := fun same => unused (Finset.mem_image.2 ⟨e, Finset.mem_univ _, same⟩)
  have other (q) (has : C.Has q) : C.address q ≠ a := fun same =>
    unused (inl (⟨_, member q has⟩, fun i => a (groupAndPlace (inr i)))) (funext fun i => by
      obtain ⟨j | j, rfl⟩ := groupAndPlace.surjective i <;>
        simp only [used, elim_inl, elim_inr, Equiv.symm_apply_apply, same])
  refine ⟨other, fun Δ => (C.override_other (fun q row => other q (.inl row)) ..).trans ?_⟩
  exact by_contra fun nonzero => (support a nonzero).elim (fun ⟨q, h⟩ => other q h.1 h.2)
    fun ⟨i, same⟩ => unused (inr i) same

end Advice
end ShannonKEM.KEM.Simulation
