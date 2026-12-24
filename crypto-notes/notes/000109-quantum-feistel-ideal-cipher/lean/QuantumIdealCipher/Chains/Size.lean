import QuantumIdealCipher.Chains.Fresh
import QuantumIdealCipher.Chains.Counting
import QuantumIdealCipher.Chains.Waves

/-! # The size of a closure

Every table that the simulator or the analysis uses lies in the closure of a real table, and a query adds at most `r`
entries to the real table. For a Feistel network the closure has linear size, by the count in `Counting`. For
Even–Mansour it has cubic size, by the count in `Waves`. This is why the two theorems have different exponents. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K K' : Submodule F2 V}
  {s t : ℕ}

/-- The number of cells that suffices for the closure of `t` entries. The exponent is 1 for a Feistel network and 3 for
Even–Mansour. -/
def Network.capacity (net : Network) (t : ℕ) : ℕ := (net.r + 2) ^ 2 * t ^ (5 - 2 * net.d)

/-- While the attacker knows `K`, the closure of the real table has at most `s` entries and at most `s` complete
cycles. -/
structure FitsIn (F : Oracle net.roundShape V) (K : Submodule F2 V) (s : ℕ) : Prop where
  generic : Generic F
  fg : K.FG
  rounds : (generated F (F.held K)).ncard ≤ s
  cycles : (cycles F (generated F (F.held K))).ncard ≤ s

namespace FitsIn

theorem finite (h : FitsIn F K s) : (generated F (F.held K)).Finite := h.generic.generated_finite h.fg

theorem mono (h : FitsIn F K' s) (le : K ≤ K') : FitsIn F K s :=
  have sub : generated F (F.held K) ⊆ generated F (F.held K') := generated_mono (Oracle.held_mono le)
  { generic := h.generic
    fg := h.fg.of_le le
    rounds := (Set.ncard_le_ncard sub h.finite).trans h.rounds
    cycles := (Set.ncard_le_ncard (cycles_mono sub) (cycles_finite h.finite)).trans h.cycles }

theorem of_le (h : FitsIn F K t) (le : t ≤ s) : FitsIn F K s := ⟨h.generic, h.fg, h.rounds.trans le, h.cycles.trans le⟩

/-! Then the tables of both worlds fit too. -/

theorem held (h : FitsIn F K s) : (F.held K).ncard ≤ s := (Set.ncard_le_ncard subset_generated h.finite).trans h.rounds

theorem ideal_cycles (h : FitsIn F K s) : (QuantumIdealCipher.cycles F (ideal F K)).ncard ≤ s :=
  (Set.ncard_le_ncard (cycles_mono (h.generic.ideal_subset_generated h.fg)) (cycles_finite h.finite)).trans h.cycles

protected theorem ideal (h : FitsIn F K s) : (ideal F K).ncard ≤ s :=
  (Set.ncard_le_ncard (h.generic.ideal_subset_generated h.fg) h.finite).trans h.rounds

protected theorem idealCiphers (h : FitsIn F K s) : (idealCiphers F K).ncard ≤ s :=
  have finite := cycles_finite (F := F) h.finite
  (Set.ncard_le_ncard (h.generic.idealCiphers_subset h.fg) (finite.image _)).trans
    ((Set.ncard_image_le finite).trans h.cycles)

end FitsIn

/-- A query to the network adds to the real table only entries of the cycle through that query. For the real table
together with this cycle is a presentation that knows the answer. -/
theorem Generic.held_learn_cipher_subset (hF : Generic F) (hK : K.FG) (Z : Cycle F) {back : Bool}
    (known : (Z.cipher.point back).In K) :
    F.held (F.cipher.learn K (Z.cipher.point back)) ⊆ F.held K ∪ roundsOf {Z} := by
  obtain ⟨U, le, real⟩ := hF.exists_real hK
  have complete : Z ∈ cycles F (F.held K ∪ roundsOf {Z}) := fun j => .inr ⟨Z, rfl, j, rfl⟩
  have derived : Derived F U (F.held K ∪ roundsOf {Z}) := by
    rintro w (old | ⟨Y, rfl, onCycle⟩)
    · exact .inl ⟨false, (real.rounds_in w old).point false⟩
    · exact .inr ⟨Y, ⟨complete, Cycle.touches_of_cipher_point (known.mono le)⟩, onCycle⟩
  have next := real.toPresents.add (H := ∅) Set.subset_union_left
    (Set.union_subset real.rounds_mem (roundsOf_subset.2 fun Z _ => Z.round_mem)) derived fun _ he => he.elim
  refine Database.Admissible.held_subset ⟨next, fun _ he => by simp at he⟩ (fun _ he => by simp at he) ?_
  refine Oracle.learn_le (le_sup_of_le_left (le_sup_of_le_left le)) ?_
  rw [Oracle.entryAt_point Z.cipher_mem]
  exact (Cycle.in_of_rounds fun j => next.rounds_in _ (complete j)).cipher

/-- So it adds at most `r` entries. -/
theorem Generic.ncard_held_learn_cipher (hF : Generic F) (hK : K.FG) {z : Point net.cipherShape V} (hz : z.In K) :
    (F.held (F.cipher.learn K z)).ncard ≤ (F.held K).ncard + net.r := by
  obtain ⟨Z, point⟩ := Cycle.exists_cipher_point F z
  have finite := (hF.held_finite hK).union (roundsOf_finite (Set.finite_singleton Z))
  rw [← point] at hz ⊢
  calc _ ≤ (F.held K ∪ roundsOf {Z}).ncard := Set.ncard_le_ncard (hF.held_learn_cipher_subset hK Z hz) finite
    _ ≤ (F.held K).ncard + (roundsOf {Z}).ncard := Set.ncard_union_le _ _
    _ ≤ (F.held K).ncard + net.r := by simpa using ncard_roundsOf_le (Set.finite_singleton Z)

/-- **Lemmas 11.15 (b) and A.1**, with other constants. The closure of a good table has linear size for a Feistel
network, and cubic size for Even–Mansour. -/
theorem Generic.fitsIn (hF : Generic F) (hK : K.FG) (good : Good (F.held K')) (size : (F.held K).ncard ≤ t) :
    FitsIn F K (net.capacity t) := by
  have finite := hF.generated_finite hK
  have power : t ≤ t ^ (5 - 2 * net.d) := Nat.le_self_pow (by have := net.bounds; omega) t
  have fewCycles : (cycles F (generated F (F.held K))).ncard ≤ (net.r + 1) * t ^ (5 - 2 * net.d) := by
    rcases net.d_eq with d | d
    · obtain ⟨U, -, real⟩ := hF.exists_real hK
      simpa only [d] using real.ncard_cycles_le_cube rfl d size
    · have closureGood := good.of_held (generated_subset_entries Oracle.held_subset_entries) finite
      calc _ ≤ t := (closureGood.ncard_cycles_le d finite).trans size
        _ ≤ _ := power.trans (Nat.le_mul_of_pos_left _ net.r.succ_pos)
  have fewRounds := (ncard_generated_le_cycles finite (Nat.sub_le _ _)).trans
    (Nat.add_le_add (size.trans power) (Nat.mul_le_mul_left net.r fewCycles))
  have expand (T : ℕ) : (net.r + 2) ^ 2 * T = T + net.r * ((net.r + 1) * T) + 3 * ((net.r + 1) * T) := by ring
  rw [Network.capacity, expand]
  exact ⟨hF, hK, by omega, by omega⟩

end QuantumIdealCipher
