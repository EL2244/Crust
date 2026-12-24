import RamLinearTime.Certificate.Counting

/-!
# One XOR serves many receivers

Labels are strings of `k` letters, and every packet belongs to a message `r → s`, named by the labels of its writer and its reader. The
test for `s` reruns the writers whose label shares a letter with `s`, so it lacks only the messages `r → s` in which `r` and `s` differ
everywhere. Swap letters between `r` and `s` in all `2 ^ k` ways, and XOR the resulting messages. Every swap puts a letter of `s` into
the writer's label, so the test knows all the terms but the one that it wants. The same XOR serves `2 ^ k` tests (Sections 2.1 and 5.3).
-/

namespace RamLinearTime.Certificate

open Finset

variable {Γ : Type} {k : ℕ}

/-- Two labels have the same letter in some position. -/
abbrev Share (r s : Fin k → Γ) : Prop := ∃ i, r i = s i

/-- A message is named by the label of its writers and the label of its readers. -/
abbrev Message (Γ : Type) (k : ℕ) := (Fin k → Γ) × (Fin k → Γ)

namespace Message

/-- Exchange the letters of the two labels in the positions `T`. -/
def exchange (T : Fin k → Bool) (μ : Message Γ k) : Message Γ k :=
  (fun i => bif T i then μ.2 i else μ.1 i, fun i => bif T i then μ.1 i else μ.2 i)

theorem exchange_exchange (T U : Fin k → Bool) (μ : Message Γ k) :
    exchange T (exchange U μ) = exchange (fun i => T i ^^ U i) μ := by
  ext i <;> simp only [exchange] <;> cases T i <;> cases U i <;> rfl

variable [DecidableEq Γ] {μ ν : Message Γ k}

/-- All the results of exchanging letters. -/
def orbit (μ : Message Γ k) : Finset (Message Γ k) := univ.image (exchange · μ)

theorem mem_orbit : ν ∈ orbit μ ↔ ∃ T, exchange T μ = ν := by simp [orbit]

theorem mem_orbit_self (μ : Message Γ k) : μ ∈ orbit μ := mem_orbit.2 ⟨fun _ => false, rfl⟩

theorem orbit_eq (h : ν ∈ orbit μ) : orbit ν = orbit μ := by
  obtain ⟨U, rfl⟩ := mem_orbit.1 h
  ext ρ
  simp only [mem_orbit, exchange_exchange]
  exact ⟨fun ⟨_, eq⟩ => ⟨_, eq⟩, fun ⟨T, eq⟩ => ⟨fun i => T i ^^ U i, by simpa using eq⟩⟩

/-- **The other messages of an orbit are leftovers.** -/
theorem share_of_mem_orbit (h : ν ∈ orbit μ) (ne : ν ≠ μ) : Share ν.1 μ.2 := by
  obtain ⟨T, rfl⟩ := mem_orbit.1 h
  obtain ⟨i, swapped⟩ : ∃ i, T i = true := by
    by_contra! none
    exact ne (by simp [exchange, none])
  exact ⟨i, by simp [exchange, swapped]⟩

theorem card_orbit (opposite : ¬ Share μ.1 μ.2) : #(orbit μ) = 2 ^ k := by
  rw [orbit, card_image_of_injective _ fun T U eq => funext fun i => ?_]
  · simp
  have : (bif T i then μ.2 i else μ.1 i) = bif U i then μ.2 i else μ.1 i := congrFun (congrArg Prod.fst eq) i
  have : μ.1 i ≠ μ.2 i := fun eq => opposite ⟨i, eq⟩
  grind

end Message

open Message

variable [DecidableEq Γ] [Fintype Γ]

/-- The orbits of the messages whose two labels differ everywhere. -/
def orbits (Γ : Type) [DecidableEq Γ] [Fintype Γ] (k : ℕ) : Finset (Finset (Message Γ k)) :=
  (univ.filter fun μ : Message Γ k => ¬ Share μ.1 μ.2).image orbit

theorem card_of_mem_orbits {Ω : Finset (Message Γ k)} (h : Ω ∈ orbits Γ k) : #Ω = 2 ^ k := by
  obtain ⟨μ, opposite, rfl⟩ := mem_image.1 h
  exact card_orbit (mem_filter.1 opposite).2

/-- The orbits are disjoint. -/
theorem sum_orbits_le (F : Message Γ k → ℕ) : ∑ Ω ∈ orbits Γ k, ∑ μ ∈ Ω, F μ ≤ ∑ μ, F μ := by
  refine (sum_biUnion (t := id) fun Ω h Ω' h' ne => ?_).ge.trans (sum_le_sum_of_subset (subset_univ _))
  obtain ⟨μ, -, rfl⟩ := mem_image.1 (mem_coe.1 h)
  obtain ⟨μ', -, rfl⟩ := mem_image.1 (mem_coe.1 h')
  exact disjoint_left.2 fun ν mem mem' => ne ((orbit_eq mem).symm.trans (orbit_eq mem'))

theorem card_orbits_le : #(orbits Γ k) * 2 ^ k ≤ Fintype.card (Fin k → Γ) ^ 2 :=
  calc #(orbits Γ k) * 2 ^ k = ∑ Ω ∈ orbits Γ k, #Ω := (sum_const_nat fun _ => card_of_mem_orbits).symm
    _ ≤ _ := by simpa [sq] using sum_orbits_le (Γ := Γ) (k := k) fun _ => 1

/-! ## The coded messages -/

variable (packets : Finset ℕ) (message : ℕ → Message Γ k)

/-- The XOR of the messages of an orbit is as long as the longest of them. -/
def codedLength (Ω : Finset (Message Γ k)) : ℕ := Ω.sup fun μ => #{e ∈ packets | message e = μ}

/-- For each orbit and each `i`, the XOR of the `i`th packets of its messages. This is equation (5.6) of the paper. -/
def codedMessages : Finset (Finset ℕ) :=
  (orbits Γ k).biUnion fun Ω => (range (codedLength packets message Ω)).image fun i =>
    {e ∈ packets | message e ∈ Ω ∧ position packets message e = i}

variable {packets message}

theorem terms_codedMessages {X : Finset ℕ} (h : X ∈ codedMessages packets message) : X ⊆ packets ∧ #X ≤ 2 ^ k := by
  obtain ⟨Ω, hΩ, h⟩ := mem_biUnion.1 h
  obtain ⟨i, -, rfl⟩ := mem_image.1 h
  refine ⟨filter_subset .., card_of_mem_orbits hΩ ▸ card_le_card_of_injOn message (fun e he => (mem_filter.1 he).2.1) ?_⟩
  intro e he f hf same
  rw [mem_coe, mem_filter] at he hf
  exact eq_of_position_eq he.1 hf.1 same (he.2.2.trans hf.2.2.symm)

/-- **Decoding** (Construction 6.1). A packet that a test lacks is a term of an XOR whose other terms the test recomputes. -/
theorem exists_codedMessage {e : ℕ} (he : e ∈ packets) (opposite : ¬ Share (message e).1 (message e).2) :
    ∃ X ∈ codedMessages packets message, e ∈ X ∧ ∀ f ∈ X, f ≠ e → Share (message f).1 (message e).2 := by
  have inside : position packets message e < codedLength packets message (orbit (message e)) :=
    (position_lt he).trans_le (le_sup (f := fun μ => #{e ∈ packets | message e = μ}) (mem_orbit_self _))
  refine ⟨_, mem_biUnion.2 ⟨orbit (message e), mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, opposite⟩),
    mem_image_of_mem _ (mem_range.2 inside)⟩, mem_filter.2 ⟨he, mem_orbit_self _, rfl⟩, fun f hf ne => ?_⟩
  obtain ⟨hf, mem, aligned⟩ := mem_filter.1 hf
  exact share_of_mem_orbit mem fun same => ne (eq_of_position_eq hf he same aligned)

/-- **The saving is exponential in `k`** if the messages are about equally long, that is, if few pairs of packets are in the same
message. -/
theorem card_codedMessages_sq :
    2 ^ k * #(codedMessages packets message) ^ 2 ≤ Fintype.card (Fin k → Γ) ^ 2 * #(collisions packets message) := by
  have total : #(codedMessages packets message) ≤ ∑ Ω ∈ orbits Γ k, codedLength packets message Ω :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le.trans (card_range _).le)
  have squares : ∑ Ω ∈ orbits Γ k, codedLength packets message Ω ^ 2 ≤ #(collisions packets message) := by
    rw [card_collisions_eq_sum_sq]
    refine le_trans (sum_le_sum fun Ω hΩ => ?_) (sum_orbits_le _)
    obtain ⟨μ, mem, longest⟩ := Ω.exists_mem_eq_sup (card_pos.1 (card_of_mem_orbits hΩ ▸ Nat.two_pow_pos k))
      fun μ => #{e ∈ packets | message e = μ}
    rw [codedLength, longest]
    exact single_le_sum (f := fun μ => #{e ∈ packets | message e = μ} ^ 2) (fun _ _ => Nat.zero_le _) mem
  calc 2 ^ k * #(codedMessages packets message) ^ 2
      ≤ 2 ^ k * (#(orbits Γ k) * ∑ Ω ∈ orbits Γ k, codedLength packets message Ω ^ 2) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left total 2).trans sq_sum_le_card_mul_sum_sq)
    _ = #(orbits Γ k) * 2 ^ k * ∑ Ω ∈ orbits Γ k, codedLength packets message Ω ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul card_orbits_le squares

end RamLinearTime.Certificate
