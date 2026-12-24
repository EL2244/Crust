import QuantumIdealCipher.Chains.Stripping
import QuantumIdealCipher.Chains.Closure

/-! # The two least presentations

This is Lemma 11.9. For each span `K` of known words, the real world keeps the least presentation without cipher
entries, and the ideal world the least closed one. To find the second, strip any closed presentation and complete the
long chains that remain. What was left after stripping lies in every closed presentation, and so do the completions.

The last section says how the simulator's table changes when the attacker learns an answer. -/

noncomputable section
namespace QuantumIdealCipher
open Database
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K K' : Submodule F2 V}
  {A I : Database net V}

theorem ideal_mono (le : K ≤ K') : ideal F K ⊆ ideal F K' := fun _ h A closed hK => h A closed (le.trans hK)

theorem saturated_ideal : Saturated F (ideal F K) :=
  fun Z window j A closed hK => closed.saturated Z (window.mono fun _ h => h A closed hK) j

/-- The simulator keeps an entry whose point and answer the attacker knows. -/
theorem entryAt_mem_ideal {z : Point net.roundShape V} (hz : z.In K) : F.entryAt z ∈ ideal F (F.learn K z) :=
  fun _ closed le => closed.mem_rounds (F.entryAt_mem z) ((Oracle.entryAt_in_learn hz).mono le)

theorem Database.Closed.ideal_subset (h : A.Closed F) (le : K ≤ A.space) : ideal F K ⊆ A.rounds := fun _ hw => hw A h le

theorem Database.Closed.idealCiphers_subset (h : A.Closed F) (le : K ≤ A.space) : idealCiphers F K ⊆ A.ciphers :=
  h.held_subset_ciphers (sup_le le (spanOf_le.2 fun w hw => h.rounds_in w (h.ideal_subset le hw)))

/-- The two tables of the ideal world, with the words that the attacker knows. The paper calls it `S`. -/
@[reducible] def idealDatabase (F : Oracle net.roundShape V) (K : Submodule F2 V) : Database net V :=
  ⟨K, ideal F K, idealCiphers F K⟩

/-! ## The ideal database is the closure of a normal form -/

namespace Database.NormalForm

theorem ideal_eq (h : I.NormalForm F K) : ideal F K = generated F I.rounds := by
  refine Set.Subset.antisymm (h.growsTo.closed_closure.ideal_subset (le_closure_space h.known)) ?_
  refine generated_subset (fun w hw A closed le => ?_) saturated_ideal
  exact (h.stripped.sub_closed (h.finiteIn K) closed le).rounds hw

/-- The closure has no useless entry, since it adds only complete cycles. -/
theorem noUseless_closure (h : I.NormalForm F K) : ((I.closure F I.rounds).withSpace K).NoUseless := by
  have complete {Z} (hZ : Z ∈ cycles F (generated F I.rounds)) : (I.closure F I.rounds).Complete Z :=
    ⟨hZ, .inr ⟨Z, hZ, rfl⟩⟩
  have rounds : I.rounds ⊆ (I.closure F I.rounds).rounds := subset_generated
  have ciphers : I.ciphers ⊆ (I.closure F I.rounds).ciphers := Set.subset_union_left
  refine ⟨fun w hw useless => ?_, fun e he useless => ?_⟩
  · obtain old | ⟨Z, hZ, j, rfl⟩ := generated_subset_union hw
    · exact h.stripped.rounds w old (useless.mono (sup_le_sup_left (spanOf_mono ciphers) _) rounds)
    · exact (complete hZ).not_useless_round j useless
  · obtain old | ⟨Z, hZ, rfl⟩ := he
    · exact h.stripped.ciphers e old (useless.mono (sup_le_sup_left (spanOf_mono rounds) _) ciphers)
    · exact (complete hZ).not_useless_cipher useless

/-- So a compressed oracle for the cipher holds all its cipher entries. -/
theorem idealCiphers_eq (h : I.NormalForm F K) :
    idealCiphers F K = I.ciphers ∪ (·.cipher) '' cycles F (generated F I.rounds) := by
  have closed := h.growsTo.closed_closure
  refine Set.Subset.antisymm (closed.idealCiphers_subset (le_closure_space h.known)) ?_
  rw [idealCiphers, h.ideal_eq]
  exact Oracle.subset_held closed.ciphers_mem (closed.finiteIn K).ciphers h.noUseless_closure.ciphers

end Database.NormalForm

namespace Generic

/-! ## Lemma 11.9 -/

theorem exists_closed (hF : Generic F) (hK : K.FG) : ∃ A : Database net V, A.Closed F ∧ A.Real F ∧ K ≤ A.space := by
  obtain ⟨A, presents, noCiphers⟩ := hF
  have admissible : A.Admissible F := ⟨presents, fun _ mem => (noCiphers ▸ mem : _ ∈ (∅ : Set _)).elim⟩
  exact admissible.descend (P := fun _ => ∃ A : Database net V, A.Closed F ∧ A.Real F ∧ K ≤ A.space) hK
    (fun B hB le => ⟨_, hB.closed_extend, real_extend, le.trans le_reach⟩) fun _ _ => id

/-- The real table is a presentation. -/
theorem exists_real (hF : Generic F) (hK : K.FG) : ∃ U, K ≤ U ∧ (Database.mk U (F.held K) ∅).Admissible F := by
  obtain ⟨A, closed, real, le⟩ := hF.exists_closed hK
  obtain ⟨U, D, le, presents, reduced⟩ := (closed.drop_ciphers real).exists_reduced le
  have admissible : (Database.mk U D ∅).Admissible F := ⟨presents, fun _ mem => mem.elim⟩
  have held : F.held K = D := Set.Subset.antisymm (admissible.held_subset (fun _ mem => mem.elim) le)
    (Oracle.subset_held presents.rounds_mem (presents.finiteIn K).rounds reduced)
  exact ⟨U, le, held ▸ admissible⟩

theorem exists_normalForm (hF : Generic F) (hK : K.FG) : ∃ I : Database net V, I.NormalForm F K := by
  obtain ⟨A, closed, -, le⟩ := hF.exists_closed hK
  exact closed.exists_normalForm le

/-- The ideal database is a closed presentation. -/
theorem exists_ideal (hF : Generic F) (hK : K.FG) :
    ∃ U, K ≤ U ∧ (Database.mk U (ideal F K) (idealCiphers F K)).Closed F := by
  obtain ⟨I, normal⟩ := hF.exists_normalForm hK
  rw [normal.ideal_eq, normal.idealCiphers_eq]
  exact ⟨(I.closure F I.rounds).space, le_closure_space normal.known, normal.growsTo.closed_closure⟩

/-- It has no useless entry. -/
theorem noUseless_ideal (hF : Generic F) (hK : K.FG) : (idealDatabase F K).NoUseless := by
  obtain ⟨I, normal⟩ := hF.exists_normalForm hK
  rw [idealDatabase, normal.ideal_eq, normal.idealCiphers_eq]
  exact normal.noUseless_closure

theorem ideal_subset_entries (hF : Generic F) (hK : K.FG) : ideal F K ⊆ F.entries := by
  obtain ⟨U, -, closed⟩ := hF.exists_ideal hK
  exact closed.rounds_mem

/-- It lies in the closure of the real table. -/
theorem ideal_subset_generated (hF : Generic F) (hK : K.FG) : ideal F K ⊆ generated F (F.held K) := by
  obtain ⟨U, le, real⟩ := hF.exists_real hK
  exact real.growsTo.closed_closure.ideal_subset (le_closure_space le)

theorem idealCiphers_subset (hF : Generic F) (hK : K.FG) :
    idealCiphers F K ⊆ (·.cipher) '' cycles F (generated F (F.held K)) := by
  obtain ⟨U, le, real⟩ := hF.exists_real hK
  exact fun e he => (real.growsTo.closed_closure.idealCiphers_subset (le_closure_space le) he).resolve_left id

/-- **Lemma 11.9 (c).** The two worlds have the same strong closure. Completing also the chains through the cipher in
the ideal database gives the closure of the real table. -/
theorem strong_closure (hF : Generic F) (hK : K.FG) :
    generated F (ideal F K ∪ roundsOf {Z : Cycle F | Z.cipher ∈ idealCiphers F K}) = generated F (F.held K) := by
  refine Set.Subset.antisymm (generated_subset ?_ saturated_generated) (generated_subset ?_ saturated_generated)
  · refine Set.union_subset (hF.ideal_subset_generated hK) (roundsOf_subset.2 fun Z hZ => ?_)
    obtain ⟨Z', complete, same⟩ := hF.idealCiphers_subset hK hZ
    exact Cycle.eq_of_cipher same ▸ complete
  · -- In the strong closure every cipher entry is on a complete cycle, so it contains the real table.
    obtain ⟨U, le, closed⟩ := hF.exists_ideal hK
    have grows := closed.growsTo.union (𝒵 := {Z | Z.cipher ∈ idealCiphers F K}) fun _ => closed.anchors_of_cipher
    refine grows.closed_closure.held_subset ?_ (le_closure_space le)
    rintro Z (old | ⟨Z', complete, same⟩)
    · exact fun j => subset_generated (.inr ⟨Z, old, j, rfl⟩)
    · exact Cycle.eq_of_cipher same ▸ complete

/-! ## All the tables are finite -/

theorem generated_finite (hF : Generic F) (hK : K.FG) : (generated F (F.held K)).Finite := by
  obtain ⟨U, -, real⟩ := hF.exists_real hK
  exact real.growsTo.generated.finite

theorem held_finite (hF : Generic F) (hK : K.FG) : (F.held K).Finite := (hF.generated_finite hK).subset subset_generated

theorem ideal_finite (hF : Generic F) (hK : K.FG) : (ideal F K).Finite :=
  (hF.generated_finite hK).subset (hF.ideal_subset_generated hK)

theorem cipher_held_finite (hF : Generic F) (hK : K.FG) : (F.cipher.held K).Finite := by
  obtain ⟨A, closed, -, le⟩ := hF.exists_closed hK
  exact (closed.finiteIn K).ciphers.subset (closed.held_subset_ciphers le)

/-! ## The effect of a query -/

/-- In place of Lemma 11.9 (b), for a round point. Learning the answer at a round point adds its entry to the
simulator's table, and completes the long chains. -/
theorem ideal_learn (hF : Generic F) (hK : K.FG) {z : Point net.roundShape V} (hz : z.In K) :
    ideal F (F.learn K z) = generated F (insert (F.entryAt z) (ideal F K)) := by
  obtain ⟨U, le, closed⟩ := hF.exists_ideal hK
  have next := (closed.growsTo.insert (hz.mono le)).closed_closure
  refine Set.Subset.antisymm (next.ideal_subset ?_) ?_
  · exact Oracle.learn_le (le_closure_space le) (next.rounds_in _ (subset_generated (.inl rfl)))
  · exact generated_subset (Set.insert_subset (entryAt_mem_ideal hz) (ideal_mono Oracle.le_learn)) saturated_ideal

/-- Learning the answer at a cipher point leaves the simulator's table as it is. So the simulator need not see the
attacker's queries to the cipher. -/
theorem ideal_learn_cipher (hF : Generic F) (hK : K.FG) {z : Point net.cipherShape V} (hz : z.In K) :
    ideal F (F.cipher.learn K z) = ideal F K := by
  obtain ⟨U, le, closed⟩ := hF.exists_ideal hK
  have asked : Asked F (U ⊔ spanOf (ideal F K)) {F.cipher.entryAt z} := by
    rintro _ rfl
    exact ⟨F.cipher.entryAt_mem z, z.back, (F.cipher.entryAt_matches z).symm ▸ hz.mono (le.trans le_sup_left)⟩
  have next := closed.growsTo.admissible_add closed.saturated asked
  have stillClosed := Closed.mk next closed.saturated fun Z hZ => .inl (closed.cipher Z hZ)
  refine Set.Subset.antisymm (stillClosed.ideal_subset ?_) (ideal_mono Oracle.le_learn)
  exact Oracle.learn_le (le_sup_of_le_left (le_sup_of_le_left le)) (next.ciphers_in _ (.inr rfl))

end Generic
end QuantumIdealCipher
