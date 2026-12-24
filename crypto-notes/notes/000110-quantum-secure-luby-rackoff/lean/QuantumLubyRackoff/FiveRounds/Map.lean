import QuantumLubyRackoff.FiveRounds.Spread
import QuantumLubyRackoff.FiveRounds.Reading

/-! # The map Ψ from ideal databases to triples (Section 11.1)

Ψ replaces each entry of a rigid database by its three inner values, in uniform superposition over the hidden word. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Function Shared.Quantum
variable {G : Type} [DecidableEq G] {D : Triple G}

/-! ## Adding and removing one encryption -/

/-- Writes `v i` into the cell `w i` of each inner function `i`. -/
def overwrite (w : InnerRound → G) (v : InnerRound → Option G) (D : Triple G) : Triple G :=
  fun c => if c.2 = w c.1 then v c.1 else D c

@[simp] theorem overwrite_self (w : InnerRound → G) (v : InnerRound → Option G) (i : InnerRound) :
    overwrite w v D (i, w i) = v i := ite_eq_left rfl

@[simp] theorem overwrite_overwrite (w : InnerRound → G) (v v' : InnerRound → Option G) :
    overwrite w v (overwrite w v' D) = overwrite w v D := by
  funext c
  simp +contextual [overwrite]

theorem overwrite_eq_self {w : InnerRound → G} {v : InnerRound → Option G} (h : ∀ i, D (i, w i) = v i) : overwrite w v D = D :=
  funext fun ⟨i, _⟩ => ite_eq_right_iff.2 fun same => by rw [← h, ← same]

theorem update_overwrite (w : InnerRound → G) (v : InnerRound → Option G) (i : InnerRound) (u : Option G) :
    update (overwrite w v D) (i, w i) u = overwrite w (update v i u) D := by
  funext ⟨j, a⟩
  by_cases same : j = i <;> simp +contextual [overwrite, update_apply, same]

variable [AddCommGroup G] {k : Key G} {I J : Finset (Entry G)} {b : Entry G → G} {e : Entry G} {β : G}

/-- Records the encryption `e` with the hidden word `β`. -/
abbrev record (k : Key G) (e : Entry G) (β : G) : Triple G → Triple G :=
  overwrite (input k e β) fun i => some (output k e β i)

/-- Removes it again. -/
abbrev unrecord (k : Key G) (e : Entry G) (β : G) : Triple G → Triple G := overwrite (input k e β) fun _ => none

namespace IsTriple

theorem vacant (h : IsTriple k J b D) (new : e ∉ J) (rigid : IsRigid k (insert e J)) (free : D (middle, β) = none) :
    ∀ i, D (i, input k e β i) = none
  | middle => free
  | side s => Option.eq_none_iff_forall_ne_some.2 fun v hv => by
    obtain ⟨e', he', same, -⟩ := (h.cells _ _ _).1 hv
    exact new (rigid.injOn s (mem_insert_of_mem he') (mem_insert_self e J) same ▸ he')

protected theorem insert (h : IsTriple k J b D) (new : e ∉ J) (rigid : IsRigid k (insert e J))
    (free : D (middle, β) = none) : IsTriple k (insert e J) (update b e β) (record k e β D) := by
  have old {e'} (he' : e' ∈ J) : update b e β e' = b e' := update_of_ne (ne_of_mem_of_not_mem he' new) _ _
  refine ⟨rigid, ?_, fun i w v => ?_⟩
  · rw [coe_insert]
    refine (Set.injOn_insert new).2 ⟨h.distinct.congr fun _ he' => (old he').symm, fun ⟨e', he', same⟩ => ?_⟩
    rw [old he', update_self] at same
    simp [← same, h.apply_middle he'] at free
  · have others : (∃ e' ∈ J, input k e' (update b e β e') i = w ∧ output k e' (update b e β e') i = v) ↔ D (i, w) = some v :=
      (exists_congr fun e' => and_congr_right fun he' => by rw [old he']).trans (h.cells i w v).symm
    rw [exists_mem_insert, others, update_self]
    by_cases here : w = input k e β i
    · simp [here, h.vacant new rigid free]
    · simp [overwrite, here, Ne.symm here]

protected theorem erase (h : IsTriple k I b D) (he : e ∈ I) : IsTriple k (I.erase e) b (unrecord k e (b e) D) := by
  refine ⟨Rigid.mono h.rigid (erase_subset e I), h.distinct.mono (erase_subset e I), fun i w v => ⟨fun found => ?_, ?_⟩⟩
  · obtain ⟨elsewhere, found⟩ : w ≠ input k e (b e) i ∧ D (i, w) = some v := by simpa [overwrite] using found
    obtain ⟨e', he', rfl, rfl⟩ := (h.cells i w v).1 found
    exact ⟨e', mem_erase.2 ⟨fun same => elsewhere (by rw [same]), he'⟩, rfl, rfl⟩
  · rintro ⟨e', he', rfl, rfl⟩
    obtain ⟨ne, he'⟩ := mem_erase.1 he'
    exact (ite_eq_right fun same => ne (h.injOn i he' he same)).trans (h.apply he' i)

end IsTriple

/-! ## The map -/

variable [Fintype G]

open Classical in
/-- The triples [I, b], for all choices of the hidden words. -/
def triples (k : Key G) (I : Finset (Entry G)) : Finset (Triple G) := {D | ∃ b, IsTriple k I b D}

theorem mem_triples : D ∈ triples k I ↔ ∃ b, IsTriple k I b D := by simp [triples]

/-- No triple has two readings. -/
theorem disjoint_triples : Pairwise (Disjoint on triples k) := fun _ _ ne => disjoint_left.2 fun _ h h' => by
  obtain ⟨_, h⟩ := mem_triples.1 h
  obtain ⟨_, h'⟩ := mem_triples.1 h'
  exact ne ((h.subset h').antisymm (h'.subset h))

theorem triples_empty : triples k ∅ = {Database.empty} := by
  ext D
  rw [mem_triples, mem_singleton]
  refine ⟨fun ⟨b, h⟩ => funext fun ⟨i, w⟩ => Option.eq_none_iff_forall_ne_some.2 fun v => by simp [h.cells], ?_⟩
  rintro rfl
  exact ⟨0, rigid_empty, by simp, by simp [Database.empty]⟩

/-- The hidden word of each further entry can be any word that is not yet in use. -/
theorem card_triples (rigid : IsRigid k I) : #(triples k I) = (Fintype.card G).descFactorial #I := by
  induction I using Finset.induction with
  | empty => simp [triples_empty]
  | insert e J new ih =>
    have slots {p : Σ _ : Triple G, G} : p ∈ (triples k J).sigma (fun D => (domain D middle)ᶜ) ↔
        (∃ b, IsTriple k J b p.1) ∧ p.1 (middle, p.2) = none := by rw [mem_sigma, mem_triples, mem_compl, notMem_domain]
    have bijection : #((triples k J).sigma fun D => (domain D middle)ᶜ) = #(triples k (insert e J)) := by
      refine card_bij (fun p _ => record k e p.2 p.1) (fun p hp => ?_) ?_ fun D hD => ?_
      · obtain ⟨⟨b, h⟩, free⟩ := slots.1 hp
        exact mem_triples.2 ⟨_, h.insert new rigid free⟩
      · rintro ⟨D, β⟩ hp ⟨D', β'⟩ hp' same
        obtain ⟨⟨b, h⟩, free⟩ := slots.1 hp
        obtain ⟨⟨b', h'⟩, free'⟩ := slots.1 hp'
        obtain rfl : β = β' := by simpa [overwrite, input, output] using congrFun same (side false, word k false e)
        simpa [overwrite_eq_self (h.vacant new rigid free), overwrite_eq_self (h'.vacant new rigid free')]
          using congrArg (unrecord k e β) same
      · obtain ⟨b, h⟩ := mem_triples.1 hD
        have rest := h.erase (mem_insert_self e J)
        rw [erase_insert new] at rest
        exact ⟨⟨unrecord k e (b e) D, b e⟩, slots.2 ⟨⟨b, rest⟩, ite_eq_left rfl⟩,
          (overwrite_overwrite _ _ fun _ => none).trans (overwrite_eq_self (h.apply (mem_insert_self e J)))⟩
    have each : ∀ D ∈ triples k J, #(domain D middle)ᶜ = Fintype.card G - #J := fun D hD =>
      (mem_triples.1 hD).elim fun b h => by rw [card_compl, h.card_domain]
    rw [← bijection, card_sigma, sum_congr rfl each, sum_const, ih (Rigid.mono rigid (subset_insert e J)),
      card_insert_of_notMem new, Nat.descFactorial_succ, smul_eq_mul, mul_comm]

/-- Sends a rigid database to the uniform superposition of its triples, and any other to 0. -/
def Ψ (k : Key G) : Matrix (Triple G) (Finset (Entry G)) ℂ := spread (triples k)

theorem IsTriple.Ψ_apply (h : IsTriple k I b D) (ψ : Ket (Finset (Entry G))) :
    (Ψ k *ᵥ ψ) D = ψ I / (√((Fintype.card G).descFactorial #I) : ℝ) := by
  rw [Ψ, spread_mulVec_of_mem disjoint_triples (mem_triples.2 ⟨b, h⟩), card_triples h.rigid]

theorem exists_isTriple {ψ : Ket (Finset (Entry G))} (h : (Ψ k *ᵥ ψ) D ≠ 0) : ∃ I b, IsTriple k I b D ∧ ψ I ≠ 0 := by
  obtain ⟨I, hD, hI⟩ := exists_of_spread_mulVec_ne_zero h
  exact ⟨I, (mem_triples.1 hD).imp fun _ h => ⟨h, hI⟩⟩

theorem norm₂_Ψ_le (k : Key G) (ψ : Ket (Finset (Entry G))) : ‖Ψ k *ᵥ ψ‖₂ ≤ ‖ψ‖₂ := norm₂_spread_le disjoint_triples ψ

theorem opNorm_Ψ_good_le (k : Key G) : (Ψ k * proj (Good k)).opNorm ≤ 1 :=
  opNorm_mul_le_one (opNorm_le_one_iff.2 (norm₂_Ψ_le k)) (isProjection_proj _).opNorm_le_one

/-- Ψ is an isometry on the good databases. -/
theorem normSq_Ψ_good (k : Key G) (ψ : Ket (Finset (Entry G))) :
    normSq (Ψ k *ᵥ proj (Good k) *ᵥ ψ) = normSq ψ - normSq (proj (¬Good k ·) *ᵥ ψ) := by
  classical
  have nonempty {I} (good : Good k I) : (triples k I).Nonempty := by
    rw [← card_pos, card_triples good.1, Nat.descFactorial_pos, ← card_image_iff.2 (good.1.injOn false)]
    exact card_le_univ _
  rw [Ψ, normSq_spread disjoint_triples, outcomeProb_congr _ (F := fun _ => True), outcomeProb_true,
    ← outcomeProb_eq_normSq, ← outcomeProb_eq_normSq, eq_sub_iff_add_eq, outcomeProb_add_not]
  exact fun I ne => iff_true_intro (nonempty (not_not.1 fun bad => ne (by rw [proj_mulVec, ite_eq_right bad])))

/-- The decompression operator G_x of the network with the outer functions `k`. -/
abbrev decompress (k : Key G) (s : Bool) (x : G × G) : Op (Triple G) := decompressInner s (mix k s x) x.2

end QuantumLubyRackoff.Five
