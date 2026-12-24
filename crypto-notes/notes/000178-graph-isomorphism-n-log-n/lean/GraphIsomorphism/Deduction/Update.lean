import GraphIsomorphism.Deduction.Complement
import GraphIsomorphism.Deduction.Patterns
import GraphIsomorphism.Deduction.Setting

/-!
# Reading one more orbit (Lemma 7.7)

Let `B` be the group of an admissible pattern, `O` an invariant set, and `H = Aut_B^O(x)`. Whether `H` still induces a
given 3-cycle is an instance whose group is the kernel of `B` on `Γ`. If `H` induces them all, then `B = (B ∩ Q) H`, so
it is enough to search cosets of `B ∩ Q` in place of cosets of `B`. Instances with these two groups are reduced.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv Finset PermGroups Pointwise

section
variable {A Ω X L : Type} [Group A] [MulAction A Ω] [MulAction A X] [DecidableEq X]

/-- For each `s ∈ S`, the coset `s M` has been searched for an element that takes `x` to `z` on `O`. -/
structure Searched (M : Subgroup A) (O : Finset Ω) (x z : Ω → L) (S found : Finset A) : Prop where
  sound : ∀ g ∈ found, ∃ s ∈ S, ∃ m ∈ M, g = s * m ∧ ∀ p ∈ O, z (g • p) = x p
  complete : ∀ s ∈ S, ∀ m ∈ M, (∀ p ∈ O, z ((s * m) • p) = x p) → ∃ m' ∈ M, s * m' ∈ found
  card_le : #found ≤ #S

/-- `S` consists of elements of `B` and has one for each 3-cycle. -/
structure LiftsCycles (B : Subgroup A) (parts : Finset (Finset X)) (S : Finset A) : Prop where
  sound : ∀ g ∈ S, g ∈ B
  complete : ∀ Δ ∈ parts, ∀ c, IsCycleIn Δ c → ∃ g ∈ S, ∀ z ∈ ground parts, g • z = c z
  card_le : #S ≤ #(ground parts) ^ 3

variable [Coded X] {B : Subgroup A} {parts : Finset (Finset X)} {O : Finset Ω} {x : Ω → L} {S found : Finset A}

theorem fixing_le_complement : fixing B (ground parts) ≤ B ⊓ complement A parts := fun g hg => by
  obtain ⟨hg, fixes⟩ := mem_fixing.1 hg
  refine ⟨hg, mem_complement.2 fun Δ hΔ => ?_⟩
  have stays : g • Δ = Δ := MulAction.mem_stabilizer_finset'.2 fun z hz => by rwa [fixes z (subset_ground hΔ hz)]
  rw [stays, smul_list_eq_self.2 fun z hz => fixes z (subset_ground hΔ (mem_of_mem_axis hz))]
  exact ⟨hΔ, rfl⟩

/-- The 3-cycles that survive and `H ∩ Q` generate a subgroup of `H`, which is all of `H` if all 3-cycles survive. -/
theorem closure_sup_aut (sep : Separate parts) (permutes : Invariant B parts) (inv : Invariant B O)
    (lifts : LiftsCycles B parts S) (h : Searched (fixing B (ground parts)) O x x S found) :
    Subgroup.closure (found : Set A) ⊔ aut (B ⊓ complement A parts) O x ≤ aut B O x ∧
      (Alternates (aut B O x) parts →
        aut B O x ≤ Subgroup.closure (found : Set A) ⊔ aut (B ⊓ complement A parts) O x) := by
  have le : Subgroup.closure (found : Set A) ≤ aut B O x := (Subgroup.closure_le _).2 fun g hg => by
    obtain ⟨s, hs, m, hm, rfl, letters⟩ := h.sound g hg
    have mem := B.mul_mem (lifts.sound s hs) (fixing_le hm)
    exact ⟨mem, fun _ => inv.smul_mem_iff mem, letters⟩
  refine ⟨sup_le le fun g hg => ⟨hg.1.1, hg.2⟩, fun all g hg => ?_⟩
  -- The search has found every 3-cycle,
  have found_all : Alternates (Subgroup.closure (found : Set A)) parts := fun Δ hΔ c hc => by
    obtain ⟨g, hg, eq⟩ := all Δ hΔ c hc
    obtain ⟨s, hs, eq'⟩ := lifts.complete Δ hΔ c hc
    obtain ⟨m, hm, mem⟩ := h.complete s hs (s⁻¹ * g) (mem_fixing.2 ⟨B.mul_mem (B.inv_mem (lifts.sound s hs)) hg.1,
      fun z hz => by rw [mul_smul, eq z hz, ← eq' z hz, inv_smul_smul]⟩) (by simpa using hg.2.2)
    exact ⟨_, Subgroup.subset_closure mem, fun z hz => by rw [mul_smul, (mem_fixing.1 hm).2 z hz, eq' z hz]⟩
  -- and these bring any element of `H` into `Q`.
  obtain ⟨n, hn, straight⟩ := found_all.exists_mul_mem_complement sep (permutes g hg.1)
  have mem := mul_mem hg (le (fixing_le hn))
  rw [← mul_inv_cancel_right g n]
  exact mul_mem (Subgroup.mem_sup_right ⟨⟨mem.1, straight⟩, mem.2⟩) (Subgroup.mem_sup_left (inv_mem (fixing_le hn)))

end

variable {V Ω X L : Type} [MulAction (Perm V) Ω] [MulAction (Perm V) X] [DecidableEq X] [DecidableEq Ω] [Coded X]
  {I : Instance V Ω L} {parts : Finset (Finset X)} {P : Pattern V Ω X} {O : Finset Ω}

/-- The group `B ∩ Q`. -/
def Pattern.slim (P : Pattern V Ω X) (parts : Finset (Finset X)) : Subgroup (Perm V) :=
  P.group ⊓ complement (Perm V) (free parts P.pins)

/-- An instance is reduced if its group lies between the kernel of `B` on `Γ` and `B ∩ Q`. -/
theorem Admissible.reduced (h : Admissible I parts P) (inv : Invariant P.group O) (sub : O ⊆ I.window)
    {M : Subgroup (Perm V)} (kernel : fixing P.group (ground (free parts P.pins)) ≤ M) (le : M ≤ P.slim parts)
    (x y : Ω → L) : Reduced I parts ⟨M, O, x, y⟩ where
  subset := sub
  invariant := inv.mono (le.trans inf_le_left)
  cut := ⟨fun _ hg => h.group_le (le hg).1, fun g hg fixes orbits => by
    rw [mem_fixingSubgroup_iff] at fixes
    refine kernel (mem_fixing.2 ⟨h.mem_group.2 ⟨hg, fun z hz => fixes z (h.pins_subset hz), fun p hp => ?_⟩,
      fun z hz => fixes z (mem_sdiff.1 (ground_free.subset hz)).1⟩)
    obtain ⟨m, hm, -, eq⟩ := orbits p (h.window_subset hp)
    rw [← eq, h.preserves (le hm).1 p hp]⟩
  order := (card_induced_le_of_le_complement h.separate (le.trans inf_le_right) fun g hg z hz out =>
    h.fixes (le hg).1 z (by simpa [ground_free, hz] using out)).trans
      (Nat.factorial_le (Nat.mul_le_mul_left 2 card_image_le))

/-- Step (b) of Definition 7.5. -/
theorem Admissible.read (h : Admissible I parts P) (inv : Invariant P.group O) (sub : O ⊆ I.window)
    (all : Alternates (aut P.group O I.x) (free parts P.pins)) {inX inY : Finset (Perm V)}
    (hX : Searched (P.slim parts) O I.x I.x P.inX inX) (hY : Searched (P.slim parts) O I.x I.y P.inY inY) :
    Admissible I parts ⟨P.pins, P.window ∪ O, aut P.group O I.x, inX, inY⟩ := by
  have lists {z old new} (list : Lists #(ground parts) P.pins (isos I.group P.window I.x z) old)
      (searched : Searched (P.slim parts) O I.x z old new) :
      Lists #(ground parts) P.pins (isos I.group (P.window ∪ O) I.x z) new := by
    refine ⟨fun g hg => ?_, fun g hg => ?_, searched.card_le.trans list.card_le⟩
    · obtain ⟨r, hr, m, hm, rfl, letters⟩ := searched.sound g hg
      have mem := h.mul_mem_isos (list.sound r hr) hm.1
      exact ⟨mem.1, forall_mem_union.2 ⟨mem.2, letters⟩⟩
    obtain ⟨before, letters⟩ := forall_mem_union.1 hg.2
    obtain ⟨r, hr, b, hb, rfl⟩ := h.exists_eq_mul list ⟨hg.1, before⟩
    obtain ⟨n, hn, straight⟩ := all.exists_mul_mem_complement h.separate (h.invariant_free b hb)
    replace hn := fixing_le hn
    obtain ⟨m, hm, mem⟩ := searched.complete r hr (b * n) ⟨P.group.mul_mem hb hn.1, straight⟩ fun p hp => by
      rw [← mul_assoc, mul_smul, letters _ ((hn.2.1 p).2 hp), hn.2.2 p hp]
    exact ⟨_, mem, fun z hz => by rw [mul_smul, mul_smul, h.fixes hm.1 z hz, h.fixes hb z hz]⟩
  have inv' := h.group_eq ▸ inv
  exact ⟨h.giant, h.pins_subset, union_subset h.window_subset sub, h.readable.step inv',
    by simp only [h.readable.aut_union inv', h.group_eq], all, lists h.listX hX, lists h.listY hY⟩

end GraphIsomorphism.Deduction
