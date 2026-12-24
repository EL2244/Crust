import GraphIsomorphism.Deduction.Update
import Shared.Complexity.PermGroups.Homomorphisms

/-!
# The parts of the search that make no calls

In polynomial time one can test whether a group induces all 3-cycles, find elements that induce them, list the images of
six pins, and intersect with the group `Q` of equation (7.1).
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv Finset PermGroups Pointwise

section
variable {A X : Type} [Group A] [MulAction A X]

/-- If elements with a common label lie in one coset, then there are no more cosets than labels. -/
theorem relIndex_le_card {G H : Subgroup A} {Y : Type} [Finite Y] (label : A → Y → Prop)
    (total : ∀ g ∈ G, ∃ y, label g y)
    (same : ∀ g ∈ G, ∀ h ∈ G, ∀ y, label g y → label h y → g⁻¹ * h ∈ H) : H.relIndex G ≤ Nat.card Y := by
  choose rep eq using QuotientGroup.mk_surjective (s := H.subgroupOf G)
  choose y hy using fun c => total _ (rep c).2
  refine Nat.card_le_card_of_injective y fun c d h => ?_
  rw [← eq c, ← eq d, QuotientGroup.eq]
  exact same _ (rep c).2 _ (rep d).2 _ (hy c) (h ▸ hy d)

variable [DecidableEq X] {parts : Finset (Finset X)}

/-- The triples that name the 3-cycles within the parts. -/
def triples (parts : Finset (Finset X)) : Finset (X × X × X) :=
  (ground parts ×ˢ ground parts ×ˢ ground parts).filter fun t =>
    ∃ Δ ∈ parts, t.1 ∈ Δ ∧ t.2.1 ∈ Δ ∧ t.2.2 ∈ Δ ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

theorem mem_triples {t : X × X × X} : t ∈ triples parts ↔
    ∃ Δ ∈ parts, t.1 ∈ Δ ∧ t.2.1 ∈ Δ ∧ t.2.2 ∈ Δ ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 :=
  mem_filter.trans <| and_iff_right_of_imp fun ⟨_, hΔ, ha, hb, hd, _⟩ =>
    mem_product.2 ⟨subset_ground hΔ ha, mem_product.2 ⟨subset_ground hΔ hb, subset_ground hΔ hd⟩⟩

/-- The image of a point under the 3-cycle that a triple names. -/
def rotate (t : X × X × X) (z : X) : X :=
  if z = t.1 then t.2.1 else if z = t.2.1 then t.2.2 else if z = t.2.2 then t.1 else z

theorem forall_cycles {P : (X → X) → Prop} :
    (∀ Δ ∈ parts, ∀ c, IsCycleIn Δ c → P c) ↔ ∀ t ∈ triples parts, P (rotate t) := by
  have eq {a b d : X} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : Perm.threeCycle a b d = rotate (a, b, d) :=
    funext (Perm.threeCycle_apply ab ad bd)
  refine ⟨fun h t ht => ?_, fun h Δ hΔ => forall_isCycleIn.2 fun a ha b hb d hd ab ad bd => ?_⟩
  · obtain ⟨Δ, hΔ, ha, hb, hd, ab, ad, bd⟩ := mem_triples.1 ht
    exact (congrArg P (eq ab ad bd)).mp (h Δ hΔ _ ⟨_, ha, _, hb, _, hd, ab, ad, bd, rfl⟩)
  · rw [eq ab ad bd]
    exact h _ (mem_triples.2 ⟨Δ, hΔ, ha, hb, hd, ab, ad, bd⟩)

/-- An element of `Q` is known, up to the first two points of each part, once it is known how it permutes the parts. -/
theorem mem_complement_iff_of_eq [Coded X] {g m : A} (hg : g ∈ complement A parts) (same : ∀ Δ ∈ parts, m • Δ = g • Δ) :
    m ∈ complement A parts ↔ ∀ z ∈ (sorted parts).flatMap axis, m • z = g • z := by
  simp only [mem_complement, List.forall_mem_flatMap, mem_sorted]
  refine forall₂_congr fun Δ hΔ => ?_
  rw [same Δ hΔ, (mem_complement.1 hg Δ hΔ).2, and_iff_right (mem_complement.1 hg Δ hΔ).1, eq_comm]
  exact List.map_inj_left

end

variable {α : Type} {e : α → Tree} {V X : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, MulAction (Perm (V a)) (X a)] {G : ∀ a, Subgroup (Perm (V a))}
  {parts : ∀ a, Finset (Finset (X a))}

@[ptime] theorem ptime_ground (h : PTime e parts) : PTime e fun a => ground (parts a) := h.biUnion .var

@[ptime] theorem ptime_free {T : ∀ a, Finset (X a)} (h : PTime e parts) (hT : PTime e T) :
    PTime e fun a => free (parts a) (T a) := by polytime

@[ptime] theorem ptime_triples (h : PTime e parts) : PTime e fun a => triples (parts a) := by polytime

/-- The elements that induce a given 3-cycle. -/
theorem ptime_inducing (act : PAct e V X) (hG : PTime e G) (hparts : PTime e parts)
    (inv : ∀ a, Invariant (G a) (parts a)) :
    PTime (ext e fun a => X a × X a × X a) fun p =>
      transporter (G p.1 : Set (Perm (V p.1))) (ground (parts p.1)) (rotate p.2) :=
  .transporter_of_bound (Γ := fun p : Σ a, X a × X a × X a => ground (parts p.1)) (by polytime) (by polytime)
    (by polytime) (by polytime) (fun _ => isCoset_coe _) (by polytime) fun p => invariant_ground (inv p.1)

theorem pdec_alternates (act : PAct e V X) (hG : PTime e G) (hparts : PTime e parts)
    (inv : ∀ a, Invariant (G a) (parts a)) : PDec e fun a => Alternates (G a) (parts a) :=
  (PDec.ball (p := fun a t => (transporter (G a : Set (Perm (V a))) (ground (parts a)) (rotate t)).Nonempty)
    (ptime_triples hparts) (.cosetNonempty (ptime_inducing act hG hparts inv))).congr fun a =>
    forall_cycles (P := fun c => ∃ g ∈ G a, ∀ z ∈ ground (parts a), g • z = c z)

/-- One element can be found for each 3-cycle. -/
theorem exists_liftsCycles (act : PAct e V X) (hG : PTime e G) (hparts : PTime e parts)
    (inv : ∀ a, Invariant (G a) (parts a)) (all : ∀ a, Alternates (G a) (parts a)) :
    ∃ S : ∀ a, Finset (Perm (V a)), PTime e S ∧ ∀ a, LiftsCycles (G a) (parts a) (S a) := by
  refine ⟨fun a => (triples (parts a)).image fun t =>
      pick (transporter (G a : Set (Perm (V a))) (ground (parts a)) (rotate t)),
    (ptime_triples hparts).image (ptime_inducing act hG hparts inv).pick, fun a => ?_⟩
  have mem (t) (ht : t ∈ triples (parts a)) := pick_mem ((forall_cycles
    (P := fun c => (transporter (G a : Set (Perm (V a))) (ground (parts a)) c).Nonempty)).1 (all a) t ht)
  refine ⟨forall_mem_image.2 fun t ht => (mem t ht).1, ?_, card_image_le.trans ((card_filter_le ..).trans_eq ?_)⟩
  · exact (forall_cycles (P := fun c =>
        ∃ g ∈ (triples (parts a)).image _, ∀ z ∈ ground (parts a), (g : Perm (V a)) • z = c z)).2
      fun t ht => ⟨_, mem_image_of_mem _ ht, (mem t ht).2⟩
  · rw [card_product, card_product]
    ring

/-- One element can be found for each image of at most six points. -/
theorem exists_lists {Γ N : ∀ a, Finset (X a)} (act : PAct e V X) (hG : PTime e G) (hΓ : PTime e Γ) (hN : PTime e N)
    (inv : ∀ a, Invariant (G a) (Γ a)) (subset : ∀ a, N a ⊆ Γ a) (few : ∀ a, #(N a) ≤ 6) :
    ∃ S : ∀ a, Finset (Perm (V a)), PTime e S ∧ ∀ a, Lists #(Γ a) (N a) (G a) (S a) := by
  have agree (a) (g h : Perm (V a)) : g⁻¹ * h ∈ fixingSubgroup _ (N a : Set (X a)) ↔ ∀ z ∈ N a, h • z = g • z := by
    simp only [mem_fixingSubgroup_iff, mul_smul, inv_smul_eq_iff, mem_coe]
  have index (a) : (fixingSubgroup _ (N a : Set (X a))).relIndex (G a) ≤ #(Γ a) ^ #(N a) :=
    (relIndex_le_card (fun g (f : {z // z ∈ N a} → {z // z ∈ Γ a}) => ∀ z, g • z.1 = (f z).1)
      (fun g hg => ⟨fun z => ⟨_, inv a g hg z (subset a z.2)⟩, fun _ => rfl⟩)
      fun g _ h _ f hg hh => (agree a g h).2 fun z hz => (hh ⟨z, hz⟩).trans (hg _).symm).trans_eq
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe])
  obtain ⟨S, hS, spec⟩ := hG.exists_transversal (H := fun a => fixingSubgroup _ (N a : Set (X a)))
    (.congr (p := fun p : Σ a, Perm (V a) => ∀ z ∈ N p.1, p.2 • z = z) (by polytime) fun _ => mem_fixingSubgroup_iff ..)
    ((hΓ.card.succ.pbound.pow 6).of_le fun a => (index a).trans
      ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (few a))))
  refine ⟨S, hS, fun a => ⟨(spec a).mem, fun g hg => ?_, (spec a).card_eq.trans_le (index a)⟩⟩
  obtain ⟨r, hr, same⟩ := (spec a).covers g hg
  exact ⟨r, hr, fun z hz => ((agree a r g).1 same z hz).symm⟩

/-- The intersection of `Q` with a coset whose group induces the alternating groups. It is computed for one permutation
of the parts at a time, where it is given by the images of the numbered points. -/
theorem ptime_inter_complement {C : ∀ a, Set (Perm (V a))} (act : PAct e V X) (hC : PTime e C) (hparts : PTime e parts)
    (coset : ∀ a, IsCoset (C a)) (sep : ∀ a, Separate (parts a))
    (permutes : ∀ a, ∀ g ∈ C a, ∀ Δ ∈ parts a, g • Δ ∈ parts a) (all : ∀ a, Alternates (G a) (parts a))
    (closed : ∀ a, ∀ g ∈ C a, ∀ n ∈ G a, g * n ∈ C a) :
    PTime e fun a => C a ∩ (complement (Perm (V a)) (parts a) : Set (Perm (V a))) := by
  have agree (a) (g h : Perm (V a)) :
      g⁻¹ * h ∈ fixingSubgroup _ (parts a : Set (Finset (X a))) ↔ ∀ Δ ∈ parts a, h • Δ = g • Δ := by
    simp only [mem_fixingSubgroup_iff, mul_smul, inv_smul_eq_iff, mem_coe]
  -- Every permutation of the parts that occurs in the coset occurs in the intersection.
  have meets (a g) (hg : g ∈ C a) : ∃ m ∈ C a, m ∈ complement _ (parts a) ∧ ∀ Δ ∈ parts a, m • Δ = g • Δ := by
    obtain ⟨n, hn, straight⟩ := (all a).exists_mul_mem_complement (sep a) (permutes a g hg)
    exact ⟨_, closed a g hg n (fixing_le hn), straight, fun Δ hΔ => by rw [mul_smul, (mem_fixing.1 hn).2 Δ hΔ]⟩
  refine .liftCoset (fun a => fixingSubgroup _ (parts a : Set (Finset (X a)))) hC ?_ coset
    (fun a => (coset a).inter (isCoset_coe _)) (fun _ _ h => h.1) (fun a g hg n hn => ?_) fun a g hg =>
      let ⟨m, hm, straight, same⟩ := meets a g hg
      ⟨m, ⟨hm, straight⟩, (agree ..).2 same⟩
  · -- Prescribe the permutation of the parts, and then the images of the numbered points.
    let Input := {p : Σ a, Perm (V a) // p.2 ∈ C p.1}
    have onParts : PTime (sub (ext e fun a => Perm (V a)) fun p => p.2 ∈ C p.1) fun p =>
        transporter (C p.1.1) (parts p.1.1) fun Δ => p.1.2 • Δ :=
      .transporter_of_bound (Γ := fun p : Input => parts p.1.1) (by polytime) (by polytime) (by polytime) (by polytime)
        (fun _ => coset _) (by polytime) fun _ => permutes _
    have onAxes : PTime (sub (ext e fun a => Perm (V a)) fun p => p.2 ∈ C p.1) fun p =>
        transporter (transporter (C p.1.1) (parts p.1.1) fun Δ => p.1.2 • Δ)
          ((sorted (parts p.1.1)).flatMap axis).toFinset
          fun z => ((sorted (parts p.1.1)).flatMap fun Δ => axis (p.1.2 • Δ)).getD
            (((sorted (parts p.1.1)).flatMap axis).idxOf z) z := by
      refine .transporter_of_bound (Γ := fun p : Input => ground (parts p.1.1)) (by polytime) onParts (by polytime)
        (by polytime) (fun _ => (coset _).transporter _ _) (by polytime) fun p g hg z hz => ?_
      obtain ⟨Δ, hΔ, hz⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hz)
      exact mem_ground.2 ⟨_, permutes _ g hg.1 Δ (mem_sorted.1 hΔ), by simpa using mem_of_mem_axis hz⟩
    refine onAxes.congr ?_
    rintro ⟨⟨a, g⟩, hg⟩
    obtain ⟨q, -, straight, same⟩ := meets a g hg
    have images :
        ((sorted (parts a)).flatMap fun Δ => axis (g • Δ)) = ((sorted (parts a)).flatMap axis).map (q • ·) := by
      rw [List.map_flatMap, List.flatMap_def, List.flatMap_def]
      exact congrArg _ (List.map_congr_left fun Δ hΔ =>
        same Δ (mem_sorted.1 hΔ) ▸ (mem_complement.1 straight Δ (mem_sorted.1 hΔ)).2)
    have lookUp {u : List (X a)} {z} (hz : z ∈ u) : (u.map (q • ·)).getD (u.idxOf z) z = q • z := by
      simp [List.idxOf_lt_length_of_mem hz]
    ext m
    simp +contextual only [Set.mem_ofPred_eq, Set.mem_inter_iff, agree, mem_transporter, images,
      List.mem_toFinset, lookUp]
    rw [and_right_comm]
    exact and_congr_right fun h => mem_complement_iff_of_eq straight fun Δ hΔ => (h.2 Δ hΔ).trans (same Δ hΔ).symm
  · -- The kernel of the action on the parts is normal.
    have stable (g) (hg : g ∈ C a) : g ∈ MulAction.stabilizer _ (parts a) :=
      MulAction.mem_stabilizer_finset'.2 (permutes a g hg)
    have := groupOf_le (fun g hg h hh => mul_mem (inv_mem (stable g hg)) (stable h hh)) (inv_mem hg)
    rw [mem_fixingSubgroup_iff] at hn ⊢
    intro Δ hΔ
    rw [mul_smul, mul_smul, hn _ (MulAction.mem_stabilizer_finset'.1 this hΔ), smul_inv_smul]

theorem ptime_inf_complement (act : PAct e V X) (hG : PTime e G) (hparts : PTime e parts)
    (sep : ∀ a, Separate (parts a)) (inv : ∀ a, Invariant (G a) (parts a)) (all : ∀ a, Alternates (G a) (parts a)) :
    PTime e fun a => G a ⊓ complement (Perm (V a)) (parts a) :=
  .of_coeSubgroup (ptime_inter_complement act hG.coeSubgroup hparts (fun _ => isCoset_coe _) sep inv all
    fun a _ hg _ hn => (G a).mul_mem hg hn)

end GraphIsomorphism.Deduction
