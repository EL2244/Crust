import GraphIsomorphism.Deduction.NormalIntersection

/-!
# Intersecting a coset with a group that contains the alternating groups

Let `N` be the product of the alternating groups on the parts, and `N ≤ H`. Whether an element lies in `H` depends only
on its coset of `N`, and every such coset meets the small group `Q`. So `M ∩ H` is found from the intersection of the
two small cosets `M N ∩ Q` and `H ∩ Q`.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv Finset MulAction PermGroups Pointwise

section
variable {Γ : Type} [DecidableEq Γ] [Fintype Γ] {parts : Finset (Finset Γ)} {H : Subgroup (Perm Γ)}

/-- The product `N` of the alternating groups on the parts. -/
def evenPerms (parts : Finset (Finset Γ)) : Subgroup (Perm Γ) :=
  .closure ((triples parts).image fun t => Perm.threeCycle t.1 t.2.1 t.2.2 : Finset (Perm Γ))

theorem evenPerms_le_iff : evenPerms parts ≤ H ↔ ∀ Δ ∈ parts, ∀ c, IsCycleIn Δ c → c ∈ H := by
  rw [evenPerms, Subgroup.closure_le]
  refine ⟨fun h Δ hΔ => forall_isCycleIn.2 fun a ha b hb d hd ab ad bd => h (mem_image.2 ⟨(a, b, d), ?_, rfl⟩),
    fun h c hc => ?_⟩
  · exact mem_triples.2 ⟨Δ, hΔ, ha, hb, hd, ab, ad, bd⟩
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
    obtain ⟨Δ, hΔ, ha, hb, hd, ab, ad, bd⟩ := mem_triples.1 ht
    exact h Δ hΔ _ ⟨_, ha, _, hb, _, hd, ab, ad, bd, rfl⟩

theorem alternates_evenPerms : Alternates (evenPerms parts) parts :=
  fun Δ hΔ c hc => ⟨c, evenPerms_le_iff.1 le_rfl Δ hΔ c hc, fun _ _ => rfl⟩

/-- `N` is normal in the group of all permutations that map parts to parts. -/
theorem conj_mem_evenPerms (g : Perm Γ) (hg : g ∈ stabilizer (Perm Γ) parts) :
    ∀ n ∈ evenPerms parts, g * n * g⁻¹ ∈ evenPerms parts := by
  refine (evenPerms_le_iff (H := (evenPerms parts).comap (MulAut.conj g).toMonoidHom)).2 fun Δ hΔ =>
    forall_isCycleIn.2 fun a ha b hb d hd ab ad bd => ?_
  have mem {z} (hz : z ∈ Δ) : g z ∈ g • Δ := smul_mem_smul_finset hz
  exact evenPerms_le_iff.1 le_rfl _ (mem_stabilizer_finset'.1 hg hΔ) _ ⟨_, mem ha, _, mem hb, _, mem hd,
    g.injective.ne ab, g.injective.ne ad, g.injective.ne bd, Perm.conj_threeCycle ..⟩

/-- Congruence modulo `N` respects the operation under which cosets are closed. -/
theorem mem_smul_evenPerms {s t u x y z : Perm Γ} (ht : t ∈ stabilizer (Perm Γ) parts)
    (hu : u ∈ stabilizer (Perm Γ) parts) (hx : x ∈ s • (evenPerms parts : Set (Perm Γ)))
    (hy : y ∈ t • (evenPerms parts : Set (Perm Γ))) (hz : z ∈ u • (evenPerms parts : Set (Perm Γ))) :
    x * y⁻¹ * z ∈ (s * t⁻¹ * u) • (evenPerms parts : Set (Perm Γ)) := by
  simp only [mem_smul_iff, SetLike.mem_coe] at hx hy hz ⊢
  simpa [mul_assoc] using mul_mem (conj_mem_evenPerms _ (mul_mem (inv_mem hu) ht) _ (mul_mem hx (inv_mem hy))) hz

/-- `Q` has at most `(2 s)!` elements. -/
theorem ncard_inter_complement_le [Coded Γ] (sep : Separate parts) (covers : ∀ z, z ∈ ground parts) (C : Set (Perm Γ)) :
    (C ∩ (complement (Perm Γ) parts : Set (Perm Γ))).ncard ≤ (2 * #parts).factorial := by
  have induced := card_induced_le_of_le_complement (U := ground parts) sep (le_refl (complement (Perm Γ) parts))
    fun _ _ _ hz out => (out hz).elim
  refine (Set.ncard_le_ncard Set.inter_subset_right).trans (le_trans ?_ induced)
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective
    (fun g => ⟨g.1.subtypePerm fun _ => by simp only [covers], g.1, g.2, fun _ => rfl⟩) fun g h eq => ?_
  exact Subtype.ext (Equiv.ext fun z =>
    congrArg (fun σ : Perm {z // z ∈ ground parts} => (σ ⟨z, covers z⟩).1) (congrArg Subtype.val eq))

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {Γ : α → Type} [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)]
  [∀ a, DecidableEq (Γ a)] {parts : ∀ a, Finset (Finset (Γ a))} {M : ∀ a, Set (Perm (Γ a))}

@[ptime] theorem ptime_evenPerms (hΓ : Listed e Γ) (h : PTime e parts) :
    PTime e fun a => evenPerms (parts a) := by
  polytime

/-- The elements of `M` in one coset of `N`. -/
theorem ptime_inter_smul_evenPerms {q : ∀ a, Perm (Γ a)} (hparts : PTime e parts) (hM : PTime e M) (hq : PTime e q)
    (coset : ∀ a, IsCoset (M a)) (permutes : ∀ a, ∀ g ∈ M a, g ∈ stabilizer _ (parts a))
    (stable : ∀ a, q a ∈ stabilizer _ (parts a)) :
    PTime e fun a => M a ∩ q a • (evenPerms (parts a) : Set (Perm (Γ a))) := by
  have hΓ := hM.points
  have shifted : PTime e fun a => (q a)⁻¹ • M a := by polytime
  refine (hq.smulCoset (ptime_inter_normal shifted.subgroupClosure (ptime_evenPerms hΓ hparts) shifted
    (fun a => (coset a).smul _) (fun _ => Subgroup.subset_closure)
    fun a g hg => conj_mem_evenPerms g ((Subgroup.closure_le _).2 ?_ hg))).congr fun a => ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact Subgroup.mul_mem _ (inv_mem (stable a)) (permutes a m hm)
  · rw [Set.smul_set_inter, smul_inv_smul]

/-- `M ∩ H` is computed with one intersection of small cosets, as in the last paragraph of the proof of Theorem 10.2. -/
theorem _root_.GraphIsomorphism.Intersects.meet {H : ∀ a, Subgroup (Perm (Γ a))} {bound price : α → ℕ}
    (intersects : Intersects O e Γ bound price) (hparts : PTime e parts) (hH : PTime e H) (hM : PTime e M)
    (sep : ∀ a, Separate (parts a)) (covers : ∀ a z, z ∈ ground (parts a))
    (small : ∀ a, (2 * #(parts a)).factorial ≤ bound a) (inv : ∀ a, Invariant (H a) (parts a))
    (even : ∀ a, evenPerms (parts a) ≤ H a) (coset : ∀ a, IsCoset (M a))
    (permutes : ∀ a, ∀ g ∈ M a, g ∈ stabilizer _ (parts a)) :
    Computes O e price fun a => M a ∩ (H a : Set (Perm (Γ a))) := by
  have hΓ := hM.points
  let N (a) : Set (Perm (Γ a)) := evenPerms (parts a)
  let Q (a) : Set (Perm (Γ a)) := complement (Perm (Γ a)) (parts a)
  -- Compute `M N ∩ Q` and `H ∩ Q`.
  let MN (a) := {g | ∃ m ∈ M a, g ∈ m • N a}
  have hMN : PTime e MN := .of_fibers (fun a m => m • (evenPerms (parts a) : Set (Perm (Γ a)))) hΓ hM
    (by polytime) coset (fun a m _ => ⟨m, by simp [mem_smul_iff]⟩)
    fun a _ _ t ht u hu _ hx _ hy _ hz => mem_smul_evenPerms (permutes a t ht) (permutes a u hu) hx hy hz
  have cosetMN (a) : IsCoset (MN a) := fun _ ⟨s, hs, hx⟩ _ ⟨t, ht, hy⟩ _ ⟨u, hu, hz⟩ =>
    ⟨_, coset a hs ht hu, mem_smul_evenPerms (permutes a t ht) (permutes a u hu) hx hy hz⟩
  have first : PTime e fun a => MN a ∩ Q a := by
    refine ptime_inter_complement .self hMN hparts cosetMN sep ?_ (fun _ => alternates_evenPerms) ?_
    · rintro a _ ⟨m, hm, n, hn, rfl⟩ Δ hΔ
      exact (mul_smul m n Δ).symm ▸ mem_stabilizer_finset'.1 (permutes a m hm) (inv a n (even a hn) Δ hΔ)
    · rintro a _ ⟨m, hm, n, hn, rfl⟩ k hk
      exact ⟨m, hm, n * k, Subgroup.mul_mem _ hn hk, (mul_assoc ..).symm⟩
  have second : PTime e fun a => (H a : Set (Perm (Γ a))) ∩ Q a :=
    (ptime_inf_complement .self hH hparts sep inv fun a => alternates_evenPerms.mono (even a)).coeSubgroup
  -- They are small, so their intersection `E` can be had.
  let E (a) := MN a ∩ Q a ∩ (H a ∩ Q a)
  have top : Computes O e price E := Computes.pull intersects (fun a => ⟨⟨a, MN a ∩ Q a, H a ∩ Q a⟩,
    (cosetMN a).inter (isCoset_coe _), (isCoset_coe _).inter (isCoset_coe _),
    (ncard_inter_complement_le (sep a) (covers a) _).trans (small a),
    (ncard_inter_complement_le (sep a) (covers a) _).trans (small a)⟩) (PTree.self.node (first.pair second))
  -- Then `M ∩ H = M ∩ E N`, which is put together from the cosets `M ∩ q N` for generators `q` of `E`.
  have flip {a} {g m : Perm (Γ a)} (h : g ∈ m • N a) : m ∈ g • N a :=
    mem_smul_iff.2 (by simpa [N] using Subgroup.inv_mem _ (mem_smul_iff.1 h))
  have stable (a q) (hq : q ∈ E a) : q ∈ stabilizer _ (parts a) := (inv a).smul_eq hq.2.1
  have lifted : PTime (fun a => .node (e a) (enc (E a))) fun a => {g | ∃ q ∈ E a, g ∈ M a ∩ q • N a} :=
    .of_fibers (fun a q => M a ∩ q • N a) (hΓ.pull id PTree.self.fst) PTree.self.snd
      (ptime_inter_smul_evenPerms (hparts.pull _ PTree.self.fst.fst) (hM.pull _ PTree.self.fst.fst) PTree.self.snd
        (fun _ => coset _) (fun _ => permutes _) fun p => stable _ _ p.2)
      (fun a => ((cosetMN a).inter (isCoset_coe _)).inter ((isCoset_coe _).inter (isCoset_coe _)))
      (fun a q hq => hq.1.1.imp fun m hm => ⟨hm.1, flip hm.2⟩)
      fun a _ _ t ht u hu _ hx _ hy _ hz =>
        ⟨coset a hx.1 hy.1 hz.1, mem_smul_evenPerms (stable a t ht) (stable a u hu) hx.2 hy.2 hz.2⟩
  refine (top.seq (c' := fun _ => 0) lifted.computes).congr fun a => Set.ext fun g => ⟨fun ⟨hm, hg⟩ => ?_, ?_⟩
  · obtain ⟨n, hn, straight⟩ := alternates_evenPerms.exists_mul_mem_complement (sep a) (inv a g hg)
    have mem : g * n ∈ g • N a := ⟨n, fixing_le hn, rfl⟩
    exact ⟨g * n, ⟨⟨⟨g, hm, mem⟩, straight⟩, (H a).mul_mem hg (even a (fixing_le hn)), straight⟩, hm, flip mem⟩
  · rintro ⟨q, hq, hm, n, hn, rfl⟩
    exact ⟨hm, (H a).mul_mem hq.2.1 (even a hn)⟩

end GraphIsomorphism.Deduction
