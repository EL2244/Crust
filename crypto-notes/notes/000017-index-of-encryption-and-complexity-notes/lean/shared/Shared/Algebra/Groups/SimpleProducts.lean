import Shared.Algebra.Groups.Subgroups

/-!
# Subgroups of products of simple groups

Two maps onto simple groups are either jointly onto or the same up to an isomorphism (Goursat). Maps onto perfect groups that
are jointly onto in pairs are jointly onto. Together these make up Scott's lemma: a subdirect product of non-abelian simple
groups is a product of diagonals. Last, a normal subgroup of such a product is the product of some of the factors.
-/

open Subgroup Function
open scoped commutatorElement

variable {G A B ι : Type*} [Group G] [Group A] [Group B] {T : ι → Type*} [∀ i, Group (T i)]

/-- **Goursat's lemma** for simple groups. -/
theorem MonoidHom.jointly_surjective_or_exists_mulEquiv [IsSimpleGroup A] [IsSimpleGroup B] {f : G →* A} {g : G →* B}
    (hf : Surjective f) (hg : Surjective g) : (∀ a b, ∃ x, f x = a ∧ g x = b) ∨ ∃ e : A ≃* B, ∀ x, e (f x) = g x := by
  rcases (Normal.map (H := f.ker) inferInstance g hg).eq_bot_or_eq_top with h | h
  · right
    have le : f.ker ≤ g.ker := map_le_iff_le_comap.1 h.le
    let φ : A →* B := (QuotientGroup.lift f.ker g le).comp
      (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toMonoidHom
    have hφ (x : G) : φ (f x) = g x :=
      congrArg (QuotientGroup.lift f.ker g le)
        ((QuotientGroup.quotientKerEquivOfSurjective f hf).symm_apply_apply (QuotientGroup.mk x))
    have onto : Surjective φ := hg.forall.2 fun x => ⟨f x, hφ x⟩
    refine ⟨.ofBijective φ ⟨φ.ker_eq_bot_iff.1 ?_, onto⟩, hφ⟩
    refine (Normal.eq_bot_or_eq_top inferInstance).resolve_right fun e => ?_
    obtain ⟨a, ha⟩ := onto.exists.1 (exists_ne (1 : B))
    exact ha (e.ge (mem_top a))
  · refine .inl fun a b => ?_
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, (hy : f y = 1), e⟩ := h.ge (mem_top ((g x)⁻¹ * b))
    exact ⟨x * y, by simp [hy], by simp [show g y = _ from e]⟩

/-- Finitely many maps onto perfect groups that are jointly onto in pairs are jointly onto. -/
theorem MonoidHom.jointly_surjective_of_pairwise [Finite ι] (f : ∀ i, G →* T i) (perfect : ∀ i, commutator (T i) = ⊤)
    (onto : ∀ i, Surjective (f i)) (pair : ∀ i j, i ≠ j → ∀ a b, ∃ x, f i x = a ∧ f j x = b) (t : ∀ i, T i) :
    ∃ x, ∀ i, f i x = t i := by
  classical
  have := Fintype.ofFinite ι
  have key (i : ι) (s : Finset ι) (hi : i ∉ s) : ∃ N : Subgroup G, N.Normal ∧ N.map (f i) = ⊤ ∧ ∀ j ∈ s, N ≤ (f j).ker := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, normal_top, map_top_of_surjective _ (onto i), by simp⟩
    | insert j s _ ih =>
      rw [Finset.mem_insert, not_or] at hi
      obtain ⟨N, hN, hi', hs⟩ := ih hi.2
      have hj : (f j).ker.map (f i) = ⊤ := (eq_top_iff' _).2 fun a => (pair i j hi.1 a 1).imp fun _ => And.symm
      refine ⟨⁅N, (f j).ker⁆, inferInstance, by rw [map_commutator, hi', hj]; exact perfect i, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      exacts [commutator_le_right _ _, (commutator_le_left _ _).trans (hs k hk)]
  let F : G →* ∀ i, T i := .mk' (fun x i => f i x) fun x y => funext fun i => map_mul (f i) x y
  refine (pi_mem_of_mulSingle_mem (H := F.range) t fun i => ?_).imp fun _ e => congrFun e
  obtain ⟨N, -, hi, hs⟩ := key i (Finset.univ.erase i) (by simp)
  obtain ⟨x, hx, e⟩ := hi.ge (mem_top (t i))
  refine ⟨x, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; rw [Pi.mulSingle_eq_same]; exact e
  · rw [Pi.mulSingle_eq_of_ne hj]; exact hs j (by simpa using hj) hx

/-- A subgroup that the `i`-th factor normalizes, and that has an element with a nontrivial `i`-th coordinate, contains that
factor if the factor is simple and non-abelian. -/
theorem Subgroup.mulSingle_mem_of_conj_mem [DecidableEq ι] {N : Subgroup (∀ i, T i)} {i : ι} [IsSimpleGroup (T i)]
    (hT : ∃ a b : T i, a * b ≠ b * a) (hN : ∀ x ∈ N, ∀ t : T i, Pi.mulSingle i t * x * (Pi.mulSingle i t)⁻¹ ∈ N)
    {x : ∀ i, T i} (hx : x ∈ N) (hi : x i ≠ 1) (t : T i) : Pi.mulSingle i t ∈ N := by
  obtain ⟨a, b, hab⟩ := hT
  obtain ⟨c, hc⟩ : ∃ c, c * x i ≠ x i * c := by
    by_contra! h
    exact hi (mem_bot.1 (IsSimpleGroup.center_eq_bot hab ▸ mem_center_iff.2 h))
  have hM : (N.comap (MonoidHom.mulSingle T i)).Normal :=
    ⟨fun y hy g => by rw [mem_comap, map_mul, map_mul, map_inv]; exact hN _ hy g⟩
  refine (hM.eq_bot_or_eq_top.resolve_left fun e => hc ?_).ge (mem_top t)
  refine commutatorElement_eq_one_iff_mul_comm.1 (mem_bot.1 (e.le ?_))
  show Pi.mulSingle i ⁅c, x i⁆ ∈ N
  convert N.mul_mem (hN x hx c) (N.inv_mem hx) using 1
  funext j
  by_cases hj : j = i
  · subst hj; simp [commutatorElement_def]
  · simp [hj]

/-- A normal subgroup of a finite product of non-abelian simple groups is the product of some of the factors. -/
theorem Subgroup.Normal.exists_set_mem_iff [Finite ι] [∀ i, IsSimpleGroup (T i)] (hT : ∀ i, ∃ a b : T i, a * b ≠ b * a)
    {N : Subgroup (∀ i, T i)} (hN : N.Normal) : ∃ s : Set ι, ∀ x, x ∈ N ↔ ∀ i ∉ s, x i = 1 := by
  classical
  refine ⟨{i | ∃ x ∈ N, x i ≠ 1}, fun x => ⟨fun hx i hi => not_not.1 fun h => hi ⟨x, hx, h⟩, fun h => ?_⟩⟩
  refine pi_mem_of_mulSingle_mem x fun i => ?_
  by_cases hi : ∃ y ∈ N, y i ≠ 1
  · obtain ⟨y, hy, h1⟩ := hi
    exact mulSingle_mem_of_conj_mem (hT i) (fun z hz _ => hN.conj_mem z hz _) hy h1 _
  · rw [h i hi, Pi.mulSingle_one]; exact N.one_mem
