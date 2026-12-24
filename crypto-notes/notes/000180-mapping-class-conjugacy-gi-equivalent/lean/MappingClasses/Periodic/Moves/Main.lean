import MappingClasses.Periodic.Moves.Comparison
import MappingClasses.Periodic.Moves.Exploring

/-!
# Nielsen's classification, for groups

A periodic class makes its surface a cyclic cover of an orbifold. This folder classifies such covers by group theory
alone, in three steps.

1. The group `G` of the orbifold has a standard system of generators (`Exploring`, which builds on `Dessin`, `Marks`,
   `Exchange`, `Components` and `Orbifold`).
2. Twists of the orbifold (`Basis`, `Blocks`) change the monodromy `ρ` on that system in every way that keeps it onto
   and keeps its values on the marks (`Monodromy`).
3. So two such groups can be compared letter by letter (`Comparison`).

A mark is the loop around a cone point or a puncture of the orbifold. Up to conjugation in the kernel of `ρ`, it stands
for one point of the cover. This is how the action on the punctures is prescribed.
-/

noncomputable section

namespace MappingClasses

open Function

open Moves

variable {G G' X X' ι : Type} [Group G] [Group G'] {m : ι → G} {m' : ι → G'} {q r : ℕ} [NeZero q]
  {ρ : G →* Multiplicative (ZMod q)} {ρ' : G' →* Multiplicative (ZMod q)}

/-- Nielsen's theorem, for groups with a standard system of generators. -/
theorem Moves.IsOrbifold.exists_mulEquiv (onto : Surjective ρ) (onto' : Surjective ρ')
    (rank : Nat.card (ρ.ker →* Multiplicative (ZMod 2)) = 2 ^ r)
    (rank' : Nat.card (ρ'.ker →* Multiplicative (ZMod 2)) = 2 ^ r)
    {l : List ι} (nodup : l.Nodup) (all : ∀ i, i ∈ l) {n : ι → ℕ}
    (h : IsOrbifold ⊤ (l.map fun i => (m i, n i))) (h' : IsOrbifold ⊤ (l.map fun i => (m' i, n i)))
    (holes : ∀ i, m i ^ n i = 1 ∧ m' i ^ n i = 1 ∧ ρ' (m' i) = ρ (m i)) :
    ∃ θ : G ≃* G', (∀ g, ρ' (θ g) = ρ g) ∧ ∀ i, ∃ δ, ρ' δ = 1 ∧ θ (m i) = δ * m' i * δ⁻¹ := by
  classical
  -- Use the same puncture as the boundary on both sides, and put the other holes in the same order.
  obtain ⟨i₀, zero⟩ : ∃ i, n i = 0 := by
    obtain ⟨c, C, perm, -⟩ := h
    exact (List.mem_map.1 (perm.mem_iff.1 List.mem_cons_self)).imp fun _ eq => congrArg Prod.snd eq.2
  have : Fintype ι := .ofList _ all
  obtain ⟨others, nodup', all'⟩ : ∃ l : List {i // i ≠ i₀}, l.Nodup ∧ ∀ i, i ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have perm : l.Perm (i₀ :: others.map Subtype.val) :=
    (List.perm_ext_iff_of_nodup nodup (List.nodup_cons.2 ⟨by simp, nodup'.map Subtype.val_injective⟩)).2
      (by simp [all, all', em])
  have standard {G : Type} [Group G] {m : ι → G} (h : IsOrbifold ⊤ (l.map fun i => (m i, n i))) :
      ∃ (u₀ : G) (u : {i // i ≠ i₀} → G) (L : List (Block G)), (∀ X ∈ L, X.order = none) ∧
        IsSystem ⊤ (others.map (fun i => ⟨some (n i.1), m i.1, u i⟩) ++ L) (u₀ * (m i₀)⁻¹ * u₀⁻¹) := by
    replace h := h.perm (perm.map _)
    rw [List.map_cons, zero, List.map_map] at h
    obtain ⟨u₀, -, L, has, system⟩ := h.bounds
    exact ⟨u₀, IsSystem.exists_sorted (A := []) nodup' system has⟩
  obtain ⟨u₀, u, L, handles, system⟩ := standard h
  obtain ⟨u₀', u', L', handles', system'⟩ := standard h'
  clear h h' standard
  wlog fewer : L'.length ≤ L.length generalizing G G'
  · obtain ⟨θ, keeps, conj⟩ := this onto' onto rank' rank (fun i => ⟨(holes i).2.1, (holes i).1, (holes i).2.2.symm⟩)
      u₀' u' L' handles' system' u₀ u L handles system (by omega)
    refine ⟨θ.symm, fun g => by simpa using (keeps (θ.symm g)).symm, fun i => ?_⟩
    obtain ⟨δ, one, eq⟩ := conj i
    exact ⟨θ.symm δ⁻¹, by simp [← keeps, one], θ.injective (by simp [eq, mul_assoc])⟩
  obtain ⟨θ, keeps, boundary, conj⟩ := system.exists_mulEquiv_of_sorted onto onto' rank rank' nodup' all' fewer handles
    handles' system' (holes ·.1) (ρ' u₀' / ρ u₀)
  -- An inner automorphism puts the boundary in place, and takes back the change in the offsets.
  obtain ⟨v, hv⟩ : ∃ v, v = u₀'⁻¹ * θ u₀ := ⟨_, rfl⟩
  refine ⟨θ.trans (MulAut.conj v), fun g => by simp [keeps], fun i => ?_⟩
  obtain rfl | ne := eq_or_ne i i₀
  · exact ⟨1, map_one _, by simpa [hv, mul_assoc] using congrArg (u₀'⁻¹ * ·⁻¹ * u₀') boundary⟩
  · obtain ⟨δ, value, eq⟩ := conj ⟨i, ne⟩
    exact ⟨v * δ, by simp [hv, value, keeps, mul_assoc], by simp [eq, mul_assoc]⟩

/-- **The algebra behind Fact 7.2 and Lemma 7.3.** Let two cyclic covers of orbifolds have fundamental groups of the
same rank `r`, as measured by homomorphisms to `ℤ/2`. Let the cone points and punctures be matched so that the marks
have the same orders and the same monodromies. Then there is an isomorphism that keeps the monodromy and takes each mark
to its partner, up to conjugation in the cover. -/
theorem Dessin.exists_mulEquiv [MulAction G X] [MulAction G' X'] {D : Dessin G X} {D' : Dessin G' X'}
    (marks : D.Marks m) (marks' : D'.Marks m') (onto : Surjective ρ) (onto' : Surjective ρ')
    (values : ∀ i, ρ' (m' i) = ρ (m i)) (orders : ∀ i, orderOf (m' i) = orderOf (m i))
    (rank : Nat.card (ρ.ker →* Multiplicative (ZMod 2)) = 2 ^ r)
    (rank' : Nat.card (ρ'.ker →* Multiplicative (ZMod 2)) = 2 ^ r) :
    ∃ θ : G ≃* G', (∀ g, ρ' (θ g) = ρ g) ∧ ∀ i, ∃ δ, ρ' δ = 1 ∧ θ (m i) = δ * m' i * δ⁻¹ := by
  obtain ⟨l, nodup, all, h⟩ := marks.isOrbifold
  obtain ⟨l', nodup', all', h'⟩ := marks'.isOrbifold
  have perm : l'.Perm l := (List.perm_ext_iff_of_nodup nodup' nodup).2 (by simp [all, all'])
  exact h.exists_mulEquiv onto onto' rank rank' nodup all (by simpa only [orders] using h'.perm (perm.map _))
    fun i => ⟨pow_orderOf_eq_one _, orders i ▸ pow_orderOf_eq_one _, values i⟩

end MappingClasses
