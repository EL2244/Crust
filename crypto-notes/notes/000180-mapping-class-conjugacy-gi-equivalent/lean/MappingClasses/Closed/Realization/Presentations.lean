import MappingClasses.Closed.Realization.Defs
import MappingClasses.Periodic.Moves.Exploring

/-!
# Working with standard presentations

This file is pure group theory. Holes of order one can be added and removed at will, the orders of the holes can be
lowered by passing to a quotient, and the genus can be recovered by counting homomorphisms to `ℤ/2`. Finally we restate
the result of `Periodic/Moves/Exploring`: a group that acts on a tiling by ideal polygons has a standard presentation.
-/

noncomputable section

namespace MappingClasses

namespace Orbifold.Shape

variable {G H : Type} [Group G] [Group H] {σ σ' : Shape} {S : Letter → G} {x : ℕ → G} {i : ℕ}

/-- The same handles with other holes. -/
def withHoles {G : Type} (S : Letter → G) (x : ℕ → G) : Letter → G
  | .a i => S (.a i)
  | .b i => S (.b i)
  | .x j => x j

open scoped commutatorElement in
/-- The word `∏ [aᵢ, bᵢ]` for `g` handles. -/
def commutators (g : ℕ) (S : Letter → G) : G := ((List.range g).map fun i => ⁅S (.a i), S (.b i)⁆).prod

theorem relator_eq_mul : σ.relator S = (σ.holes.map fun j => S (.x j)).prod * commutators σ.genus S := rfl

theorem relator_withHoles : σ.relator (withHoles S x) = (σ.holes.map x).prod * commutators σ.genus S := rfl

theorem prod_eq_of_sublist {l l' : List ℕ} (sub : l.Sublist l') (nodup : l'.Nodup) (rest : ∀ j ∈ l', j ∉ l → x j = 1) :
    (l'.map x).prod = (l.map x).prod := by
  induction sub with
  | slnil => rfl
  | cons j sub ih =>
    rw [List.nodup_cons] at nodup
    rw [List.map_cons, List.prod_cons, rest j (by simp) fun mem => nodup.1 (sub.subset mem), one_mul,
      ih nodup.2 fun i hi => rest i (by simp [hi])]
  | cons_cons j sub ih =>
    rw [List.nodup_cons] at nodup
    simp only [List.map_cons, List.prod_cons, ih nodup.2 fun i hi new => rest i (by simp [hi]) (by grind)]

/-- The holes in `l` may be renamed by `τ`, and holes of order one may be dropped and inserted. -/
theorem Presents.change_holes (h : σ.Presents S) {l : List ℕ} (τ : ℕ → ℕ) (genus : σ'.genus = σ.genus)
    (sub : l.Sublist σ.holes) (sub' : (l.map τ).Sublist σ'.holes) (rest : ∀ j ∈ σ.holes, j ∉ l → S (.x j) = 1)
    (rest' : ∀ j ∈ σ'.holes, j ∉ l.map τ → x j = 1) (same : ∀ j ∈ l, x (τ j) = S (.x j)) :
    σ'.Presents (withHoles S x) where
  relator := by
    rw [← h.relator, relator_withHoles, relator_eq_mul, genus, prod_eq_of_sublist sub σ.nodup rest,
      prod_eq_of_sublist sub' σ'.nodup rest', List.map_map]
    exact congrArg (·.prod * _) (List.map_congr_left same)
  generates := by
    refine (Subgroup.eq_top_iff' _).2 (h.mem ?_)
    rintro (i | i | j) used
    · exact Subgroup.subset_closure ⟨.a i, genus.trans_gt used, rfl⟩
    · exact Subgroup.subset_closure ⟨.b i, genus.trans_gt used, rfl⟩
    by_cases mem : j ∈ l
    · exact Subgroup.subset_closure ⟨.x (τ j), sub'.subset (List.mem_map_of_mem mem), same j mem⟩
    · exact rest j used mem ▸ one_mem _
  exists_hom X relator orders := by
    have trivial (j) (hj : j ∈ σ'.holes) (new : j ∉ l.map τ) : X (.x j) = 1 := by
      simpa [withHoles, rest' j hj new] using orders j hj
    obtain ⟨f, values⟩ := h.exists_hom (withHoles X fun j => if j ∈ l then X (.x (τ j)) else 1) (by
      rw [relator_withHoles, prod_eq_of_sublist sub σ.nodup fun _ _ new => ite_eq_right new]
      rw [relator_eq_mul, genus, prod_eq_of_sublist sub' σ'.nodup trivial, List.map_map] at relator
      rwa [List.map_congr_left (g := fun j => X (.x (τ j))) fun _ mem => ite_eq_left mem]) fun j _ => by
      by_cases mem : j ∈ l
      · simpa [withHoles, mem, same] using orders _ (sub'.subset (List.mem_map_of_mem mem))
      · simp [withHoles, mem]
    refine ⟨f, ?_⟩
    rintro (i | i | j) used
    · exact values (.a i) (genus.symm.trans_gt used)
    · exact values (.b i) (genus.symm.trans_gt used)
    by_cases mem : j ∈ l.map τ
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mem
      simpa [withHoles, hj, same] using values (.x j) (sub.subset hj)
    · simp [withHoles, rest' j used mem, trivial j used mem]

/-- If a quotient map only lowers the orders of the holes, then the generators present the quotient too. -/
theorem Presents.map {φ : G →* H} (h : σ.Presents S) (onto : Function.Surjective φ)
    (ker : ∀ {K : Type} [Group K] (χ : G →* K),
      (∀ j ∈ σ.holes, ∀ k : ℤ, φ (S (.x j)) ^ k = 1 → χ (S (.x j)) ^ k = 1) → ∀ a, φ a = 1 → χ a = 1) :
    σ.Presents fun l => φ (S l) where
  relator := by rw [← map_relator, h.relator, map_one]
  generates := (Subgroup.eq_top_iff' _).2 <| onto.forall.2 <|
    h.mem (K := (Subgroup.closure ((φ <| S ·) '' σ.letters)).comap φ) fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩
  exists_hom S' relator orders := by
    obtain ⟨χ, eq⟩ := h.exists_hom S' relator fun j hj =>
      orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one (orders j hj)).trans (orderOf_map_dvd φ _))
    have le : φ.ker ≤ χ.ker := ker χ fun j hj k one => by
      obtain ⟨k, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.2 one
      rw [eq (.x j) hj, zpow_mul, zpow_natCast, orders j hj, one_zpow]
    exact ⟨φ.liftOfSurjective onto ⟨χ, le⟩, by simpa using eq⟩

/-- A homomorphism passes to such a quotient as soon as it respects the new orders. -/
theorem Presents.exists_factor {K : Type} [Group K] {φ : G →* H} (h : σ.Presents S) (h' : σ.Presents fun l => φ (S l))
    (χ : G →* K) (orders : ∀ j ∈ σ.holes, χ (S (.x j)) ^ orderOf (φ (S (.x j))) = 1) :
    ∃ χ' : H →* K, ∀ a, χ' (φ a) = χ a :=
  (h'.exists_hom (fun l => χ (S l)) (by rw [← map_relator, h.relator, map_one]) orders).imp fun χ' eq =>
    h.hom_ext (f := χ'.comp φ) eq

theorem Presents.surjective {φ : G →* H} (h : σ.Presents fun l => φ (S l)) : Function.Surjective φ :=
  h.mem (K := φ.range) fun l _ => ⟨S l, rfl⟩

/-- If a homomorphism takes one presentation to another, it does no more than lower the orders of the holes. -/
theorem Presents.ker_le_of_pow_mem {η : G →* H} {S' : Letter → H} (h : σ.Presents S) (h' : σ.Presents S')
    (maps : ∀ l ∈ σ.letters, η (S l) = S' l) (N : Subgroup G) [N.Normal]
    (mem : ∀ j ∈ σ.holes, S (.x j) ^ orderOf (S' (.x j)) ∈ N) : η.ker ≤ N := fun γ one => by
  obtain ⟨back, values⟩ := h'.exists_hom (fun l => QuotientGroup.mk' N (S l))
    (by rw [← map_relator, h.relator, map_one])
    fun j hj => (map_pow ..).symm.trans ((QuotientGroup.eq_one_iff _).2 (mem j hj))
  have factors := h.hom_ext (f := back.comp η) (fun l hl => (congrArg back (maps l hl)).trans (values l hl)) γ
  exact (QuotientGroup.eq_one_iff _).1 (factors.symm.trans ((congrArg back one).trans back.map_one))

/-- If all holes are punctures, a homomorphism to `ℤ/2` takes any values on the handles and on all holes but one. -/
theorem Presents.card_hom (h : σ.Presents S) (punctures : ∀ j ∈ σ.holes, orderOf (S (.x j)) = 0) :
    Nat.card (G →* Multiplicative (ZMod 2)) = 2 ^ (2 * σ.genus + (σ.holes.length - 1)) := by
  let restrict (χ : G →* Multiplicative (ZMod 2)) := (fun i : Fin σ.genus => (χ (S (.a i)), χ (S (.b i))),
    fun j : σ.holes.tail.toFinset => χ (S (.x j)))
  suffices restrict.Bijective by
    rw [Nat.card_eq_of_bijective _ this]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card,
      Fintype.card_coe, List.toFinset_card_of_nodup (σ.nodup.sublist (List.tail_sublist _)), List.length_tail]
    simp [pow_add, pow_mul]
  refine ⟨fun χ χ' eq => MonoidHom.ext (h.hom_ext ?_), fun (v, w) => ?_⟩
  · have tail (j) (hj : j ∈ σ.holes.tail) : χ (S (.x j)) = χ' (S (.x j)) :=
      congrArg (·.2 ⟨j, List.mem_toFinset.2 hj⟩) eq
    rintro (i | i | j) used
    · exact congrArg (·.1 ⟨i, used⟩ |>.1) eq
    · exact congrArg (·.1 ⟨i, used⟩ |>.2) eq
    obtain ⟨first, l, holes⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem used)
    rw [holes] at tail
    refine (List.mem_cons.1 (holes ▸ x_mem.1 used)).elim (fun eq => ?_) (tail j)
    have relators : χ (σ.relator S) = χ' (σ.relator S) := by simp [h.relator]
    rw [map_relator, map_relator] at relators
    simpa [relator_eq_prod, holes, List.map_congr_left (l := l) tail, eq] using relators
  let y (j : ℕ) := if mem : j ∈ σ.holes.tail.toFinset then w ⟨j, mem⟩ else 1
  obtain ⟨χ, values⟩ := h.exists_hom (fun
      | .a i => if lt : i < σ.genus then (v ⟨i, lt⟩).1 else 1
      | .b i => if lt : i < σ.genus then (v ⟨i, lt⟩).2 else 1
      | .x j => if j ∈ σ.holes.tail then y j else (σ.holes.tail.map y).prod⁻¹) (by
    rw [relator_eq_prod]
    clear_value y
    obtain ⟨g, _ | ⟨first, l⟩, nodup⟩ := σ
    · rfl
    · refine (congrArg₂ (· * ·) (ite_eq_right (List.nodup_cons.1 nodup).1) ?_).trans (inv_mul_cancel _)
      exact congrArg List.prod (List.map_congr_left fun _ mem => ite_eq_left mem))
    fun j hj => by rw [punctures j hj, pow_zero]
  refine ⟨χ, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · simp [restrict, values (.a i) i.2, values (.b i) i.2]
  · have mem := List.mem_toFinset.1 j.2
    exact (values (.x j) (List.mem_of_mem_tail mem)).trans ((ite_eq_left mem).trans (dite_eq_left j.2))

end Orbifold.Shape

open Orbifold

variable {G X ι : Type} [Group G] {first : ℕ} {l : List ℕ}

/-- A standard system of blocks gives a standard presentation. Its boundary becomes the first hole. -/
theorem Moves.IsOrbifold.exists_presents {m : ℕ → G} (h : IsOrbifold ⊤ ((first :: l).map fun j => (m j, orderOf (m j))))
    (nodup : (first :: l).Nodup) (puncture : orderOf (m first) = 0) :
    ∃ g S, Shape.Presents ⟨g, first :: l, nodup⟩ S ∧ ∀ j, IsConj (m j) (S (.x j)) := by
  rw [List.map_cons, puncture] at h
  obtain ⟨u, -, L, has, system⟩ := h.bounds
  obtain ⟨new, distinct⟩ := List.nodup_cons.1 nodup
  obtain ⟨v, handles, none, basis, eq⟩ := system.exists_sorted (A := []) distinct has
  obtain ⟨g, A, B, rfl⟩ : ∃ (g : ℕ) (A B : ℕ → G), handles = (List.range g).map fun i => ⟨.none, B i, A i⟩ :=
    ⟨handles.length, fun i => (handles.getD i ⟨.none, 1, 1⟩).b, fun i => (handles.getD i ⟨.none, 1, 1⟩).a,
      List.ext_getElem (by simp) fun i lt _ => by simp [lt, ← none _ (List.getElem_mem lt)]⟩
  -- The generators are the letters of the system, together with the inverse of its boundary.
  let path := Function.update v first u
  let S : Letter → G := fun | .a i => A i | .b i => B i | .x j => path j * m j * (path j)⁻¹
  have hole (j) (hj : j ∈ l) : S (.x j) = v j * m j * (v j)⁻¹ := by simp [S, path, ne_of_mem_of_not_mem hj new]
  let rest : Shape := ⟨g, l, distinct⟩
  have split {H : Type} [Group H] (Y : Letter → H) :
      Shape.relator ⟨g, first :: l, nodup⟩ Y = 1 ↔ Y (.x first) = (rest.relator Y)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    simp only [Shape.relator, List.map_cons, List.prod_cons, mul_assoc, rest]
  have around : rest.relator S = u * (m first)⁻¹ * u⁻¹ := by
    rw [← eq, Shape.relator, List.map_congr_left hole]
    simp [boundary, Function.comp_def, Block.foot, Block.second, S, rest, commutatorElement_def]
  have closes : S (.x first) = (rest.relator S)⁻¹ := by rw [around]; simp [S, path, mul_assoc]
  refine ⟨g, S, ⟨(split S).2 closes, (Subgroup.eq_top_iff' _).2 (basis.induction _ ?_), fun Y relator orders => ?_⟩,
    fun j => isConj_iff.2 ⟨_, rfl⟩⟩
  · simp only [forall_mem_letters, List.nil_append, List.forall_mem_append, List.forall_mem_map]
    exact ⟨fun j hj => ⟨Subgroup.subset_closure ⟨.x j, .tail _ hj, hole j hj⟩, one_mem _⟩, fun i hi =>
      ⟨Subgroup.subset_closure ⟨.a i, List.mem_range.1 hi, rfl⟩,
        inv_mem (Subgroup.subset_closure ⟨.b i, List.mem_range.1 hi, rfl⟩)⟩⟩
  -- The letters can be sent anywhere, and the relator then takes care of the first hole.
  obtain ⟨f, values⟩ := IsBasis.exists_hom (K := ⊤)
    (l := l.flatMap (fun j => [some (Letter.x j), .none]) ++ (List.range g).flatMap fun i => [some (.a i), some (.b i)])
    (letter := fun
      | .none => (1, 1) | some (.a i) => (A i, 0) | some (.b i) => ((B i)⁻¹, 0)
      | some (.x j) => (v j * m j * (v j)⁻¹, orderOf (m j)))
    (by simpa [letters, List.map_flatMap, List.flatMap_map, Block.first, Block.second, Block.foot] using basis)
    (fun | .none => 1 | some (.b i) => (Y (.b i))⁻¹ | some l => Y l) (by
      simp only [List.forall_mem_append, List.forall_mem_flatMap]
      refine ⟨fun j hj => ?_, by simp⟩
      have order : orderOf (S (.x j)) = orderOf (m j) := orderOf_eq_orderOf_iff.2 fun n => by simp [S]
      simpa [order] using orders j (.tail _ hj))
  replace values : ∀ k ∈ rest.letters, f (S k) = Y k
    | .a i, hi => values (some (.a i)) (by simpa using hi)
    | .b i, hi => by simpa using values (some (.b i)) (by simpa using hi)
    | .x j, hj => hole j hj ▸ values (some (.x j)) (by simpa using hj)
  refine ⟨f, fun | .a i, used => values (.a i) used | .b i, used => values (.b i) used | .x j, used => ?_⟩
  obtain rfl | hj := List.mem_cons.1 used
  · rw [closes, map_inv, Shape.map_relator, Shape.relator_congr values, (split Y).1 relator]
  · exact values (.x j) hj

/-- A group that acts on a tiling has a standard presentation. The holes are its marks, under any names and in any order
that begins with a puncture. -/
theorem Dessin.Marks.exists_presents [MulAction G X] {D : Dessin G X} {m : ι → G} (marks : D.Marks m)
    (nodup : (first :: l).Nodup) {named : ℕ → ι} (once : ∀ i, ∃! j, j ∈ first :: l ∧ named j = i)
    (puncture : orderOf (m (named first)) = 0) :
    ∃ g S, Shape.Presents ⟨g, first :: l, nodup⟩ S ∧ ∀ j, IsConj (m (named j)) (S (.x j)) := by
  obtain ⟨L, distinct, all, h⟩ := marks.isOrbifold
  have perm : L.Perm ((first :: l).map named) :=
    (List.perm_ext_iff_of_nodup distinct (nodup.map_on fun i hi j hj eq => (once _).unique ⟨hi, eq⟩ ⟨hj, rfl⟩)).2
      fun i => iff_of_true (all i) (List.mem_map.2 (once i).exists)
  exact Moves.IsOrbifold.exists_presents (m := fun j => m (named j))
    (List.map_map ▸ h.perm (perm.map _) :) nodup puncture

end MappingClasses
