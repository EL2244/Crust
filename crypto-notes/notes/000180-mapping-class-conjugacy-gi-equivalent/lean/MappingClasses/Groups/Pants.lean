import MappingClasses.Groups.Polygon
import MappingClasses.Groups.DehnNielsenBaer

/-!
# Recognizing a pair of pants

If the product of three peripheral loops is trivial, they define a map from the standard pair of pants. No surface has a
smaller area, so this map is a homeomorphism.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {a b c a' b' c' : Cusp}

/-- The standard pair of pants is a square that is folded along a diagonal. -/
def pants : Fan := ⟨4, fun i => if i % 2 = 0 then i + 1 else i - 1, by decide, by decide, by decide, by decide⟩

/-- The loop around the vertex `0`, which is glued to the vertex `2`. -/
theorem pants_loop_zero : pants.T.loop (Fan.cusp 0) = (pants.petal 0 * pants.petal 2)⁻¹ := by
  have loop := pants.loop_top
  rw [Function.minimalPeriod_eq_prime (p := 2) (by decide) (by decide)] at loop
  exact loop.trans (congrArg (fun γ => (pants.petal 0 * γ)⁻¹) (mul_one (pants.petal 2)))

/-- The loops around the two ends of the fold. -/
theorem pants_loop_succ {i : ℕ} (h : i = 0 ∨ i = 2) : pants.T.loop (Fan.cusp (i + 1)) = pants.petal i := by
  obtain ⟨lt, opp, fixed⟩ : i + 1 < pants.n ∧ pants.opp (i + 1) = i ∧
      Fan.next (pants.rev (pants.side (i + 1))) = pants.side (i + 1) := by obtain rfl | rfl := h <;> decide
  have loop : pants.T.loop (Fan.cusp (Fan.vertex (pants.side (i + 1)))) = _ :=
    pants.domain.loop_corner (e := pants.sideEdge (i + 1)) (MulAction.period_eq_one_iff.2 (Fin.ext fixed))
  rw [pants.vertex_side lt] at loop
  rw [loop, ← congrArg pants.petal opp, pants.petal_opp lt]
  simp [Triangulation.readAround, Fan.petal]

theorem pants_exists_deck (x : Cusp) : ∃ γ ∈ pants.T.deck, γ x = Fan.cusp 1 ∨ γ x = Fan.cusp 3 ∨ γ x = Fan.cusp 0 :=
  match pants.exists_deck_cusp x with
  | ⟨0, _, γ, hγ, eq⟩ => ⟨γ, hγ, .inr (.inr eq)⟩
  | ⟨1, _, γ, hγ, eq⟩ => ⟨γ, hγ, .inl eq⟩
  | ⟨2, _, γ, hγ, eq⟩ => ⟨pants.petal 0 * γ, mul_mem (pants.petal_mem 0) hγ,
      .inr (.inr ((congrArg (pants.petal 0) eq).trans (pants.petal_cusp_glued (i := 0) (by decide))))⟩
  | ⟨3, _, γ, hγ, eq⟩ => ⟨γ, hγ, .inr (.inl eq)⟩

/-- A surface with three peripheral loops whose product is trivial is a pair of pants. -/
theorem exists_isLift_pants (h : T.loop a * T.loop b * T.loop c = 1) :
    ∃ φ, IsLift pants.T T φ ∧ φ (Fan.cusp 1) = a ∧ φ (Fan.cusp 3) = b ∧ φ (Fan.cusp 0) = c := by
  let g (i : ℕ) := [T.loop a, (T.loop a)⁻¹, T.loop b].getD i (T.loop b)⁻¹
  have inv : ∀ i < pants.n, g (pants.opp i) = (g i)⁻¹
    | 0, _ | 1, _ | 2, _ | 3, _ => by simp [g, pants]
  have mem : ∀ i, g i ∈ T.deck
    | 0 | 1 | 2 | _ + 3 => by simp [g, T.loop_mem]
  have hc := pants.isCocycle_label inv
  have first : pants.T.holonomy (pants.label g) (pants.petal 0) = T.loop a := pants.holonomy_petal inv (by decide)
  have second : pants.T.holonomy (pants.label g) (pants.petal 2) = T.loop b := pants.holonomy_petal inv (by decide)
  have third : pants.T.holonomy (pants.label g) (pants.T.loop (Fan.cusp 0)) = T.loop c := by
    rw [pants_loop_zero, hc.holonomy_inv (mul_mem (pants.petal_mem 0) (pants.petal_mem 2)),
      hc.holonomy_mul (pants.petal_mem 0) (pants.petal_mem 2), first, second, inv_eq_of_mul_eq_one_right h]
  rw [← pants_loop_succ (.inl rfl)] at first
  rw [← pants_loop_succ (.inr rfl)] at second
  have hh : IsPeripheralHom pants.T T (pants.T.holonomy (pants.label g)) :=
    .of_orbits (fun _ => hc.holonomy_mem fun e => by unfold Fan.label; split; exacts [mem _, one_mem _])
      (fun _ hγ _ => hc.holonomy_mul hγ) fun p => by
        obtain ⟨γ, hγ, eq | eq | eq⟩ := pants_exists_deck p
        exacts [⟨γ, hγ, a, eq ▸ first⟩, ⟨γ, hγ, b, eq ▸ second⟩, ⟨γ, hγ, c, eq ▸ third⟩]
  obtain ⟨φ, lift, conj⟩ := hh.exists_isLift (six_le_size T)
  have image {p q : Cusp} (eq : pants.T.holonomy (pants.label g) (pants.T.loop p) = T.loop q) : φ p = q :=
    T.loop_injective (by rw [lift.loop_apply, conj _ (pants.T.loop_mem p), eq])
  exact ⟨φ, lift, image first, image second, image third⟩

/-- If the product of three peripheral loops is trivial, there are no other punctures. -/
theorem Triangulation.puncture_cases_of_loops (h : T.loop a * T.loop b * T.loop c = 1) (x : Cusp) :
    T.puncture x = T.puncture a ∨ T.puncture x = T.puncture b ∨ T.puncture x = T.puncture c := by
  obtain ⟨φ, lift, rfl, rfl, rfl⟩ := exists_isLift_pants h
  obtain ⟨x, rfl⟩ := φ.surjective x
  obtain ⟨γ, hγ, eq⟩ := pants_exists_deck x
  simp only [lift.puncture_eq_iff, ← pants.T.puncture_deck_apply hγ x]
  exact eq.imp (congrArg _) (.imp (congrArg _) (congrArg _))

/-- Any two such triples are related by a class. -/
theorem exists_isLift_of_loops (h : T.loop a * T.loop b * T.loop c = 1)
    (h' : T'.loop a' * T'.loop b' * T'.loop c' = 1) :
    ∃ g, IsLift T T' g ∧ g a = a' ∧ g b = b' ∧ g c = c' := by
  obtain ⟨φ, lift, rfl, rfl, rfl⟩ := exists_isLift_pants h
  obtain ⟨φ', lift', rfl, rfl, rfl⟩ := exists_isLift_pants h'
  exact ⟨φ' * φ⁻¹, lift'.mul lift.inv, by simp⟩

end MappingClasses
