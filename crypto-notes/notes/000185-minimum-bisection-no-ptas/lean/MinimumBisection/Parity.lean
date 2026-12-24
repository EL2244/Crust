import MinimumBisection.Parity.Time

/-!
# Hard parity equations whose pairs mix (Section 7.4)

The first system has a gap but its pairs do not mix. Scattering it along the lines of the PCP keeps the gap and makes the
pairs mix as well as the lines do. The field is chosen last: as it grows, the error of mixing vanishes, while the arity and
the gap stay fixed.
-/

noncomputable section

namespace MinimumBisection

open Complexity Constants

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] {η ε : ℝ}

/-- The second system has the three properties of Proposition 7.2. -/
theorem secondSystem_encodes {X : Type} [AddCommGroup X] [Module F X] [Module (ZMod 2) X] [Finite X] [Fintype (Var F X)]
    {H : Law X} {S : Law (QuadraticConstraint F X)} {satisfiable : Prop} (pcp : IsPCP η (1 / 2 ^ 52) H S satisfiable)
    {τ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] F} (embeds : Function.Injective τ) (large : 2 ^ 20 ≤ Fintype.card F)
    (η0 : 0 ≤ η) (η1 : η ≤ 1) (small : k ^ 2 / 2 * η ≤ ε) :
    Encodes ε (scatter (cube τ H) (firstSystem S)) satisfiable := by
  have arity : ∀ t : Kind, Even (t.arity * 255) ∧ 2 ≤ t.arity * 255 ∧ t.arity * 255 ≤ k := by decide
  refine ⟨(honest_balanced fun _ => 0).even_card, fun E hE => ?arity, fun A => ?mix, fun sat => ?complete,
    fun unsat A => ?sound⟩
  case arity =>
    simp only [scatter, firstSystem, mixture, Law.mem_support_bind, Law.mem_support_map] at hE
    obtain ⟨_, ⟨t, -, _, -, rfl⟩, _, -, rfl⟩ := hE
    exact arity t
  case mix =>
    exact ((cube_spreads embeds pcp.evading η0).pairsMix η0 η1 Kind.random (test_uniform pcp.uniform)
      (fun t => (arity t).2.2) A).trans small
  case complete =>
    obtain ⟨f, low, holds⟩ := pcp.complete sat
    refine ⟨honest f, honest_balanced f, ?_⟩
    have sums := sum_cube_honest (τ := τ) low
    rw [violated_scatter sums, firstSystem_complete holds, α_eq]
  case sound =>
    obtain ⟨A', recovered⟩ := exists_violated_le_scatter (κ := cube τ H) (firstSystem S) A
    have rare : (726 : ℝ) / Fintype.card F ^ 4 ≤ 726 / (2 ^ 20) ^ 4 := by gcongr; exact_mod_cast large
    rw [α_eq, g_eq]
    linarith [firstSystem_sound pcp.uniform (pcp.sound unsat) A', repeats_firstSystem S]

omit [CharP F 2] in
/-- A large field has room for a cube of dimension 8. -/
theorem exists_cube_embedding (large : 2 ^ 8 ≤ Fintype.card F) :
    ∃ τ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] F, Function.Injective τ := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.pow_le_pow_iff_right Nat.one_lt_two] at large
  rwa [← finrank_le_iff_exists_linearMap, Module.finrank_fin_fun]

/-- List the second system of the PCP, and number its variables. -/
theorem hardEquations_of_hasPCP [Coded F] (h : HasPCP F η (1 / 2 ^ 52)) (large : 2 ^ 20 ≤ Fintype.card F)
    (η0 : 0 ≤ η) (η1 : η ≤ 1) (small : k ^ 2 / 2 * η ≤ ε) : HardEquations ε := by
  obtain ⟨m, H, S, hm, hH, hS, pcp⟩ := h
  obtain ⟨τ, embeds⟩ := exists_cube_embedding (F := F) (by omega)
  -- The table has polynomial length, because the first point of a constraint ranges over all of it.
  have points : Listed enc fun C => Fin (m C) → F :=
    (hS.map (fun _ s => s.point 0) (by polytime)).listed fun C x => by rw [(pcp C).uniform]; exact mem_support_unif x
  have := fun C => Fintype.ofFinite (Var F (Fin (m C) → F))
  have vars : Listed enc fun C => Var F (Fin (m C) → F) := points.prod (.const _)
  obtain ⟨number, hnumber, -⟩ := vars.exists_equivFin
  exact ⟨_, _, (PTime.fintypeCard vars).polyTime, (explicit_scatter_firstSystem τ hm.ptime points hH hS).rename hnumber,
    fun C => (secondSystem_encodes (pcp C) embeds large η0 η1 small).rename (number C)⟩

/-- **Proposition 7.2**, with an error of mixing as small as we like. -/
theorem hardEquations_of_pcp (pcp : DeterminantPCP.AlgebraicPCP) (pos : 0 < ε) : HardEquations ε := by
  obtain ⟨j, large, small⟩ : ∃ j : ℕ, 23 ≤ j ∧ k ^ 2 / 2 * (5 / 2 ^ j) ≤ ε := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((k : ℝ) ^ 2 / 2 * 5 / ε) one_lt_two
    refine ⟨j + 23, by omega, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← div_le_iff₀' pos]
    exact hj.le.trans (pow_le_pow_right₀ one_le_two (by omega))
  have card : Fintype.card (GaloisField 2 (2 * j)) = 2 ^ (2 * j) := GaloisField.fintype_card 2 _ (by omega)
  let _ := Coded.ofFinite (GaloisField 2 (2 * j))
  refine hardEquations_of_hasPCP (hasPCP _ pcp large (card.trans (pow_mul ..)))
    (card ▸ Nat.pow_le_pow_right two_pos (by omega)) (by positivity) ?_ small
  rw [div_le_one (by positivity)]
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two large)

end MinimumBisection
