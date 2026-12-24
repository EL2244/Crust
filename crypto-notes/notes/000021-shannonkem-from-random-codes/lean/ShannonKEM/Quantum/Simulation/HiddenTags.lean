import ShannonKEM.Quantum.Simulation.Collisions
import ShannonKEM.Quantum.Simulation.RareEnds
/-!
# The change of the tags cannot be noticed

If no two tags with one salt had the same rest, every pad would be used once, and the bits that carry the
messages would be uniform. There are such collisions, but a given tag is in one only with probability
2^-352. So the attacker cannot tell either function, with or without the messages, from its version
without collisions. Those two versions are equal in distribution.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params Chain Reprogramming
set_option exponentiation.threshold 600

section
variable {P : Params} {u : ℕ} (split : Fin u ⊕ Fin P.m ≃ Fin 1088)

/-- A block from its rest and its other bits. -/
def joinEnd (rest : Bits (Fin u)) (other : Bits (Fin P.m)) : Block :=
  fun o => (rest ⧺ other) (split.symm o)

theorem restOf_joinEnd (rest other) : restOf split (joinEnd split rest other) = rest :=
  funext fun _ => by rw [restOf, joinEnd, Equiv.symm_apply_apply, Sum.elim_inl]

theorem ex_joinEnd (F : (TagName P → Block) → ℝ) : (unif _).ex F =
    (unif (TagName P → Bits (Fin u))).ex fun rest => (unif (TagName P → Bits (Fin P.m))).ex fun other =>
      F fun ξ => joinEnd split (rest ξ) (other ξ) :=
  (ex_unif_equiv (Ω' := (TagName P → Bits (Fin u)) × (TagName P → Bits (Fin P.m)))
    ⟨fun p ξ => joinEnd split (p.1 ξ) (p.2 ξ),
      fun ends => (fun ξ => restOf split (ends ξ), fun ξ j => ends ξ (split (inr j))),
      fun p => by simp only [restOf_joinEnd]; simp [joinEnd], fun ends => by
        funext ξ o
        obtain ⟨_ | _, rfl⟩ := split.surjective o <;> simp [joinEnd, restOf]⟩ F).symm.trans
    (ex_unif_pair _)

/-- Without collisions, the pads hide the messages perfectly. -/
theorem ex_pads {rest : TagName P → Bits (Fin u)} (free : CollisionFree rest)
    (F : (TagName P → Bits (Fin P.m)) → ℝ) :
    ((unif (Pads P u)).ex fun G => F fun ξ => ξ.2 ∘ inr + G (ξ.1 ⧺ rest ξ)) = (unif _).ex F := by
  have once : Injective fun ξ : TagName P => ξ.1 ⧺ rest ξ := fun ξ ξ' same =>
    free ξ ξ' (funext fun i => congrFun same (inl i)) (funext fun i => congrFun same (inr i))
  rw [← ex_unif_comp (law_add_left fun ξ : TagName P => ξ.2 ∘ inr) F,
    ← law_restrict (Ω := Bits (Fin P.m)) once]
  rfl

include split in
theorem many_rests (short : P.m ≤ 264) :
    Fintype.card (Bits (Fin 208 ⊕ Fin P.m)) * 2 ^ 352 ≤ Fintype.card (Bits (Fin u)) := by
  have total : u + P.m = 1088 := by simpa using Fintype.card_congr split
  simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ZMod.card]
  exact (Nat.pow_add 2 _ 352).ge.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

end

variable {L : QuantumLevel} {S u : ℕ} {r : Resources} {f : L.Observer S} (hL : L.IsSpecified)
  (X : L.params.Implementation) (few : S ≤ 2 ^ 20) (hf : IsProgramWithin r f)
  (split : Fin u ⊕ Fin L.params.m ≃ Fin 1088) (focus : Focus S) (real : Bool) (seed : Seed)
  (y : Bits (Fin L.params.ℓA × Fin L.params.k)) (ζ : Seed) (xs : Fin S → L.params.Point)
include hL few hf

/-- **She does not find the collisions**, however the other bits depend on the rests. -/
theorem collisions_are_hidden (H : L.params.Hash) {rest : TagName L.params → Bits (Fin u)}
    (free : CollisionFree rest) (other : TagName L.params → Bits (Fin u) → Bits (Fin L.params.m)) :
    let game (rest : TagName L.params → Bits (Fin u)) := play X f focus real
      (stageWithEnds seed y ζ xs H fun ξ => joinEnd split (rest ξ) (other ξ (rest ξ)))
    Near (1 / 2 ^ 166 + √(r.work / 2 ^ 341))
      ((unif (TagName L.params → Bits (Fin u))).ex fun ρ => game fun ξ => rest (representative ρ ξ))
      (game rest) := by
  have rare (ξ : TagName L.params) :
      (unif (TagName L.params → Bits (Fin u))).pr (Collides · ξ) ≤ 1 / 2 ^ 352 := by
    refine (pr_collides ξ).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), one_mul]
    exact_mod_cast many_rests split (sizes hL).m_le
  refine near_of_rare_ends hL X hf focus real seed y ζ xs H _ few (fun ξ => ?_) fun salt block => ?_
  · exact le_trans (Law.pr_mono _ fun ρ ne => (collides_of_ne fun h => ne (by simp only [h])).1) (rare ξ)
  -- Only one tag with this salt has the rest of the block, and it must be in a collision.
  have collides (ρ : TagName L.params → Bits (Fin u)) (h : Affects
      (fun ξ => joinEnd split (rest ξ) (other ξ (rest ξ)))
      (fun ξ => joinEnd split (rest (representative ρ ξ)) (other ξ (rest (representative ρ ξ))))
      salt block) : ∃ ξ, (ξ.1 = salt ∧ rest ξ = restOf split block) ∧ Collides ρ ξ := by
    obtain ⟨ξ, own, ne, which⟩ := h
    obtain ⟨old, new⟩ := collides_of_ne (ρ := ρ) (ξ := ξ) fun h => ne (by simp only [h])
    rcases which with rfl | rfl
    exacts [⟨ξ, ⟨own, (restOf_joinEnd ..).symm⟩, old⟩,
      ⟨representative ρ ξ, ⟨own, (restOf_joinEnd ..).symm⟩, new⟩]
  by_cases found : ∃ ξ, ξ.1 = salt ∧ rest ξ = restOf split block
  · obtain ⟨ξ, own, value⟩ := found
    refine le_trans (Law.pr_mono _ fun ρ h => ?_) (rare ξ)
    obtain ⟨ξ', ⟨own', value'⟩, h⟩ := collides ρ h
    rwa [free ξ ξ' (own.trans own'.symm) (value.trans value'.symm)]
  · exact (Law.pr_eq_zero _ fun ρ h => found ((collides ρ h).imp fun _ => And.left)).trans_le
      (by positivity)

/-- **The change of the tags goes unnoticed**, also if the rows are changed in a way that does not depend
on the ends of the tags. -/
theorem tags_are_hidden (changes : L.params.Hash → Changes L.params)
    (blind : ∀ H H', SameOffTags seed H H' → changes H = changes H') :
    let game (H : L.params.Hash) := play X f focus real (simulatedStage H (seed ⧺ y) ζ xs)
    Near (√(r.work / 2 ^ 339) + 1 / 2 ^ 160)
      ((unif L.params.Hash).ex fun H => (unif (Pads L.params u)).ex fun G =>
        game (addToRows (changeTags split seed H G) seed (changes H)))
      ((unif L.params.Hash).ex fun H => game (addToRows H seed (changes H))) := by
  intro game
  have game0 (H) : 0 ≤ game H := (hf.isProbability ..).1
  have mean {α : Type} (μ : Law α) {p : α → ℝ} (h : ∀ a, 0 ≤ p a) : 0 ≤ μ.ex p := μ.ex_nonneg _ h
  -- Draw the ends of the tags last.
  have redraw (F : L.params.Hash → ℝ) : (unif _).ex F = (unif _).ex fun H => (unif _).ex fun rest =>
      (unif _).ex fun other => F (withEnds seed H fun ξ =>
        joinEnd split ((rest : TagName L.params → _) ξ) ((other : TagName L.params → _) ξ)) :=
    ((ex_redraw (isPart_ends seed) F).trans (Law.ex_comm _ _ _)).trans
      (Law.ex_congr _ fun _ => ex_joinEnd split _)
  have rows (H : L.params.Hash) (ends Δ) :
      addToRows (withEnds seed H ends) seed Δ = withEnds seed (addToRows H seed Δ) ends := by
    funext q
    by_cases second : IsSecond seed q
    · rw [addToRows_of_use _ _ _ (by rw [second.fields.1]; decide), withEnds, withEnds, ite_eq_left second,
        ite_eq_left second]
    · rw [addToRows_eq, withEnds, withEnds, ite_eq_right second, ite_eq_right second, addToRows_eq H]
  have tags (H : L.params.Hash) (ends G) : changeTags split seed (withEnds seed H ends) G =
      withEnds seed H fun ξ => joinEnd split (restOf split (ends ξ))
        (ξ.2 ∘ inr + G (ξ.1 ⧺ restOf split (ends ξ))) := funext fun q => by
    simp only [changeTags, withEnds]
    split_ifs <;> rfl
  refine (congrArg₂ (Near _) (redraw _) (redraw _)).mpr <|
    .ex _ (fun _ => mean _ fun _ => mean _ fun _ => mean _ fun _ => game0 _)
      (fun _ => mean _ fun _ => mean _ fun _ => game0 _) (by positivity) fun H => ?_
  have unchanged (ends) := blind _ _ (sameOffTags_withEnds seed H ends)
  simp only [unchanged, tags, rows, restOf_joinEnd, Law.ex_const]
  generalize addToRows H seed (changes H) = H
  -- Draw the rests without collisions first, and then the collisions.
  obtain ⟨μ, twoSteps⟩ := exists_collisionFree (C := Bits (Fin 256))
    (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (many_rests split (sizes hL).m_le))
  refine (congrArg₂ (Near _) (twoSteps _) (twoSteps _)).mpr <|
    .ex μ (fun _ => mean _ fun _ => mean _ fun _ => game0 _)
      (fun _ => mean _ fun _ => mean _ fun _ => game0 _) (by positivity) fun ⟨rest, free⟩ => ?_
  have hidden := collisions_are_hidden hL X few hf split focus real seed y ζ xs H free
  have first := Near.ex (unif (Pads L.params u)) (fun _ => mean _ fun _ => (hf.isProbability ..).1)
    (fun _ => (hf.isProbability ..).1) (by positivity) fun G => hidden fun ξ z => ξ.2 ∘ inr + G (ξ.1 ⧺ z)
  have second := Near.ex (unif (TagName L.params → Bits (Fin L.params.m)))
    (fun _ => mean _ fun _ => (hf.isProbability ..).1) (fun _ => (hf.isProbability ..).1) (by positivity)
    fun other => hidden fun ξ _ => other ξ
  rw [Law.ex_comm] at first second
  rw [ex_pads free fun other => play X f focus real
    (stageWithEnds seed y ζ xs H fun ξ => joinEnd split (rest ξ) (other ξ))] at first
  refine (first.trans second.symm).mono ?_
  rw [show r.work / 2 ^ 339 = 2 ^ 2 * (r.work / 2 ^ 341) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq zero_le_two]
  linarith

end ShannonKEM.KEM.Simulation
