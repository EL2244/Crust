import TweakableRounds.AddingUp
import TweakableRounds.Model.Given

/-!
# Renumbering the rounds

The statements index the layers by `Fin (r + 1)` and the S-boxes by `Fin r`. The proof indexes both by natural numbers, and
counts the S-boxes from 1 as the paper does. This file translates between the two.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting

/-- A family of `r` things, numbered from 1, with `other` at all other indices. -/
def fromOne {α : Type} {r : ℕ} (other : α) (f : Fin r → α) (i : ℕ) : α :=
  if h : i ∈ Icc 1 r then f ⟨i - 1, by rw [mem_Icc] at h; omega⟩ else other

@[simp] theorem fromOne_succ {α : Type} {r : ℕ} (other : α) (f : Fin r → α) (i : Fin r) : fromOne other f (i + 1) = f i :=
  dite_eq_left (mem_Icc.2 ⟨by omega, i.2⟩)

namespace Setting

variable (τ : Setting)

def layersOf (T : Fin (τ.r + 1) → Layer τ.Tw τ.X τ.w) : τ.Layers := fun i => if h : i < τ.r + 1 then T ⟨i, h⟩ else fun _ => 1

def sboxesOf (S : Fin τ.r → Perm τ.X) : τ.SBoxes := fromOne (Classical.arbitrary _) S

variable {τ}

theorem layersOf_val (T : Fin (τ.r + 1) → Layer τ.Tw τ.X τ.w) (i : Fin (τ.r + 1)) : τ.layersOf T i = T i := dite_eq_left i.2

theorem network_eq_upTo (T : τ.Layers) (S : τ.SBoxes) (t : τ.Tw) (r : ℕ) :
    network (fun i : Fin (r + 1) => T i) (fun i : Fin r => S (i + 1)) t = T r t * τ.upTo T S t r := by
  induction r with
  | zero => simp [network, inOrder, upTo]
  | succ r ih =>
    rw [upTo, mul_assoc, ← ih, network, inOrder, List.ofFn_succ_last]
    simp [network, inOrder, mul_assoc]

theorem joins_iff_network {T : Fin (τ.r + 1) → Layer τ.Tw τ.X τ.w} {S : Fin τ.r → Perm τ.X} {ℓ : τ.ι} :
    τ.Joins (τ.layersOf T) (τ.sboxesOf S) ℓ ↔ network T S (τ.t ℓ) (τ.x ℓ) = τ.y ℓ := by
  have := network_eq_upTo (τ.layersOf T) (τ.sboxesOf S) (τ.t ℓ) τ.r
  simp only [layersOf_val, sboxesOf, fromOne_succ] at this
  rw [this]
  rfl

/-- `τ.sboxes` is the law of uniform S-boxes, given that they contain the attacker's entries. -/
theorem sboxes_eq : τ.sboxes = ((unif _).cond fun S => τ.Agree τ.asked τ.Q (τ.sboxesOf S)).map τ.sboxesOf := by
  have uniform : (unif _).map τ.sboxesOf = independent (Icc 1 τ.r) fun _ => unif (Perm τ.X) := by
    have injective : Injective fun i : Icc 1 τ.r => (⟨i - 1, by have := mem_Icc.1 i.2; omega⟩ : Fin τ.r) := fun i k e =>
      Subtype.ext (by have := mem_Icc.1 i.2; have := mem_Icc.1 k.2; have := Fin.mk.inj e; omega)
    rw [independent, ← Law.pi_map_comp (fun _ : Fin τ.r => unif (Perm τ.X)) injective, unif_fun]
    rfl
  rw [← Law.cond_map, uniform]
  exact (independent_cond (E := fun i => AgreeOn (τ.asked i) (τ.Q i)) fun _ _ => pr_agreeOn_pos _ _).symm

theorem admits_layersOf {layers : Law (Fin (τ.r + 1) → Layer τ.Tw τ.X τ.w)} (forward : Forward τ.δ layers)
    (backward : Backward τ.δ layers) : τ.Admits (layers.map τ.layersOf) where
  forward i hi := by
    simp only [universalGiven_map, layersOf, dite_eq_left (Nat.lt_succ_of_lt hi)]
    exact (forward ⟨i, by omega⟩ hi).mono fun T T' same => funext fun k =>
      dite_congr rfl (fun hk => congrFun same ⟨⟨k, hk⟩, k.2⟩) fun _ => rfl
  backward i hi := by
    obtain ⟨pos, le⟩ := mem_Icc.1 hi
    simp only [universalGiven_map, layersOf, dite_eq_left (Nat.lt_succ_of_le le)]
    exact (backward ⟨i, by omega⟩ pos).mono fun T T' same => funext fun k =>
      dite_congr rfl (fun hk => congrFun same ⟨⟨k, hk⟩, k.2⟩) fun _ => rfl

end Setting

/-- A set of entries is given by its outputs and by one permutation that contains it. -/
theorem Contains.iff_agreeOn {X : Type} [DecidableEq X] {r : ℕ} {entries : Fin r → Finset (X × X)} {S₀ : Fin r → Perm X}
    (contains : Contains S₀ entries) (S : Fin r → Perm X) (π π' : Perm X) :
    Contains S entries ↔
      ∀ i ∈ Icc 1 r, AgreeOn ((fromOne ∅ entries i).image Prod.snd) (fromOne π S₀ i) (fromOne π' S i) := by
  have round (i : Fin r) : (∀ e ∈ entries i, S i e.1 = e.2) ↔ AgreeOn ((entries i).image Prod.snd) (S₀ i) (S i) := by
    simp only [AgreeOn, Set.EqOn, mem_coe, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun e he => by rw [(S₀ i).symm_apply_eq.2 (contains i e he).symm, symm_apply_eq, eq_comm]
  simp only [Contains, round]
  refine ⟨fun h i hi => ?_, fun h i => by simpa using h (i + 1) (mem_Icc.2 ⟨by omega, i.2⟩)⟩
  rw [mem_Icc] at hi
  obtain ⟨i, rfl⟩ : ∃ k : Fin r, i = k + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
  simpa using h i

section
variable {Tw M : Type} {E : Tweakable Tw M} {triples : Finset (Tw × M × M)}

theorem Connects.plaintexts_distinct (h : Connects E triples) : Injective fun ℓ : triples => (ℓ.1.1, ℓ.1.2.1) := by
  rintro ⟨⟨t, x, y⟩, mem⟩ ⟨⟨t', x', y'⟩, mem'⟩ e
  obtain ⟨rfl, rfl⟩ : t = t' ∧ x = x' := Prod.mk.inj e
  obtain rfl : y = y' := (h _ mem).symm.trans (h _ mem')
  rfl

theorem Connects.ciphertexts_distinct (h : Connects E triples) : Injective fun ℓ : triples => (ℓ.1.1, ℓ.1.2.2) := by
  rintro ⟨⟨t, x, y⟩, mem⟩ ⟨⟨t', x', y'⟩, mem'⟩ e
  obtain ⟨rfl, rfl⟩ : t = t' ∧ y = y' := Prod.mk.inj e
  obtain rfl : x = x' := (E t).injective ((h _ mem).trans (h _ mem').symm)
  rfl

end

/-- `Setting.Admits.ratio`, in the terms of the statements. The transcript is possible, and has at least one cipher query. -/
theorem ratio_of_possible {X Tw : Type} [Finite X] [Finite Tw] {w r p : ℕ} {δ : ℝ} {layers : Law (Fin (r + 1) → Layer Tw X w)}
    (one_le_w : 1 ≤ w) (one_le_r : 1 ≤ r) (forward : Forward δ layers) (backward : Backward δ layers)
    {entries : Fin r → Finset (X × X)} {triples : Finset (Tw × (Fin w → X) × (Fin w → X))} (few : ∀ i, #(entries i) ≤ p)
    (possible : ∃ E S, Contains S entries ∧ Connects E triples) (nonempty : triples.Nonempty)
    (small : (r + 1) ^ 2 * w * (w * (p + w * #triples) * δ) ≤ 1 / 4) :
    (1 - 64 * r * #triples * (4 * (w * (p + w * #triples) * δ)) ^ r : ℝ) *
        ((unif (Fin r → Perm X)).pr (Contains · entries) * (unif (Tweakable Tw (Fin w → X))).pr (Connects · triples)) ≤
      layers.ex fun T => (unif (Fin r → Perm X)).pr fun S => Contains S entries ∧ Connects (network T S) triples := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Tw
  obtain ⟨E₀, S₀, contains, connects⟩ := possible
  obtain ⟨e, he⟩ := nonempty
  let τ : Setting := {
    X, Tw, ι := triples, nonemptyX := ⟨e.2.1 ⟨0, one_le_w⟩⟩, nonemptyι := ⟨⟨e, he⟩⟩, w, r, p, δ, one_le_w, one_le_r
    asked := fun i => (fromOne ∅ entries i).image Prod.snd, Q := fromOne 1 S₀
    t := fun ℓ => ℓ.1.1, x := fun ℓ => ℓ.1.2.1, y := fun ℓ => ℓ.1.2.2
    card_asked_le := fun i => card_image_le.trans (by rw [fromOne]; split_ifs <;> simp [few])
    plaintexts_distinct := connects.plaintexts_distinct
    ciphertexts_distinct := connects.ciphertexts_distinct
    one_div_card_le := (forward 0 one_le_r).one_div_card_le e.1 e.2.1 ⟨0, one_le_w⟩
    few_queries := by rwa [Fintype.card_coe] }
  have real (T) : ((unif _).pr fun S => Contains S entries ∧ Connects (network T S) triples) =
      (unif _).pr (Contains · entries) * τ.sboxes.pr fun S => ∀ ℓ, τ.Joins (τ.layersOf T) S ℓ := by
    have agree (S) : τ.Agree τ.asked τ.Q (τ.sboxesOf S) ↔ Contains S entries := (contains.iff_agreeOn S _ _).symm
    simp only [sboxes_eq, Law.pr_map, joins_iff_network, agree]
    exact Eq.trans (Law.pr_congr _ fun S => and_congr_right' ⟨fun h ℓ => h _ ℓ.2, fun h e he => h ⟨e, he⟩⟩)
      (Law.pr_mul_pr_cond ..).symm
  have ideal : (unif _).pr (Connects · triples) = τ.ideal univ :=
    Law.pr_congr _ fun E => ⟨fun h ℓ _ => h _ ℓ.2, fun h e he => h ⟨e, he⟩ (mem_univ _)⟩
  simp only [real, Law.ex_const_mul]
  rw [mul_left_comm, ideal, ← Fintype.card_coe triples]
  exact mul_le_mul_of_nonneg_left (τ.admits_layersOf forward backward).ratio (Law.pr_nonneg _ _)

end TweakableRounds
