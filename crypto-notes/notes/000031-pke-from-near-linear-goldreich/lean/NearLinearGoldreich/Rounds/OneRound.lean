import NearLinearGoldreich.Identity.Cylinders
import NearLinearGoldreich.Rounds.Expansion

/-! # One round (Lemma 9.4)

The generator on the grid is pseudorandom. Up to rare errors it is a sum of products whose factors ignore disjoint sets, so the
identity turns it into one lookup at a shorter address, plus a simple matrix. -/
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NearLinearGoldreich.Rounds
open Finset Function Pke Pke.Keys

/-- A round shortens the address from d to d' bits. Its coins are a public string, and a secret for each row in R. -/
structure Round (L : Layout) (R : Type) [Finite R] (Λ d d' q S t : ℕ) (ε : ℝ) : Type 1 where
  (Pub Secret : Type)
  [bits : Bits Pub]
  [finitePub : Finite Pub]
  [nonemptyPub : Nonempty Pub]
  [finiteSecret : Finite Secret]
  [nonemptySecret : Nonempty Secret]
  (θ error : Pub → Secret → V d → F2)
  /-- The digest depends on the address and on the blocks of this round. -/
  ζ : Pub → V d → L.Row → V d'
  pseudorandom : Pseudorandom S ε fun ω : Pub × (R → Secret) => (ω.1, fun x : V d × R => θ ω.1 (ω.2 x.2) x.1)
  rare : ∀ p α, (unif Secret).pr (error p · α = 1) ≤ 1 / 2 ^ q
  /-- Fix the rest of the row, and let σ give the secret for each value of the blocks. -/
  rewrites : ∀ p (σ : L.Row → Secret), ∃ (lookup : V d' → L.Row → F2) (simple : V d × L.Row → F2), IsSimple Λ simple ∧
    ∀ α y, θ p (σ y) α + error p (σ y) α = lookup (ζ p α y) y + simple (α, y)
  circuit : ∀ α y (lookup : V d' → F2), HasCirc (fun p => lookup (ζ p α y)) t

attribute [instance] Round.bits Round.finitePub Round.nonemptyPub Round.finiteSecret Round.nonemptySecret

/-- The conclusion of Proposition 9.1. -/
def Shortens (L : Layout) (Λ B d d' : ℕ) : Prop := ∀ (I K W : Type) [Fintype I] [Fintype K] [Fintype W] (E : K → Finset I),
  Fintype.card I ≤ d + B → Fintype.card K ≤ B → Fintype.card W ≤ 2 ^ B →
  (Pairwise fun l l' => Disjoint (E l) (E l')) → (∀ l, d ≤ B * #(E l)) →
  ∃ ζ : (W → I → F2) → L.Row → V d', (∀ y, HasCirc (ζ · y) (2 ^ (5 * d))) ∧
    ∀ h : W → K → L.Row → Table I, (∀ w l y, h w l y ∈ Bl (E l)) →
      ∃ (lookup : V d' → L.Row → F2) (S : (W → I → F2) × L.Row → F2), IsSimple Λ S ∧
        ∀ x y, ∑ w, ∏ l, h w l y (x w) = lookup (ζ x y) y + S (x, y)

variable {L : Layout} {Λ : ℕ}

/-- A simple matrix stays simple when its columns are copied. -/
theorem isSimple_comp {A A' : Type} {g : A × L.Row → F2} (h : IsSimple Λ g) (φ : A' → A) :
    IsSimple Λ fun x : A' × L.Row => g (φ x.1, x.2) := by
  obtain ⟨C, hC, R, hR, rfl⟩ := h
  let ψ (x : A' × L.Row) : A × L.Row := (φ x.1, x.2)
  have lin : Lin A L ≤ (Lin A' L).comap (LinearMap.funLeft F2 F2 ψ) :=
    iSup_le fun i g hg => Submodule.mem_iSup_of_mem i fun x x' same => hg (ψ x) (ψ x') (congrArg ψ same)
  exact ⟨_, Cyl.comp hC ψ fun i => ⟨i, fun _ _ same => congrArg ψ same⟩, _, lin hR, rfl⟩

/-- **Lemma 9.4.** The address is cut into h parts of v + e bits, and a pointer has v bits. The number Z bounds all sizes. -/
theorem exists_round {R : Type} [Fintype R] {b ε : ℝ} {q h v e K B d d' S S' Z : ℕ} [NeZero K] (W : Walk b q h)
    (hard : ParitiesHard (v + e) v K b S ε) (shortens : Shortens L Λ B d d') (hε : 0 ≤ ε) (pos : 0 < h) (shorter : d' ≤ d)
    (covers : d ≤ h * (v + e)) (length : h * (v + 1 + e) ≤ d + B) (factors : h ≤ B) (products : (2 * K) ^ h ≤ 2 ^ B) (saves : d ≤ B * e)
    (large : 64 ≤ Z) (hZ : 2 ^ (d + B) ≤ Z) (rows : Fintype.card R ≤ Z) (hK : K ≤ Z) (size : Z ^ 15 * (S' + 1) ≤ S) :
    Nonempty (Round L R Λ d d' q S' (Z ^ 12) ((Z ^ 3 : ℕ) * ε)) := by
  have pow {n : ℕ} (le : n ≤ d + B) : 2 ^ n ≤ Z := (Nat.pow_le_pow_right two_pos le).trans hZ
  have small {n : ℕ} (le : n ≤ d + B) : n ≤ Z := n.lt_two_pow_self.le.trans (pow le)
  have part := Nat.le_mul_of_pos_left (v + 1 + e) pos
  have points : Fintype.card (Grid h (v + e)) = 2 ^ (h * (v + e)) := by simp [pow_mul']
  obtain ⟨point⟩ : Nonempty (V d ↪ Grid h (v + e)) :=
    Embedding.nonempty_of_card_le (by rw [points]; simpa using Nat.pow_le_pow_right two_pos covers)
  have bits : Fintype.card (Fin h × (Fin (v + 1) ⊕ Fin e)) ≤ d + B := by simpa using length
  replace products := (card_product_le (K := K) W.Dec).trans products
  obtain ⟨ζ, circuit, identity⟩ := shortens _ (Fin h) (Product W.Dec K) (ignored v e) bits (by simpa using factors) products
    ignored_disjoint fun t => by rwa [card_ignored]
  refine ⟨{ Pub := Wiring (v + e) v K
            Secret := GridCoins W (v + e) v K
            θ := fun p s α => generator W p s (point α)
            error := fun p s α => generator W p s (point α) + W.Dec (alongLines p s.1 (point α))
            ζ := fun p α => ζ fun w => sorted p w.2 (point α)
            pseudorandom := ?_
            rare := fun p α => by simpa only [F2.add_eq_one_iff] using generator_errs W p (point α)
            rewrites := fun p σ => ?_
            circuit := fun α y lookup => ?_ }⟩
  · exact (generator_pseudorandom (R := R) W hard hε large (points.trans_le (pow (le_trans (Nat.mul_le_mul_left _ (by omega)) length))) rows
      (small (by omega)) hK (pow (by omega)) size).map_proj (f := fun u => (u.1, fun x : V d × R => u.2 (point x.1, x.2))) (by fun_prop)
      (law_pair_unif law_id fun _ => law_restrict (point.prodMap (Embedding.refl R)).injective)
  · choose φ blind expansion using fun y => exists_expansion W.Dec p (σ y).1
    obtain ⟨lookup, simple, isSimple, eq⟩ := identity (fun w t y => φ y w t) fun w t y => blind y w t
    refine ⟨lookup, _, isSimple_comp isSimple fun α w => sorted p w.2 (point α), fun α y => ?_⟩
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, expansion]
    exact eq (fun w => sorted p w.2 (point α)) y
  · refine ((HasCirc.table lookup).comp ((circuit y).comp (f := fun (p : Wiring (v + e) v K) w => sorted p w.2 (point α))
      (.pi_const fun w => .pi_const (hasCirc_sorted large (pow (by omega)) w.2 (point α))))).mono ?_
    have := small bits
    have := products.trans (pow (by omega))
    have : 2 ^ d' ≤ Z := pow (by omega)
    have : d' ≤ Z := small (by omega)
    have : 2 ^ (5 * d) ≤ Z ^ 5 := by rw [pow_mul']; exact Nat.pow_le_pow_left (pow (by omega)) 5
    rw [show Fintype.card (V d') = 2 ^ d' by simp, show len (V d') = d' by simp, len_F2]
    monomial_bound large

end NearLinearGoldreich.Rounds
