import ConcreteGap.Parameters.Scaling

/-!
# The overhead vanishes at large sizes

When the rows are long and the buckets large, only the coins of the string, the pass, and the switching and selecting of
symbols matter. All other costs are bounded crudely here, by orders of magnitude.
-/

namespace ConcreteGap
open Complexity Circuit Layout Finset

/-- Three magnitudes: the number of columns, the number of blocks in a row, and a bound on all small parameters. -/
structure Scale where
  (R lam X : ℕ)
  R_pos : 0 < R
  lam_pos : 0 < lam
  X_large : 2 ^ 20 ≤ X

namespace Scale

/-- The order of magnitude of `z`. -/
@[irreducible] def Bounds (s : Scale) (r l k z : ℕ) : Prop := z ≤ s.R ^ r * s.lam ^ l * s.X ^ k

namespace Bounds
variable {s : Scale} {r l k r' l' k' x y : ℕ}

theorem of_le (h : s.Bounds r l k x) (le : y ≤ x) : s.Bounds r l k y := by rw [Bounds] at *; omega

theorem mono (h : s.Bounds r l k x) (le : r ≤ r' ∧ l ≤ l' ∧ k ≤ k') : s.Bounds r' l' k' x := by
  rw [Bounds] at *
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right s.R_pos le.1) (Nat.pow_le_pow_right s.lam_pos le.2.1))
    (Nat.pow_le_pow_right (by have := s.X_large; omega) le.2.2))

theorem small (h : x ≤ s.X) : s.Bounds 0 0 1 x := by simpa [Bounds]

theorem const (h : x ≤ 2 ^ 20) : s.Bounds 0 0 1 x := small (h.trans s.X_large)

theorem mul (hx : s.Bounds r l k x) (hy : s.Bounds r' l' k' y) : s.Bounds (r + r') (l + l') (k + k') (x * y) := by
  rw [Bounds] at *; exact (Nat.mul_le_mul hx hy).trans_eq (by ring)

theorem ite {c : Prop} [Decidable c] (hx : s.Bounds r l k x) (hy : s.Bounds r' l' k' y) :
    s.Bounds (max r r') (max l l') (max k k') (if c then x else y) := by
  split; exacts [hx.mono (by omega), hy.mono (by omega)]

theorem add (hx : s.Bounds r l k x) (hy : s.Bounds r' l' k' y) : s.Bounds (max r r') (max l l') (max k k' + 1) (x + y) :=
  ((ite (c := y ≤ x) hx hy).mul (const (x := 2) (by decide))).of_le (by split <;> omega)

theorem div (hx : s.Bounds r l k x) : s.Bounds r l k (x / y) := hx.of_le (Nat.div_le_self _ _)

theorem sub (hx : s.Bounds r l k x) : s.Bounds r l k (x - y) := hx.of_le (Nat.sub_le _ _)

theorem sum {κ : Type} {t : Finset κ} {f : κ → ℕ} (ht : s.Bounds r l k #t) (hf : ∀ i ∈ t, s.Bounds r' l' k' (f i)) :
    s.Bounds (r + r') (l + l') (k + k') (∑ i ∈ t, f i) :=
  (ht.mul (y := s.R ^ r' * s.lam ^ l' * s.X ^ k') (by rw [Bounds])).of_le
    (by simpa using sum_le_sum (g := fun _ => s.R ^ r' * s.lam ^ l' * s.X ^ k') (by simpa only [Bounds] using hf))

theorem range (hx : s.Bounds r l k x) : s.Bounds r l k #(range x) := by rwa [card_range]

theorem filter {t : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] (h : s.Bounds r l k #t) : s.Bounds r l k #(t.filter P) :=
  h.of_le (card_filter_le _ _)

theorem tree {forks : Finset (List F2)} {fork leaf : List F2 → ℕ} (hfork : ∀ y, s.Bounds r l k (fork y))
    (hleaf : ∀ y, s.Bounds r' l' k' (leaf y)) (d : ℕ) (y : List F2) :
    s.Bounds (max r r') (max l l') (max k k' + 2 * d) (treeSum forks fork leaf d y) := by
  induction d generalizing y with
  | zero => exact (hleaf y).mono (by omega)
  | succ d ih => exact ((((ih _).add (ih _)).add (hfork y)).ite (hleaf y)).mono (by omega)

end Bounds

/-- Bounds an expression by following its structure. -/
scoped macro "magnitude" : tactic => `(tactic| (
  apply Bounds.mono
  · repeat' first
      | with_reducible assumption
      | with_reducible first
        | apply Bounds.add | apply Bounds.mul | apply Bounds.div | apply Bounds.sub | apply Bounds.ite | apply Bounds.sum
        | apply Bounds.range | apply Bounds.filter | apply Bounds.tree | intro _
      | exact Bounds.const (by decide)
  · decide))

end Scale

open Scale Parameters

variable {s : Scale} {P : Modulus}

/-- A modulus with a small degree and few terms. -/
def Scale.Small (s : Scale) (P : Modulus) : Prop := s.Bounds 0 0 1 P.degree ∧ s.Bounds 0 0 1 P.lower.length

theorem karatsubaCost_le (b n d r k : ℕ) : karatsubaCost b n d r k ≤ 3 ^ k * (d * b * b * 2 + (n + 6 * r) * b) := by
  suffices karatsubaCost b n d r k + (n + 6 * r) * (b * 2 ^ k) = 3 ^ k * (d * b * b * 2 + (n + 6 * r) * b) by omega
  induction k with
  | zero => simp [karatsubaCost]
  | succ k ih => rw [karatsubaCost, pow_succ, pow_succ]; linarith

theorem Scale.Small.mulCost (h : s.Small P) : s.Bounds 0 0 9 (mulCost P) := by
  obtain ⟨_, _⟩ := h
  refine .of_le ?_ (Nat.add_le_add_right (karatsubaCost_le ..) _)
  unfold reduceCost; magnitude

/-- The parameters have 48 stages of depths from 2 to 6, masks that are pairwise independent, and no packing. -/
structure Parameters.OnScale (p : Parameters) (s : Scale) : Prop where
  grid : p.columns = s.R ∧ p.lam = s.lam ∧ 2 ^ p.a ≤ p.lam
  small : p.a ≤ s.X ∧ p.W ≤ s.X ∧ p.code.sums.length = 0
  shape : p.K = 48 ∧ p.depth 0 = 6 ∧ #p.classes ≤ 2 ^ 20 ∧ #p.forks ≤ 2 ^ 20
  words : ∀ j, 2 ≤ p.depth j ∧ p.depth j ≤ 6 ∧ (p.label j).length = 2
  hulls : ∀ j < p.K, p.hullSize (p.word j) j ≤ 4
  stage : ∀ j, (p.stage j).θ = 2 ∧ (p.stage j).μ = 1 ∧ (p.stage j).κ = 0
  fields : ∀ j, s.Small (p.stage j).maskField ∧ s.Small (p.stage j).hash.F ∧ s.Small (p.stage j).hash.V
  hash : ∀ j, (p.stage j).hash.f = 2 ∧ (p.stage j).hash.η ≤ s.X ∧ stride (p.stage j).hash ≤ p.lam

/-- Each block costs its coins, two passes and 72 gates more. The rest does not grow with the number of tiles. -/
theorem Parameters.OnScale.size_le {p : Parameters} (h : p.OnScale s) :
    p.size ≤ p.columns * 2 ^ p.a * p.lam * (p.code.blockLength + 2 * p.code.gates + 72) + p.columns * p.lam * s.X ^ 50 := by
  have row {x} (le : x ≤ p.lam) : s.Bounds 0 1 0 x := by simpa [Bounds, ← h.grid.2.1]
  have := row le_rfl
  have := row h.grid.2.2
  have : s.Bounds 1 0 0 p.columns := by simp [Bounds, h.grid.1]
  have : s.Bounds 0 0 1 p.a := .small h.small.1
  have : s.Bounds 0 0 1 p.W := .small h.small.2.1
  have : s.Bounds 0 0 1 p.K := .const (by simp [h.shape.1])
  have : s.Bounds 0 0 1 #p.classes := .const h.shape.2.2.1
  have : s.Bounds 0 0 1 #p.forks := .const h.shape.2.2.2
  have depth (j) : s.Bounds 0 0 1 (p.depth j) := .const ((h.words j).2.1.trans (by decide))
  have talk (j) : s.Bounds 0 0 4 (p.talkLength j) := by have := depth j; rw [talkLength, (h.words j).2.2]; magnitude
  have sampler (j) : s.Bounds 0 0 5 (p.samplerLength j) := by
    have := talk j; have := (h.fields j).1.1; rw [samplerLength, (h.stage j).1]; magnitude
  have seed (j) : s.Bounds 0 0 7 (p.seedLength j) := by
    have := sampler j; have := sampler (j + 1); have := (h.fields j).2.1.1; have := (h.fields j).2.2.1
    unfold seedLength hashLength Hash.seedLength; magnitude
  have stage (j) : s.Bounds 1 1 30 (p.masksCost j + p.digestCost j) := by
    obtain ⟨W, F, V⟩ := h.fields j
    have := W.mulCost; have := F.mulCost; have := V.mulCost; have := F.1; have := F.2
    have := talk j; have := sampler (j + 1); have := seed (j + 1)
    have := row (h.hash j).2.2
    have := Bounds.small (h.hash j).2.1
    have : s.Bounds 1 1 20 (productsCost (p.stage j).hash.F 9 (p.arrayLength j + 2 * stride (p.stage j).hash)
        (2 * p.arrayLength j) (2 * stride (p.stage j).hash)) := by
      refine .of_le ?_ (Nat.add_le_add_right (karatsubaCost_le ..) _)
      simp only [reduceCost, arrayLength, windows, buckets, h.stage j]; magnitude
    simp only [masksCost, maskCost, digestCost, compactCost, hashCost, condenseCost, reduceCost, windows, buckets, h.stage j,
      (h.hash j).1, ite_true]
    magnitude
  have visit (j) (hj : j < p.K) : ∃ z, p.talkLength j + p.visitCost j = 4 * (2 ^ p.a * p.lam) + z ∧ s.Bounds 0 1 30 z := by
    have : s.Bounds 0 0 1 j := .of_le ‹s.Bounds 0 0 1 p.K› hj.le
    have : s.Bounds 0 0 1 (p.label j).length := .const (by simp [h.words j])
    have spent (n) : s.Bounds 0 0 9 (p.spentCost j n) := by
      refine Bounds.sum (k := 1) (k' := 8) (r := 0) (r' := 0) (l := 0) (l' := 0) (.range ‹_›) fun k _ => ?_
      have := depth k; have := (depth j).of_le (meet_le_depth (p.word k) j)
      rw [crossCost, (h.words k).2.2]; magnitude
    have levels : s.Bounds 0 0 12 (∑ n ∈ range (p.depth j), (2 * p.spentCost j n + 18)) :=
      Bounds.sum (k' := 11) (r' := 0) (l' := 0) (.range (depth j)) fun n _ => by have := spent n; magnitude
    have := talk j; have := depth j
    have : s.Bounds 0 0 1 (p.hullSize (p.word j) j) := .const ((h.hulls j hj).trans (by decide))
    have := row ((Nat.pow_le_pow_right two_pos (Nat.div_le_self p.a 2)).trans h.grid.2.2)
    have := row ((Nat.pow_le_pow_right two_pos (Nat.sub_le p.a (p.a / 2))).trans h.grid.2.2)
    have select (d T e) : 2 * (d + 2 * T * (p.lam + e)) = 4 * (T * p.lam) + 2 * (d + 2 * T * e) := by ring
    simp only [visitCost, openingCost, select, add_assoc]
    exact ⟨_, Nat.add_left_comm .., by unfold decoderCost; magnitude⟩
  choose! z visit small using visit
  have visits : s.Bounds 0 1 31 (∑ j ∈ range p.K, z j) :=
    Bounds.sum (k := 1) (r := 0) (l := 0) (.range ‹_›) fun j hj => small j (mem_range.1 hj)
  have stages : s.Bounds 1 1 31 (∑ j ∈ range p.K, (p.masksCost j + p.digestCost j)) :=
    Bounds.sum (k := 1) (r := 0) (l := 0) (.range ‹_›) fun j _ => stage j
  have selecting : ∑ j ∈ range p.K, p.buckets j * (p.talkLength j + p.visitCost j) ≤
      ∑ j ∈ range p.K, (p.columns * (2 ^ p.a * p.lam) + p.columns * z j) := sum_le_sum fun j hj => by
    have : p.buckets j * 4 ≤ p.columns :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (h.words j).1)).trans (Nat.div_mul_le_self _ _)
    rw [visit j (mem_range.1 hj), mul_add, ← mul_assoc]; gcongr; omega
  rw [sum_add_distrib, sum_const, card_range, ← mul_sum, smul_eq_mul, congrArg (· * _) h.shape.1] at selecting
  have dealing : p.dealCost ≤ 6 * (2 * (p.columns * 2 ^ p.a * (p.lam + 6))) := by
    suffices ∀ d y, y.length + d = 6 → 2 ^ y.length *
        treeSum p.forks (fun y => p.columns / 2 ^ (y.length + 1) * (2 ^ p.a * (4 * (p.lam + y.length)))) (fun _ => 0) d y ≤
      d * (2 * (p.columns * 2 ^ p.a * (p.lam + 6))) by simpa [dealCost, h.shape.2.1] using this 6 [] rfl
    intro d
    induction d with
    | zero => simp [treeSum]
    | succ d ih =>
      intro y length
      have side (b) := ih (b :: y) (by simp; omega)
      have here := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ p.a) (Nat.div_mul_le_self p.columns (2 ^ (y.length + 1))))
        (show p.lam + y.length ≤ p.lam + 6 by omega)
      rw [treeSum]
      split
      · simp only [List.length_cons, pow_succ] at side here ⊢; linarith [side 0, side 1]
      · simp
  have := seed 0
  have rest : s.Bounds 1 1 50 (p.seedLength 0 + p.columns * ∑ j ∈ range p.K, z j +
      ∑ y ∈ p.classes, p.columns / 2 ^ y.length * (p.a * (p.a + p.W + 3) + 2 + drawCost p.a p.W) +
      ∑ y ∈ p.forks, p.columns / 2 ^ (y.length + 1) * (2 * 2 ^ p.a) + p.positionsCost alice + p.positionsCost bob +
      144 * (p.columns * 2 ^ p.a) + 2 * ∑ j ∈ range p.K, (p.masksCost j + p.digestCost j)) := by
    unfold positionsCost bucketCost quadraticCost drawCost; rw [h.shape.2.1]; magnitude
  simp only [Bounds, pow_one, ← h.grid.1, ← h.grid.2.1] at rest
  rw [size_eq, gridCost, passCost, q, h.small.2.2]
  linarith

end ConcreteGap
