import Vrf.Ring.Quantum.Statement.Tables
import Vrf.Ring.Quantum.Statement.Ideal
/-! # Pins for the goals after one message and on two inputs, for the bounds under any key, and figures for ε_tell -/
noncomputable section
namespace Vrf.Ring.Owned.Witness
open Common Classical Function Vrf.Ideal Vrf.Qrom Scheme

/-- Two messages, the newest first: the key 1 with the coin true, after the key 0 with the coin false. -/
def said : Said ℕ Unit Bool := [(([1], ()), true), (([0], ()), false)]
/-- The target reads the number of messages. -/
def aim (s : Said ℕ Unit Bool) : Finset ℕ := {s.length}
def Steering : Prop :=
  qsteers 1 2 id aim said [⟨[0, 1], true, 2⟩] ∧ qsteers 0 1 id aim said [⟨[0], false, 1⟩] ∧
  ¬ qsteers 1 1 id aim said [⟨[1], true, 2⟩] ∧ ¬ qsteers 1 2 id aim said [⟨[0], false, 2⟩] ∧
  ¬ qsteers 1 2 id aim said [⟨[0], true, 1⟩] ∧ ¬ qsteers 0 2 id aim said [⟨[1], false, 1⟩] ∧ ¬ qsteers 2 2 id aim said [⟨[0], true, 2⟩]
theorem split_said {late e early m} (h : said = late ++ e :: early) (l : early.length = m) :
    (m = 1 ∧ e = (([1], ()), true) ∧ early = [(([0], ()), false)]) ∨ (m = 0 ∧ e = (([0], ()), false) ∧ early = []) := by
  rcases late with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [said] at h
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨l.symm, rfl, rfl⟩
  · obtain ⟨-, rfl, rfl⟩ := h; exact .inr ⟨l.symm, rfl, rfl⟩
theorem steering : Steering := by
  refine ⟨⟨[], _, _, rfl, rfl, by simp, _, List.mem_singleton_self _, by simp, rfl, by simp [aim]⟩,
    ⟨[_], _, [], rfl, rfl, by simp, _, List.mem_singleton_self _, by simp, rfl, by simp [aim]⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨late, e, early, h, l, c⟩
    rcases split_said h l with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ <;> simp [aim] at m c
/-- One key must hit both inputs, in rings of that key alone. -/
def Hitting : Prop := let x : Fin 2 → ℕ := ![5, 6]; let A : Fin 2 → Finset ℕ := ![{7}, {8}]
  let Φ := qhitsAll (V := ℕ) (N := Unit) (B := Unit) x A []
  Φ [⟨[0], 5, 7⟩, ⟨[0], 6, 8⟩] ∧ ¬ Φ [⟨[0], 5, 7⟩] ∧ ¬ Φ [⟨[0], 5, 7⟩, ⟨[1], 6, 8⟩] ∧ ¬ Φ [⟨[0], 5, 7⟩, ⟨[0], 6, 7⟩] ∧
    ¬ Φ [⟨[0, 1], 5, 7⟩, ⟨[0], 6, 8⟩]
theorem hitting : Hitting := by
  refine ⟨⟨0, by simp [Fin.forall_fin_two]⟩, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨pk, h⟩ <;> simp [Fin.forall_fin_two] at h
  all_goals omega
/-- Each clause of the bounds under any key, spelled out. -/
def Clauses : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] (T : AnyKey W K X M V) b nv, T.Bounds b nv →
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (q d h n : ℕ),
  (∀ A, Core.Short n A → Counted all onProof 1 q d h (A ()) →
    (T.L.vrf Y).wrong (T.S.upon T.E₀ Y) (T.S.truth Y T.plain.F) A ≤ b q d (h + n * nv) + twin T.S.F (side T.E₀) (T.L.keysOf (A ())) ∧
    (T.L.vrf Y).exceeds (T.S.upon T.E₀ Y) A ≤ b q d (h + n * nv) + twin T.S.F (side T.E₀) (T.L.keysOf (A ()))) ∧
  ∀ (N B : Type) (β : PMF B) (A : T.L.QOwner Y N B) (q' d' h' : ℕ) (p : ℝ), Leaves (·.length ≤ n) A →
    Counted first (Sum.elim onProof fun _ => false) 1 q d h A → Counted first onLast 1 q' d' h' A →
    let e := b q d (h + n * nv) + twin T.S.F (side T.E₀) (T.L.pairsOf (Prod.fst <$> A.run β))
    (∀ Φ, T.L.reaches T.E₀ β Φ A ≤ qtrial (side T.E₀) β Φ (T.L.player A) + e) ∧
    (∀ [Fintype X] [Fintype V] (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * Fintype.card Y) →
      T.L.reaches T.E₀ β (qhitsAll x D) A ≤ Core.work q' d' (h' + n + 1) * p ^ j + e) ∧
    ∀ (m c : ℕ) (input : B → X) (D : Said V N B → Finset Y) (η : ℝ), (∀ s, ((D s).card : ℝ) ≤ p * Fintype.card Y) →
      Core.Spread (β.map input) η → T.L.reaches T.E₀ β (qsteers m c input D) A ≤ c * p + √(Core.work q' d' (h' + n) * η) + e
theorem clauses : Clauses := fun _ _ _ _ _ _ _ _ _ _ H Y _ _ q d h n =>
  ⟨(H Y q d h n).1, fun N B β A q' d' h' p a b c => by
    have := (H Y q d h n).2 N B β A q' d' h' p a b c
    simpa only [add_assoc] using this⟩
/-- Rounds of requests count as depth. After 2^64 requests in turn the split bound on ε_tell is below 1/2 at 2^58 queries of depth 2^58 and
above it at 2^60, and after 2^32 requests it is below 1/2 at 2^61 queries of depth 2^61. With classical queries alone it is linear. -/
def TellFigures : Prop := let ε : ℝ := 1 / 2 ^ 128
  splitCost (2 ^ 58) (2 ^ 58) 0 (2 ^ 64 - 1) ε < 1 / 2 ∧ 1 / 2 < splitCost (2 ^ 60) 1 0 (2 ^ 64 - 1) ε ∧
  splitCost (2 ^ 61) (2 ^ 61) 0 (2 ^ 32 - 1) ε < 1 / 2 ∧ ∀ h n, splitCost 0 0 h n ε = 2 * h / 2 ^ 128
theorem tellFigures : TellFigures := by
  have lt {x y : ℝ} (hy : 0 < y) (h : x < y ^ 2) : √x < y := (Real.sqrt_lt' hy).2 h
  have gt {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 < x) : y < √x := Real.lt_sqrt hy |>.2 h
  refine ⟨?_, ?_, ?_, fun h n => by simp [splitCost]; ring⟩ <;> unfold splitCost
  · have a := lt (x := 2 * (1 / 2 ^ 128) * ((2 ^ 58 : ℕ) : ℝ) * ((2 ^ 58 : ℕ) : ℝ)) (y := 1 / 40) (by norm_num) (by norm_num)
    have b := lt (x := 8 * (1 / 2 ^ 128) * ((2 ^ 58 : ℕ) : ℝ) * (((2 ^ 64 - 1 : ℕ) : ℝ) + 1)) (y := 2 / 5) (by norm_num) (by norm_num)
    simp only [Nat.cast_zero, mul_zero, add_zero]; linarith
  · have b := gt (x := 8 * (1 / 2 ^ 128) * ((2 ^ 60 : ℕ) : ℝ) * (((2 ^ 64 - 1 : ℕ) : ℝ) + 1)) (y := 1 / 2) (by norm_num) (by norm_num)
    have a := Real.sqrt_nonneg (2 * (1 / 2 ^ 128) * ((2 ^ 60 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))
    simp only [Nat.cast_zero, mul_zero, add_zero]; linarith
  · have a := lt (x := 2 * (1 / 2 ^ 128) * ((2 ^ 61 : ℕ) : ℝ) * ((2 ^ 61 : ℕ) : ℝ)) (y := 1 / 5) (by norm_num) (by norm_num)
    have b := lt (x := 8 * (1 / 2 ^ 128) * ((2 ^ 61 : ℕ) : ℝ) * (((2 ^ 32 - 1 : ℕ) : ℝ) + 1)) (y := 1 / 100) (by norm_num) (by norm_num)
    simp only [Nat.cast_zero, mul_zero, add_zero]; linarith
end Vrf.Ring.Owned.Witness
