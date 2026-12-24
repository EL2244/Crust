import ShannonKEM.DecryptionFailures.OneBlock.RankAndReliability
import ShannonKEM.DecryptionFailures.OneBlock.Computation
import ShannonKEM.DecryptionFailures.OneBlock.RankLemmas
/-! This file bounds the number of wrong symbols of small metric in an inner block by a count of
pairs of symbols at small distance from the received strings. It then splits events according to the
clamped weight of the block's noise. The main result, `acc_ok`, shows that adding up packed upper
bounds, one for each clamped weight, gives upper bounds on the scaled probabilities of the
events. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open Classical Counting ReedSolomon NoiseLaw
variable {k : Packed} {p q : V} {F : ℕ → ℚ} {R : ℕ → Prop} {B n : ℕ}
/-- The packed vector `u`, with digits of `B` bits, represents a sequence whose entry at `i` is at
least `F i` for every index `i` that satisfies `R`. -/
def Ov (B : ℕ) (u : V) (F : ℕ → ℚ) (R : ℕ → Prop) : Prop := ∃ x, NoiseLaw.Has B u x ∧ ∀ i, R i → F i ≤ x i
/-- The start of one table of upper bounds, followed by the rest of another, is a table of upper
bounds. -/
theorem Ov.pick (a : Ov k.b p F fun i => R i ∧ i < n) (c : Ov k.b q F R) : Ov k.b (pick k n p q) F R := by
  obtain ⟨x, hx, a⟩ := a
  obtain ⟨y, hy, c⟩ := c
  simp only [InnerBlock.pick, force_eq, Checks.mn_eq]
  generalize len k _ _ _ = g
  refine ⟨_, (hx.take (min n g)).add ((hy.shr (min n g)).shl (min n g)), fun i r => ?_⟩
  split
  · exact a i ⟨r, by omega⟩
  · rw [Nat.zero_add, Nat.add_sub_cancel' (by omega)]; exact c i r
/-- A constant bound gives a constant table. -/
theorem Ov.flat (b0 : 0 < k.b) {c : ℕ} (a : ∀ i, R i → i < k.m * (k.l + 1) ∧ F i ≤ c) : Ov k.b (k.one.mul c) F R :=
  ⟨_, (NoiseLaw.Has.one b0).mul c, fun i r => by rw [un, ite_eq_left (a i r).1, Nat.mul_one]; exact (a i r).2⟩
/-- If no digit can overflow, the digits themselves are upper bounds. -/
theorem Ov.dig (a : Ov B p F R) (c : p.c.blt (2 ^ B) = true) {i} (r : R i) : F i ≤ Packed.dig B p.x i := let ⟨_, h, a⟩ := a; (h (Nat.blt_eq.mp c) i).1 ▸ a i r
variable {Ω : Type} {G b h u l lo clip d y y' : ℕ} {w : Ω → ℕ} {σ : Fin G → Num h u → Symbol b} {f : Symbol 32 → Symbol h → Symbol h} {v : Win} {x : Line} {κ : ℚ}
/-- The metric of the correct symbol is at most the clipped noise weight. -/
theorem self (m : Mds σ) (t : Mult f) (ξ : BlockInput Ω G b l h) : sc lo clip w σ f ξ 0 ≤ max lo (min clip (wt l w (ξ.1, ξ.2.1))) := by
  have a := ciInf_le' (fun e => dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 0, e)) 0
  have e : dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 0, 0) = wt l w (ξ.1, ξ.2.1) := Finset.sum_congr rfl fun c _ => ite_eq_left (by
    rw [show f _ 0 = 0 from (t.add _ 0 0).trans (ReedSolomon.add_self _)]; exact (m.add c (0, 0) (0, 0)).trans (ReedSolomon.add_self _))
  rw [sc]; omega
/-- Each symbol has a nearest inner message, and these are distinct. That of a wrong symbol of small
metric is near. -/
theorem best (t : Mult f) (ξ : BlockInput Ω G b l h) : ∃ e : Symbol h → Num h u, (∀ a a', e a = e a' → a = a') ∧ ∀ a, (e a).1 = f ξ.2.2.2 a ∧ ∀ y, y ≤ clip → near (sc lo clip w σ f ξ) y a → Near l w σ (ξ.1, ξ.2.1) y (e a) := by
  choose e q using fun a => ciInf_mem fun e => dis (fun c => w (ξ.1 c)) σ ξ.2.1 (f ξ.2.2.2 a, e)
  refine ⟨fun a => (f ξ.2.2.2 a, e a), fun a a' z => eq_of (t.inj ξ.2.2.2 _ ?_), fun a => ⟨rfl, fun y c z => ⟨mt (t.inj _ _) z.1, ?_⟩⟩⟩
  · rw [t.add, show f _ a = f _ a' from congrArg (·.1) z, ReedSolomon.add_self]
  · have := z.2
    rw [sc, ← q a] at this
    dsimp only at this ⊢; omega
/-- So there are at most as many wrong symbols of metric below `y` as near inner messages. -/
theorem near_le (t : Mult f) {ζ : Cols Ω G b l} (g) (c : y ≤ clip) : (cn (near (sc lo clip w σ f (ζ.1, ζ.2, 0, g)) y) : ℚ) ≤ (cn (Near l w σ ζ y) : ℕ) :=
  let ⟨e, i, q⟩ := best t (ζ.1, ζ.2, 0, g); Rat.natCast_le_natCast.2 (cn_inj e i fun a => (q a).2 y c)
/-- The same holds for pairs. -/
theorem duo_le (t : Mult f) {ζ : Cols Ω G b l} (g) (c : y ≤ clip) (c' : y' ≤ clip) : (duo (sc lo clip w σ f (ζ.1, ζ.2, 0, g)) y y' : ℚ) ≤
    (cn fun p : Num h u × Num h u => p.1 ≠ p.2 ∧ Near l w σ ζ y p.1 ∧ Near l w σ ζ y' p.2 : ℕ) :=
  let ⟨e, i, q⟩ := best t (ζ.1, ζ.2, 0, g); Rat.natCast_le_natCast.2 (cn_inj (fun a => (e a.1, e a.2)) (fun _ _ z => Prod.ext (i _ _ (congrArg (·.1) z)) (i _ _ (congrArg (·.2) z)))
    fun a z => ⟨mt (i _ _) z.1, (q _).2 y c z.2.1, (q _).2 y' c' z.2.2⟩)
variable [Fintype Ω] [Nonempty Ω] {E : BlockInput Ω G b l h → Prop}
attribute [local irreducible] avg
/-- A bound over the multiplier and the tie-breaking value, for fixed distances, can be averaged
over the distances. -/
theorem lift (C : Cols Ω G b l → Prop) (H : Cols Ω G b l → ℚ) (e : ∀ ζ, C ζ → (avg fun g => Pr fun p => E (ζ.1, ζ.2, p, g)) * κ ≤ H ζ) :
    (Pr fun ξ : BlockInput Ω G b l h => C (ξ.1, ξ.2.1) ∧ E ξ) * κ ≤ avg fun ζ => ind (C ζ) * H ζ := by
  rw [Pr, avg_prod, avg_prod, ← avg_mul']
  refine avg_le fun a => ?_
  rw [avg_prod, ← avg_mul']
  refine avg_le fun X => ?_
  simp only [ind_and, avg_mul, Rat.mul_assoc]
  by_cases c : C (a, X)
  · rw [avg_prod, avg_comm]; exact mul_le_mul_of_nonneg_left (e _ c) (ind_nonneg _)
  · rw [ind_neg c, Rat.zero_mul, Rat.zero_mul]
/-- This is the probability that `E` occurs and that the weight of the noise in the inner block,
clamped by `v.cl`, equals `d`. -/
def At (w : Ω → ℕ) (v : Win) (d : ℕ) (E : BlockInput Ω G b l h → Prop) : ℚ := Pr fun ξ : BlockInput Ω G b l h => v.cl (wt l w (ξ.1, ξ.2.1)) = d ∧ E ξ
theorem scale {a z : ℚ} {s c t : ℕ} (e : a ≤ z) (o : z * 2 ^ s ≤ t) : c * (a * 2 ^ s) ≤ (c * t : ℕ) :=
  Rat.natCast_mul .. ▸ mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e (two0 _)) o) Rat.natCast_nonneg
/-- The trivial bound: the probability of the noise weight `d` itself. -/
theorem mass (o : x.Ok l w σ v d) (c : ℕ) : c * (At w v d E * 2 ^ v.S) ≤ (c * x.f : ℕ) := by
  have := lift (E := E) (κ := 1) (fun ζ => v.cl (wt l w ζ) = d) (fun _ => 1) fun _ _ => mul_le_of_le_one_left (by decide) (avg_le_const fun _ => Checks.pr1 _)
  simp only [Rat.mul_one] at this
  exact scale this o.1
/-- An event that is impossible at the noise weight `d` contributes 0. -/
theorem never (e : ∀ ξ, v.cl (wt l w (ξ.1, ξ.2.1)) = d → ¬ E ξ) : κ * (At w v d E * 2 ^ v.S) ≤ (0 : ℕ) := by
  rw [At, Pr, avg_congr (g := fun _ => 0) fun ξ => ind_neg fun z => e ξ z.1 z.2, avg_const, Rat.zero_mul, Rat.mul_zero]; exact Rat.le_refl
/-- The bounds for the single noise weights add up to bounds on the probabilities of the events. -/
theorem acc_ok {φ fin} {c : ℕ} {E : ℕ → BlockInput Ω G b l h → Prop} (o : v.d0 ≤ v.d1) (step : ∀ d x, Line.Ok l w σ v d x → Ov B (φ d x) (fun j => c * (At w v d (E j) * 2 ^ v.S)) R) {X}
    (a : Lines l w σ v v.d0 X) (e : acc φ fin X v.d0 ⟨0, 0⟩ = true) : ∃ z, fin z = true ∧ Ov B z (fun j => Pr (E j) * (c * 2 ^ v.S : ℕ)) R := by
  suffices k : ∀ X d z, Lines l w σ v d X → Ov B z (fun j => c * ((Pr fun ξ => v.cl (wt l w (ξ.1, ξ.2.1)) < d ∧ E j ξ) * 2 ^ v.S)) R → acc φ fin X d z = true → _ from k X _ _ a ⟨_, .nil, fun j _ => by
    dsimp only
    rw [Pr, avg_congr (g := fun _ => 0) fun ξ => ind_neg fun z => by have := z.1; unfold Win.cl at this; omega, avg_const, Rat.zero_mul, Rat.mul_zero]; exact Rat.le_refl⟩ e
  intro X
  induction X with
  | nil => exact fun d z (a : _ < d) ⟨y, hy, s⟩ e => ⟨z, e, y, hy, fun j r => Rat.le_trans (le_of_eq (by
      dsimp only
      rw [Rat.natCast_mul, cast2, Rat.mul_comm c, Rat.mul_comm c, Rat.mul_assoc]
      exact congrArg (· * _) (avg_congr fun ξ => ind_congr ⟨fun z => ⟨by unfold Win.cl; omega, z⟩, And.right⟩))) (s j r)⟩
  | cons x X ih =>
    intro d z a ⟨y, hy, s⟩ e
    obtain ⟨t, ht, s'⟩ := step d x a.1
    refine ih (d + 1) _ a.2 ⟨_, hy.add ht, fun j r => Rat.le_trans (le_of_eq ?_) (Rat.natCast_add .. ▸ add_le_add (s j r) (s' j r))⟩ (by simpa only [acc, force_eq] using e)
    dsimp only
    rw [← Rat.mul_add, ← Rat.add_mul, At, Pr, Pr, Pr, ← avg_add]
    refine congrArg (_ * ·) (congrArg (· * _) (avg_congr fun ξ => ?_))
    simp only [ind_and, ← Rat.add_mul]
    refine congrArg (· * _) ?_
    generalize v.cl _ = i
    rcases Nat.lt_trichotomy i d with o | o | o
    · rw [ind_pos (by omega), ind_pos o, ind_neg (by omega), Rat.add_zero]
    · rw [ind_pos (by omega), ind_neg (by omega), ind_pos o, Rat.zero_add]
    · rw [ind_neg (by omega), ind_neg (by omega), ind_neg (by omega), Rat.add_zero]
/-- `side` bounds any events whose probabilities are bounded by the numbers of near inner messages. -/
theorem side_ok {m α β : ℕ} {E : ℕ → BlockInput Ω G b l h → Prop} (hb : k.b = v.B) (b0 : 0 < k.b) (hn : n - m ≤ v.d1) (o : x.Ok l w σ v d) (r : ∀ i, R i → i < k.m * (k.l + 1))
    (e : ∀ i ζ, i + d < n → v.cl (wt l w ζ) = d → (avg fun g => Pr fun p => E i (ζ.1, ζ.2, p, g)) * β ≤ α * (cn (Near l w σ ζ (d + 1 + i - m)) : ℕ)) :
    Ov k.b (side k m n α β d x) (fun i => β * (At w v d (E i) * 2 ^ v.S)) R := by
  obtain ⟨A, _, hA, -, a, -⟩ := o.2
  refine .pick ⟨_, ((((hb ▸ hA :).take _).shl m).shr _).mul α, fun i z => ?_⟩ (.flat b0 fun i z => ⟨r i z, mass o β⟩)
  have t := lift _ _ fun ζ => e i ζ (by omega)
  simp only [← Rat.mul_assoc, Rat.mul_comm (ind _) α] at t
  simp only [Rat.mul_assoc, avg_mul] at t
  dsimp only
  rw [← Rat.mul_assoc, Rat.mul_comm β]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right t (two0 _)) (Rat.mul_assoc .. ▸ scale Rat.le_refl ?_)
  split
  · rw [avg_congr (g := fun _ => 0) fun ζ => by rw [cn_eq, Fintype.sum_eq_zero _ fun r => ind_neg fun z => by have := z.2; omega, Rat.mul_zero], avg_const, Rat.zero_mul]; exact Rat.le_refl
  · rw [ite_eq_left (by omega)]; exact a _ (by omega)
end ShannonKEM.Slots.InnerBlock
