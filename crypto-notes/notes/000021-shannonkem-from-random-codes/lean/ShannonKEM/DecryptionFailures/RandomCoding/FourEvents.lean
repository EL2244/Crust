import ShannonKEM.DecryptionFailures.Steps.Ranges
import ShannonKEM.DecryptionFailures.RandomCoding.IndependentBlocks
import ShannonKEM.Specification.Sampler.DistributionOfKey
import ShannonKEM.DecryptionFailures.KeyClasses.ProbabilityOfClass
/-! Shannon's random-coding argument, and the sum of the four failure events. The masks make every
message behave like the message 0, so the bounds for the two polynomials add up to a bound on the
probability that a message is not decodable (`zone`). This is for the keys in one range of total
overlap, and a few such ranges cover all keys that pass the overlap test (`banded`). -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Sum Scheme ReedSolomon Basic Tables
variable {Ω α : Type} {h u n G b l s k ta t lm a y : ℕ} {As : List (ℕ × ℕ × ℕ)} {δ : ℚ} {K : OverlapBounds} {C : MessageCode}
/-- The inner messages of the symbol 0 form an MDS code of their own. -/
theorem mds_inner {p : ℕ} (q : Whole b p) (hG : G < 2 ^ b) (l : u ≤ 3 * b) : Mds fun (c : Fin G) (r : Num u 0) => slot b p (0 : Symbol h) r.1 c :=
  have e (c : ℕ) (r : Num u 0) : slot b p (0 : Symbol h) r.1 c = slot b p r.1 r.2 c := congrArg (ReedSolomon.evalAt p (c + 1)) (funext fun d => funext fun x => by
    simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
    split <;> rename_i q
    · rfl
    · rw [bitAt.eq_1 r.1, dite_eq_right q, bitAt]; split <;> rfl)
  by simp only [e]; exact mds q hG l
/-- Exchanging the two halves of every vector of a key does not change its overlap. -/
theorem band_swap {β : Type} [Fintype α] [Fintype β] {e : Table (Fin l) (α ⊕ β)} (q : InRange K a y e) : InRange K a y fun i => e i ∘ Sum.swap := by
  obtain ⟨⟨most, total, shared, pairs⟩, range⟩ := q
  have swap {M : Type} [AddCommMonoid M] (φ : α ⊕ β → M) : ∑ x : β ⊕ α, φ x.swap = ∑ x, φ x :=
    (Equiv.sumComm β α).sum_comp φ
  have count (p : α ⊕ β → Prop) [DecidablePred p] :
      (Finset.univ.filter fun x : β ⊕ α => p x.swap).card = (Finset.univ.filter p).card :=
    Finset.card_equiv (Equiv.sumComm β α) (by simp)
  refine ⟨⟨fun x => most x.swap, (swap fun x => 2 ^ onesAt e x).trans_le total,
    fun i => (count fun x => e i x = 1 ∧ 2 ≤ onesAt e x).trans_le (shared i),
    fun i j ne => (count fun x => e i x = 1 ∧ e j x = 1).trans_le (pairs i j ne)⟩, ?_⟩
  rwa [show totalOverlap (fun i => e i ∘ Sum.swap) = totalOverlap e from
    swap fun x => ((onesAt e x * (onesAt e x - 1) / 2 : ℕ) : ℚ)]
attribute [local irreducible] avg
/-- The bound for one polynomial, stated for the message 0, holds for every polynomial `c` and every
decoding table `T`, because the masks absorb both. -/
theorem levelE [Fintype Ω] [Nonempty Ω] {L : Level} (p : LevelBound L G b l u s As n δ) (q : Whole L.h L.poly) (hn : L.Apart n) {z : Ω → Fin l → Bit} (d : WeightBounds (fun ω => cn fun x => z ω x = 1) l s As)
    {σ : Fin G → Num L.h u → Symbol b} {f} (m : Mds σ) (m' : Mds fun c (r : Num u 0) => σ c (0, r.1)) (mf : Mult f) (T : Fin n → Book G b l) (o : Fin n → Fin G → Symbol b) (c) (e0 : Fin n → Symbol u) : (Pr fun ξ : Fin n → BlockInput Ω G b l L.h =>
    ¬ L.Wins (fun i a => max L.lo (min L.clip (⨅ e, raw (T i) (ξ i).2.1 (fun j => z ((ξ i).1 j)) (fun j => (σ j (f (ξ i).2.2.2 (L.codeword c i), e0 i)) + o i j)
      fun j => (σ j (f (ξ i).2.2.2 a, e)) + o i j))) (fun i => (ξ i).2.2.1) c) ≤ δ := by
  obtain ⟨e, δ1, δ2, ⟨rfl, w⟩, covered, B⟩ := p
  have k := pr_or (fun _ => And.intro) (covered Ω _ σ f d m mf) (B Ω _ σ f d m m' mf _ (lin L q hn))
  let p0 (i g j) := (σ j (f g (L.codeword c i), e0 i)) + o i j
  let φ (ξ : Fin (L.k + e) → BlockInput Ω G b l L.h) (i) : BlockInput Ω G b l L.h := ((ξ i).1, turn (mv (p0 i (ξ i).2.2.2) (T i)) (fun j => z ((ξ i).1 j)) (ξ i).2.1, (ξ i).2.2)
  let ψ (ξ : Fin (L.k + e) → BlockInput Ω G b l L.h) (i) : BlockInput Ω G b l L.h := ((ξ i).1, mv (p0 i (ξ i).2.2.2) (ξ i).2.1, (ξ i).2.2.1 + L.codeword c i, (ξ i).2.2.2)
  have v (ξ) : φ (φ ξ) = ξ := funext fun i => by simp only [φ, turn_turn]
  have v' (ξ) : ψ (ψ ξ) = ξ := funext fun i => by simp only [ψ, mv_mv, add_add]
  rw [Pr, ← avg_inv φ φ v v, ← avg_inv ψ ψ v' v'] at k
  refine Rat.le_trans (avg_le fun ξ => ind_le (mt fun x => ?_)) (Rat.le_trans k w)
  refine Eq.mp (congrArg (fun s => L.Wins s _ _) (?_ : (fun i a => sc L.lo L.clip (fun ω => cn fun x => z ω x = 1) σ f (φ (ψ ξ) i) (a + L.codeword c i)) = _)) ?_
  · refine funext fun i => funext fun a => congrArg (fun y => max _ (min _ y)) ?_
    rw [← least_flip (· + e0 i) (add_add · _)]
    refine congrArg _ (funext fun e => (raw_eq ..).symm.trans (congrArg _ (funext fun j => ?_)))
    rw [mf.add, m.add j (_, _) (_, _)]
    exact funext fun _ => (by decide : ∀ a b c : Bit, a + b + (b + c) = a + c) _ _ _
  · simp only [Level.Wins, idx_shift, sure_shift]
    exact ⟨x.1, ahead_shift (lin L q hn) _ c x.2⟩
section
attribute [local irreducible] Level.Wins MessageCode.distance MessageCode.received MessageCode.read MessageCode.blockStream raw slot times book
/-- **Four failure events.** For a key in the range and uniform vectors of the sender, any message
is not decodable with probability at most `δ`. -/
theorem zone (fit : C.Fit) (ht : t ≤ k + k) (Z : C.RangeBound k ta t K a y δ) (e : Fin C.l → OfWeight (Fin k ⊕ Fin k) ta) (pa : InRange K a y fun i => (e i).1) (T) (μ : Fin lm → Bit) :
    (avg fun f : Fin (C.n * C.G) → OfWeight (Fin k ⊕ Fin k) t => Pr fun g : C.Masks => ¬ C.Decodable (C.read g) T (C.received (C.read g) T (fun i => (e i).1) (fun j => (f j).1) μ) μ) ≤ δ := by
  obtain ⟨⟨hG, ok⟩, ⟨u1, u2⟩, w1, w2, u3⟩ := fit
  obtain ⟨s, As, δ1, δ2, w, law, p, q⟩ := Z
  have z : Nat.card (Fin k ⊕ Fin k) = k + k := by rw [Nat.card_sum, Nat.card_fin]
  have := word_ne (κ := Fin k ⊕ Fin k) (t := t) (by rw [z]; exact ht)
  have d : WeightBounds (fun f : OfWeight _ t => cn fun x => ((e x).1 ∘ Sum.swap) ⬝ᵥ f.1 = 1) _ _ _ := law _ z _ (fun i => (cn_swap fun x => (e i).1 x = 1).trans (e i).2) (band_swap pa)
  have m1 := mult C.first (by omega) (by omega) w1
  have m2 := mult C.second (by omega) (by omega) w2
  have A := stream C (o := 32) (u := C.second.h) (by omega) fun g => levelE p w1 u1 d (mds u3 hG (by omega)) (mds_inner u3 hG (by omega)) m1 (book C T ·) (fun _ _ => 0) (C.firstPolynomial μ) fun i => times C.second (val (g i)) (C.second.codeword (C.secondPolynomial μ) i)
  have B := stream C (o := 64) (u := 0) (by omega) fun g => levelE q w2 u2 d (mds u3 hG (by omega)) (mds_inner u3 hG (by omega)) m2 (book C T ·)
      (fun i c => slot C.b C.p (times C.first (val (g i)) (C.first.codeword (C.firstPolynomial μ) i)) (0 : Symbol C.second.h) c) (C.secondPolynomial μ) fun _ => 0
  refine Rat.le_trans ?_ w
  refine Rat.le_trans (le_of_eq (avg_prod fun x : (Fin (C.n * C.G) → OfWeight _ t) × C.Masks => ind (¬ C.Decodable (C.read x.2) T (C.received (C.read x.2) T (fun i => (e i).1) (fun j => (x.1 j).1) μ) μ)).symm) (pr_or (fun x a b => ⟨?_, ?_⟩) A B)
  · refine Eq.mp (congrArg (fun s => C.first.Wins s _ _) (funext fun i => funext fun a => congrArg (fun y => max _ (min _ y)) ?_)) a
    let g (j : Fin 32) := C.blockStream (C.read x.2) i (64 + j)
    have onto : Function.Surjective (times C.second (val g)) := Finite.surjective_of_injective <|
      (injective_iff_map_eq_zero (AddMonoidHom.mk' _ (m2.add g))).2 (m2.inj g)
    rw [← onto.iInf_comp]
    simp only [add_zero]
    exact congrArg _ (funext fun y => (dist_eq C _ T (fun i => (e i).1) (fun j => (x.1 j).1) μ i a y).symm)
  · simp only [Nat.zero_add, ← slot_low] at b
    refine Eq.mp (congrArg (fun s => C.second.Wins s _ _) (funext fun i => funext fun a => congrArg (fun y => max _ (min _ y)) ?_)) b
    refine Eq.trans (iInf_congr fun _ => ?_) (ciInf_const (ι := Symbol 0))
    exact (dist_eq C (C.read x.2) T (fun i => (e i).1) (fun j => (x.1 j).1) μ i
      (C.first.codeword (C.firstPolynomial μ) i) a).symm
end
/-- `RangeBound` holds for each of the consecutive ranges of total overlap that start at `a` and
have the upper ends given in the list. The last end reaches the greatest total overlap that the
overlap test allows. -/
def MessageCode.RangeBounds (C : MessageCode) (k ta t : ℕ) (K : OverlapBounds) (δ : ℚ) : ℕ → List ℕ → Prop
  | a, [] => K.B1 ≤ k + k + C.l * ta + a
  | a, y :: Y => C.RangeBound k ta t K a y δ ∧ C.RangeBounds k ta t K δ y Y
/-- A key that passes the overlap test lies in one of the ranges. -/
theorem banded (e : Fin C.l → OfWeight (Fin k ⊕ Fin k) ta) (q : PassesOverlapTest K fun i => (e i).1) : ∀ Y a y, C.RangeBounds k ta t K δ a (y :: Y) → (a : ℕ) ≤ totalOverlap (fun i => (e i).1) →
    ∃ a y, C.RangeBound k ta t K a y δ ∧ InRange K a y fun i => (e i).1
  | [], a, y, Z, o => ⟨a, y, Z.1, q, o, by
    have : ∑ x, (2 : ℚ) ^ onesAt (fun i => (e i).1) x ≤ (k + k + C.l * ta + y : ℕ) :=
      mod_cast q.2.1.trans (show K.B1 ≤ k + k + C.l * ta + y from Z.2)
    rw [twos e q.1, Nat.card_sum, Nat.card_fin, Rat.natCast_add _ y, Rat.add_le_add_left] at this
    exact Rat.le_trans (Finset.sum_le_sum fun x _ => Rat.natCast_le_natCast.2 ((by decide : ∀ v, v ≤ 5 → v * (v - 1) / 2 ≤ bend v) _ (q.1 x))) this⟩
  | z :: Y, a, y, Z, o => Rat.le_total.elim (fun w => ⟨a, y, Z.1, q, o, w⟩) (banded e q Y y z Z.2)
end ShannonKEM.Slots
