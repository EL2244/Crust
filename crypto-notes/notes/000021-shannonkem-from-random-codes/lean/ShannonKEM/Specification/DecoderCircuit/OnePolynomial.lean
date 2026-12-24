import ShannonKEM.Specification.DecoderCircuit.TestPatterns
import ShannonKEM.Specification.DecoderCircuit.SortingBlocks
/-! This file bounds the size of a circuit for the part of the message decoder that handles one of
the two polynomials. Its main result, `levelCost`, shows under conditions on the parameters and the
code that, given the metrics, the tie-breaking values and a way to compute the metric of one symbol
with `cs` gates, `L.gates n cs` gates suffice to compute the polynomial that satisfies `L.Wins`, if
there is one. The file also defines how message bits are read back
from the coefficients of a polynomial. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting Sum
variable {X : Type} {W : Wires X} {n m e e' M cs lm : ℕ}
theorem tot_bd {f : Fin n → ℕ} (h : ∀ i, f i ≤ m) : ∑ i, f i ≤ n * m := by
  simpa using Finset.sum_le_card_nsmul .univ f m fun i _ => h i
/-- The number of gates for decoding one polynomial, where computing the metric of one symbol takes
`cs` gates. -/
def Level.gates (L : Level) (n cs : ℕ) : ℕ := n * sortG L.h L.most + (n * (L.theta * (2 ^ L.h * (L.h * 2 + 63) + L.h * 8 + 39)) + n * (n * 121)) +
  (Tables.Metrics.chF n L.k * (n * (n * 2) + (Tables.Metrics.chF n L.k * (n * 2) + L.k * L.h * (n * L.h * (Tables.Metrics.chF n L.k * 2)))) +
  ((L.pats2 n + 1) * (n * (L.h * (n * 2)) + (L.k * (L.h * (n * L.h * 2)) + (n * L.h * (L.k * L.h * 2) + n * (cs + 90)))) + (L.pats2 n + 2) * (L.k * L.h * 3 + 105)))
/-- A circuit finds the winning polynomial, if there is one. It ranks the symbols, sorts the blocks,
interpolates for each test pattern, and keeps the candidate with the least total metric. -/
theorem levelCost (L : Level) (ok : L.k + e = n ∧ 2 ≤ e ∧ L.most ≤ L.h ∧ n * M < 2 ^ 14 ∧ n ≤ 32 ∧ 0 < L.h ∧ M < 2 ^ 15 ∧ L.theta < 2 ^ 15) (lin : Lin e (L.codeword (n := n))) {s : X → Fin n → Symbol L.h → ℕ} {pd : X → Fin n → Symbol L.h}
    (hs : ∀ i a, Num 15 W (s · i a)) (bd : ∀ x i a, s x i a ≤ M) (hp : HasM W pd)
    (sc : ∀ (V : Wires X), (∀ {g}, Has W g → Has V g) → ∀ i (a : X → Symbol L.h), HasV V a → Cost cs V (vec (bnum 15 fun x => s x i (a x)))) :
    ∃ p : X → Fin L.k → Symbol L.h, (∀ x c, L.Wins (s x) (pd x) c → p x = c) ∧ Cost (L.gates n cs) W (ent p) := by
  obtain ⟨rfl, he, hl, o1, o3, o2⟩ := ok
  obtain ⟨P, P1, P2⟩ := patterns2 L e he
  obtain ⟨A, hA⟩ := matrix lin
  obtain ⟨t, ht⟩ := axiomOfChoice fun i => sorted hl (s := fun x => s x i) (p := fun x => pd x i) (hs i) (fun x a => Nat.lt_of_le_of_lt (bd ..) o2.2.1) (hp i)
  obtain ⟨σ, σ1, σ2⟩ := order o3 (W := ShannonKEM.both W fun g => ∃ i, vec (bnum 15 fun x => reliability L.theta (s x i)) g) (key := fun x i => reliability L.theta (s x i)) (fun i j => .new ⟨i, j, rfl⟩) fun x i => by rw [reliability]; omega
  have c1 := (Cost.all _ fun i => (ht i).2).both ((Cost.all _ fun i => sureV o2 (s := fun x => s x i) (hs i) fun x => bd x i).next σ2)
  have pt (x p) (f : Fin (L.k + e) → Bit) : (fun q => bit (σ x q = σ x p)) ⬝ᵥ f = f p := by
    simp [dotProduct, bit, Function.Injective.eq_iff (σ1 x).1]
  let K (T : OfWeight (Fin (L.k + e)) L.k) (x i) : Bit := (fun q => bit (σ x q = i)) ⬝ᵥ T.1
  let B (T x j q) : Bit := bit (∃ T' : OfWeight (Fin (L.k + e)) L.k, K T x = T'.1 ∧ A T'.1 j q = 1)
  let V0 : Wires X := ShannonKEM.both W (ShannonKEM.both (fun g => ∃ i, ent (fun x (r : Fin (2 ^ L.most)) => t i x r) g) (ent fun x i p => bit (σ x p = i)))
  have c2 := Cost.all (W := V0) (fun T => ent (B T)) fun T => (Cost.vec (v := K T) fun i => C1.dot (fun q => .new (.inr ⟨i, q, rfl⟩)) fun _ => .const _).next
    ((Cost.vec (v := fun x (T' : OfWeight (Fin (L.k + e)) L.k) => bit (K T x = T'.1)) fun T' => sameV (fun i => .new ⟨i, rfl⟩) fun _ => .const _).next
      (Cost.ent fun j q => B1.any _ fun T' => B1.op And (Has.c1 (n := 0) (.new ⟨T', rfl⟩)) ((Has.const _).c1 (n := 0))))
  let V : Wires X := ShannonKEM.both V0 fun g => ∃ T, ent (B T) g
  let π (u : Fin (P.length + 1)) := P.getD u fun _ => 0
  let v (u x i) (j : Fin L.h) : Bit := (fun q => bit (σ x q = i)) ⬝ᵥ (fun q => (if π u q - 1 < 2 ^ L.most then t i x (π u q - 1) else 0) j)
  let c (u x) (a : Fin L.k) (b : Fin L.h) : Bit := (if w : (cn fun q => bit (π u q ≠ 0) = 1) = L.k then B ⟨_, w⟩ x (a, b) else 0) ⬝ᵥ (fun q => v u x q.1 q.2)
  let key (x) (v : Fin L.k → Symbol L.h) := ∑ i, s x i (L.codeword v i)
  let T (u) : Wires X := ShannonKEM.both (ent (c u)) (vec (bnum 15 fun x => key x (c u x)))
  have cT := Cost.all (W := V) T fun u => (Cost.ent (M := v u) fun i j => C1.dot (fun q => .old (.new (.inr ⟨i, q, rfl⟩))) fun q => by
      by_cases w : π u q - 1 < 2 ^ L.most
      · simp only [ite_eq_left w]; exact .old (.new (.inl ⟨i, ⟨_, w⟩, j, rfl⟩))
      · simp only [ite_eq_right w]; exact .const _).bind fun V1 u1 q1 => (Cost.ent (M := c u) fun a b => C1.dot (fun q => by
      by_cases w : (cn fun q => bit (π u q ≠ 0) = 1) = L.k
      · simp only [dite_eq_left w]; exact u1 (.new ⟨⟨_, w⟩, (a, b), q, rfl⟩)
      · simp only [dite_eq_right w]; exact .const _) fun q => hasM q1 q.1 q.2).bind fun V2 u2 q2 => (wordCost lin (hasM q2)).bind fun V' up q =>
    (totv _ _ fun i => sc V' (fun w => up (u2 (u1 w.old.old))) i _ (hasM q i)).next (m := 0) (.done fun g w => w.elim (fun w => (up (q2 g w)).old) .new)
  obtain ⟨p, least, b⟩ := best (c := 0) (L := 15) (W := ShannonKEM.both V fun g => ∃ u, T u g) 0
    (fun u x => key x (c u x)) (fun u x (j : Fin L.k × Fin L.h) => c u x j.1 j.2)
    (fun u x => (tot_bd fun i => bd ..).trans_lt (o1.trans (by decide)))
    fun u => .done <| HasV.vec fun
      | inl j => .new ⟨u, .inr ⟨j, rfl⟩⟩
      | inr j => .new ⟨u, .inl ⟨j.1, j.2, rfl⟩⟩
  replace b := b.out (U := ent fun x => c (p x) x) fun g ⟨i, j, q⟩ => .inl ⟨inr (i, j), q⟩
  refine ⟨fun x => c (p x) x, fun x c0 w => ?_, (c1.next (c2.next (cT.next b))).le ?_⟩
  · obtain ⟨ρ, r1, r2, r3⟩ := P2 _ _ (σ x) (σ1 x).1 (σ1 x).2 w.1
    obtain ⟨u, l, q⟩ := List.getElem_of_mem r1
    obtain ⟨u, rfl⟩ : ∃ u, π u = ρ := ⟨⟨u, by omega⟩, by simp only [π, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some, q]⟩
    obtain ⟨τ, τ1⟩ := axiomOfChoice (Finite.surjective_of_injective (σ1 x).1)
    have k : (cn fun q => bit (π u q ≠ 0) = 1) = L.k := (cn_congr fun _ => bit_one).trans r2
    have k' : (cn fun i => K ⟨_, k⟩ x i = 1) = L.k := (cn_bij (σ x) τ (fun i => (σ1 x).1 _ _ (τ1 _)) τ1 _).trans ((cn_congr fun q => by simp only [K, pt]).trans k)
    have y : c u x = c0 := funext fun a => funext fun b => by
      refine Eq.trans (congrArg (· ⬝ᵥ _) ((dite_eq_left k).trans (funext fun q => ?_))) (hA _ k' (v u x) c0 (fun i m => funext fun j => ?_) (a, b))
      · rcases F01 (A (K ⟨_, k⟩ x) (a, b) q) with o | o <;> rw [o]
        · exact ite_eq_right fun ⟨T', m, m'⟩ => by rw [← m, o] at m'; exact absurd m' (by decide)
        · exact ite_eq_left ⟨⟨_, k'⟩, rfl, o⟩
      · obtain ⟨q, rfl⟩ := Finite.surjective_of_injective (σ1 x).1 i
        have m := r3 q (bit_one.1 ((pt x q _).symm.trans m))
        refine (pt ..).trans ?_
        rw [m.1, Nat.add_sub_cancel, ite_eq_left m.2, (ht _).1]
    by_contra other
    exact (w.2 _ other).not_ge ((least x u).trans_eq (congrArg (key x) y))
  · simp only [Nat.card_fin, Nat.card_prod, Level.gates, ShannonKEM.Tables.Metrics.chF_eq, show Nat.card (OfWeight (Fin (L.k + e)) L.k) = Nat.choose (L.k + e) L.k from Rat.natCast_inj.1 (by rw [card_ch, Nat.card_fin])]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) (by omega))) _) _
variable (U L : Level)
/-- The code has `e ≥ 2` blocks to spare and at most 32 in all, and distances up to `m`, metrics and
total metrics fit into the 15 bits that the circuit gives them. -/
def Level.Small (L : Level) (n m e : ℕ) : Prop := (L.k + e = n ∧ 2 ≤ e ∧ L.most ≤ L.h ∧ n * max L.lo L.clip < 2 ^ 14 ∧ n ≤ 32 ∧ 0 < L.h ∧ max L.lo L.clip < 2 ^ 15 ∧ L.theta < 2 ^ 15) ∧ (m < 2 ^ 15 ∧ L.lo < 2 ^ 15 ∧ L.clip < 2 ^ 15) ∧ 0 < L.h
instance (L : Level) (n m e) : Decidable (L.Small n m e) := by unfold Level.Small; infer_instance
/-- Bit `t` of the table of coefficients `v`. If the coefficients are read from the message starting
at an offset `off`, this is bit `off + t` of the message. -/
def Level.bit (L : Level) (v : Fin L.k × Fin L.h → Bit) (t : ℕ) : Bit := if q : t / L.h < L.k ∧ t % L.h < L.h then v (⟨_, q.1⟩, ⟨_, q.2⟩) else 0
/-- Reading the coefficients back gives the bits of the message. -/
theorem Level.bit_eq (h0 : 0 < L.h) (μ : Fin lm → Bit) (off : ℕ) (t : Fin lm) (q : off ≤ t ∧ t < off + L.h * L.k) : L.bit (fun j => L.coef off μ j.1 j.2) (t - off) = μ t := by
  rw [Level.bit, dite_eq_left ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ h0⟩]
  simp only [Level.coef, Nat.div_add_mod, Nat.add_sub_cancel' q.1, bitAt, dite_eq_left t.2]
theorem Level.has_bit {v : X → Fin L.k × Fin L.h → Bit} (hv : HasV W v) (t : ℕ) : Has W fun x => L.bit (v x) t := by
  unfold Level.bit; split; exact hv _; exact .const _
end ShannonKEM.ReedSolomon
