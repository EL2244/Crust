import ThreeXors.AnyPredicate.NoisyParities.AmplificationByMajority
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! # Lowering the advantage against noisy parities

Advantage 1/4 on 2^(u+u/d) noisy parities gives advantage 1/u² on 2^(u+u/(d+1)) of them, against smaller circuits
(`sharpSt`). The samples are divided into batches, each batch gets an independent key by linearity, and a majority vote
over the batches amplifies the distinguisher.

This belongs to step 1 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset

/-- The randomness of m noisy parities: the hypergraph, the key and the noise coins. -/
abbrev ParityCoins (u k b m : ℕ) : Type := (Fin m → Fin k → V u) × (V u → F2) × (Fin m → Fin (b + 1))

/-- The hypergraph and its m noisy parities. -/
def hypergraphWithParities {u k b m : ℕ} (a : ℕ) (ω : ParityCoins u k b m) : (Fin m → Fin k → V u) × V m :=
  (ω.1, fun i => ∑ j, ω.2.1 (ω.1 i j) + nz a (ω.2.2 i))

/-- If n batches of noisy parities under one key are pseudorandom, then so are n batches under independent keys. The
reduction adds to each batch the parities of a key of its own. -/
theorem parity_batches_pseudorandom {u k a b m n s s' : ℕ} (h : Uni (xr k) a b u (Fin n × Fin m) s (1 / 4))
    (hs : s' + n * (m * (k * (2 ^ u * (u + 2) + 1) + 1)) ≤ s) :
    Pseudorandom s' (1 / 4) fun (κ : Fin n → ParityCoins u k b m) i => hypergraphWithParities a (κ i) := by
  classical
  let In := (Fin n × Fin m → Fin k → V u) × (Fin n × Fin m → F2)
  -- The reduction `Φ` adds the parities of the key `ξ i` to batch i, and it has a small circuit.
  let Φ (ξ : Fin n → V u → F2) (z : In) : Fin n → (Fin m → Fin k → V u) × V m :=
    fun i => (fun r => z.1 (i, r), fun r => z.2 (i, r) + ∑ j, ξ i (z.1 (i, r) j))
  have circ (ξ) : HasCirc (Φ ξ) (n * (m * (k * (2 ^ u * (u + 2) + 1) + 1))) := by
    have one (i : Fin n) (r : Fin m) :
        HasCirc (fun z : In => z.2 (i, r) + ∑ j, ξ i (z.1 (i, r) j)) (k * (2 ^ u * (u + 2) + 1) + 1) :=
      (HasCirc.op (· + ·) ((show IsProj fun z : In => z.2 (i, r) by unfold In; fun_prop).hasCirc (s := 0))
        (HasCirc.sum univ fun j _ =>
          (HasCirc.table (β := F2) (ξ i)).comp_proj (f := fun z : In => z.1 (i, r) j) (by unfold In; fun_prop))).mono
        (le_of_eq (by simp))
    have row (i : Fin n) : HasCirc (fun z : In => Φ ξ z i) (m * (k * (2 ^ u * (u + 2) + 1) + 1)) :=
      (((show IsProj fun (z : In) (r : Fin m) => z.1 (i, r) by unfold In; fun_prop).hasCirc (s := 0)).prodMk
        (HasCirc.pi_const (δ := fun _ : Fin m => F2) fun r => one i r)).mono (le_of_eq (by simp))
    exact (HasCirc.pi_const (δ := fun _ : Fin n => (Fin m → Fin k → V u) × V m) row).mono (le_of_eq (by simp))
  -- So its outputs on real and on uniform samples are indistinguishable.
  let Sr := (Fin n × Fin m → Fin k → V u) × (V u → F2) × (Fin n × Fin m → Fin (b + 1))
  have st := Indist.law_prod (Ξ := Fin n → V u → F2) (s := s') (ε := 1 / 4)
    (X := fun p : (Fin n → V u → F2) × Sr => Φ p.1 (p.2.1, fun i => ∑ j, p.2.2.1 (p.2.1 i j) + nz a (p.2.2.2 i)))
    (Y := fun p : (Fin n → V u → F2) × In => Φ p.1 p.2) fun ξ => Pseudorandom.coins_circ h (X := Φ ξ) (circ ξ) hs
  -- On real samples, batch i has the sum of the true key and `ξ i` as its key. These sums are independent.
  have two (f g : V u → F2) : f + g + f = g := by
    funext v; show f v + g v + f v = g v
    generalize f v = x; generalize g v = y; revert x y; decide
  let E : (Fin n → V u → F2) × Sr ≃ (Fin n → ParityCoins u k b m) × (V u → F2) :=
    ⟨fun p => (fun i => (fun r => p.2.1 (i, r), p.2.2.1 + p.1 i, fun r => p.2.2.2 (i, r)), p.2.2.1),
      fun q => (fun i => q.2 + (q.1 i).2.1, fun x => (q.1 x.1).1 x.2, q.2, fun x => (q.1 x.1).2.2 x.2),
      fun p => Prod.ext (funext fun i => by
        show p.2.2.1 + (p.2.2.1 + p.1 i) = p.1 i; rw [add_comm p.2.2.1 (p.2.2.1 + p.1 i)]; exact two _ _) rfl,
      fun q => Prod.ext (funext fun i => Prod.ext rfl (Prod.ext
        (by show q.2 + (q.2 + (q.1 i).2.1) = (q.1 i).2.1; rw [add_comm q.2 (q.2 + (q.1 i).2.1)]; exact two _ _) rfl))
          rfl⟩
  have l1 := law_comp (law_fst_of_bijective E.bijective) fun (κ : Fin n → ParityCoins u k b m) i =>
    hypergraphWithParities a (κ i)
  have e1 : (law fun p : (Fin n → V u → F2) × Sr =>
        Φ p.1 (p.2.1, fun i => ∑ j, p.2.2.1 (p.2.1 i j) + nz a (p.2.2.2 i))) =
      law fun (κ : Fin n → ParityCoins u k b m) i => hypergraphWithParities a (κ i) := by
    refine Eq.trans ?_ l1
    refine law_congr fun p => funext fun i => Prod.ext rfl (funext fun r => ?_)
    show ∑ j, p.2.2.1 (p.2.1 (i, r) j) + nz a (p.2.2.2 (i, r)) + ∑ j, p.1 i (p.2.1 (i, r) j) =
      ∑ j, (p.2.2.1 (p.2.1 (i, r) j) + p.1 i (p.2.1 (i, r) j)) + nz a (p.2.2.2 (i, r))
    rw [sum_add_distrib]; ring
  -- On uniform samples the reduction is a bijection, so its output is uniform.
  have cancel (x y : F2) : x + y + y = x := by revert x y; decide
  have each (ξ : Fin n → V u → F2) : law (Φ ξ) = unif _ := law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun y => ((fun x => (y x.1).1 x.2, fun x => (y x.1).2 x.2 + ∑ j, ξ x.1 ((y x.1).1 x.2 j)) : In),
      fun z => Prod.ext rfl (funext fun x => cancel _ _),
      fun y => funext fun i => Prod.ext rfl (funext fun r => cancel _ _)⟩)
  have e2 : (law fun p : (Fin n → V u → F2) × In => Φ p.1 p.2) = unif _ :=
    law_prod_const (X := fun p : (Fin n → V u → F2) × In => Φ p.1 p.2) each
  rw [e1, e2] at st
  exact st

/-- Lowering the stretch from 1/d to 1/(d + 1) leaves room for 2^(2j+4) batches, if j² ≤ u and u is large. -/
theorem room_for_batches {d u j : ℕ} (d0 : 0 < d) (hu : 16 * (d * (d + 1)) ^ 2 ≤ u) (hj : j ^ 2 ≤ u) :
    2 * j + 4 + u / (d + 1) ≤ u / d := by
  refine (Nat.le_div_iff_mul_le d0).2 ?_
  have a := Nat.div_mul_le_self u (d + 1)
  have b := Nat.lt_mul_div_succ u (show 0 < d + 1 by omega)
  generalize u / (d + 1) = t at *
  -- Otherwise u < d(d + 1)(2j + 4), which contradicts one hypothesis for small j and the other for large j.
  have : (2 * j + 4) * d ≤ t := by
    by_contra! c
    have c1 : (d + 1) * (t + 1) ≤ (d + 1) * ((2 * j + 4) * d) := Nat.mul_le_mul_left _ c
    have c2 : (d + 1) * ((2 * j + 4) * d) = d * (d + 1) * (2 * j + 4) := by ring
    have D1 : 1 ≤ d * (d + 1) := Nat.mul_pos d0 (by omega)
    rw [c2] at c1
    generalize d * (d + 1) = D at *
    have lt : u < D * (2 * j + 4) := by omega
    by_cases x : j ≤ 6 * D
    · have : D * (2 * j + 4) ≤ D * (16 * D) := Nat.mul_le_mul_left _ (by omega)
      have : D * (16 * D) = 16 * D ^ 2 := by ring
      omega
    · have y1 : D * (2 * j + 4) ≤ D * (6 * j) := Nat.mul_le_mul_left _ (by omega)
      have y2 : 6 * D * j ≤ j * j := Nat.mul_le_mul_right _ (by omega)
      have y3 : D * (6 * j) = 6 * D * j := by ring
      rw [sq] at hj
      omega
  have e1 : (2 * j + 4 + t) * d = (2 * j + 4) * d + t * d := by ring
  have e2 : t * (d + 1) = t * d + t := by ring
  omega

/-- The majority vote, the copies of the distinguisher and the changes of key together cost a factor of at most 2^(6u)
in size. -/
theorem amplification_size_le {u k a b m : ℕ} (u8 : 8 ≤ u) (hk : k ≤ u) (hb : b ≤ u)
    (hm : (2 ^ b - 1) * m ≤ 2 ^ u * 2 ^ u) :
    2 ^ b * (b + 2) ^ 2 + (2 ^ b - 1) * (2 ^ a + 1) + (2 ^ b - 1) * (m * (k * (2 ^ u * (u + 2) + 1) + 1)) ≤
      2 ^ (a + 6 * u) := by
  rw [add_comm a]
  have lt : u - 2 < 2 ^ (u - 2) := Nat.lt_two_pow_self
  have e4 : 2 ^ u = 2 ^ (u - 2) * 4 := by rw [show 4 = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
  have uX : u + 2 ≤ 2 ^ u := by omega
  have bX : 2 ^ b ≤ 2 ^ u := Nat.pow_le_pow_right two_pos hb
  have S0 := Nat.two_pow_pos a
  rw [pow_add, mul_comm 6 u, pow_mul, ← mul_assoc]
  -- With X = 2^u and S = 2^a, each of the three terms is a small multiple of X^5 S at most.
  have t1 : 2 ^ b * (b + 2) ^ 2 ≤ 2 ^ u * (2 ^ u) ^ 2 := Nat.mul_le_mul bX (Nat.pow_le_pow_left (by omega) 2)
  have t2 : (2 ^ b - 1) * (2 ^ a + 1) ≤ 2 ^ u * (2 * 2 ^ a) := Nat.mul_le_mul (by omega) (by omega)
  generalize 2 ^ u = X at *
  generalize 2 ^ a = S at *
  have X8 : 10 ≤ X := by omega
  have xx : X ≤ X * X := Nat.le_mul_self X
  have t3 : k * (X * (u + 2) + 1) + 1 ≤ X * (X * X + X * X) + X * (X * X) := by
    have a1 : k * (X * (u + 2) + 1) ≤ X * (X * X + X * X) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul_left _ uX) (by omega))
    have a2 : 1 ≤ X * (X * X) := Nat.mul_pos (by omega) (by omega)
    omega
  have t4 := Nat.mul_le_mul hm t3
  have e5 : X * X * (X * (X * X + X * X) + X * (X * X)) = 3 * X ^ 5 := by ring
  have p1 : X * X ^ 2 ≤ X ^ 5 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : X ≤ X ^ 5 := Nat.le_self_pow (by omega) X
  have p3 : X * (2 * S) ≤ X ^ 5 * (2 * S) := Nat.mul_le_mul_right _ p2
  have p4 : X ^ 5 ≤ X ^ 5 * S := Nat.le_mul_of_pos_right _ S0
  have p5 : 10 * (X ^ 5 * S) ≤ X * (X ^ 5 * S) := Nat.mul_le_mul_right _ X8
  have e6 : X ^ 6 * S = X * (X ^ 5 * S) := by ring
  have e7 : X ^ 5 * (2 * S) = 2 * (X ^ 5 * S) := by ring
  omega

/-- For l = ⌊log u⌋, this says that j = 2(l + 1), which makes 2^-j at most 1/u², has j² ≤ u. -/
theorem sq_twice_succ_le_two_pow {l : ℕ} (h : 10 ≤ l) : (2 * (l + 1)) ^ 2 ≤ 2 ^ l := by
  induction l, h using Nat.le_induction with
  | base => decide
  | succ l h ih => rw [pow_succ 2 l]; nlinarith

/-- Give each batch its own key, and apply `pseudorandom_of_many_copies` with j about 2 log u. -/
theorem sharpSt (cu : FewerSamplesStayPseudorandom) : FewerParitiesLowerAdvantage :=
  ⟨6, fun k d d0 => ⟨16 * (d * (d + 1)) ^ 2 + k + 1024, fun u hu a b i H => by
  -- Choose j with u² ≤ 2^j and j² ≤ u.
  have u0 : u ≠ 0 := by omega
  have l0 : 10 ≤ u.log2 := (Nat.le_log2 u0).2 (by omega)
  have l2 : u < 2 ^ (u.log2 + 1) := Nat.lt_log2_self
  have hj := (sq_twice_succ_le_two_pow l0).trans (Nat.log2_self_le u0)
  have l3 : u ^ 2 ≤ 2 ^ (2 * (u.log2 + 1)) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left l2.le 2
  generalize 2 * (u.log2 + 1) = j at hj l3
  -- The samples are enough for 2^(2j+4) - 1 batches.
  have rm := room_for_batches d0 (by omega) hj
  have dv := Nat.div_le_self u d
  have c1 : (2 ^ (2 * j + 4) - 1) * 2 ^ (u + u / (d + 1)) ≤ 2 ^ (u + u / d) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  have c2 : 2 ^ (u + u / d) ≤ 2 ^ u * 2 ^ u := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hb : 2 * j + 4 ≤ u := ((Nat.le_add_right _ _).trans rm).trans dv
  have dec := cu.1 k (xr k) a b u _ (Fin (2 ^ (2 * j + 4) - 1) × Fin (2 ^ (u + u / (d + 1)))) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; exact c1) H
  -- So one batch has advantage at most 2^-j.
  have sz := amplification_size_le (a := i) (k := k) (b := 2 * j + 4) (m := 2 ^ (u + u / (d + 1))) (by omega)
    (by omega) hb (c1.trans c2)
  have g : Uni (xr k) a b u (Fin (2 ^ (u + u / (d + 1)))) (2 ^ i) (1 / 2 ^ j) :=
    pseudorandom_of_many_copies (j := j) (s := 2 ^ i) (parity_batches_pseudorandom dec sz) le_rfl
  have up : (0 : ℝ) < (u : ℝ) ^ 2 := by
    have : 0 < u := by omega
    positivity
  refine (cu.1 k (xr k) a b u _ (V (u + u / (d + 1))) _ _ (by simp) g).mono le_rfl (one_div_le_one_div_of_le up ?_)
  exact_mod_cast l3⟩⟩

end NoisyParity
