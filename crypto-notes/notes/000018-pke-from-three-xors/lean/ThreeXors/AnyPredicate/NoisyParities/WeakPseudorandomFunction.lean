import ThreeXors.AnyPredicate.NoisyParities.MajorityOverRows
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.AnyPredicate.NoisyParities.WeakFunctionDefinitionsAgree
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! # A shallow weak pseudorandom function from noisy lookups

A pseudorandom table whose entries are sums of products of lookups, up to rare errors (`Cell`), gives a weak
pseudorandom function of small depth (`decSt`). Pointers are written as indicator vectors, so that a lookup is an inner
product, and majority votes correct the errors.

This belongs to step 6 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.Keys Pke.Split Finset NoisyTools NoisyTools.DecP

/-- A sum of products of lookups, as a polynomial in the indicator vectors r of the pointers and in the secret tables
k. -/
def lookupPolynomial {ν R K lo : ℕ} (r : Fin ν → Fin K → V lo → F2) (k : Fin ν → Fin R → Fin K → V lo → F2) : F2 :=
  ∑ i, ∑ t, ∏ a, (0 + ∑ c, r i a c * k i t a c)

/-- A sum of products of at most 2^κ lookups takes κ + 3 layers. -/
theorem hasTower_lookupPolynomial {ν R K lo κ : ℕ} (hK : K ≤ 2 ^ κ) :
    HasTower (fun p : (Fin ν → Fin K → V lo → F2) × (Fin ν → Fin R → Fin K → V lo → F2) => lookupPolynomial p.1 p.2)
      (κ + 3) (ν * R * (K * (2 * 2 ^ lo + 1) + (K + 1) ^ 2) + 1) := by
  -- A product of K bits has a branching program of size K, and so few layers.
  have pr : HasProg (fun y : V K => ∏ a, y a) K :=
    (HasProg.prod_const univ fun a _ => IsAffine.hasProg (IsAffine.apply a)).mono
      (by rw [card_univ, Fintype.card_fin, mul_one])
  have top : HasTower (fun y : Fin ν → Fin R → F2 => ∑ i, ∑ t, y i t) 0 1 := IsAffine.hasTower (by fun_prop)
  -- Apply it to the lookups, each of which is an inner product.
  have all : HasTowers (fun (p : (Fin ν → Fin K → V lo → F2) × (Fin ν → Fin R → Fin K → V lo → F2)) i t =>
      ∏ a, (0 + ∑ c, p.1 i a c * p.2 i t a c)) (κ + 2) (K * (2 * 2 ^ lo + 1) + (K + 1) ^ 2) := by
    rintro ⟨i, t, ⟨⟩⟩
    have r : HasTowers (fun (p : (Fin ν → Fin K → V lo → F2) × (Fin ν → Fin R → Fin K → V lo → F2)) (a : Fin K) =>
        0 + ∑ c, p.1 i a c * p.2 i t a c) 1 (2 * 2 ^ lo + 1) := by
      rintro ⟨a, ⟨⟩⟩
      have := hasTower_affine_add_inner (O := V lo) (IsAffine.const (0 : F2))
        (u := fun c (p : (Fin ν → Fin K → V lo → F2) × (Fin ν → Fin R → Fin K → V lo → F2)) => p.1 i a c)
        (v := fun c p => p.2 i t a c) (fun c => by fun_prop) fun c => by fun_prop
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
      exact this
    have := (HasProg.hasTower pr hK).subst r
    rw [len_fun, len_F2, Fintype.card_fin, mul_one] at this
    exact this.mono (by omega) le_rfl
  -- Add up the products.
  have := top.subst all
  simp only [len_fun, len_F2, Fintype.card_fin, mul_one] at this
  exact this

/-- The table of a `Cell` is hidden given the indicator vectors of its pointers, and differs from `lookupPolynomial` by
sparse noise. -/
theorem exists_table_near_lookupPolynomial {n lo K R ν z s s' c : ℕ} {ε : ℝ} (h : Cell n lo K R ν z s c ε)
    (hs : s' + (2 * s' + 1) * (lo + c) ≤ s) :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (ψ : Ω → V n → Fin ν → Fin K → V lo → F2) (T : Ω → V n → F2)
      (x : Ω → Fin ν → Fin R → Fin K → V lo → F2),
      Hides s' ε ψ T ∧ Thin (1 / 2 ^ z) fun ω a => T ω a + lookupPolynomial (ψ ω a) (x ω) := by
  classical
  obtain ⟨W, _, _, _, Y, _, _, ptr, T, S, circ, -, prf, near⟩ := h
  have e₃ : (law fun q : (W × Y) × (V n → F2) => (q.1.1, q.2)) = unif _ :=
    law_pair_unif ((law_fst fun a : W => a).trans law_id) fun _ => law_id
  have hid : Hides s ε (fun ω : W × Y => ω.1) fun ω => T ω.1 ω.2 := indist_congr prf rfl e₃.symm
  -- Each bit of an indicator vector has a small circuit in the public string.
  have loc : LocalCirc
      (fun (w : W) (x : V n) (i : Fin ν) (a : Fin K) (v : V lo) => if ptr w i x a = v then (1 : F2) else 0) (lo + c) :=
    .pi fun x => .pi fun i => .pi fun a => .pi fun v => localCirc_F2.2 (((hasCirc_eq_const v).comp
      (IsProj.comp_circ (g := fun y : Fin ν → V n → Fin K → V lo => y i x a) (by fun_prop) circ)).mono
        (by rw [len_fun, len_F2, Fintype.card_fin, mul_one]))
  refine ⟨W × Y, inferInstance, inferInstance, _, _, fun ω => S ω.2, hid.pub_local loc hs,
    Thin.mix (e := fun w y x => T w y x + lookupPolynomial (fun i a v => if ptr w i x a = v then (1 : F2) else 0) (S y))
      fun w x => ?_⟩
  -- The inner product with an indicator vector is the lookup, so the errors are those of the table.
  refine (Law.pr_mono _ fun y hy e => ?_).trans (near w x)
  have : lookupPolynomial (fun i a v => if ptr w i x a = v then (1 : F2) else 0) (S y) =
      ∑ i, ∑ t, ∏ a, S y i t a (ptr w i x a) :=
    sum_congr rfl fun i _ => sum_congr rfl fun t _ => prod_congr rfl fun a _ => by simp
  exact zero_ne_one ((LinearBits.add_eq_zero.2 (e.trans this.symm)).symm.trans hy)

/-- If it takes K wrong votes to spoil a majority, and ζK ≥ N + 2, then all 2^N majorities are right with probability
3/4. -/
theorem dc_few {N ζ K : ℕ} (h : N + 2 ≤ ζ * K) : ((2 ^ N : ℕ) : ℝ) * (4 / 2 ^ (ζ + 2) : ℝ) ^ K ≤ 1 / 4 := by
  have e : (4 / 2 ^ (ζ + 2) : ℝ) = 1 / 2 ^ ζ := by
    rw [div_eq_div_iff (by positivity) (by positivity), pow_add]; norm_num [mul_comm]
  have := mul_err_le (c := ((2 ^ N : ℕ) : ℝ)) (x := N) (L := 2) (L' := ζ * K) (by push_cast; exact le_rfl) h
  rw [err_eq, err_eq] at this
  rw [e, one_div_pow, ← pow_mul]
  exact this.trans (by norm_num)

/-- The width of the whole function, and the lengths of its key and input, are at most Z^9. There are Z majorities of m
votes, each vote has size X, and M bounds the width of one majority. -/
theorem all_votes_size_le {Z m M X : ℕ} (four : 4 ≤ Z) (hm : m ≤ Z) (hM : M ≤ Z) (hX : X ≤ 17 * (Z * Z * (Z * Z))) :
    Z * m * X + (Z * M + 1) ≤ Z ^ 9 := by
  have p : 0 < Z * Z := Nat.mul_pos (by omega) (by omega)
  have h₁ : Z * m * X ≤ Z * Z * (17 * (Z * Z * (Z * Z))) := Nat.mul_le_mul (Nat.mul_le_mul_left Z hm) hX
  have h₂ : Z * M ≤ Z * Z := Nat.mul_le_mul_left Z hM
  have h₃ : Z * Z ≤ Z * Z * (Z * Z * (Z * Z)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos p p)
  have h₄ : 4 ^ 3 * (Z * Z * (Z * Z * (Z * Z))) ≤ Z ^ 3 * (Z * Z * (Z * Z * (Z * Z))) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left four 3)
  have h₅ : Z ^ 9 = Z ^ 3 * (Z * Z * (Z * Z * (Z * Z))) := by ring
  rw [mul_left_comm (Z * Z) 17] at h₁
  omega

/-- The width of the layers for one vote, and the length of its part of the input, are at most 17 Z^4. -/
theorem one_vote_size_le {Z ν R K B : ℕ} (four : 4 ≤ Z) (a : ν ≤ Z) (b : R ≤ Z) (c : K ≤ Z) (d : B ≤ Z) :
    2 * (ν * R * (K * (2 * B + 1) + (K + 1) ^ 2) + 1) + 1 ≤ 17 * (Z * Z * (Z * Z)) ∧
    ν * (K * B) + ν * (R * (K * B)) + 1 ≤ 17 * (Z * Z * (Z * Z)) := by
  have p : 0 < Z * Z := Nat.mul_pos (by omega) (by omega)
  have q := Nat.mul_pos p p
  have h₁ : ν * R * (K * (2 * B + 1) + (K + 1) ^ 2) ≤ Z * Z * (Z * (3 * Z) + (2 * Z) ^ 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul a b)
      (Nat.add_le_add (Nat.mul_le_mul c (by omega)) (Nat.pow_le_pow_left (by omega) 2))
  have h₂ : Z * Z * (Z * (3 * Z) + (2 * Z) ^ 2) = 7 * (Z * Z * (Z * Z)) := by ring
  have h₃ : ν * (K * B) ≤ Z * Z * (Z * Z) :=
    Nat.mul_le_mul (a.trans (Nat.le_mul_of_pos_left _ (by omega))) (Nat.mul_le_mul c d)
  have h₄ : ν * R * (K * B) ≤ Z * Z * (Z * Z) := Nat.mul_le_mul (Nat.mul_le_mul a b) (Nat.mul_le_mul c d)
  rw [mul_assoc ν R (K * B)] at h₄
  omega

/-- Add up 2^σ majorities, each of 2^(α + 1) - 1 votes. For that number of votes, the majority is the elementary
symmetric polynomial of degree 2^α. -/
theorem decSt : DecSt := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  refine ⟨120, fun n lo K κ ρ q ζ α σ γ L L' hK votes l1 k1 r1 q1 a1 ht hL cell => HasShallowWeakPrf.hasWeakPrf ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, J + 1 = 2 ^ α := ⟨_, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  rw [pow_succ] at a1
  -- The table is hidden, and close to the polynomial.
  have lt := Nat.lt_two_pow_self (n := σ)
  have loc : lo + 2 ^ γ ≤ 2 ^ (γ + σ + 1) := by
    have a := pow (show γ ≤ γ + σ by omega)
    have b := pow (show σ ≤ γ + σ by omega)
    rw [pow_succ]; omega
  obtain ⟨Ω₀, _, _, ψ, T, x, hid, thin⟩ :=
    exists_table_near_lookupPolynomial cell (local_map_size_le (L := L) loc (by omega))
  -- One majority of 2J + 1 votes is usually right everywhere, so the sum of 2^σ majorities is pseudorandom.
  have few : Fintype.card (V (4 * n + 3)) * (4 / 2 ^ (ζ + 2) : ℝ) ^ (J + 1) ≤ 1 / 4 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact dc_few (by rw [hJ]; exact votes)
  obtain ⟨Ω, _, _, P, shift, sec⟩ := sumOfMajorities_pseudorandom hid thin few (2 ^ σ)
  -- Count the layers. Their width, the key and the input all have size at most 2^(9σ).
  have tower := hasTower_sumOfMajorities (H := Fin (2 ^ σ)) (L := Fin (2 * J + 1)) (a := α)
    (hasTower_lookupPolynomial (ν := 2 ^ q) (R := 2 ^ ρ) (lo := lo) hK)
    (Nat.le_add_left ..) fun x => by rw [Obf.majority_eq_esymm ⟨_, hJ⟩, hJ]
  rw [Fintype.card_fin, Fintype.card_fin] at tower
  have four : 4 ≤ 2 ^ σ := pow (show 2 ≤ σ by omega)
  obtain ⟨s₁, s₂⟩ := one_vote_size_le four (pow q1) (pow r1) (hK.trans (pow k1)) (pow l1)
  have w₁ := all_votes_size_le (m := 2 * J + 1) four (by omega) (pow (show 2 * J + 1 ≤ σ by omega)) s₁
  have w₂ := all_votes_size_le (m := 2 * J + 1) four (by omega) (pow (show 2 * J + 1 ≤ σ by omega)) s₂
  rw [← pow_mul] at w₁ w₂
  -- The advantage is at most 2^-L.
  have error : 4 * ((2 * J + 1 : ℕ) : ℝ) * (1 / 2 ^ L') + 1 / 2 ^ 2 ^ σ ≤ err L := by
    have c : 4 * (2 * J + 1) ≤ 2 ^ (σ + 2) := by rw [pow_add]; omega
    have a := mul_err_le (c := 4 * ((2 * J + 1 : ℕ) : ℝ)) (x := σ + 2) (L := L + 1) (L' := L') (by exact_mod_cast c)
      (by omega)
    have b := err_le ht
    rw [err_eq (2 ^ σ)] at b
    rw [err_eq L'] at a
    rw [← err_add_err L]
    exact add_le_add a b
  -- Write the keys and inputs as strings, and round the bounds up.
  have deep : (2 * (σ * 9) + 4) * (κ + 3 + α + 3) ≤ 120 * (κ + α + 1) * σ :=
    (Nat.mul_le_mul (show _ ≤ 20 * σ by omega) (show _ ≤ 6 * (κ + α + 1) by omega)).trans (le_of_eq (by ring))
  have main : NoisyTools.HasShallowWeakPrf n (120 * (κ + α + 1) * σ) (κ + 3 + α + 3) L := by
    refine hasShallowWeakPrf_of_spaces (s := σ * 9) (le_trans ?_ w₂) (le_trans ?_ w₂) (tower.mono le_rfl w₁)
      (le_trans (le_of_eq (mul_comm _ _)) (Nat.mul_le_mul_right σ (by omega))) deep shift (sec.mono le_rfl error)
    · simp only [len_fun, len_F2, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_one, mul_assoc]
      exact le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    · simp only [len_fun, len_prod, len_F2, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_one, mul_assoc]
      exact Nat.le_add_right ..
  obtain ⟨k, p, f, a, b, c, d⟩ := main
  exact ⟨k, p, f, a, b, c.mono (by omega) le_rfl, d⟩

end NoisyParity
