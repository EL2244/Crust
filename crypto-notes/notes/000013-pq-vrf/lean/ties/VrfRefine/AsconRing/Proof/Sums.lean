import Vrf.Ring.Statement.Code
/-! # Sums over wires, constraints and places, in the order of the code -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Finset Vrf.Ring Vrf.Ring.Code Vrf.Math Vrf.Ascon
variable {K : Type} [CommRing K]

/-! ## Wires -/
/-- Where vector k of the selector begins, its length, and the number of places that the vectors before it span. -/
def offset (k : ℕ) : ℕ := if k ≤ 2 then 2 * k else k + 2
def radix (k : ℕ) : ℕ := if k < 2 then 3 else 2
def span : ℕ → ℕ | 0 => 1 | k + 1 => span k * radix k
theorem radix_eq : ∀ a : Fin 9, c10 a + 1 = radix a := by decide
theorem wire_s (p : Σ a, Fin (c10 a)) : wire (.s p) = 1184 + (offset p.1 + p.2) := by revert p; decide
theorem sel_lt : ∀ p : Σ a, Fin (c10 a), offset p.1 + p.2 < 11 := by decide
theorem sel_inj : ∀ p q : Σ a, Fin (c10 a), offset p.1 + p.2 = offset q.1 + q.2 → p = q := by decide
theorem sel_onto : ∀ n < 11, ∃ p : Σ a, Fin (c10 a), offset p.1 + p.2 = n := by decide
theorem wire_lt (w : Wire c10) : wire w < 1195 := by
  rcases w with j | j | j | j | ⟨g, i, j⟩ | p
  case s => have := sel_lt p; rw [wire_s]; omega
  case k3 => simp only [wire]; omega
  all_goals have := j.val_lt; simp only [wire]; omega
theorem wire_inj : Function.Injective wire := by
  have inj := ZMod.val_injective 64
  rintro (j | j | j | j | ⟨g, i, j⟩ | j) (j' | j' | j' | j' | ⟨g', i', j'⟩ | j') h <;>
    (try rw [wire_s j] at h) <;> (try rw [wire_s j'] at h) <;> (try simp only [wire] at h) <;>
    (try have := ZMod.val_lt j) <;> (try have := ZMod.val_lt j') <;> (try omega)
  · rw [inj h]
  · rw [inj (show j.val = j'.val by omega)]
  · rw [show j = j' by omega]
  · rw [inj (show j.val = j'.val by omega)]
  · rw [inj (show j.val = j'.val by omega), show g = g' by omega, show i = i' by omega]
  · rw [sel_inj j j' (by omega)]
theorem wire_onto {n : ℕ} (h : n < 1195) : ∃ w, wire w = n := by
  by_cases n < 64
  · exact ⟨.k1 n, by simp only [wire, ZMod.val_natCast]; omega⟩
  by_cases n < 128
  · exact ⟨.k2 n, by simp only [wire, ZMod.val_natCast]; omega⟩
  by_cases n < 160
  · exact ⟨.k3 ⟨n - 128, by omega⟩, by simp only [wire]; omega⟩
  by_cases n < 224
  · exact ⟨.z (n - 160 : ℕ), by simp only [wire, ZMod.val_natCast]; omega⟩
  by_cases n < 1184
  · exact ⟨.state ⟨(n - 224) / 320, by omega⟩ ⟨(n - 224) % 320 / 64, by omega⟩ (n - 224 : ℕ),
      by simp only [wire, ZMod.val_natCast]; omega⟩
  · obtain ⟨p, hp⟩ := sel_onto (n - 1184) (by omega)
    exact ⟨.s p, by rw [wire_s]; omega⟩
theorem sum_wire (f : ℕ → K) : ∑ w, f (wire w) = ∑ n ∈ range 1195, f n :=
  sum_bij (fun w _ => wire w) (fun w _ => mem_range.2 (wire_lt w)) (fun _ _ _ _ h => wire_inj h)
    (fun _ h => (wire_onto (mem_range.1 h)).imp fun _ e => ⟨mem_univ _, e⟩) fun _ _ => rfl

/-! ## Constraints -/
theorem sum_check {c : Fin 9 → ℕ} (f : Check c → K) : ∑ n, f n = ∑ j, f (.product j) + ∑ g, ∑ i, ∑ j, f (.gap g i j) +
    ∑ p, f (.oneHot p) + ∑ r, f (.key r) := by
  let e : ((ZMod 64 ⊕ Fin 4 × Fin 5 × ZMod 64) ⊕ Σ a, Fin (c a - 1)) ⊕ Fin 3 ≃ Check c :=
    { toFun := Sum.elim (Sum.elim (Sum.elim .product fun q => .gap q.1 q.2.1 q.2.2) .oneHot) .key
      invFun := fun | .product j => .inl (.inl (.inl j)) | .gap g i j => .inl (.inl (.inr (g, i, j)))
                    | .oneHot p => .inl (.inr p) | .key r => .inr r
      left_inv := by rintro (((_ | _) | _) | _) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]; rfl
theorem sum_oneHot (v p : ℕ → K) : ∑ q, v (check (.inl (.oneHot q))) * oneHot (Wires.read fun w => p (wire w)).s q =
    v 1344 * (p 1185 * p 1184) + v 1345 * (p 1187 * p 1186) := by
  rw [show (univ : Finset (Σ a, Fin (c10 a - 1))) = {⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩} by decide, sum_pair (by decide)]
  unfold oneHot
  rw [show (univ.filter fun j : Fin (c10 0) => j.val ≤ 0) = {⟨0, by decide⟩} by decide,
    show (univ.filter fun j : Fin (c10 1) => j.val ≤ 0) = {⟨0, by decide⟩} by decide, sum_singleton, sum_singleton]
  rfl
theorem sum_pack (v : ℕ → K) (β : Fin 128 → K) (s : State K) : ∑ r : Fin 3, v r * pack β s r = ∑ i : Fin 5, ∑ j : ZMod 64,
    v ((64 * i.val + j.val) / 128) * β ⟨(64 * i.val + j.val) % 128, Nat.mod_lt _ (by decide)⟩ * s i j := by
  simp only [pack, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  have := j.val_lt
  rw [sum_eq_single ⟨(64 * i.val + j.val) / 128, by omega⟩ (fun r _ h => by rw [if_neg fun e => h (Fin.ext e.symm), mul_zero])
    (by simp), if_pos rfl, mul_assoc]
theorem sum_lookUp {t : ℕ} {c : Fin t → ℕ} (v : Fin 3 → K) (T : Digits c → Fin 3 → K) (s : Sel c K) :
    ∑ r, v r * lookUp (T · r) s = lookUp (fun i => ∑ r, T i r * v r) s := by
  simp only [lookUp, mul_sum, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
/-- The weighted sum of all constraints, in the pieces that the code adds up. -/
theorem sum_constraint [Algebra (ZMod 2) K] (v p : ℕ → K) (β : Fin 128 → K) (u : Public c10 (ZMod 2)) :
    let w : Wires c10 K := .read fun w => p (wire w); let u' := u.map (algebraMap _ K)
    let weigh := fun (a : ℕ) (s : State K) => ∑ i : Fin 5, ∑ j : ZMod 64, v (a + 64 * i.val + j.val) * s i j
    ∑ k, v (check k) * constraint β u k (fun w => p (wire w)) = ∑ j : ZMod 64, v j.val * (w.z + w.k.k1 * w.k.k2) j +
      weigh 64 (gap 1 3 2 (afterFirst u'.hIn w.k w.z) w.in6) + weigh 384 (gap 6 3 2 w.in6 (beforeLast u'.v w.k w.z)) +
      weigh 704 (gap 1 3 2 (afterFirst u'.hKey w.k w.z) w.key6) + weigh 1024 (gap 6 3 2 w.key6 w.key11) +
      (v 1344 * (p 1185 * p 1184) + v 1345 * (p 1187 * p 1186)) +
      ∑ i : Fin 5, ∑ j : ZMod 64, v (1346 + (64 * i.val + j.val) / 128) *
        β ⟨(64 * i.val + j.val) % 128, Nat.mod_lt _ (by decide)⟩ * (chiFwd 11 1 w.key11 + w.k.out) i j +
      lookUp (fun i => ∑ r : Fin 3, pack β (u'.table i) r * v (1346 + r)) w.s +
      ∑ n ∈ range 1195, v (1349 + n) * (p n * p n + p n) := by
  intro w u' weigh
  rw [Fintype.sum_sum_type, sum_check, Fin.sum_univ_four, ← sum_oneHot, ← sum_wire, ← sum_pack fun r => v (1346 + r),
    ← sum_lookUp (fun r => v (1346 + r)) fun i => pack β (u'.table i), add_assoc _ _ (∑ r : Fin 3, v (1346 + r) * lookUp _ _),
    ← sum_add_distrib (ι := Fin 3)]
  simp only [← mul_add, ← add_assoc]
  rfl

/-! ## The table -/
theorem sum_blocks (f : ℕ → K) (a b : ℕ) : ∑ q ∈ range (a * b), f q = ∑ d ∈ range b, ∑ q ∈ range a, f (a * d + q) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
theorem radix_pos (k) : 0 < radix k := by unfold radix; split <;> omega
theorem span_succ (k) : span (k + 1) = span k * radix k := rfl
theorem span_pos : ∀ k, 0 < span k | 0 => one_pos | k + 1 => mul_pos (span_pos k) (radix_pos k)
theorem span_dvd {a k} (h : a ≤ k) : span a ∣ span k := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.mul_right _
/-- Digit a of the place q. -/
def digit (q a : ℕ) : ℕ := q / span a % radix a
theorem digits_val (q) (a : Fin 9) : (finPiFinEquiv (n := fun a => c10 a + 1).symm q a).val = digit q a := by
  show q.val / _ % _ = _
  rw [digit, ← radix_eq]; congr 2; revert a; decide
/-- The table f after k vectors, where V a d is entry d of vector a. -/
def level (V : ℕ → ℕ → K) (f : ℕ → K) : ℕ → ℕ → K
  | 0 => f
  | k + 1 => fun m => ∑ d ∈ range (radix k), V k d * level V f k (radix k * m + d)
theorem level_eq (V : ℕ → ℕ → K) (f : ℕ → K) (k m : ℕ) :
    level V f k m = ∑ q ∈ range (span k), f (span k * m + q) * ∏ a ∈ range k, V a (digit q a) := by
  induction k generalizing m with
  | zero => simp [level, span]
  | succ k ih =>
    simp only [level, ih, span_succ, sum_blocks, mul_sum, prod_range_succ]
    refine sum_congr rfl fun d hd => sum_congr rfl fun q hq => ?_
    rw [mem_range] at hd hq
    have e : digit (span k * d + q) k = d := by
      rw [digit, Nat.mul_add_div (span_pos k), Nat.div_eq_of_lt hq, add_zero, Nat.mod_eq_of_lt hd]
    have e' : ∀ a ∈ range k, V a (digit (span k * d + q) a) = V a (digit q a) := fun a ha => by
      obtain ⟨x, hx⟩ : span (a + 1) ∣ span k := span_dvd (mem_range.1 ha)
      rw [digit, hx, span_succ, mul_assoc, mul_assoc, Nat.mul_add_div (span_pos a), Nat.mul_add_mod, digit]
    rw [e, prod_congr rfl e', show span k * radix k * m + (span k * d + q) = span k * (radix k * m + d) + q by ring]; ring
/-- Entry d of vector a, from the committed entries p. -/
def entry (p : ℕ → K) (a d : ℕ) : K := if d < radix a - 1 then p (offset a + d) else 1 + ∑ i ∈ range (radix a - 1), p (offset a + i)
theorem lookUp_eq (p f : ℕ → K) :
    lookUp (c := c10) (fun i => f (finPiFinEquiv i)) (fun a j => p (offset a + j)) = level (entry p) f 9 0 := by
  rw [level_eq, lookUp, ← finPiFinEquiv.symm.sum_comp, show span 9 = ∏ a, (c10 a + 1) by decide, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun q _ => ?_
  rw [Equiv.apply_symm_apply, mul_zero, zero_add, ← Fin.prod_univ_eq_prod_range]
  refine congrArg _ (prod_congr rfl fun a _ => ?_)
  rw [← digits_val, entry, ← radix_eq, Nat.add_sub_cancel]
  generalize finPiFinEquiv.symm q a = d
  refine Fin.lastCases ?_ (fun d => ?_) d
  · rw [full, Fin.snoc_last, if_neg (by simp), Fin.sum_univ_eq_sum_range fun i => p (offset a + i)]
  · rw [full, Fin.snoc_castSucc, if_pos (by simp)]; rfl

/-! ## Words as elements -/
theorem ofWord_sum {w : ℕ} (h : w < 2 ^ 128) :
    (Gf.ofWord w : Gf 128) = ∑ n ∈ range 128, Gf.ofWord (2 ^ n) * algebraMap (ZMod 2) _ (bit w n) := by
  rw [← Gf.ev_poly, (poly w).as_sum_range' 128 (by
    by_cases e : poly w = 0
    · simp [e]
    · exact (Polynomial.natDegree_lt_iff_degree_lt e).2 (degree_poly_lt h)), map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← Gf.ev_poly, poly_two_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, coeff_poly, mul_comm]
  congr 1; exact Polynomial.aeval_C ..
end VrfRefine.AsconRing
