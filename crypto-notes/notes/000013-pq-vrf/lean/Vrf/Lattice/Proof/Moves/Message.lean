import Vrf.Lattice.Proof.Moves.Fan
import Vrf.Lattice.Proof.Bytes.Pack
/-! # Lemma 4 -/
namespace Vrf.Lattice.Moves
open Finset

/-- A cell of W in Z/Q, where W divides Q or is at least Q, keeps a residue that moves by δ with room to spare. -/
theorem cell_eq {Q W x x' δ : ℤ} (hQ : 0 < Q) (hW : W ∣ Q ∨ Q ≤ W) (h : x' ≡ x + δ [ZMOD Q])
    (h1 : 0 ≤ x' % Q % W - δ) (h2 : x' % Q % W - δ < W) : x' % Q - x' % Q % W = x % Q - x % Q % W := by
  have l := Int.emod_nonneg x' hQ.ne'; have u := Int.emod_lt_of_pos x' hQ
  rcases hW with ⟨t, rfl⟩ | hW
  · have := quotient_gain (Δ := W) (p := t) (η := 0) (by rw [mul_comm]) (by simpa using h) h1 h2
      (by simpa using Int.ediv_nonneg l (by omega)) (by simpa using Int.ediv_lt_of_lt_mul (by omega) (by rwa [mul_comm t]))
    rw [Int.emod_def (x' % _), Int.emod_def (x % _), this]; ring
  · rw [Int.emod_eq_of_lt l (by omega), Int.emod_eq_of_lt (Int.emod_nonneg x hQ.ne') ((Int.emod_lt_of_pos x hQ).trans_le hW)]; ring

variable {P : Params} (hP : P.Sized)
include hP
theorem places_mul (n : ℕ) : P.m * P.places n = 8 * n := Nat.mul_div_cancel' (hP.value.2.1.mul_right n)
theorem prefixClaim_length (w : Fin P.m → ℤ) (n : ℕ) : (prefixClaim P w n).length = n := by
  rw [prefixClaim, pack_length, List.length_ofFn, places_mul hP, Nat.mul_div_cancel_left _ (by norm_num)]
theorem places_lt {n : ℕ} (hn : n ≤ P.longest) : P.places n < P.logQ :=
  (Nat.div_le_div_right (Nat.mul_le_mul_left 8 hn)).trans_lt hP.value.2.2.2.2.1
theorem unit_eq {n : ℕ} (hn : n ≤ P.longest) : P.unit n = 2 ^ (P.logQ - P.places n) :=
  Nat.pow_div (places_lt hP hn).le (by norm_num)
/-- v = ⌊w/U⌋·U + U/2. -/
theorem centres_prefixClaim {w : Fin P.m → ℤ} (hw : ∀ i, 0 ≤ w i ∧ w i < P.Q) {n : ℕ} (hn : n ≤ P.longest) (i : Fin P.m) :
    centres P (prefixClaim P w n) i = w i / P.unit n * P.unit n + P.unit n / 2 := by
  have hU : (0 : ℤ) < P.unit n := by rw [unit_eq hP hn]; positivity
  have e : (P.Q : ℤ) = (2 ^ P.places n : ℕ) * P.unit n := by
    rw [unit_eq hP hn, ← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' (places_lt hP hn).le, Params.Q]
  rw [centres, prefixClaim_length hP, prefixClaim, unpack_pack (by rw [List.length_ofFn, places_mul hP]; exact Dvd.intro _ rfl) fun x hx => ?_,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · push_cast; rw [Int.toNat_of_nonneg (Int.ediv_nonneg (hw i).1 hU.le)]
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' ..).1 hx
    exact (Int.toNat_lt (Int.ediv_nonneg (hw j).1 hU.le)).2 (Int.ediv_lt_of_lt_mul hU (e ▸ (hw j).2))
/-- |w - v| ≤ U/2. -/
theorem abs_sub_centres {w : Fin P.m → ℤ} (hw : ∀ i, 0 ≤ w i ∧ w i < P.Q) {n : ℕ} (hn : n ≤ P.longest) (i : Fin P.m) :
    |w i - centres P (prefixClaim P w n) i| ≤ P.unit n / 2 := by
  have hU : (0 : ℤ) < P.unit n := by rw [unit_eq hP hn]; positivity
  have e : (2 : ℤ) ∣ P.unit n := by
    rw [unit_eq hP hn]; push_cast; exact dvd_pow_self _ (by have := places_lt hP hn; omega)
  have := Int.ediv_mul_add_emod (w i) (P.unit n)
  have := Int.emod_nonneg (w i) hU.ne'; have := Int.emod_lt_of_pos (w i) hU
  rw [centres_prefixClaim hP hw hn, abs_le]; omega
omit hP
theorem dot_range (b z : Vec P.n6) (i : Fin P.m) : 0 ≤ dot P b z i ∧ dot P b z i < P.Q :=
  have : (0 : ℤ) < P.Q := by simp [Params.Q]
  ⟨Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩
theorem dot_add (b z k : Vec P.n6) (g : ℤ) (i : Fin P.m) : dot P b (z + g • k) i ≡ dot P b z i + g * dot P b k i [ZMOD P.Q] := by
  have : ∑ l, b l * (z + g • k) l = ∑ l, b l * z l + g • ∑ l, b l * k l := by simp [mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  rw [dot, this, at'_add, at'_smul]
  exact (Int.mod_modEq ..).trans ((Int.mod_modEq ..).symm.add ((Int.mod_modEq ..).symm.mul_left _))
theorem step_cases {c g : ℤ} (hc : Even c) (hg : |g| ≤ 1) : g = 0 ∨ (c + g) % 2 = 1 ∧ (g = 1 ∨ g = -1) := by
  rw [Int.even_iff] at hc; rw [abs_le] at hg; omega

include hP
/-- φ_j gains γ[j]·e_7 and stays in its cell. -/
theorem bind_cell (A7 : Mat 1 P.bind P.n6) {S : Secrets P} (he : ∀ a, Ternary (S.e7 a)) {c g : ℤ} (hc : Even c) (hg : |g| ≤ 1) (z : Vec P.n6)
    (G : ∀ i k, Keeps (bindPhase (.make A7 S) (c + g) (z + g • S.k) i k % P.Δ) ((c + g) % 2) P.Δ) (i k) :
    bindPhase (.make A7 S) (c + g) (z + g • S.k) i k / P.Δ = bindPhase (.make A7 S) c z i k / P.Δ := by
  rcases step_cases hc hg with rfl | ⟨h1, h2⟩
  · rw [add_zero, zero_smul, add_zero]
  have m := phase_gain P.q A7 0 S.e7 S.k z c g 0 i k
  rw [show (fun l => (g : R) * S.k l) = g • S.k from funext fun l => (zsmul_eq_mul ..).symm, ← Int.cast_add, intCast_mul_apply,
    intCast_mul_apply, show (0 : Blocks 1 P.bind) 0 i k = 0 from rfl, mul_zero, ← mul_zero (P.Δ : ℤ)] at m
  have b := abs_le.1 (he 0 i k)
  obtain ⟨k1, k2⟩ := G i k
  have hq : (P.q : ℤ) = P.p * P.Δ + 1 := by exact_mod_cast hP.prime.1
  have hΔ : (0 : ℤ) < P.Δ := by simp [Params.Δ]
  have l : 0 ≤ bindPhase (.make A7 S) (c + g) (z + g • S.k) i k := Int.emod_nonneg _ (by rw [hq]; positivity)
  have u : bindPhase (.make A7 S) (c + g) (z + g • S.k) i k < P.q := Int.emod_lt_of_pos _ (by rw [hq]; positivity)
  have u' : bindPhase (.make A7 S) (c + g) (z + g • S.k) i k < P.p * P.Δ :=
    lt_of_le_of_ne (by omega) fun e => by rw [e, Int.mul_emod_left] at k1; omega
  have := quotient_gain (p := P.p) (by omega) m (by rcases h2 with rfl | rfl <;> linarith!) (by rcases h2 with rfl | rfl <;> linarith!)
    (by linarith! [Int.ediv_nonneg l hΔ.le]) (by linarith! [Int.ediv_lt_of_lt_mul hΔ u'])
  exact this.trans (add_zero _)
/-- ψ_j gains γ[j]·(w - v) and stays in its cell. -/
theorem value_cell (b k z : Vec P.n6) {n : ℕ} (hn : n ≤ P.longest) {c g : ℤ} (hc : Even c) (hg : |g| ≤ 1) (i : Fin P.m) :
    let claim := prefixClaim P (dot P b k) n; let U : ℤ := P.unit claim.length
    let ψ := valuePhase b claim c z i; let ψ' := valuePhase b claim (c + g) (z + g • k) i
    Keeps (ψ' % (P.G * U)) ((c + g) % 2 * (U / 2)) (P.G * U) → ψ' - ψ' % (P.G * U) = ψ - ψ % (P.G * U) := by
  intro claim U ψ ψ' ⟨k1, k2⟩
  rcases step_cases hc hg with rfl | ⟨h1, h2⟩
  · simp only [ψ, ψ', add_zero, zero_smul]
  have b1 := abs_le.1 (abs_sub_centres hP (dot_range b k) hn i)
  have hU : U = P.unit n := by simp only [U, claim, prefixClaim_length hP]
  rw [h1, one_mul] at k1 k2
  rw [← hU] at b1
  refine cell_eq (δ := g * (dot P b k i - centres P claim i)) (by simp [Params.Q]) ?_ ?_ (by rcases h2 with rfl | rfl <;> linarith!)
    (by rcases h2 with rfl | rfl <;> linarith!)
  · rw [hU, unit_eq hP hn, Params.G, Params.Q, ← Nat.cast_mul, ← pow_add]
    exact (le_total _ _).imp (fun h => Int.natCast_dvd_natCast.2 (pow_dvd_pow _ h)) fun h => Nat.cast_le.2 (Nat.pow_le_pow_right (by norm_num) h)
  · convert (dot_add b z k g i).sub_right ((c + g) * centres P claim i) using 1; ring
omit hP

theorem flatMap_list_congr {n : ℕ} {α : Type} {f : ℤ → List α} {v v' : Vec n} (h : ∀ i k, f (v i k) = f (v' i k)) :
    v.list.flatMap f = v'.list.flatMap f := by
  have e (i) : (List.ofFn (v i)).map f = (List.ofFn (v' i)).map f :=
    List.map_ofFn.trans ((congrArg List.ofFn (funext (h i))).trans List.map_ofFn.symm)
  simp only [Vec.list, List.flatMap_def, List.map_flatten, List.map_ofFn, Function.comp_def, e]

theorem sameMessage : SameMessage := by
  intro P A A7 S γ y b n hP ⟨_, _, t2, t3, t4, t5, t6, _, _, e3, e4, e5, e6, e7⟩ hγ _ hn K K7 claim _ ⟨g3, g4, g5, g6, g7⟩
  have hc (k) : |low γ k| ≤ 1 ∧ (low γ k ≠ 0 ↔ (low y.1 + low γ) k % 2 = 1) := by
    rw [Digest.Poly.add_apply, low_apply, low_apply]; split_ifs with h
    · have := hγ ⟨k, h⟩; rw [Int.even_iff, abs_le] at this; rw [abs_le]; omega
    · simp
  have h2 := stretchMoves P A S γ y hP
  rw [moved_c, low_add] at g3 g4 g5 g6
  have h3 := fanMoves _ _ _ 1 4 _ _ A.A3 S.e3 S.s3 S.s2 _ _ (fun _ => y.stretch K) _ hP.prime.1 (by decide) t3 e3 hc
    (fun j hj => by rw [Nat.lt_one_iff.1 hj, strided_one]; exact h2) g3
  have h4 := fanMoves _ _ _ 4 4 _ _ A.A4 S.e4 S.s4 S.s3 _ _ _ _ hP.prime.1 (by decide) t4 e4 hc h3 g4
  have h5 := fanMoves _ _ _ 16 4 _ _ A.A5 S.e5 S.s5 S.s4 _ _ _ _ hP.prime.1 (by decide) t5 e5 hc h4 g5
  have h6 := fanMoves _ _ _ 64 _ _ _ A.A6 S.e6 S.k S.s5 _ _ _ _ hP.prime.1 hP.r6_dvd t6 e6 hc h5 g6
  have hT : P.T ≤ P.r6 * 64 := mul_comm 64 _ ▸ hP.tests.2.1
  have H (j : Fin P.T) : (moved S γ y).expand K j = y.expand K j + γ j • S.k := by
    have := h6 j (j.2.trans_le hT)
    rw [strided_low hT hP.T_le, show (fun l => (γ j : R) * S.k l) = γ j • S.k from funext fun l => (zsmul_eq_mul ..).symm] at this
    rw [State.expand, moved_c, low_add]; exact this
  refine ⟨H, ?_⟩
  have g (j) := g7 j
  simp only [show ∀ j, fan K (low (moved S γ y).1) ((moved S γ y).stretch K) j = (moved S γ y).expand K j from fun _ => rfl, H] at g
  simp only [moved_c, Pi.add_apply] at g
  have e1 : bindCells K7 (moved S γ y).1 ((moved S γ y).expand K) = bindCells K7 y.1 (y.expand K) :=
    congrArg List.flatten (congrArg List.ofFn (funext fun j => by
      rw [H, moved_c, Pi.add_apply]
      exact flatMap_list_congr fun i k => by rw [bind_cell hP A7 e7 (hγ j).1 (hγ j).2 _ (g j).1]))
  have e2 : valueCells b claim (moved S γ y).1 ((moved S γ y).expand K) = valueCells b claim y.1 (y.expand K) :=
    congrArg List.flatten (congrArg List.ofFn (funext fun j => by
      rw [H, moved_c, Pi.add_apply, List.flatMap_def, List.flatMap_def, List.map_ofFn, List.map_ofFn]
      exact congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg (fun x : ℤ => toLE _ x.toNat)
        (value_cell hP b S.k _ hn (hγ j).1 (hγ j).2 i ((g j).2 i))))))
  rw [State.message, State.message, firstMessage, firstMessage, e1, e2]
end Vrf.Lattice.Moves
