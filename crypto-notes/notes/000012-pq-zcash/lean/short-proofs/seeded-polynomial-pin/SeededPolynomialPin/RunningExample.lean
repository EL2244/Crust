import Mathlib
import SeededPolynomialPin.OpeningComplete
import SeededPolynomialPin.SharpOpeningSoundness
import SeededPolynomialPin.ZetaGenerationTests
/-! The hypotheses of opening_sound_sharp at the running example, with the pad rule of step 4. -/
open Polynomial Finset EvaluationGadget
namespace OneTreeOpening

section
variable {F : Type} [Field F]
open Classical in
/-- Λ_i, on the first 2R - 1 nodes -/
noncomputable def Lam (ν : ℕ → F) (R i : ℕ) : F[X] := Lagrange.basis (range (2 * R - 1)) ν i

open Classical in
/-- l ← Λ_0 l + ∑ κ_i 1_(d_i), read at column d; col i is the column of message i -/
noncomputable def padRule (ν : ℕ → F) (R : ℕ) (col : ℕ → ℕ) (l : ℕ → F) (d : ℕ) : F[X] :=
  C (l d) * Lam ν R 0 + ∑ i ∈ Ico 1 (2 * R - 1),
    C (if d = col i then 1 else 0) * (Lam ν R i - if i < R then Lam ν R 0 else 0)

theorem padRule_ok {ν : ℕ → F} {R : ℕ} (hR : 1 ≤ R) (hν : Set.InjOn ν (range (2 * R - 1))) (col l d) :
    (padRule ν R col l d).natDegree ≤ 2 * (R - 1) ∧ ∑ i : Fin R, (padRule ν R col l d).eval (ν i) = l d := by
  classical
  have dg : ∀ i < 2 * R - 1, (Lam ν R i).natDegree ≤ 2 * (R - 1) := fun i hi => by
    rw [Lam, Lagrange.natDegree_basis hν (mem_range.2 hi), card_range]; omega
  have ev : ∀ i < 2 * R - 1, ∑ j : Fin R, (Lam ν R i).eval (ν j) = if i < R then 1 else 0 := fun i hi => by
    have : ∀ j : Fin R, (Lam ν R i).eval (ν j) = if i = j then 1 else 0 := fun j => by
      split_ifs with e
      · rw [← e]; exact Lagrange.eval_basis_self hν (mem_range.2 hi)
      · exact Lagrange.eval_basis_of_ne e (mem_range.2 (by have := j.2; omega))
    simp only [this]
    rw [Fin.sum_univ_eq_sum_range (fun j => if i = j then (1 : F) else 0)]
    simp
  constructor
  · refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (dg 0 (by omega)))
      (natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le _ _).trans (max_le (dg i (mem_Ico.1 hi).2) ?_))))
    split_ifs
    · exact dg 0 (by omega)
    · simp
  · simp only [padRule, eval_add, eval_mul, eval_C, eval_finsetSum, sum_add_distrib, ← mul_sum]
    rw [ev 0 (by omega), if_pos (by omega), mul_one, sum_comm, add_eq_left]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum]
    simp only [eval_sub, sum_sub_distrib, ev i (mem_Ico.1 hi).2]
    split_ifs with h1 h2 h2 <;> simp [ev 0 (by omega), show 0 < R by omega]
end

abbrev B32 := GaloisField 2 32
abbrev K64 := FiniteField.Extension B32 2 2
abbrev F128 := FiniteField.Extension B32 2 4
noncomputable instance : Fintype B32 := Fintype.ofFinite _
noncomputable instance : Fintype K64 := Fintype.ofFinite _
noncomputable instance : Fintype F128 := Fintype.ofFinite _
lemma cB : Fintype.card B32 = 2 ^ 32 := by rw [Fintype.card_eq_nat_card, GaloisField.card 2 32 (by norm_num)]
lemma cK : Fintype.card K64 = 2 ^ 64 := by
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, GaloisField.card 2 32 (by norm_num)]; norm_num
lemma cF : Fintype.card F128 = 2 ^ 128 := by
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, GaloisField.card 2 32 (by norm_num)]; norm_num
lemma rF : Module.finrank B32 F128 = 4 := FiniteField.finrank_extension _ 2 4

lemma card_idx : ∀ l : List ℕ, Fintype.card (Idx l) = l.prod
  | [] => rfl
  | R :: l => by
    rw [List.prod_cons, ← card_idx l, ← Fintype.card_fin R, ← Fintype.card_prod, Fintype.card_fin]; rfl

abbrev Pts (m : ℕ) := Fin 13 × Fin m

/-- The parameters of the running example: fields of 32, 64 and 128 bits, μ = 18, H = 23, 13 strata of m points,
and the pad rule of step 4. -/
theorem par_exists {m : ℕ} (h0 : 0 < m) (hm : 13 * m ≤ 2 ^ 32) :
    ∃ π : Par B32 F128 (Pts m), π.OK [3, 3, 3, 3, 3] (Fintype.card (Pts m)) ∧ π.mu = 18 ∧ π.H = 23 ∧
    π.t = 13 ∧ π.lg = [3, 3, 2] ∧ 2 ^ 127 ≤ #π.Fo ∧ qVal π univ = 1 ∧
    ∀ R hist l d, π.pad R hist l d = padRule π.ν R (fun i => if hist.length = 4 ∧ i = 4 then 13
      else 13 + 4 * hist.length + i) l d := by
  classical
  obtain ⟨pt⟩ : Nonempty (Pts m ↪ B32) := Function.Embedding.nonempty_of_card_le (by simpa [cB] using hm)
  obtain ⟨nd⟩ : Nonempty (Fin 5 ↪ B32) := Function.Embedding.nonempty_of_card_le (by simp [cB])
  let ν : ℕ → F128 := fun n => if h : n < 5 then algebraMap B32 F128 (nd ⟨n, h⟩) else 0
  have hν : Set.InjOn ν (range 5) := fun a ha b hb e => by
    have ha : a < 5 := by simpa using ha
    have hb : b < 5 := by simpa using hb
    simp only [ν, ha, hb, dif_pos] at e
    simpa using nd.injective ((algebraMap B32 F128).injective e)
  have hν' : ∀ R ≤ 5, Function.Injective fun i : Fin R => ν i := fun R hR a b e =>
    Fin.ext (hν (by have := a.2; simp; omega) (by have := b.2; simp; omega) e)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ 64 := ⟨_, rfl⟩
  let Fo : Finset F128 := {z | z ^ N ≠ z}
  have gen : ∀ z : F128, ∃ pb : PowerBasis B32 F128, z ∈ Fo → pb.gen = z := fun z => by
    by_cases hz : z ∈ Fo
    · obtain ⟨pb, h⟩ := gen_of_gates (B := B32) (z := z) fun p hp hd => by
        rw [rF] at hd ⊢
        obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
          (hp.dvd_of_dvd_pow (n := 2) (by simpa using hd))
        rw [cB, ← pow_mul, show (2 ^ (32 * (4 / 2)) : ℕ) = N by rw [hN]]
        exact (mem_filter.1 hz).2
      exact ⟨pb, fun _ => h⟩
    · exact ⟨Field.powerBasisOfFiniteOfSeparable B32 F128, fun h => absurd h hz⟩
  choose pb hpb using gen
  have hFo : 2 ^ 127 ≤ #Fo := by
    have h1 : 1 < N := by rw [hN]; norm_num
    have hne : (X ^ N - X : F128[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F128 h1
    have h2 : #{z : F128 | ¬ z ^ N ≠ z} ≤ N := by
      refine (card_le_card (t := (X ^ N - X : F128[X]).roots.toFinset) fun z hz => ?_).trans
        ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (FiniteField.X_pow_card_sub_X_natDegree_eq F128 h1).le))
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      exact not_not.1 (mem_filter.1 hz).2
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset F128)) fun z => z ^ N ≠ z
    rw [card_univ, cF] at h3
    change #Fo + _ = _ at h3
    omega
  refine ⟨⟨18, 23, pt, ν, fun R hist l d => padRule ν R (fun i => if hist.length = 4 ∧ i = 4 then 13
      else 13 + 4 * hist.length + i) l d, [3, 3, 2],
    Fintype.equivFinOfCardEq (card_idx _), Fo, pb, 13, fun i => {i} ×ˢ univ⟩,
    ⟨by norm_num, pt.injective, fun R hR => hν' R (by simp at hR; omega), fun R hR => hν' R (by simp at hR; omega),
      fun R hR hist l d => ?_, hpb, fun i j hij => ?_, m, fun i => by simp, by simp⟩,
    rfl, rfl, rfl, rfl, hFo, ?_, fun _ _ _ _ => rfl⟩
  · obtain rfl : R = 3 := by simpa using hR
    exact padRule_ok (by norm_num) hν _ _ _
  · exact disjoint_product.2 (.inl (disjoint_singleton.2 hij))
  · simp only [qVal, mem_univ, implies_true, filter_true]
    exact div_self (by
      rw [Nat.cast_ne_zero, Fintype.card_piFinset]; simp; omega)

/-- the right side of opening_sound_sharp at the running example, with 212 words -/
theorem running_bound {n : ℕ} (hn : 2 ^ 127 ≤ n) :
    ((212 : ℚ) / 2 ^ 64) ^ 106 * (230685 : ℕ).choose 625 / (623 : ℕ).choose 519 ≤ 1 / 2 ^ 141 ∧
    ((212 : ℚ) / 2 ^ 64) ^ 106 * (230685 : ℕ).choose 625 / (623 : ℕ).choose 519
      + (23 / 2 ^ 128 + (10 / 2 ^ 128 + (127 / n + (728 / 230685) ^ 13))) ≤ 1 / 2 ^ 108 := by
  have h1 : ((212 : ℚ) / 2 ^ 64) ^ 106 * (230685 : ℕ).choose 625 / (623 : ℕ).choose 519 ≤ 1 / 2 ^ 141 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have h2 : (127 / n : ℚ) ≤ 127 / 2 ^ 127 := by gcongr; exact_mod_cast hn
  refine ⟨h1, (add_le_add h1 (add_le_add le_rfl (add_le_add le_rfl (add_le_add h2 le_rfl)))).trans ?_⟩
  norm_num

open Classical in
/-- At the running example (203 rows, one zero word, 4 + 4 mask rows): a prover from which nothing extracts is
accepted with chance at most 2^(-108), and an honest one with chance 1 - 2^(-128). -/
theorem running_example : ∃ (π : Par B32 F128 (Pts 17745)) (θ : Fin 4 → F128) (rf : Idx [3, 3, 3, 3, 3] → Fin 212)
    (rp rm : Fin 4 → Fin 212),
    (π.OK [3, 3, 3, 3, 3] (Fintype.card (Pts 17745)) ∧ π.mu = 18 ∧ π.H = 23 ∧ π.t = 13 ∧ π.lg = [3, 3, 2] ∧
      2 ^ 127 ≤ #π.Fo ∧ LinearIndependent B32 θ ∧ (∀ j, (rp j : ℕ) = 204 + j ∧ (rm j : ℕ) = 208 + j) ∧
      (∀ i : Fin 212, (i : ℕ) < 204 ↔ ∃ t, rf t = i) ∧
      ∀ R hist l d, π.pad R hist l d = padRule π.ν R (fun i => if hist.length = 4 ∧ i = 4 then 13
        else 13 + 4 * hist.length + i) l d) ∧
    (∀ U U0 (g : (Fin (105 + 1) → K64 × K64) → K64[X]) (a : _ → _ → ℕ → F128) (c0 : _ → F128)
      (P : _ → Prover B32 F128),
      (∑ s, if (g s).degree < (414 + 105 : ℕ) ∧ ¬ ∃ q, Extracts π.pt 414 105 729 U
          (SeededPinCounts.agree π.pt U U0 s (g s)) rf (a s) (c0 s) q
        then acc π (P s) U (SeededPinCounts.agree π.pt U U0 s (g s)) θ rf rp rm (a s) (c0 s) else 0)
        / Fintype.card (Fin (105 + 1) → K64 × K64) ≤ 1 / 2 ^ 108) ∧
    ∀ (q : Fin 212 → B32[X]) (f0 : K64[X]) s a, (∀ i, (q i).degree < (414 : ℕ)) → f0.degree < (414 + 105 : ℕ) →
      ∃ g : K64[X], ∃ P, g.degree < (414 + 105 : ℕ) ∧ acc π P (fun i x => (q i).eval (π.pt x))
        (SeededPinCounts.agree π.pt (fun i x => (q i).eval (π.pt x))
          (fun x => f0.eval (algebraMap B32 K64 (π.pt x))) (s : Fin (105 + 1) → K64 × K64) g) θ rf rp rm a
        (∑ t, ip 414 (a t) ((q (rf t)).map (algebraMap B32 F128))) = 1 - 1 / 2 ^ 128 := by
  obtain ⟨π, ok, e1, e2, e3, e4, hFo, hq, hpad⟩ := par_exists (m := 17745) (by norm_num) (by norm_num)
  have ek : π.mu * π.H = 414 := by rw [e1, e2]
  let θ := Module.finBasisOfFinrankEq B32 F128 rF
  let e : Idx [3, 3, 3, 3, 3] ≃ Fin 243 := Fintype.equivFinOfCardEq (card_idx _)
  refine ⟨π, θ, fun t => ⟨min (e t) 203, by omega⟩, fun j => ⟨204 + j, by omega⟩, fun j => ⟨208 + j, by omega⟩,
    ⟨ok, e1, e2, e3, e4, hFo, θ.linearIndependent, fun _ => ⟨rfl, rfl⟩, fun i => ⟨fun h => ⟨e.symm ⟨i, by omega⟩,
      Fin.ext (by simp; omega)⟩, by rintro ⟨t, rfl⟩; simp only; omega⟩, hpad⟩, fun U U0 g a c0 P => ?_, fun q f0 s a hd h0 => ?_⟩
  · have := opening_sound_sharp (Ω := Unit) (r := 105) (As := 729) ok (by omega) (by omega) (by norm_num) U U0
      θ.linearIndependent (fun t => ⟨min (e t) 203, by omega⟩) (fun j => ⟨204 + j, by omega⟩)
      (fun j => ⟨208 + j, by omega⟩) (fun i => by
        have := i.2
        by_cases h1 : (i : ℕ) < 204
        · exact .inl ⟨e.symm ⟨i, by omega⟩, Fin.ext (by simp; omega)⟩
        by_cases h2 : (i : ℕ) < 208
        · exact .inr (.inl ⟨⟨i - 204, by omega⟩, Fin.ext (by simp; omega)⟩)
        · exact .inr (.inr ⟨⟨i - 208, by omega⟩, Fin.ext (by simp; omega)⟩))
      g (fun s _ => a s) (fun s _ => c0 s) fun s _ => P s
    have kt : π.kTot = 485 := by rw [Par.kTot, rF, e1, e2]
    have cP : Fintype.card (Pts 17745) = 230685 := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [ek, kt, cK, cF, cP, e2, e3, e4] at this
    simp only [univ_unique, sum_singleton, Fintype.card_unit, Nat.cast_one, div_one] at this
    refine this.trans (le_of_eq_of_le ?_ (running_bound hFo).2)
    congr <;> norm_num
  · obtain ⟨P, h⟩ := opening_complete ok (card_pos.1 (by omega)) (fun i x => (q i).eval (π.pt x)) univ θ
      (fun t => ⟨min (e t) 203, by omega⟩) (fun j => ⟨204 + j, by omega⟩) (fun j => ⟨208 + j, by omega⟩) q
      (by rwa [ek]) (fun _ _ _ => rfl) a _ rfl
    rw [ek, hq, cF] at h
    obtain ⟨g, g1, g2⟩ := pin_complete π.pt q hd f0 h0 s
    exact ⟨g, P, g1, by rw [g2]; exact h.trans (by norm_num)⟩
end OneTreeOpening
#print axioms OneTreeOpening.par_exists
#print axioms OneTreeOpening.running_example
