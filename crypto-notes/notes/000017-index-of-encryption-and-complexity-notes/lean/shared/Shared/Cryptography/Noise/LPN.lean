import Shared.Cryptography.Noise.NormalForm
import Shared.Cryptography.Noise.Rates
import Shared.Cryptography.Noise.SearchToDecision

/-! # The standard facts about LPN, at one length and asymptotically -/

noncomputable section
namespace Cryptography
open Complexity Matrix Filter Noise NoisyEquations Shared

/-! ## At one length -/

section
variable {k k' m m' n r g S T N : ℕ} {η η' ε : ℝ}

/-- More unknowns, fewer equations and more noise make search no easier. -/
theorem lpn_search_mono (h : (lpn k m η).SearchHard T ε) (hk : k ≤ k') (hm : m' ≤ m) (hη : η ≤ η') (half : η' ≤ 1 / 2)
    (size : S + 2 * m' * (k' + 1) + k' ≤ T) : (lpn k' m' η').SearchHard S ε := by
  obtain ⟨ν, hν⟩ := exists_extra_noise hη half
  rw [lpn_eq] at h ⊢
  rw [← hν, ← addError_iid]
  exact ((h.fewer (by simpa)).wider ringCirc_F2 (by simpa) (by simp only [Fintype.card_fin]; linarith)).addError
    (T := S + m') ringCirc_F2 _ (by simp)

/-- The same for decision. -/
theorem lpn_decision_mono (h : (lpn k m η).DecisionHard T ε) (hk : k ≤ k') (hm : m' ≤ m) (hη : η ≤ η') (half : η' ≤ 1 / 2)
    (size : S + 2 * m' * (k' + 1) ≤ T) : (lpn k' m' η').DecisionHard S ε := by
  obtain ⟨ν, hν⟩ := exists_extra_noise hη half
  rw [lpn_eq] at h ⊢
  rw [← hν, ← addError_iid]
  exact ((h.fewer (by simpa)).wider ringCirc_F2 (by simpa) (by simp only [Fintype.card_fin]; linarith)).addError
    (T := S + m') ringCirc_F2 _ (by simp)

theorem lpn_decision_of_search (h : (lpn k m η).SearchHard (N ^ 23) (1 / (N : ℝ) ^ 23)) (hN : 2 ≤ N) (hk : k ≤ N)
    (hm : m ≤ N) : (lpn k m η).DecisionHard N (1 / N) :=
  SearchHard.decision h hN (by simpa) (by simpa)

/-- **From decision to search.** Run the solver, and test its answer on one more equation. -/
theorem lpn_search_of_decision (h : (lpn k (m + 1) η).DecisionHard T ε) (h0 : 0 ≤ η) (half : η < 1 / 2)
    (size : S + 2 * k + 1 ≤ T) : (lpn k m η).SearchHard S (ε / (1 / 2 - η)) := by
  intro D hD
  rw [lpn_eq] at h
  have p := IsProj.id (α := (Matrix (Fin m) (Fin k) F2 × Str m) × Matrix Unit (Fin k) F2 × (Unit → F2))
  have key := indist_twoBlocks (decisionHard_iff_noisySample.1 (h.fewer (ι' := Fin m ⊕ Unit) (by simp)))
    (fun p => (p.2.1 *ᵥ D p.1 + p.2.2) ()) (((IsProj.apply ()).comp_circ (ringCirc_F2.addVec (ringCirc_F2.mulVec
      (p.snd.fst.hasCirc (s := 0)) (hD.comp_proj p.fst)) (p.snd.snd.hasCirc (s := 0)))).mono (by simpa using size))
  have fair : ((unif (Unit → F2)).pr fun b => b () = 1) = 1 / 2 := by
    refine (pr_eq_of_unif (law_additive (f := fun b : Unit → F2 => b ()) (fun _ _ => rfl) fun c => ⟨fun _ => c, rfl⟩) 1).trans ?_
    simp
  have last (d s : Str k) : ((Law.pi fun _ : Unit => bernoulliBit η).ex fun e => (unif (Matrix Unit (Fin k) F2)).pr fun A =>
      (A *ᵥ d + (A *ᵥ s + e)) () = 1) = if d = s then η else 1 / 2 := by
    simp only [← add_assoc, ← mulVec_add]
    split_ifs with eq
    · simp only [eq, LinearBits.add_self, mulVec_zero, zero_add, Law.pr_eq, Law.ex_const]
      refine (Law.ex_pi_apply (fun _ : Unit => bernoulliBit η) () fun b => if b = 1 then 1 else 0).trans ?_
      rw [ex_bernoulliBit h0 (half.le.trans (by norm_num))]
      simp
    · exact (Law.ex_congr _ fun e => (pr_unif_comp ((law_comp (law_mulVec (mt LinearBits.add_eq_zero.1 eq)) _).trans
        (law_add_right e)) fun b => b () = 1).trans fair).trans (Law.ex_const _ _)
  replace key : |((lpn k m η).planted.ex fun p => if D p.1 = p.2 then η else 1 / 2) - 1 / 2| ≤ ε := by
    refine (congrArg₂ (|· - ·|) ?_ ?_).symm.trans_le key
    · simp only [twoBlocks, Law.pr_bind, Law.ex_prod, Law.iid, Law.pi_sumElim, Law.ex_bind, Law.ex_map, pr_law,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      simp only [Law.ex_comm _ (unif (Matrix (Fin m) (Fin k) F2)), last, ex_planted, lpn, bernoulliBits, Law.iid]
    · simp only [pr_unif_prod, fun c : Unit → F2 => pr_unif_comp (law_add_left c) fun b => b () = 1, fair, Law.ex_const]
  rw [Law.ex_ite, abs_le] at key
  rw [le_div_iff₀ (by linarith)]
  linarith [key.1]

private theorem hasCirc_inv : HasCirc (fun x : F2 => x⁻¹) 1 := IsProj.op (fun x _ => x⁻¹) .id .id

/-- **The normal form:** a secret of `n ≥ k + g` bits may be drawn like the noise. -/
theorem lpn_normalForm (h : (lpn k (n + m) η).DecisionHard T ε) (longer : k + g ≤ n) (size : S + 32 * (n + m) ^ 5 ≤ T) :
    DecisionHard ⟨unif _, bernoulliBits (Fin n) η, bernoulliBits (Fin m) η⟩ S (ε + 1 / 2 ^ g) := by
  rw [lpn_eq] at h
  exact (h.normalForm (g := g) ringCirc_F2 hasCirc_inv (by simpa) (by simp) (by simpa)).mono (le_refl S) (by simp)

/-- **The syndrome form** of a random binary code, for any law `χ` of the error. -/
theorem syndrome_pseudorandom {σ : Law (Str k)} {χ : Law (Str n)} (h : DecisionHard ⟨unif _, σ, χ⟩ T ε)
    (enough : k + r + 2 * g ≤ n) (size : S + 4 * n ^ 3 + 32 * n ^ 5 ≤ T) :
    Pseudorandom ((syndromeDecoding r χ).map Prod.fst) S (ε + 3 / 2 ^ g) := by
  rw [syndromeDecoding_map_fst]
  exact (h.syndrome (g := g) ringCirc_F2 hasCirc_inv (by simpa) (by simpa)).mono (le_refl S) (by simp)

/-- Search to decision for syndromes (Fischer and Stern). -/
theorem syndrome_pseudorandom_of_search {χ : Law (Str n)}
    (h : Unpredictable (syndromeDecoding r χ) (N ^ 23) (1 / (N : ℝ) ^ 23)) (hN : 2 ≤ N) (hr : r ≤ N) (hn : n ≤ N) :
    Pseudorandom ((syndromeDecoding r χ).map Prod.fst) N (1 / N) := by
  rw [syndromeDecoding_eq] at h ⊢
  rw [Pseudorandom, ← unif_prod_unif]
  exact SearchHard.decision h hN (by simpa) (by simpa)

end

/-! ## Asymptotically -/

variable {L : Level} [L.IsStandard] {η η' : ℕ → ℝ} {m : ℕ → ℕ}

/-- Search to decision for any family with a uniform binary matrix of polynomial dimensions. -/
theorem reduces_search_decision {ι κ : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] (σ : ∀ n, Law (κ n → F2))
    (χ : ∀ n, Law (ι n → F2)) (hι : PolyBounded fun n => Fintype.card (ι n)) (hκ : PolyBounded fun n => Fintype.card (κ n)) :
    Reduces (fun n => SearchHard ⟨unif _, σ n, χ n⟩) fun n => DecisionHard ⟨unif _, σ n, χ n⟩ :=
  .intro_poly (by monotonic) (by monotonic) (hι.add hκ) 23 ((eventually_ge_atTop 2).mono fun _ two _ large dims h =>
    h.decision (by omega) (by omega) (by omega))

/-- **Search LPN gives decision LPN.** -/
theorem SearchLPN.decision (h : SearchLPN L η) : DecisionLPN L η :=
  Level.reduce (L := L) h (by monotonic) (by monotonic) 23 ((eventually_ge_atTop 2).mono fun _ two S large _ h m hm =>
    lpn_decision_of_search (h m (hm.trans (Nat.le_self_pow (by omega) S))) (by omega) large hm)

private theorem overhead_le {S k m : ℕ} (two : 2 ≤ S) (hk : k ≤ S) (hm : m ≤ S) : S + 2 * m * (k + 1) + k ≤ S ^ 4 := by
  linarith [Nat.mul_le_mul hm hk, Nat.mul_le_mul_left S two, Nat.mul_le_mul_left (S ^ 2) (Nat.mul_le_mul two two)]

/-- **Decision LPN gives search LPN,** if the rate is noticeably below 1/2. -/
theorem DecisionLPN.search (h : DecisionLPN L η) {c : ℕ} (rate : ∀ᶠ k in atTop, 0 ≤ η k ∧ η k ≤ 1 / 2 - 1 / (k : ℝ) ^ c) :
    SearchLPN L η := by
  refine Level.reduce (L := L) h (by monotonic) (by monotonic) (c + 4) ?_
  filter_upwards [rate, eventually_ge_atTop 2] with k rate two S large _ h m hm
  have room : S + 2 * k + 1 ≤ S ^ (c + 4) := le_trans (by linarith [overhead_le (m := 1) (two.trans large) large (by omega)])
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 4 c))
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have S1 : (1 : ℝ) ≤ S := Nat.one_le_cast.2 (by omega)
  have pos : 0 < 1 / (S : ℝ) ^ c := by positivity
  have gap : 1 / (S : ℝ) ^ c ≤ 1 / 2 - η k := by
    linarith [rate.2, one_div_le_one_div_of_le (pow_pos k0 c) (pow_le_pow_left₀ k0.le (Nat.cast_le.2 large) c)]
  refine (lpn_search_of_decision (h _ (by omega)) rate.1 (by linarith) room).mono le_rfl ?_
  calc 1 / (S : ℝ) ^ (c + 4) / (1 / 2 - η k) ≤ 1 / (S : ℝ) ^ (c + 4) / (1 / (S : ℝ) ^ c) := by gcongr
    _ = 1 / (S : ℝ) ^ 4 := by rw [pow_add]; field_simp
    _ ≤ 1 / S := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ S1 (by omega))

theorem SearchLPN.more_noise (h : SearchLPN L η) (le : ∀ᶠ k in atTop, η k ≤ η' k ∧ η' k ≤ 1 / 2) : SearchLPN L η' := by
  refine Level.reduce (L := L) h (by monotonic) (by monotonic) 4 ?_
  filter_upwards [le, eventually_ge_atTop 2] with k le two S large _ h m hm
  have room := overhead_le (two.trans large) large hm
  exact lpn_search_mono (h m (by omega)) le_rfl le_rfl le.1 le.2 room |>.mono le_rfl
    (by exact_mod_cast one_div_natCast_le (S := S) (T := S ^ 4) (by omega) (by omega))

theorem DecisionLPN.more_noise (h : DecisionLPN L η) (le : ∀ᶠ k in atTop, η k ≤ η' k ∧ η' k ≤ 1 / 2) :
    DecisionLPN L η' := by
  refine Level.reduce (L := L) h (by monotonic) (by monotonic) 4 ?_
  filter_upwards [le, eventually_ge_atTop 2] with k le two S large _ h m hm
  have room := overhead_le (two.trans large) large hm
  exact lpn_decision_mono (h m (by omega)) le_rfl le_rfl le.1 le.2 ((Nat.le_add_right _ k).trans room) |>.mono le_rfl
    (by exact_mod_cast one_div_natCast_le (S := S) (T := S ^ 4) (by omega) (by omega))

/-- The assumption covers every polynomial number of equations. -/
theorem SearchLPN.samples (h : SearchLPN L η) (hm : PolyBounded m) : L fun k => (lpn k (m k) (η k)).SearchHard :=
  Level.of_reduces (L := L) h (.intro_poly (by monotonic) (by monotonic) hm 1 (.of_forall fun _ _ _ le h => by
    simpa using h _ (by simpa using le)))

theorem DecisionLPN.samples (h : DecisionLPN L η) (hm : PolyBounded m) : L fun k => (lpn k (m k) (η k)).DecisionHard :=
  Level.of_reduces (L := L) h (.intro_poly (by monotonic) (by monotonic) hm 1 (.of_forall fun _ _ _ le h => by
    simpa using h _ (by simpa using le)))

theorem searchLPN_polynomially_iff :
    SearchLPN Polynomially η ↔ ∀ c : ℕ, Polynomially fun k => (lpn k (k ^ c) (η k)).SearchHard :=
  ⟨fun h c => h.samples ⟨c, fun _ => Nat.le_add_right _ _⟩, fun h c => Eventually.mono (h c c) fun k h m hm =>
    SearchHard.fewer (χ := bernoulliBit (η k)) h (by simpa)⟩

theorem decisionLPN_polynomially_iff :
    DecisionLPN Polynomially η ↔ ∀ c : ℕ, Polynomially fun k => (lpn k (k ^ c) (η k)).DecisionHard :=
  ⟨fun h c => h.samples ⟨c, fun _ => Nat.le_add_right _ _⟩, fun h c => Eventually.mono (h c c) fun k h m hm =>
    DecisionHard.fewer (χ := bernoulliBit (η k)) h (by simpa)⟩

/-- LPN stays hard when the secret has `2 k` bits and is drawn like the noise. -/
theorem DecisionLPN.normalForm (h : DecisionLPN L η) (hm : PolyBounded m) :
    L fun k => DecisionHard ⟨unif _, bernoulliBits (Fin (2 * k)) (η k), bernoulliBits (Fin (m k)) (η k)⟩ := by
  have total : PolyBounded fun k => 2 * k + m k := ((PolyBounded.const 2).mul .id).add hm
  refine Level.of_reduces (Level.and (h.samples total) (Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl))
    (by monotonic) (by monotonic)) (.linear (by monotonic) (by monotonic) (.const 1) ((PolyBounded.const 32).mul (total.pow 5))
    (.const 2) (.of_forall fun k S ε _ h => ?_))
  exact (lpn_normalForm (g := k) h.1 (by omega) (by rw [one_mul])).mono le_rfl (by push_cast; linarith [h.2])

end Cryptography
