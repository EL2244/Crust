import QuantumLubyRackoff.FiveRounds.Map
import QuantumLubyRackoff.FiveRounds.Risk

/-! # A query that the database does not answer (Lemma 11.4)

The real world decompresses three empty cells, which puts b, c and d in uniform superposition. The ideal world adds an entry
with a uniform answer (c, d), to which Ψ gives a uniform hidden word b. The two results agree, up to a factor close to 1, on
the triples of the good databases, and these carry nearly all of the norm. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Function Shared.Quantum IdealOracle

/-- If `ξ` nearly agrees with `χ` on the support of `χ`, then it differs from `χ` by little more than its excess of norm. -/
theorem normSq_sub_le_of_proportional {ι : Type} [Fintype ι] {ξ χ : Ket ι} {ε : ℝ}
    (h : ∀ i, χ i ≠ 0 → ∃ ρ : ℝ, 1 - ε ≤ ρ ∧ ξ i = ρ * χ i) : normSq (ξ - χ) ≤ normSq ξ - (1 - 2 * ε) * normSq χ := by
  rw [normSq, normSq, normSq, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases zero : χ i = 0
  · simp [zero]
  obtain ⟨ρ, large, value⟩ := h i zero
  rw [Pi.sub_apply, value, ← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ‖χ i‖]

/-- The factor ρ_m, by which the normalizations of the two worlds differ, is close to 1. -/
theorem le_normalization {m : ℕ} {n u : ℝ} (pos : 0 < n) (le : m / n ≤ u) (small : u ≤ 1 / 144) :
    1 - 0.51 * u ≤ √(n * n - m) * √(n - m) / √n ^ 3 := by
  obtain ⟨v, nonneg, hm⟩ : ∃ v, 0 ≤ v ∧ m = v * n := ⟨m / n, by positivity, by field_simp⟩
  have square : (m : ℝ) ≤ m * m := mod_cast Nat.le_mul_self m
  rw [hm, mul_div_cancel_right₀ _ pos.ne'] at le
  have bound : (1 - 0.51 * v) ^ 2 ≤ (1 - v ^ 2) * (1 - v) := by nlinarith [pow_nonneg nonneg 3]
  have room : 0 ≤ n - m := by nlinarith
  refine le_trans (by linarith : _ ≤ 1 - 0.51 * v) ?_
  rw [le_div_iff₀ (by positivity), ← Real.sqrt_mul' _ room]
  refine Real.le_sqrt_of_sq_le ?_
  calc ((1 - 0.51 * v) * √n ^ 3) ^ 2 = (1 - 0.51 * v) ^ 2 * (√n ^ 2) ^ 3 := by ring
    _ ≤ (1 - v ^ 2) * (1 - v) * n ^ 3 := by rw [Real.sq_sqrt pos.le]; exact mul_le_mul_of_nonneg_right bound (by positivity)
    _ = (n * n - m * m) * (n - m) := by rw [hm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) room

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {k : Key G} {keys : Law (Key G)} {s : Bool} {x : G × G}
  {t : ℕ} {J : Finset (Entry G)} {b : Entry G → G} {D : Triple G} {φ : Ket (Finset (Entry G))}
local notation "N" => Fintype.card G

/-- Decompressing three empty cells gives each triple of values the amplitude N^(-3/2). -/
theorem decompressInner_of_vacant {χ : Ket (Triple G)} {w u : InnerRound → G} {r : G} (hb : r + u (side s) = w middle)
    (hc : w (side s) + u middle = w (side !s)) (vacant : ∀ v i, v i ≠ none → χ (overwrite w v D) = 0) :
    (decompressInner s (w (side s)) r *ᵥ χ) (overwrite w (fun i => some (u i)) D) =
      amplitude G ^ 3 * χ (overwrite w (fun _ => none) D) := by
  have step {α : Address (InnerRound × G) (Option G)} {χ : Ket (Triple G)} {v} (i : InnerRound)
      (found : α.find (overwrite w v D) = some (i, w i)) (filled : v i = some (u i))
      (empty : ∀ y, χ (overwrite w (update v i (some y)) D) = 0) :
      (α.compress *ᵥ χ) (overwrite w v D) = amplitude G * χ (overwrite w (update v i none) D) := by
    rw [Address.compress_of_empty found (by simpa only [update_overwrite] using empty), update_overwrite,
      ite_eq_right (by simp [filled])]
  have first {v} (h : v (side s) = some (u (side s))) :=
    step (α := cell₂ s (w (side s))) (χ := χ) (v := v) (side s) rfl h fun _ => vacant _ (side s) (by simp)
  have second {v} (h : v (side s) = some (u (side s))) (h' : v middle = some (u middle)) :=
    step (α := cell₃ s (w (side s)) r) (χ := (cell₂ s (w (side s))).compress *ᵥ χ) (v := v) middle
      (by simp [cell₃, h, hb]) h' fun _ => by rw [first (by simpa using h), vacant _ middle (by simp), mul_zero]
  rw [decompressInner_mulVec, step (side !s) (by simp [cell₄, hb, hc]) rfl fun _ => by
    rw [second (by simp) (by simp), first (by simp), vacant _ (side !s) (by simp), mul_zero, mul_zero]]
  rw [second (by simp) (by simp), first (by simp), ← mul_assoc, ← mul_assoc, ← pow_three']
  congr 3
  funext i
  rcases i with ⟨_ | _⟩ | _ <;> cases s <;> rfl

/-- In the image of Ψ the three databases have the same size. So if one of three vacant cells stays empty, all of them do. -/
theorem IsTriple.balanced {I : Finset (Entry G)} {b' w v} (h : IsTriple k J b D) (vacant : ∀ i, D (i, w i) = none)
    (h' : IsTriple k I b' (overwrite w v D)) {i j : InnerRound} (empty : v j = none) : v i = none := by
  have size (i : InnerRound) : #I = #J + if v i = none then 0 else 1 := by
    have : domain (overwrite w v D) i = if v i = none then domain D i else insert (w i) (domain D i) := by
      ext a
      by_cases here : a = w i <;> cases value : v i <;> simp [domain, overwrite, here, value, vacant]
    rw [← h'.card_domain i, ← h.card_domain i, this]
    split_ifs
    exacts [rfl, card_insert_of_notMem (notMem_domain.2 (vacant i))]
  simpa [empty] using (size i).symm.trans (size j)

variable [Module (ZMod 2) G]

/-- The amplitude, after decompression, of a triple with one more encryption. -/
theorem IsTriple.decompress_apply {e : Entry G} (h : IsTriple k (insert e J) b D) (new : e ∉ J)
    (fresh : ∀ J, φ J ≠ 0 → ¬Repeats k s (pick s e) J) :
    (decompress k s (pick s e) *ᵥ Ψ k *ᵥ φ) D = amplitude G ^ 3 * (φ J / (√((N).descFactorial #J) : ℝ)) := by
  have rest := h.erase (mem_insert_self e J)
  rw [erase_insert new] at rest
  rw [← rest.Ψ_apply, ← decompressInner_of_vacant (s := s) (u := output k e (b e)) (r := half s e) (cancel_xor_left _ _)
    (word_add_output k s e (b e)), overwrite_eq_self (h.apply (mem_insert_self e J))]
  · rfl
  intro v i filled
  by_contra ne
  obtain ⟨I, b', other, hI⟩ := exists_isTriple ne
  have empty : v (side s) = none := Option.eq_none_iff_forall_ne_some.2 fun y hy =>
    fresh I hI (((other.cells _ _ _).1 ((overwrite_self _ v (side s)).trans hy)).imp fun _ h => ⟨h.1, h.2.1⟩)
  rw [← overwrite_overwrite _ v fun _ => none] at other
  exact filled (rest.balanced (overwrite_self _ _) other empty)

/-- For a fixed key, the error on safe databases is little more than the part that the new entry makes bad. -/
theorem new_entry_safe (few : Few G t) (absent : Absent (ideal G) (s, x) t φ) (safe : ∀ J, φ J ≠ 0 → Safe k s x J) :
    normSq (decompress k s x *ᵥ Ψ k *ᵥ φ - Ψ k *ᵥ proj (Good k) *ᵥ fill (ideal G) (s, x) *ᵥ φ) ≤
      1.02 * (t / N) * normSq φ + normSq (proj (¬Good k ·) *ᵥ fill (ideal G) (s, x) *ᵥ φ) := by
  classical
  have pos : (0 : ℝ) < N := mod_cast Fintype.card_pos
  refine (normSq_sub_le_of_proportional (ε := 0.51 * (t / N)) fun D ne => ?_).trans ?_
  · obtain ⟨I, b, triple, hI⟩ := exists_isTriple ne
    obtain ⟨J, extension, hJ⟩ := exists_of_spread_mulVec_ne_zero (of_proj_mulVec_ne_zero hI).2
    obtain ⟨new, y, rfl⟩ := exists_answer extension
    obtain ⟨database, -, size⟩ := absent J hJ
    have ratio : (#J / N : ℝ) ≤ t / N := by gcongr
    have room : #J ≤ N := Nat.cast_le.1 ((div_le_one pos).1 (by linarith [few.linear]))
    have real := triple.decompress_apply (s := s) (φ := φ) (fun mem => new ⟨y, mem⟩) (by simpa using fun J h => (safe J h).2)
    rw [pick_entry] at real
    refine ⟨_, le_normalization pos ratio few.linear, ?_⟩
    rw [triple.Ψ_apply, proj_mulVec, ite_eq_left (of_proj_mulVec_ne_zero hI).1, fill_apply extension, card_extensions_forget new,
      cast_card_answers_permutation database new, card_insert_entry new, Nat.descFactorial_succ, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_sub room, Fintype.card_prod, Nat.cast_mul, Complex.ofReal_mul] at ne ⊢
    simp only [div_ne_zero_iff, mul_ne_zero_iff] at ne
    generalize √(N * N - #J) = answers at ne ⊢
    obtain ⟨⟨-, _⟩, _, _⟩ := ne
    rw [real, amplitude]
    push_cast
    field_simp
  · have unitary : IsUnitary (decompress k s x) := (innerOracle G).isUnitary (s, mix k s x, x.2)
    rw [unitary.normSq_mulVec, normSq_Ψ_good, absent.normSq_fill]
    nlinarith [norm₂_le_norm₂.1 (norm₂_Ψ_le k φ),
      mul_nonneg (by positivity : (0 : ℝ) ≤ t / N) (normSq_nonneg (proj (¬Good k ·) *ᵥ fill (ideal G) (s, x) *ᵥ φ))]

/-- **Lemma 11.4.** -/
theorem new_entry (universal : Universal keys) (few : Few G t) (absent : Absent (ideal G) (s, x) t φ) :
    (rms keys fun k => decompress k s x *ᵥ Ψ k *ᵥ proj (Good k) *ᵥ φ - Ψ k *ᵥ proj (Good k) *ᵥ fill (ideal G) (s, x) *ᵥ φ) ≤
      3.471 * √(t / N) * ‖φ‖₂ := by
  classical
  have repeating := rms_le_mul_sqrt 1 (universal.repeating_le absent)
  have each (k : Key G) := new_entry_safe few (absent.restrict (Safe k s x)) fun _ ne => (of_proj_mulVec_ne_zero ne).1
  have safe := rms_le_mul_sqrt (C := 6.105) (u := t / N) (φ := φ) 2.471 <| (keys.ex_mono each).trans <| by
    have := keys.ex_le_const fun k => norm₂_le_norm₂.1 (norm₂_proj_mulVec_le (Safe k s x) φ)
    rw [Law.ex_add, Law.ex_const_mul]
    linarith [universal.turning_bad_le few absent, mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ t / N)]
  refine (rms_le_add fun k => ?_).trans ((add_le_add repeating safe).trans_eq (by ring))
  have split : proj (Good k) *ᵥ φ = proj (fun J => Good k J ∧ Repeats k s x J) *ᵥ φ + proj (Safe k s x) *ᵥ φ := by
    ext J
    by_cases repeats : Repeats k s x J <;> simp [proj_mulVec, Safe, repeats]
  rw [← proj_fill_proj (Q := Safe k s x) fun _ _ extension good => Good.safe good extension, split, mulVec_add, mulVec_add,
    add_sub_assoc]
  exact (norm₂_add_le _ _).trans (add_le_add
    ((((innerOracle G).isUnitary (s, mix k s x, x.2)).norm₂_mulVec _).trans_le (norm₂_Ψ_le k _)) le_rfl)

end QuantumLubyRackoff.Five
