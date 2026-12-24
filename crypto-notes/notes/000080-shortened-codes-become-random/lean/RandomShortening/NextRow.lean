import RandomShortening.Growth
import RandomShortening.Hashing.Advantage
import RandomShortening.Hashing.Halving

/-!
# The next row looks uniform

Here the two halves of the proof meet. Fix a test, and call a code *structured* if the test tells its last row from a
uniform vector. This property persists under shortening, because the advantage is a martingale. By hashing, it keeps
the observer's list short in every dimension. But the list is bound to grow. So no code of large dimension is structured.
-/

noncomputable section

namespace RandomShortening

open Finset Hashing Module Submodule

variable {F X : Type} [Field F] [Finite F] [AddCommGroup X] [Module F X]
variable (p : Params F) (test : Submodule F X → Prop) {r K : ℕ}

/-- The codes of small bias that the test recognizes, for some kept vectors, after shortening to dimension `r`. The
threshold is a little lower in lower dimensions, so that a run has a chance of staying above it. -/
def structured (r : ℕ) : CodeClass F := fun K =>
  {ν | SmallBias F p.β ν ∧ ∃ J : X →ₗ[F] Fin K → F, 4 / p.N + K * (1 / p.N / 2 ^ p.κ) ≤ advantage test J ν (K - r)}

/-- **Structure persists.** -/
theorem structured_persistent (hr : r ≤ p.N) : Persistent p (structured p test r) where
  smallBias _ hν := hν.1
  survives {K ω} hω lt small ν := by
    rintro ⟨smallBias, J, high⟩
    have sizes := p.sizes
    have N_pos := p.N_pos_real
    have survives := advantage_survives test (smallBias.flat p.β_pos.le) p.β_pos.le J (hr.trans hω) lt.le
      (t := 4 / p.N + ω * (1 / p.N / 2 ^ p.κ)) (by positivity)
    have gap : (ω + 1) * (1 / p.N / 2 ^ p.κ : ℝ) ≤ K * (1 / p.N / 2 ^ p.κ) := by gcongr; exact_mod_cast lt
    have slack : (1 / (8 * p.N) / 2 ^ p.κ : ℝ) ≤ 1 / p.N / 2 ^ p.κ := by gcongr; linarith
    refine le_trans ?_ (runPr_mono fun ψ onto high => ⟨smallBias.map onto, ψ ∘ₗ J, high⟩)
    linarith [p.degenerate_le small (by omega : p.g ≤ ω), p.β_pos]

theorem structured_invariant {ν : Law (Fin K → F)} (hν : ν ∈ structured p test r K) (e : (Fin K → F) ≃ₗ[F] Fin K → F) :
    ν.map e ∈ structured p test r K :=
  let ⟨smallBias, J, high⟩ := hν
  ⟨smallBias.map (ψ := e.toLinearMap) e.surjective, e.toLinearMap ∘ₗ J, by rwa [advantage_equiv]⟩

variable [Finite X]

/-- **Structure keeps the list short** (Sections 6 and 7). Name the kept vectors, and list the vectors of high score. -/
theorem structured_listed (hr : 2 * r ≤ p.N) (hX : finrank F X ≤ p.N) (hK : K ≤ 2 ^ p.κ) :
    CanName (p.κ * (p.N ^ 17 * K)) (structured p test r K) (ListedInSomeBasis p) := by
  have := Fintype.ofFinite F
  have sizes := p.sizes
  have N_pos := p.N_pos_real
  have two_le : (2 : ℝ) ≤ p.N := by exact_mod_cast (by omega : 2 ≤ p.N)
  have add_le {i j : ℕ} (h : i ≤ j) : (p.N : ℝ) ^ i + p.N ^ j ≤ p.N ^ (j + 1) := by
    have := pow_le_pow_right₀ (one_le_two.trans two_le) h
    have := mul_le_mul_of_nonneg_left two_le (pow_nonneg N_pos.le j)
    rw [pow_succ]; linarith
  refine lists_by_halving p (structured_persistent p test (by omega)) (fun _ => structured_invariant p test)
    (fun K large small c => ?_) hK
  have K_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have kept : CanName (p.N ^ 2 * K) {ν | ν ∈ structured p test r K ∧ ν.ex c.length ≤ p.N ^ 7}
      fun ν (J : X →ₗ[F] Fin K → F) => 2 * (2 / p.N) ≤ advantage test J ν (K - r) := by
    have := Fintype.ofFinite (X →ₗ[F] Fin K → F)
    refine ⟨univ, ?_, fun ν ⟨⟨_, J, high⟩, _⟩ =>
      ⟨J, mem_univ J, le_trans (le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)) high⟩⟩
    have : Nat.card (X →ₗ[F] Fin K → F) ≤ 2 ^ (p.N ^ 2 * K) := by
      rw [natCard_eq_pow_finrank (K := F), finrank_linearMap, finrank_fin_fun]
      refine (Nat.pow_le_pow_left p.card_le _).trans ?_
      rw [← pow_mul, ← Nat.mul_assoc, sq]
      gcongr <;> omega
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast this
  have one_le : (1 : ℝ) ≤ p.N ^ 7 := one_le_pow₀ (by linarith)
  refine (kept.bind (σ' := p.N ^ 9 * p.N ^ 7 * K) fun J => ?_).mono ?_
  · refine ((list_high_scores p (betOn test J) (finrank_fin_fun F) small hr c one_le).subset
      fun ν hν => ⟨hν.1.1.1, hν.1.2⟩).weaken fun ν ⟨_, high⟩ Ω ⟨short, few⟩ => ⟨short, .refl .., ?_⟩
    have low := pr_low_score_le test J ν (K - r) (by positivity) high
    have rows : (K : ℝ) ≤ 4 * ((K - r : ℕ) + 1) := by exact_mod_cast (by omega : K ≤ 4 * (K - r + 1))
    have small : (K : ℝ) ≤ 2 ^ p.κ := by exact_mod_cast small
    calc _ ≤ _ := ν.pr_le_add fun x hx => (lt_or_ge _ _).imp_right fun high => And.intro high hx
      _ ≤ _ := add_le_add low few
      _ = (p.N ^ 2 / (4 * ((K - r : ℕ) + 1)) + p.N ^ 5 / 2 ^ p.κ : ℝ) := by congr 1; field_simp; norm_num
      _ ≤ p.N ^ 2 / K + p.N ^ 5 / K := by gcongr
      _ ≤ _ := by rw [← add_div]; gcongr; exact add_le (by decide)
  · calc _ = (p.N ^ 2 + p.N ^ 16 : ℝ) * K := by ring
      _ ≤ _ := by gcongr; exact add_le (by decide)

/-- **The structure cannot last.** Put each structured code into the basis of its list, and apply `list_grows`. -/
theorem no_structured (hr : 2 * r ≤ p.N) (hX : finrank F X ≤ p.N) : structured p test r (2 ^ p.κ) = ∅ := by
  have sizes := p.sizes
  have le_D {c : ℕ} (h : c ≤ 100) : p.N ^ c ≤ p.D := (Nat.pow_le_pow_right (by omega) h).trans p.N_pow_le_D
  have persistent := structured_persistent p test (by omega : r ≤ p.N)
  choose lists few listed using fun K => structured_listed p test (K := K) hr hX
  let 𝔅 : CodeClass F := fun K => {ν | ν ∈ structured p test r K ∧ ∀ hK, ∃ Ω ∈ lists K hK, HasList p ν Ω}
  have rebase {K} (hK : K ≤ 2 ^ p.κ) {ν} (hν : ν ∈ structured p test r K) :
      ∃ e : (Fin K → F) ≃ₗ[F] Fin K → F, ν.map e ∈ 𝔅 K := by
    obtain ⟨Ω, hΩ, short, e, misses⟩ := listed K hK ν hν
    refine ⟨e, structured_invariant p test hν e, fun _ =>
      ⟨Ω, hΩ, short.trans (Nat.pow_le_pow_right two_pos (le_D (by decide))), misses.trans ?_⟩⟩
    gcongr
    exact_mod_cast le_D (by decide)
  have empty : 𝔅 (2 ^ p.κ) = ∅ := by
    refine list_grows ⟨fun ν hν => hν.1.1, fun hω lt small ν hν => ?_⟩ fun K hK => ?_
    · refine (persistent.survives hω lt small ν hν.1).trans (Law.pr_mono _ fun u ⟨ψ, onto, kills, mem⟩ => ?_)
      obtain ⟨e, he⟩ := rebase (lt.le.trans small) mem
      exact ⟨e.toLinearMap ∘ₗ ψ, e.surjective.comp onto, by simpa using kills, he⟩
    · refine CanName.mono ⟨lists K hK, few K hK, fun ν hν => hν.2 hK⟩ ?_
      have : p.κ * p.N ^ 17 ≤ p.D :=
        (Nat.mul_le_mul_right _ (by omega)).trans ((pow_succ' p.N 17).ge.trans (le_D (by decide)))
      rw [← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right K this
  exact Set.eq_empty_of_forall_notMem fun ν hν => (rebase le_rfl hν).elim fun e he => empty.le he

/-- **The next row looks uniform.** Shorten a large code of small bias to dimension `r`. The relations among the kept
vectors, after one more shortening, hardly depend on whether it is made at a row or at a uniform vector. -/
theorem next_row_looks_uniform {k₀ : ℕ} {β : ℝ} {ν : Law (Fin k₀ → F)} (smallBias : SmallBias F β ν) (β_nonneg : 0 ≤ β)
    (β_le : β ≤ p.β) (independent : k₀ * β ≤ 1 / p.N) (large : 2 ^ p.κ ≤ k₀) (hr : 2 * r ≤ p.N)
    (hX : finrank F X ≤ p.N) (J : X →ₗ[F] Fin k₀ → F) :
    Close (9 / p.N) ((randomSpan F ν (k₀ - r)).bind fun U => ν.map fun x => (U ⊔ span F {x}).comap J)
      ((randomSpan F ν (k₀ - r)).bind fun U => (unif (Fin k₀ → F)).map fun x => (U ⊔ span F {x}).comap J) := by
  refine close_of_pr_le fun test => ?_
  have N_pos := p.N_pos_real
  have N_le := p.N_le_two_pow
  have survives := advantage_survives test (smallBias.flat β_nonneg) β_nonneg J (by omega : r ≤ 2 ^ p.κ) large
    (t := 4 / p.N + (2 ^ p.κ : ℕ) * (1 / p.N / 2 ^ p.κ)) (by positivity)
  rw [runPr, Law.pr_eq_zero _ fun u ⟨ψ, onto, _, high⟩ =>
    (no_structured p test hr hX).le ⟨(smallBias.mono β_le).map onto, _, high⟩] at survives
  have room : (2⁻¹ : ℝ) ^ 2 ^ p.κ ≤ 1 / p.N := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le N_pos (by exact_mod_cast N_le.trans Nat.lt_two_pow_self.le)
  rw [← sub_le_iff_le_add']
  calc _ = advantage test J ν (k₀ - r) := by
        rw [advantage, funext (score_betOn test J ν _), Law.ex_sub, Law.ex_const]
        exact congrArg (· - _) (Law.ex_comm ..)
    _ ≤ 4 / p.N + (2 ^ p.κ : ℕ) * (1 / p.N / 2 ^ p.κ) + 0 + 2 * (1 / p.N + 1 / p.N) := survives.trans (by gcongr)
    _ = 9 / p.N := by push_cast; field_simp; norm_num

end RandomShortening
