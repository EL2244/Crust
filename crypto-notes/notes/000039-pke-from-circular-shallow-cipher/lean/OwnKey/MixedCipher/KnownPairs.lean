import OwnKey.MixedCipher.Gate

/-! # What can be made from known plaintexts

The reduction has random plaintext–ciphertext pairs, and uses them to sample from distributions that depend on the
unknown key k. Its errors are proportional to k', and they add up from step to step.

Such a bound is worthless for a typical k'. But enough values of k' are small. So if key recovery is hard, then nothing
that can be sampled in this way gives k away. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {n S S' T Z : ℕ} {A B C : Type} [Bits A] [Bits B] [Bits C] {P : Str n → Str n}

/-- One may ignore all but the first S pairs. -/
theorem examples_take (le : S ≤ S') (E : Str n → Str n) :
    ((examples S' E).map fun pairs i => pairs (Fin.castLE le i)) = examples S E :=
  law_comp (law_restrict (Fin.castLE_injective le)) fun x i => (x i, E (x i))

/-- Given an input `a` and S known pairs under the key (k, k'), a circuit of size S samples from `μ k a`, with a
statistical error of at most S k'/2^n. -/
def CanSample (P : Str n → Str n) (μ : Str n → A → Law B) (S : ℕ) : Prop :=
  ∃ sample : A × (Fin S → Str n × Str n) → B, HasCirc sample S ∧ ∀ k k' a,
    Close (S * (num k' / 2 ^ n)) ((examples S (mixedCipher P (k, k'))).map fun pairs => sample (a, pairs)) (μ k a)

namespace CanSample
variable {μ : Str n → A → Law B}

/-- The sampler need not use all the pairs. -/
theorem of_fewer_pairs {q : ℕ} {sample : A × (Fin q → Str n × Str n) → B} (size : HasCirc sample S) (few : q ≤ S)
    (close : ∀ k k' a,
      Close (q * (num k' / 2 ^ n)) ((examples q (mixedCipher P (k, k'))).map fun pairs => sample (a, pairs)) (μ k a)) :
    CanSample P μ S := by
  refine ⟨fun p => sample (p.1, fun i => p.2 (Fin.castLE few i)), size.comp_proj (by fun_prop), fun k k' a => ?_⟩
  have close := close k k' a
  rw [← examples_take few] at close
  exact close.mono (by gcongr)

theorem mono (h : CanSample P μ S) (le : S ≤ S') : CanSample P μ S' :=
  let ⟨_, size, close⟩ := h
  of_fewer_pairs (size.mono le) le close

theorem congr {ν : Str n → A → Law B} (h : CanSample P μ S) (same : ∀ k a, ν k a = μ k a) : CanSample P ν S :=
  funext₂ same ▸ h

theorem of_circuit {f : A → B} (size : HasCirc f S) : CanSample P (fun _ a => .pure (f a)) S :=
  ⟨fun p => f p.1, size.comp_proj IsProj.id.fst, fun _ _ a => .of_eq (Law.map_const _ (f a)) (by positivity)⟩

theorem comp_proj (h : CanSample P μ S) {f : C → A} (free : IsProj f) : CanSample P (fun k c => μ k (f c)) S :=
  let ⟨sample, size, close⟩ := h
  ⟨fun p => sample (f p.1, p.2), size.comp_proj (by fun_prop), fun k k' c => close k k' (f c)⟩

/-- One sampler after another, each with its own pairs. -/
theorem bind {ν : Str n → A × B → Law C} (first : CanSample P μ S) (second : CanSample P ν S') :
    CanSample P (fun k a => (μ k a).bind fun b => ν k (a, b)) (S + S') := by
  obtain ⟨f, f_size, f_close⟩ := first
  obtain ⟨g, g_size, g_close⟩ := second
  let Input := A × (Fin (S + S') → Str n × Str n)
  have early : IsProj fun p : Input => (p.1, fun i => p.2 (Fin.castAdd S' i)) := by unfold Input; fun_prop
  have late : IsProj fun q : Input × B => ((q.1.1, q.2), fun i => q.1.2 (Fin.natAdd S i)) := by
    unfold Input; fun_prop
  refine ⟨_, (f_size.comp_proj early).share (g_size.comp_proj late), fun k k' a => ?_⟩
  have both := (f_close k k' a).bind_bind fun b => g_close k k' (a, b)
  rw [Nat.cast_add, add_mul, examples, ← law_equiv (Fin.appendEquiv S S'), law_prod]
  simpa [examples, Fin.appendEquiv] using both

/-- A sampler followed by a circuit. -/
theorem map (h : CanSample P μ S) {f : A × B → C} (size : HasCirc f S') :
    CanSample P (fun k a => (μ k a).map fun b => f (a, b)) (S + S') := h.bind (of_circuit size)

/-- Samplers side by side, each with its own pairs. -/
theorem pi {ι : Type} [Fintype ι] {μ : ι → Str n → A → Law B} (h : ∀ i, CanSample P (μ i) S) :
    CanSample P (fun k a => Law.pi fun i => μ i k a) (Fintype.card ι * S) := by
  choose f size close using h
  obtain ⟨e⟩ : Nonempty (ι × Fin S ≃ Fin (Fintype.card ι * S)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  refine ⟨fun p i => f i (p.1, fun t => p.2 (e (i, t))), .pi_const fun i => (size i).comp_proj (by fun_prop),
    fun k k' a => ?_⟩
  have all := Close.pi fun i => close i k k' a
  simp only [examples, law_map, ← law_pi_eq_pi] at all
  rw [← law_equiv ((e.symm.arrowCongr (.refl _)).trans (.curry ..))] at all
  exact all.mono (by simp [mul_assoc])

end CanSample

/-- **Lemma 9.2**, in these terms. From the labels L₁ and L₂ of two known bits one can sample a label of their AND. -/
theorem canSample_and {P : Equiv.Perm (Str n)} (size : HasSize P T) (b₁ b₂ : F2) :
    CanSample P (fun k (L : Str n × Str n) =>
      law fun ρ => (ρ, andMask P (L.1 + b₁ • k) (L.2 + b₂ • k) ρ + (b₁ * b₂) • k)) (160 * T) := by
  have circuit := (hasCirc_evaluateAnd (max_le size.length_le size.two_le) size.forward).comp_proj
    ((IsProj.const (b₁, b₂)).prodMk .id)
  refine .of_fewer_pairs circuit (by linarith [size.two_le]) fun k k' L => ?_
  have correct := evaluateAnd_correct P k k' (L.1 + b₁ • k) (L.2 + b₂ • k) b₁ b₂
  rw [LinearBits.add_add_cancel_right, LinearBits.add_add_cancel_right, mul_div_assoc] at correct
  exact correct.mono (by gcongr; norm_num)

/-! ## The key cannot be sampled -/

namespace KeyRecoveryIsHard

theorem fewer_pairs (hard : KeyRecoveryIsHard P Z) (few : S ≤ Z) {attack : (Fin S → Str n × Str n) → Str n × Str n}
    (size : HasCirc attack Z) :
    ((unif _).ex fun key => (examples S (mixedCipher P key)).pr fun pairs => attack pairs = key) ≤ 1 / Z := by
  simp only [← examples_take few]
  exact hard _ (size.comp_proj (by fun_prop))

theorem mono {Z' : ℕ} (hard : KeyRecoveryIsHard P Z) (pos : 0 < Z') (le : Z' ≤ Z) : KeyRecoveryIsHard P Z' :=
  fun _ size => (hard.fewer_pairs le (size.mono le)).trans (by gcongr)

/-- It is as hard to find k alone, since k' follows from k and one pair. -/
theorem first_key (hard : KeyRecoveryIsHard P Z) (hP : HasCirc P T) (pos : 0 < S) (fits : S + T + 8 * n ≤ Z)
    {attack : (Fin S → Str n × Str n) → Str n} (size : HasCirc attack S) :
    ((unif _).ex fun k' => (unif _).ex fun k => (examples S (mixedCipher P (k, k'))).pr (attack · = k)) ≤ 1 / Z := by
  have input := IsProj.id (α := (Fin S → Str n × Str n) × Str n)
  have pair := (IsProj.apply (⟨0, pos⟩ : Fin S)).comp input.fst
  have k := input.snd.wiring
  have k' := hasCirc_subMod pair.snd.wiring (hP.comp (pair.fst.wiring.add k))
  refine le_trans ?_ (hard.fewer_pairs (by omega) ((size.share (k.prodMk k')).mono (by simp; omega)))
  rw [ex_unif_pair, Law.ex_comm]
  refine Law.ex_mono _ fun k => Law.ex_mono _ fun k' => Law.pr_mono (unif _) fun x (found : attack _ = k) => ?_
  exact Prod.ext found (by simp only [found]; exact addMod_subMod_cancel_left ..)

/-- **There are enough small keys** (Step 4 of Proposition 9.4). A guess that can be sampled is rarely equal to k.
Indeed, for a fraction 1/(SM) of all k' the sampler errs by at most 1/M. -/
theorem cannot_sample_key (hard : KeyRecoveryIsHard P Z) (hP : HasCirc P T) {guess : Str n → A → Law (Str n)}
    (sampler : CanSample P guess S) (a : A) {M : ℕ} (S_pos : 0 < S) (M_pos : 0 < M)
    (fits : S * M * M + T + 8 * n ≤ Z) : ((unif _).ex fun k => (guess k a).pr (· = k)) ≤ 2 / M := by
  obtain ⟨sample, size, close⟩ := sampler
  have SM_pos : 0 < S * M := by positivity
  have S_le : S ≤ S * M * M := (Nat.le_mul_of_pos_right _ M_pos).trans (Nat.le_mul_of_pos_right _ M_pos)
  set p := (unif _).ex fun k => (guess k a).pr (· = k)
  -- The sampler is an attack on the cipher, so on average over k' it rarely succeeds.
  let success (k' : Str n) :=
    (unif _).ex fun k => (examples S (mixedCipher P (k, k'))).pr fun pairs => sample (a, pairs) = k
  have rarely : (unif _).ex success ≤ 1 / (S * M * M : ℕ) :=
    (hard.first_key hP S_pos (by omega) (size.comp_proj (by fun_prop))).trans (by gcongr; omega)
  -- For a small k' it succeeds almost as often as the guess is right.
  have small_key (k' : Str n) (small : num k' / 2 ^ n ≤ (1 / (S * M : ℕ) : ℝ)) : p - 1 / M ≤ success k' := by
    have error : S * (num k' / 2 ^ n : ℝ) ≤ 1 / M :=
      (mul_le_mul_of_nonneg_left small S.cast_nonneg).trans_eq (by push_cast; field_simp)
    linarith [(abs_le.1 ((unif _).abs_ex_sub_le_const fun k => close k k' a (· = k) : |success k' - p| ≤ _)).1]
  -- If that were often, Markov's inequality would leave too few small keys.
  by_contra! often
  have gap : 1 / M < p - 1 / M := by linear_combination often
  have M_inv : (0 : ℝ) < 1 / M := by positivity
  refine lt_irrefl (1 / (S * M : ℕ) : ℝ) ?_
  calc _ ≤ (unif _).pr fun k' => p - 1 / M ≤ success k' :=
        (le_pr_small (div_le_one_of_le₀ (Nat.one_le_cast.2 SM_pos) (by positivity))).trans (Law.pr_mono _ small_key)
    _ ≤ (unif _).ex success / (p - 1 / M) :=
        Law.pr_ge_le _ (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) (M_inv.trans gap)
    _ ≤ 1 / (S * M * M : ℕ) / (p - 1 / M) := div_le_div_of_nonneg_right rarely (M_inv.trans gap).le
    _ < 1 / (S * M * M : ℕ) / (1 / M) := div_lt_div_of_pos_left (by positivity) M_inv gap
    _ = _ := by push_cast; field_simp

end KeyRecoveryIsHard
end OwnKey
