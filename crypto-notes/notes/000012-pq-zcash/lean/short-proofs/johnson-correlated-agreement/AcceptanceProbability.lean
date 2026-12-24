import MainSoundness
/-! From doomed states to a probability, and the round errors of the modelled verifier at the sizes of shape9. -/
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false

/-- The best acceptance probability of any prover. -/
noncomputable def val : Game → ℝ
  | .done acc => if acc then 1 else 0
  | .round _ C fc _ k => ⨆ m, (∑ c ∈ @univ C fc, val (k m c)) / @Fintype.card C fc

/-- At most r rounds, each with claimed error at most ε. -/
def Small (ε : ℝ) : Game → ℕ → Prop
  | .done _, _ => True
  | .round _ _ _ eps k, r => ∃ r', r = r' + 1 ∧ eps ≤ ε ∧ ∀ m c, Small ε (k m c) r'

theorem val_le_one : ∀ g, val g ≤ 1
  | .done _ => by unfold val; split <;> norm_num
  | .round _ C fc _ k => Real.iSup_le (fun m => div_le_one_of_le₀
      ((sum_le_card_nsmul _ _ 1 fun c _ => val_le_one (k m c)).trans (by simp)) (by positivity)) zero_le_one

theorem val_le {ε : ℝ} (e : 0 ≤ ε) : ∀ g r, Doomed g → Small ε g r → val g ≤ r * ε
  | .done acc, r, d, _ => by unfold val; rw [if_neg d]; positivity
  | .round _ C fc eps k, _, d, ⟨r, rfl, s, t⟩ => Real.iSup_le (fun m => by
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      calc _ ≤ ∑ c ∈ @univ C fc, (r * ε + if ¬ Doomed (k m c) then 1 else 0) := sum_le_sum fun c _ => by
            by_cases h : Doomed (k m c)
            · simpa [h] using val_le e _ r h (t m c)
            · have := val_le_one (k m c); have : 0 ≤ (r : ℝ) * ε := by positivity
              simp only [h, not_false_eq_true, if_true]; linarith
        _ = Fintype.card C * (r * ε) + #(univ.filter fun c => ¬ Doomed (k m c)) := by
            rw [sum_add_distrib, ← sum_filter]; simp
        _ ≤ _ := by
            have := d m; have := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) (Fintype.card C))
            push_cast; linarith) (by positivity)

/-- A round that claims an error of 1 or more is doomed whatever follows, so nothing is accepted without a bad challenge. -/
theorem no_accept_of_one_le {M C fc eps k} (h : 1 ≤ eps) : ¬ AcceptNoBad (.round M C fc eps k) := fun a =>
  not_doomed_of_accept a fun m => (Nat.cast_le.2 (card_le_univ _)).trans (le_mul_of_one_le_left (by positivity) h)

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] {ε : ℝ}
theorem rnd_small {M n} {k : M → F → Game} {r} (h : n / Fintype.card F ≤ ε) (t : ∀ m c, Small ε (k m c) r) : Small ε (rnd M n k) (r + 1) :=
  ⟨r, rfl, h, t⟩
theorem plain_small {L : ℕ} {msg : ℕ → F → V} (h : ((2 : ℕ) : ℝ) * L / Fintype.card F ≤ ε) {r} :
    ∀ k c K, (∀ x c, Small ε (K x c) r) → Small ε (plain L msg k c K) (r + k)
  | 0, _, _, t => t _ _
  | k + 1, _, _, t => rnd_small h fun _ _ => plain_small h k _ _ fun _ _ => t _ _
theorem eqr_small {L : ℕ} {msg : ℕ → F → V} (h : ((2 : ℕ) : ℝ) * L / Fintype.card F ≤ ε) {r} :
    ∀ k p c K, (∀ x c, Small ε (K x c) r) → Small ε (eqr L msg k p c K) (r + k)
  | 0, _, _, _, t => t _ _
  | k + 1, _, _, _, t => rnd_small h fun _ _ => eqr_small h k _ _ _ fun _ _ => t _ _
theorem folds_small {P : Type} [Fintype P] {c : Code F P} {msg : ℕ → F → V} (h : (c.Bscaled + (2 : ℕ) * c.L) / Fintype.card F ≤ ε) {r} :
    ∀ k v K, (∀ x c, Small ε (K x c) r) → Small ε (folds c msg k v K) (r + k)
  | 0, _, _, t => t _ _
  | k + 1, _, _, t => rnd_small h fun _ _ => folds_small h k _ _ fun _ _ => t _ _
theorem query_small {P : Type} [Fintype P] {c : Code F P} {L : ℕ} {M K r}
    (h : 1 / 2 ^ c.g * ((((c.A : ℝ) - 1) / (c.t * c.s)) ^ c.t + (c.t + 1) * L / Fintype.card F) ≤ ε)
    (t : ∀ m x y, Small ε (K m x y) r) : Small ε (query c L M K) (r + 1) :=
  ⟨r, rfl, h, fun _ _ => by dsimp only; split; exacts [t _ _ _, trivial]⟩
end LeafProofGame

namespace CorrAgreeCount
open LeafProofGame
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
/-- the two levels of shape9 -/
def par9 (w0 : Fin 48 × Fin (2 ^ 12) → F) (w1 : Fin 28 × Fin (2 ^ 12) → F) : List ℕ → Par F
  | [] => Lv.par ⟨4,12,28,19,7657,3453,51740,114505573⟩ 511 w1
  | _ => Lv.par ⟨6,12,48,18,40135,4845,23739,73756337⟩ 8191 w0
theorem c9 : Fintype.card (Idx 9 []) = 512 := card_cube 9
theorem c13 : Fintype.card (Idx 9 [4]) = 8192 := (Fintype.card_prod (Cube 4) (Idx 9 [])).trans (by rw [c9, card_cube]; rfl)

theorem small9 (q : Fintype.card F = 2 ^ 192) (w0 w1) (R : Rel F (Idx 9 [4]) 6)
    (s : R.n = 62 ∧ R.nb = 11 ∧ R.h = 2 ∧ R.mm = 31 ∧ R.Ln = 2) (pad pad8 u uG) :
    Small (1 / 2 ^ 128) (iopZK (rs 9 512 (par9 w0 w1)) [4] R pad pad8 u uG) (0 + 9 + 1 + 4 + 1 + 1 + 1 + 6 + 1 + 1 + R.Y + 1 + 1 + R.X + 1 + 1) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  have L0 : ((rs 9 512 (par9 w0 w1)).code [4]).L = 15619 := by simp only [rs, c13, par9, Lv.par]; decide +kernel
  have L1 : ((rs 9 512 (par9 w0 w1)).code []).L = 34033 := by simp only [rs, c9, par9, Lv.par]; decide +kernel
  have b0 : bound (Lv.n ⟨6,12,48,18,40135,4845,23739,73756337⟩) 8191 40135 23739 73756337 ≤ 2 ^ 59 := by decide +kernel
  have b1 : bound (Lv.n ⟨4,12,28,19,7657,3453,51740,114505573⟩) 511 7657 51740 114505573 ≤ 2 ^ 58 := by decide +kernel
  have B0 : ((rs 9 512 (par9 w0 w1)).code [4]).Bscaled ≤ 2 ^ 60 := by
    have : (((rs 9 512 (par9 w0 w1)).code [4]).N : ℝ) ≤ 2 ^ 59 := by exact_mod_cast b0
    rw [Code.Bscaled, q, div_le_iff₀ (by norm_num)]; exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have B1 : ((rs 9 512 (par9 w0 w1)).code []).Bscaled ≤ 2 ^ 60 := by
    have : (((rs 9 512 (par9 w0 w1)).code []).N : ℝ) ≤ 2 ^ 58 := by exact_mod_cast b1
    rw [Code.Bscaled, q, div_le_iff₀ (by norm_num)]; exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have f0 : (((rs 9 512 (par9 w0 w1)).code [4]).Bscaled + (2 : ℕ) * ((rs 9 512 (par9 w0 w1)).code [4]).L) / Fintype.card F ≤ 1 / 2 ^ 128 := by
    rw [L0, q, div_le_iff₀ (by positivity)]; exact (add_le_add_left B0 _).trans (by norm_num)
  have f1 : (((rs 9 512 (par9 w0 w1)).code []).Bscaled + (2 : ℕ) * ((rs 9 512 (par9 w0 w1)).code []).L) / Fintype.card F ≤ 1 / 2 ^ 128 := by
    rw [L1, q, div_le_iff₀ (by positivity)]; exact (add_le_add_left B1 _).trans (by norm_num)
  unfold iopZK Rel.piop
  rw [L0]
  refine rnd_small (by rw [q, s2, s3, s5]; norm_num) fun _ _ => rnd_small (by rw [q, s1]; norm_num) fun _ _ => eqr_small (by rw [q]; norm_num) _ _ _ _ fun _ _ => ?_
  simp only [if_true]
  refine rnd_small (by rw [q]; norm_num) fun _ _ => rnd_small (by rw [q, s5]; norm_num) fun _ _ => plain_small (by rw [q]; norm_num) _ _ _ fun _ _ =>
    rnd_small (by rw [q]; norm_num) fun _ _ => ⟨_, rfl, by rw [q, s4]; norm_num, fun _ _ => folds_small f0 _ _ _ fun _ _ => rnd_small f0 fun _ _ => ?_⟩
  unfold tail
  refine rnd_small (by rw [L1, q]; simp only [rs, c13]; norm_num [Nat.choose_two_right]) fun _ _ => query_small (by rw [L1, q]; simp only [rs, par9, Lv.par]; norm_num) fun _ _ _ => folds_small f1 _ _ _ fun _ _ => ?_
  unfold tail
  exact query_small (by rw [q]; simp only [rs, par9, Lv.par]; norm_num) fun _ _ _ => plain_small (by rw [q]; norm_num) _ _ _ fun _ _ => trivial

/-- If the list of the first oracle holds no valid witness, every prover is accepted with probability at most 62 / 2^128. -/
theorem sound9 (q : Fintype.card F = 2 ^ 192) (w0 w1) (h0 : Function.Injective w0) (h1 : Function.Injective w1) (R : Rel F (Idx 9 [4]) 6) (hR : R.Good)
    (s : R.n = 62 ∧ R.nb = 11 ∧ R.h = 2 ∧ R.mm = 31 ∧ R.Ln = 2) (t : R.X = 19 ∧ R.Y = 14) (K : Subfield F)
    (hK : ∀ w ∈ K, ∑ i, R.bits w i * R.β i = w) (hw : ∀ x, w0 x ∈ K) (pad pad8 u uG) (hu : ∀ r x, u r x ∈ K)
    (no : ∀ W G, ((rs 9 512 (par9 w0 w1)).code [4]).In (Sum.elim u fun _ : Unit => uG) (Sum.elim W fun _ => G) → ¬ R.Valid W) :
    val (iopZK (rs 9 512 (par9 w0 w1)) [4] R pad pad8 u uG) ≤ 62 / 2 ^ 128 := by
  have g := shape9_good w0 w1 h0 h1
  have := val_le (by positivity) _ _ (by
    by_contra n
    obtain ⟨W, G, a, b, -⟩ := iopZK_sound _ [4] R (rs_good 9 512 (by norm_num) (by norm_num) (par9 w0 w1) [4] fun k hk => by
      rcases List.suffix_cons_iff.1 hk with rfl | hk
      · exact g.1
      · rw [List.suffix_nil.1 hk]; exact g.2) hR K hK (fun x p => ten_mem K 9 [4] _ (hw x) p) pad pad8 u uG hu n
    exact no W G a b) (small9 q w0 w1 R s pad pad8 u uG)
  rw [t.1, t.2] at this
  exact this.trans (by norm_num)
#print axioms sound9
end CorrAgreeCount
