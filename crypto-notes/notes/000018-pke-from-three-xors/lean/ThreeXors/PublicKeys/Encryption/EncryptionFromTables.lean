import ThreeXors.Compression.Decoding.RandomSpanningList
import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.PublicKeys.Encryption.EncryptionFromCompression
import Foundations.Math.ExpBounds

/-! # Encryption from noisy encodings

A noisy encoding by thin tables and a pseudorandom generator give an encryption scheme that is secure against chosen
ciphertexts (`exists_uCca_of_tables`). As in Theorem 13.8, we get a compression scheme by keeping only the entries at a
random list of points, for enough copies that their majority is right. The list is published with the key. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e small : α → Unif.Tree} {n₁ n₂ n c d σ D z : α → ℕ} {Ω K K' A R : α → Type} [∀ a, Bits (Ω a)]
  [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)]
  [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, AddCommGroup (K a)] [∀ a, LinearBits (K a)]
  [∀ a, Finite (K a)] [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))] [∀ a, AddCommGroup (K' a)]
  [∀ a, LinearBits (K' a)] [∀ a, Finite (K' a)] [∀ a, Bits (A a)] [∀ a, Coded (A a)] [∀ a, Coded (Idx (A a))]
  [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)]
  [∀ a, Finite (R a)] {G : ∀ a, V (n a) → V (n a) × F2}
  {X : ∀ a, SeededTables (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (d a)}

/-- A majority of `N D²` copies with bias `1 / D` errs with probability at most `2^-N`, which meets the margin for every
`Y ≤ 2^N`. -/
private theorem error_le {D N Y : ℕ} (pos : 0 < D) (le : Y ≤ 2 ^ N) : Y * (1 - (1 / D : ℝ) ^ 2) ^ (N * D ^ 2) ≤ 1 := by
  have one : (1 : ℝ) ≤ (D ^ 2 : ℕ) := by exact_mod_cast Nat.pow_pos pos
  have each := Real.one_sub_div_pow_le_exp_neg (n := D ^ 2) (t := 1) one
  rw [one_div_pow, ← Nat.cast_pow, mul_comm N, pow_mul]
  calc _ ≤ Real.exp N * Real.exp (-1) ^ N := by
        gcongr
        · exact pow_nonneg (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ one (by positivity))) _) _
        · exact le_trans (by exact_mod_cast le) (two_pow_le_exp N)
        · exact pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ one (by positivity))) _
    _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp

/-- Bounds the size of the circuit that writes `q` copies of an encoding at the listed points. Up to a small factor, it
is the cost `σ` of one entry times the sum of the length `P` of a program, the number `r` of coins and the dimension
`d`. -/
private theorem compression_size_le {q D d z σ r P : ℕ} (pos : 0 < σ) (cells : 0 < P) :
    q * (4 * D * (d + z + D) * (σ + 2) + r) + P ≤ (q * (12 * D * (1 + z + D) + 1) + 1) * (σ * (P + r + d)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = P + r + d := ⟨_, rfl⟩
  have le {x : ℕ} (h : x ≤ c) : x ≤ σ * c := h.trans (Nat.le_mul_of_pos_left c pos)
  have list : d + z + D ≤ (1 + z + D) * c := by
    have := Nat.le_mul_of_pos_right z (show 0 < c by omega)
    have := Nat.le_mul_of_pos_right D (show 0 < c by omega)
    simp only [add_mul]
    omega
  rw [← hc]
  calc _ ≤ q * (4 * D * ((1 + z + D) * c) * (3 * σ) + σ * c) + σ * c := by
        gcongr
        exacts [by omega, le (by omega), le (by omega)]
    _ = _ := by ring

/-- **Encryption from a noisy encoding** `X` with bias `1 / D` and a generator `G`. The encoding must compress: the cost
`σ` of one entry, times the sum of the lengths of its inputs and the dimension `d`, is smaller than the table by a
factor `Y`. The cost `Z₀` of processing the seeds is shared by `2^m` tables. Each of the two published strings is bad
with probability at most `2^-z`. -/
theorem exists_uCca_of_tables (le : PTree e small) (tables : UTables e X σ) (rows : PTime small n₁)
    (cols : PTime small n₂) (step : UStep small G c) (hD : PTime small D) (hz : PTime small z) :
    ∃ Z₀, PBound e Z₀ ∧ ∀ {m : α → ℕ}, PTime small m → (PBound e fun a => 2 ^ m a) →
      ∃ Y Z, PBound small Y ∧ PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E => 0 < D a → (X a).Correct (D a) (1 / D a) →
        0 < σ a → Z₀ a < 2 ^ m a →
        Y a * (σ a * (len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) + len (R a) + d a)) ≤ 2 ^ (n₁ a + n₂ a) →
        ∀ S S' ε, (X a).Secure S ε → Pseudorandom S ε (G a) → (S' + 1) * Z a ≤ S →
          E.Correct (1 / 2 ^ n a + 2 / 2 ^ z a) ∧ E.Secure S' ((S' + 1) * Z a * (ε + 1 / 2 ^ n a) + 2 / 2 ^ z a) := by
  have dim := tables.dim
  have rows' := tables.rows
  have cols' := tables.cols
  have hD' := hD.pull id le
  have hz' := hz.pull id le
  -- The list has `M` points, and `q` copies vote.
  let M (a : α) := 4 * D a * (d a + z a + D a)
  let q (a : α) := (n₁ a + n₂ a) * D a ^ 2
  have hM : PTime e M := by unfold M; ptime
  have hq : PTime small q := by unfold q; ptime
  have lists : PSpace e fun a => Fin (M a) → V (n₁ a) × V (n₂ a) := by ptime
  -- Each list gives a compression scheme, and so an encryption scheme.
  obtain ⟨solve, solves, texts⟩ := tables.exists_uTexts hM (hq.pull id le)
  obtain ⟨Z₅, hZ₅, sized⟩ := tables.exists_sized
  have up : PTree (fun p : Σ a, Fin (M a) → V (n₁ a) × V (n₂ a) => small p.1) fun p => small p.1 := .self
  obtain ⟨Z₀, hZ₀, cca⟩ := exists_encryption_of_compression (le.pull _ ptree_ext) texts (rows.pull _ up)
    (cols.pull _ up) ⟨step.seed.pull _ up, step.size.pull _ up, step.progs.pull _ up⟩ (hD.pull _ up) (hz.pull _ up)
  obtain ⟨Z₀', hZ₀', seeds⟩ := hZ₀.exists_forall_le lists.bounded
  refine ⟨Z₀', hZ₀', fun {m} hm contexts => ?_⟩
  obtain ⟨Y, Z₃, ⟨i, hY⟩, hZ₃, ω, k, ρ, ct, E, hE, system⟩ := cca (hm.pull _ up) (contexts.pull _ ptree_ext)
  obtain ⟨Z₃', hZ₃', bound⟩ := hZ₃.exists_forall_le lists.bounded
  -- Draw the list with the key.
  obtain ⟨Z₄, hZ₄, ω', k', ρ', ct', E', hE', drawn⟩ := hE.exists_draw lists
  have points := tables.points
  have size : PBound small fun a => (small a).size := .size
  have factors : PBound small fun a => q a * (12 * D a * (1 + z a + D a) + 1) + 1 :=
    PTime.pbound (by unfold q; ptime)
  refine ⟨fun a => (((small a).size + 1) ^ i + 1) * (2 * (q a * (12 * D a * (1 + z a + D a) + 1) + 1)),
    fun a => (2 ^ (n₁ a + n₂ a) + Z₃' a + Z₄ a + Z₅ a + 2) ^ 6,
    (((size.add (.const 1)).pow i).add (.const 1)).mul ((PBound.const 2).mul factors), by ptime,
    ω', k', ρ', ct', E', hE', fun a pos correct point context saving S S' ε secure safe room => ?_⟩
  beta_reduce at saving room ⊢
  have nonneg := safe.nonneg
  have cells : 0 < len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) := by simp [len_prod, len_fun]
  have maker := compression_size_le (q := q a) (D := D a) (d := d a) (z := z a) (r := len (R a)) point cells
  replace system (J) := system ⟨a, J⟩
  replace hY (J) := hY ⟨a, J⟩
  dsimp only [id] at system hY
  -- `Z₁` is the size of the circuit that compresses, and `W` bounds every size and every loss.
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁, Z₁ = q a * (M a * (σ a + 2) + len (R a)) + len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) :=
    ⟨_, rfl⟩
  rw [← hZ₁] at maker
  generalize ((small a).size + 1) ^ i = Y' at hY saving
  replace saving : (Y' + 1) * (2 * Z₁) ≤ 2 ^ (n₁ a + n₂ a) :=
    le_trans (by rw [mul_assoc, mul_assoc]; gcongr) saving
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (n₁ a + n₂ a) + Z₃' a + Z₄ a + Z₅ a + 2 := ⟨_, rfl⟩
  rw [← hW] at room ⊢
  have one : 0 < Z₁ := by omega
  have table : 2 * Z₁ ≤ 2 ^ (n₁ a + n₂ a) := (Nat.le_mul_of_pos_left _ Y'.succ_pos).trans saving
  have factor : Y' ≤ 2 ^ (n₁ a + n₂ a) := Y'.le_succ.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans saving)
  have copies : q a * (M a * (σ a + 1)) ≤ Z₁ := hZ₁ ▸ le_add_right (by gcongr; exact le_add_right (by gcongr; omega))
  have many : q a ≤ Z₁ := hZ₁ ▸ le_add_right (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨two, h₁, h₃, h₄, h₅, h₆⟩ : 2 ≤ W ∧ q a * (M a * (σ a + 1)) ≤ W ∧ Z₃' a ≤ W ∧ Z₄ a ≤ W ∧ Z₅ a ≤ W ∧
    q a + 1 ≤ W := by omega
  have size : ((S' + 1) * W + 1) * W + 3 * W ≤ S := le_trans (by rw [mul_comm _ (W ^ 6)]; monomial_bound two) room
  have add (x : ℝ) : x + 2 / 2 ^ z a = x + 1 / 2 ^ z a + 1 / 2 ^ z a := by ring
  rw [add, add]
  -- Few lists fail to determine the tables, so it remains to treat the others.
  refine drawn a ((S' + 1) * W) S' _ _ _ (by positivity) (by positivity) (le_trans (Law.pr_mono _ fun J bad spans => ?_)
    (SeededTables.pr_not_spans (X a) pos le_rfl)) (by gcongr)
  have le := (bound ⟨a, J⟩).trans h₃
  have short : Z₀ ⟨a, J⟩ + 2 ^ m a * Z₁ + 1 ≤ 2 ^ m a * Z₁ + 2 ^ m a * Z₁ := by
    have := Nat.le_mul_of_pos_right (2 ^ m a) one
    have : Z₀ ⟨a, J⟩ ≤ Z₀' a := seeds ⟨a, J⟩
    omega
  subst hZ₁
  -- For such a list the compression scheme is correct, has both margins, and is secure.
  obtain ⟨right, safe'⟩ := system J _ pos (correct.texts (by positivity) (solves a) spans)
    (error_le pos ((hY J).trans factor)) ((Nat.mul_le_mul ((hY J).trans (Y'.le_add_right 1)) short).trans
      (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_left (2 ^ m a) saving).trans_eq (pow_add ..).symm)))
    (((S' + 1) * W + 1) * W) ((S' + 1) * W) _ (secure.texts (sized a) (by omega))
    (safe.mono (by omega) (le_mul_of_one_le_left nonneg (le_add_of_nonneg_left (q a).cast_nonneg)))
    (Nat.mul_le_mul_left _ le)
  refine bad ⟨right, fun τ _ A₁ A₂ q₁ q₂ => (safe' τ A₁ A₂ q₁ q₂).trans (add_le_add_left ?_ _)⟩
  -- The losses multiply to at most W⁶.
  have loss : ((S' + 1) * W + 1) * Z₃ ⟨a, J⟩ * (q a + 1) ≤ W ^ 6 * (S' + 1) := by
    generalize q a + 1 = q' at h₆
    monomial_bound two
  exact_mod_cast loss_le nonneg (by positivity) (Nat.succ_pos _) (loss.trans_eq (mul_comm ..))

end Pke.IndependentFactors
