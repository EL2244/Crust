import ThreeXors.Compression.Decoding.RandomSpanningList
import ThreeXors.PublicKeys.Obfuscation.ObfuscatorFromShortEncodings

/-! # Obfuscation from biased tables

This file joins the last step of Theorem 13.8 to Theorem 14.3. It starts from encodings that are whole tables
(`SeededTables`): they lie in a space of small dimension and are biased towards the table of the program. They are
compressed to their entries at a random list of points, and repeated so that their majority rarely errs. The list
becomes a part of the common random string of the obfuscator (`obfuscation_of_biased_tables`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Pke.Keys Pke.IndependentFactors Unif

/-- The first condition of the margin. The majority of N D² copies of bias 1/D errs with probability at most 2^-N, which
offsets any factor `Y ≤ 2^N`. -/
theorem error_le {D N Y : ℕ} (pos : 0 < D) (le : Y ≤ 2 ^ N) : Y * (1 - (1 / D : ℝ) ^ 2) ^ (N * D ^ 2) ≤ 1 := by
  have one : (1 : ℝ) ≤ (D ^ 2 : ℕ) := by exact_mod_cast Nat.pow_pos pos
  have each := Real.one_sub_div_pow_le_exp_neg (n := D ^ 2) (t := 1) one
  rw [one_div_pow, ← Nat.cast_pow, mul_comm N, pow_mul]
  calc _ ≤ Real.exp N * Real.exp (-1) ^ N := by
        gcongr
        · exact pow_nonneg (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ one (by positivity))) _) _
        · exact le_trans (by exact_mod_cast le) (two_pow_le_exp N)
        · exact pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ one (by positivity))) _
    _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp

/-- The circuit for `q` copies of an encoding at 4D (d + z + D) points has size σ (P + r + d), up to a small factor.
Here one entry costs `σ` gates, a program has `P` bits, a copy has `r` coins, and the space has dimension `d`. -/
theorem maker_le {q D d z σ r P : ℕ} (pos : 0 < σ) (cells : 0 < P) :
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

variable {α : Type} {e small : α → Unif.Tree} {n₁ n₂ n c d σ D z l' s' : α → ℕ} {Ω K K' A R : α → Type}
  [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)]
  [∀ a, Finite (Ω a)] [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, AddCommGroup (K a)]
  [∀ a, LinearBits (K a)] [∀ a, Finite (K a)] [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))]
  [∀ a, AddCommGroup (K' a)] [∀ a, LinearBits (K' a)] [∀ a, Finite (K' a)] [∀ a, Bits (A a)] [∀ a, Coded (A a)]
  [∀ a, Coded (Idx (A a))] [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)]
  [∀ a, LinearBits (R a)] [∀ a, Finite (R a)] {G : ∀ a, V (n a) → V (n a) × F2}
  {X : ∀ a, SeededTables (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (d a)}

/-- Biased tables and a generator give an obfuscator with a common random string. The main condition is that the cost
`σ` of one entry, times the length of a program and its coins plus the dimension `d`, is a factor `Y` below the size of
a table. The list of points and the shift that removes the error each fail with probability 2^-z. -/
theorem obfuscation_of_biased_tables (le : PTree e small) (tables : UTables e X σ) (rows : PTime small n₁)
    (cols : PTime small n₂) (step : UStep small G c) (hD : PTime small D) (hz : PTime small z)
    (hl' : PTime small l') (hs' : PTime small s') :
    ∃ Z₀, PBound e Z₀ ∧ ∀ {m : α → ℕ}, PTime small m → (PBound e fun a => 2 ^ m a) →
      ∃ Y Z, PBound small Y ∧ PBound e Z ∧ ExistsUPub e l' s' fun a _ _ _ O =>
        0 < D a → (X a).Correct (D a) (1 / D a) → 0 < σ a → Z₀ a < 2 ^ m a →
        Y a * (σ a * (len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) + len (R a) + d a)) ≤ 2 ^ (n₁ a + n₂ a) →
        ∀ S S' ε, (X a).Secure S ε → Pseudorandom S ε (G a) → (S' + 1) * Z a ≤ S →
          Good O S' (2 ^ l' a * (Z a * ε)) (1 / 2 ^ z a + 1 / 2 ^ z a) := by
  have dim := tables.dim
  have rows' := tables.rows
  have cols' := tables.cols
  have hD' := hD.pull id le
  have hz' := hz.pull id le
  -- Each list of `M` points gives a compression scheme, with `q` copies of every encoding.
  let M (a : α) := 4 * D a * (d a + z a + D a)
  let q (a : α) := (n₁ a + n₂ a) * D a ^ 2
  have hM : PTime e M := by unfold M; ptime
  have hq : PTime small q := by unfold q; ptime
  have lists : PSpace e fun a => Fin (M a) → V (n₁ a) × V (n₂ a) := by ptime
  obtain ⟨solve, solves, texts⟩ := tables.exists_uTexts hM (hq.pull id le)
  obtain ⟨Z₅, hZ₅, sized⟩ := tables.exists_sized
  -- Theorem 14.3 gives an obfuscator for each list, with bounds that hold for all lists at once.
  have up : PTree (fun p : Σ a, Fin (M a) → V (n₁ a) × V (n₂ a) => small p.1) fun p => small p.1 := .self
  obtain ⟨Z₀, hZ₀, obfuscate⟩ :=
    obfuscation_of_compression_scheme (le.pull _ ptree_ext) texts (rows.pull _ up) (cols.pull _ up)
      ⟨step.seed.pull _ up, step.size.pull _ up, step.progs.pull _ up⟩
      (hD.pull _ up) (hz.pull _ up) (hl'.pull _ up) (hs'.pull _ up)
  obtain ⟨Z₀', hZ₀', seeds⟩ := hZ₀.exists_forall_le lists.bounded
  refine ⟨Z₀', hZ₀', fun {m} hm contexts => ?_⟩
  obtain ⟨Y, Z₃, ⟨i, hY⟩, hZ₃, ω, ρ, ct, E, hE, system⟩ := obfuscate (hm.pull _ up) (contexts.pull _ ptree_ext)
  obtain ⟨Z₃', hZ₃', bound⟩ := hZ₃.exists_forall_le lists.bounded
  -- Publish the list, and choose the overhead and the loss.
  obtain ⟨ω', ρ', ct', E', hE', drawn⟩ := hE.exists_draw lists (hl'.pull id le) (hs'.pull id le)
  have points := tables.points
  have size : PBound small fun a => (small a).size := .size
  have factors : PBound small fun a => q a * (12 * D a * (1 + z a + D a) + 1) + 1 :=
    PTime.pbound (by unfold q; ptime)
  refine ⟨fun a => (((small a).size + 1) ^ i + 1) * (2 * (q a * (12 * D a * (1 + z a + D a) + 1) + 1)),
    fun a => (2 ^ (n₁ a + n₂ a) + Z₃' a + Z₅ a + 2) ^ 6,
    (((size.add (.const 1)).pow i).add (.const 1)).mul ((PBound.const 2).mul factors),
    (((points.add hZ₃').add hZ₅).add (.const 2)).pow 6,
    ω', ρ', ct', E', hE', fun a pos correct point context saving S S' ε secure safe room => ?_⟩
  beta_reduce at saving room ⊢
  have nonneg := safe.nonneg
  -- One compressed encoding costs `Z₁` gates, which is a factor `Y'` below the size of a table.
  have cells : 0 < len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) := by simp [len_prod, len_fun]
  have maker := maker_le (q := q a) (D := D a) (d := d a) (z := z a) (r := len (R a)) point cells
  replace system (J) := system ⟨a, J⟩
  replace hY (J) := hY ⟨a, J⟩
  dsimp only [id] at system hY
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁, Z₁ = q a * (M a * (σ a + 2) + len (R a)) + len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) :=
    ⟨_, rfl⟩
  rw [← hZ₁] at maker
  generalize ((small a).size + 1) ^ i = Y' at hY saving
  replace saving : (Y' + 1) * (2 * Z₁) ≤ 2 ^ (n₁ a + n₂ a) :=
    le_trans (by rw [mul_assoc, mul_assoc]; gcongr) saving
  -- `W` bounds all the sizes and losses of the reductions.
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (n₁ a + n₂ a) + Z₃' a + Z₅ a + 2 := ⟨_, rfl⟩
  rw [← hW] at room ⊢
  have one : 0 < Z₁ := by omega
  have table : 2 * Z₁ ≤ 2 ^ (n₁ a + n₂ a) := (Nat.le_mul_of_pos_left _ Y'.succ_pos).trans saving
  have factor : Y' ≤ 2 ^ (n₁ a + n₂ a) := Y'.le_succ.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans saving)
  have copies : q a * (M a * (σ a + 1)) ≤ Z₁ := hZ₁ ▸ le_add_right (by gcongr; exact le_add_right (by gcongr; omega))
  have many : q a ≤ Z₁ := hZ₁ ▸ le_add_right (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨two, h₁, h₃, h₅, h₆⟩ : 2 ≤ W ∧ q a * (M a * (σ a + 1)) ≤ W ∧ Z₃' a ≤ W ∧ Z₅ a ≤ W ∧
    q a + 1 ≤ W := by omega
  have size : (S' + 1) * W + 3 * W ≤ S := le_trans (by rw [mul_comm _ (W ^ 6)]; monomial_bound two) room
  -- Most lists span the space at most points (Lemma 13.7). Fix such a list `J`.
  refine drawn a S' _ _ _ (by positivity) (le_trans (Law.pr_mono _ fun J bad spans => ?_)
    (SeededTables.pr_not_spans (X a) pos le_rfl))
  have le := (bound ⟨a, J⟩).trans h₃
  have short : Z₀ ⟨a, J⟩ + 2 ^ m a * Z₁ + 1 ≤ 2 ^ m a * Z₁ + 2 ^ m a * Z₁ := by
    have := Nat.le_mul_of_pos_right (2 ^ m a) one
    have : Z₀ ⟨a, J⟩ ≤ Z₀' a := seeds ⟨a, J⟩
    omega
  subst hZ₁
  -- Its compression scheme is correct and secure, and has the margin that Theorem 14.3 asks for.
  have fine := system J _ pos (correct.texts (by positivity) (solves a) spans)
    (error_le pos ((hY J).trans factor)) ((Nat.mul_le_mul ((hY J).trans (Y'.le_add_right 1)) short).trans
      (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_left (2 ^ m a) saving).trans_eq (pow_add ..).symm)))
    ((S' + 1) * W) S' _ (secure.texts (sized a) (by omega))
    (safe.mono (by omega) (le_mul_of_one_le_left nonneg (le_add_of_nonneg_left (q a).cast_nonneg)))
    (Nat.mul_le_mul_left _ le)
  refine bad (fine.mono le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  have loss : Z₃ ⟨a, J⟩ * (q a + 1) ≤ W ^ 6 := by
    generalize q a + 1 = q' at h₆
    monomial_bound two
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast loss) nonneg

end Pke.Schemes
