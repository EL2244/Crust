import RefutingSat.Encryption.Matrix
import RefutingSat.Encryption.Shallow
import Shared.LinearAlgebra.GrowthTactic

/-!
# Choosing the parameters (Proposition 9.4)

The matrix has `2 ^ n` columns and its seeds have `2 ^ z` bits, where `8 n = 2 ^ e z`. The constants depend on each
other in a cycle. The chain must start from a key of about `2 ^ (z / A)` bits, so it needs `O(e + log A)` links. And `A`
must exceed a constant times the number of links, for the new seed to fit. The cycle closes with `A = O(e)`.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Filter
open Generic (LookupMatrix ShallowWeakPrf)

variable {k D P ℓ ℓ' v : ℕ}

/-- The two assumptions at the length `2 ^ v` and the level `ℓ`, which is at most the `P`-th root of the length. -/
structure Assumed (k D P ℓ v : ℕ) : Prop where
  modest : ℓ ^ P ≤ 2 ^ v
  refutation : PartiteHard k (2 ^ v) (2 ^ (v + v / D)) (2 ^ ℓ)
  hints : HintIsHard v ℓ

theorem Assumed.mono (h : Assumed k D P ℓ v) (le : ℓ' ≤ ℓ) : Assumed k D P ℓ' v :=
  ⟨(Nat.pow_le_pow_left le P).trans h.modest, h.refutation.mono le_rfl (Nat.pow_le_pow_right two_pos le), h.hints.mono le⟩

/-- A hard hint problem gives tables of polynomial size with a hidden bit. -/
theorem hiddenBit_of_hints : ∃ c > 0, ∀ y N d ℓ, 0 < y → budget N (d + 1) ≤ 2 ^ ℓ → HintIsHard y (ℓ + 2) →
    ∃ (r : ℕ) (W : Type) (_ : Fintype W), Fintype.card (Coordinate W (Fin (2 ^ y))) + 1 ≤ 2 ^ (c * y) ∧
      Nonempty (HiddenBit (Str r) W (Fin (2 ^ y)) N d) := by
  obtain ⟨c, puzzles⟩ := exists_hard_puzzles
  refine ⟨c + 5, by omega, fun y N d ℓ pos level hard => ?_⟩
  obtain ⟨r, g, μ, short, circuit, begins, alike⟩ := puzzles y ℓ pos hard
  obtain ⟨W, _, wires, hidden⟩ := exists_hiddenBit (N := N) (d := d) circuit begins
    (alike.mono level (one_div_le_one_div_of_le (budget_pos ..) (by exact_mod_cast level)))
  refine ⟨r, W, inferInstance, ?_, hidden⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (Nat.le_self_pow pos.ne' 2)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n := c * y))
  calc _ = (2 ^ y + (r + (2 + 2 ^ (c * y)))) * (2 ^ y + 1) + 1 := by simp [wires, len_fun]
    _ ≤ (2 ^ y + (2 ^ (c * y) + (2 + 2 ^ (c * y)))) * (2 ^ y + 1) + 1 := by gcongr
    _ ≤ 2 ^ (c * y) * (2 ^ y) ^ 5 := by rw [ha, hb]; ring_nf; omega
    _ = _ := by ring

/-- The forger's cipher, with enough turns for the level `ℓ`. -/
theorem PartiteHard.cipher_at_level {m N d : ℕ} (hard : PartiteHard k (2 ^ v) m (budget (2 ^ (3 * ℓ + 4)) 7))
    (level : budget N d ≤ 2 ^ ℓ) (narrow : k ≤ ℓ) (wide : 2 * k ^ 2 ≤ v) (few_variables : 2 ^ v ≤ N)
    (few_clauses : m ≤ N) :
    IsCipher decrypt (unif (Fin (2 ^ (k + 2) * (2 * ℓ + 1)) → Formula k (2 ^ v) m)) (budget N d) (1 / budget N d) := by
  have size : N ≤ 2 ^ ℓ := (le_budget (by omega)).trans level
  have exponential : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
  have clauses := few_clauses.trans size
  have short : m * (k * (2 ^ v + 1)) ≤ 2 ^ (3 * ℓ + 4) :=
    (Nat.mul_le_mul clauses (Nat.mul_le_mul (by omega : k ≤ 2 ^ ℓ) (by omega : _ ≤ 16 * 2 ^ ℓ))).trans_eq (by ring)
  have turns : 2 ^ (k + 2) * (2 * ℓ + 1) ≤ 2 ^ (ℓ + 2) * (2 * 2 ^ ℓ) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) (by omega)
  refine fun y => (hard.isCipher short (Nat.two_pow_pos _) (wide.trans Nat.lt_two_pow_self.le) le_rfl
    (clauses.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))) y).imp fun μ h =>
      ⟨h.1, h.2.mono (level.trans (Nat.pow_le_pow_right two_pos (by omega))) ?_⟩
  calc _ ≤ ((2 ^ (ℓ + 2) * (2 * 2 ^ ℓ) : ℕ) : ℝ) / (2 ^ (3 * ℓ + 4) : ℕ) + (2 ^ ℓ : ℕ) / 2 ^ (2 * ℓ + 1) := by
        exact add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.2 turns) (by positivity))
          (div_le_div_of_nonneg_right (Nat.cast_le.2 clauses) (by positivity))
    _ = 1 / (2 ^ ℓ : ℕ) := by push_cast; field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (budget_pos ..) (Nat.cast_le.2 level)

/-- **The two assumptions give a lookup matrix and a shallow weak PRF.** The number of lookups is a fixed power of
`n / z`, and the depth is a fixed multiple of its logarithm. -/
theorem matrix_and_function (k : ℕ) (pos : 0 < D) : ∃ x > 0, ∀ᶠ e : ℕ in atTop, ∃ F > 0, ∃ P, ∀ᶠ z : ℕ in atTop, ∀ n L,
    8 * n = 2 ^ e * z → z ≤ L → (∀ v, z / F ≤ v → Assumed k D P (F * L) v) →
      (∃ K ≤ 2 ^ (x * e), LookupMatrix n K z z L) ∧ ∀ w ≥ z, ∀ depth ≥ x * e, ∀ L' ≤ L,
        ShallowWeakPrf n w depth L' := by
  obtain ⟨c, c_pos, hiddenBit⟩ := hiddenBit_of_hints
  obtain ⟨G, def_G⟩ : ∃ G, 2 * D + 1 = G := ⟨_, rfl⟩
  have G_pos : 0 < G := by omega
  refine ⟨4 * k * G + 4, by omega, ?_⟩
  have cycle (a b : ℕ) : ∀ᶠ e : ℕ in atTop, a * e + b ≤ 2 ^ e := by growth
  filter_upwards [cycle (4 * c * G * k * G) (12 * c * G), eventually_ge_atTop 3] with e closes three
  -- There are `r` links, a junta reads `2 ^ h` bits, and all circuits have size polynomial in `2 ^ (C * L)`.
  obtain ⟨r, def_r⟩ : ∃ r, G * (2 * e) = r := ⟨_, rfl⟩
  obtain ⟨h, def_h⟩ : ∃ h, k * r = h := ⟨_, rfl⟩
  obtain ⟨A, def_A⟩ : ∃ A, c * G * (h + 6) = A := ⟨_, rfl⟩
  obtain ⟨d, def_d⟩ : ∃ d, 2 ^ h + 10 + k = d := ⟨_, rfl⟩
  obtain ⟨C, def_C⟩ : ∃ C, G * 2 ^ (2 * e) + (G * 2 ^ h + 2 ^ 2 ^ h) + 2 = C := ⟨_, rfl⟩
  have reads_pos := Nat.two_pow_pos h
  have tables_pos := Nat.two_pow_pos (2 ^ h)
  have A_pos : 0 < A := def_A ▸ by positivity
  have A_small : 2 * A ≤ 2 ^ e := by subst def_A def_h def_r; linarith
  have lookups : 2 * h + 4 ≤ (4 * k * G + 4) * e := by subst def_h def_r; linarith
  obtain ⟨c₁, first⟩ := exists_budget_le_two_pow (d + 7 + 2 * r)
  obtain ⟨c₂, second⟩ := exists_budget_le_two_pow 7
  obtain ⟨a, def_a⟩ : ∃ a, c₁ * C + 1 = a := ⟨_, rfl⟩
  obtain ⟨F, def_F⟩ : ∃ F, c₂ * (3 * a + 4) + (k + 1) * 2 ^ (k + 2) * (2 * a + 1) + (a + 2) + A = F := ⟨_, rfl⟩
  refine ⟨F, by omega, (k + 2) ^ r, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 * k ^ 2 + (h + (2 + 2 ^ h)) + 1) * A), eventually_ge_atTop k,
    eventually_ge_atTop (2 ^ 2 ^ (2 * h + 4))] with z large narrow few_tables n L length above assumed
  rw [← Nat.le_div_iff_mul_le A_pos] at large
  replace assumed (v) (le : z / A ≤ v) := assumed v ((Nat.div_le_div_left (by omega) A_pos).trans le)
  have fits : z / A * A ≤ z := Nat.div_mul_le_self z A
  have fills : z < A * (z / A + 1) := Nat.lt_mul_div_succ z A_pos
  have q_le : z / A ≤ L := (Nat.div_le_self z A).trans above
  generalize z / A = q at *
  have two_pow {i j : ℕ} (le : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos le
  have scaled (i : ℕ) : i ≤ i * L := Nat.le_mul_of_pos_right i (by omega)
  have z_le : z ≤ n := by have := Nat.mul_le_mul_right z (two_pow three); omega
  have long : 8 * n ≤ G * (2 ^ (2 * e) * q) :=
    calc 8 * n ≤ 2 ^ e * (2 * A * q) := length ▸
        Nat.mul_le_mul_left _ (by linarith [Nat.le_mul_of_pos_right A (by omega : 0 < q)])
      _ ≤ 2 ^ e * (2 ^ e * q) := by gcongr
      _ = 2 ^ (2 * e) * q := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ G_pos
  have outputs : G * (2 ^ (2 * e) * q) ≤ C * L := (mul_assoc ..).symm.trans_le (Nat.mul_le_mul (by omega) q_le)
  have twice : 2 * L ≤ C * L := Nat.mul_le_mul_right L (by omega)
  have level {d'} (le : d' ≤ d + 7 + 2 * r) : budget (2 ^ (C * L)) d' ≤ 2 ^ (a * L) :=
    ((budget_mono le_rfl le).trans (first _ (by omega) _ le_rfl)).trans
      (two_pow ((mul_assoc ..).symm.trans_le (Nat.mul_le_mul_right L (by omega))))
  have juntas : juntaCount (2 ^ h) (2 ^ (G * q)) ≤ 2 ^ (C * L) := by
    rw [juntaCount, ← pow_mul, ← pow_add]
    refine two_pow (le_trans ?_ (Nat.mul_le_mul_right L (by omega : G * 2 ^ h + 2 ^ 2 ^ h ≤ C)))
    linarith [Nat.mul_le_mul_left (G * 2 ^ h) q_le, scaled (2 ^ 2 ^ h)]
  -- The chain, in which each cipher has `J` turns.
  obtain ⟨J, def_J⟩ : ∃ J, 2 ^ (k + 2) * (2 * (a * L) + 1) = J := ⟨_, rfl⟩
  have turns : ((k + 1) * J) ^ (k + 2) ^ r ≤ 2 ^ q := ((assumed q le_rfl).mono <| le_trans
    (by subst def_J; linarith [scaled ((k + 1) * 2 ^ (k + 2))])
    (Nat.mul_le_mul_right L (by omega : (k + 1) * 2 ^ (k + 2) * (2 * a + 1) ≤ F))).modest
  have chain := hasJuntaCipher_chain (k := k) (J := J) (N := 2 ^ (C * L)) (d := d + 7) (q := q) (e := 2 * e)
      (r := r) pos
  rw [def_G, def_h] at chain
  obtain ⟨T, K, _, _, _, terms, reads, cipher⟩ := chain def_r (by omega) (def_J ▸ by positivity)
    ((Nat.le_self_pow (by positivity) _).trans turns) (two_pow outputs) juntas fun v m le short few dense d' low => by
      subst def_J
      refine ((assumed v le).refutation.mono dense ((second _ (by omega) _ le_rfl).trans (two_pow ?_))).cipher_at_level
        (level low) (le_trans (by omega) (Nat.le_mul_of_pos_left L (by omega))) (by omega) short few
      exact le_trans (by linarith [scaled c₂]) (Nat.mul_le_mul_right L (by omega : c₂ * (3 * a + 4) ≤ F))
  -- The puzzle, whose labels are as long as the key of the chain.
  have y_large : q ≤ G * q := Nat.le_mul_of_pos_left q G_pos
  have B_large : G * q ≤ c * (G * q) := Nat.le_mul_of_pos_left _ c_pos
  obtain ⟨_, W, _, coordinates, ⟨puzzle⟩⟩ := hiddenBit (G * q) _ (d + 4) _ (by omega) (level (by omega))
    ((assumed _ y_large).mono (le_trans (by linarith [scaled 2]) (Nat.mul_le_mul_right L (by omega : a + 2 ≤ F)))).hints
  have short_sums : Fintype.card T ≤ 2 ^ (c * (G * q)) :=
    ((terms.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left J k.succ_pos) _)).trans turns).trans (two_pow (by omega))
  have wide : (2 ^ (c * (G * q))) ^ (h + 6) ≤ 2 ^ z := by rw [← pow_mul]; exact two_pow (by subst def_A; linarith)
  replace juntas := (juntaCount_mono (Nat.two_pow_pos _) reads).trans juntas
  classical
  have eight : 2 ^ 3 ≤ 2 ^ (c * (G * q)) := two_pow (by omega)
  have z_pos : 0 < z := (Nat.two_pow_pos _).trans_le few_tables
  refine ⟨⟨_, two_pow lookups, ?_⟩, fun w wider depth deeper L' lower => ?_⟩
  · exact JuntaCipher.lookupMatrix (cipher.mono (by rw [← pow_add]; exact two_pow (by omega)) le_rfl) puzzle reads
      (by omega) coordinates short_sums (two_pow (by omega)) (by simpa using two_pow B_large) eight wide few_tables
      (two_pow (by omega)) (by rw [← pow_add]; exact two_pow (by omega)) (by simpa using juntas) (two_pow (by omega))
  · exact JuntaCipher.shallowWeakPrf (cipher.mono (two_pow (by omega)) (by omega)) reads short_sums (two_pow (by omega))
      (two_pow B_large) eight (((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)).trans wide).trans (two_pow wider))
      (by omega) juntas (two_pow (by omega))

end RefutingSat
