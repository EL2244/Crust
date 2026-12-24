import NearLinearGoldreich.FixedParameters
import NearLinearGoldreich.Rounds.AllRounds
import NearLinearGoldreich.Scheme.Tree
import Shared.Cryptography.Basic
import Shared.Cryptography.Noise.Elimination
import Shared.Cryptography.Noise.Local
import ThreeXors.ThinTables.Windows.DimensionBound

/-! # Tests of the definitions

Nothing here is used in the proof. -/

namespace NearLinearGoldreich
open Filter Complexity Cryptography
open ThreeXors.Paper (HardToInvert)

variable {ξ η : ℝ} {n m k v S : ℕ}

/-! ## The number of outputs -/

/-- The range from M(v) to n² is not empty. -/
theorem outputs_le_square (hξ : 0 ≤ ξ) (pos : 0 < v) : outputs ξ v ≤ (2 ^ v) ^ 2 := by
  have : ⌊(v : ℝ) ^ (1 - ξ)⌋₊ ≤ v := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 pos) (by linarith))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- For ξ < 1, the theorem says nothing about a linear number of outputs. -/
theorem outputs_superlinear (hξ : ξ < 1) (C : ℕ) : ∀ᶠ v in atTop, 2 ^ v * C ≤ outputs ξ v := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hξ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C : ℝ)] with v large
  rw [outputs, pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.le_floor large).trans Nat.lt_two_pow_self.le)

/-! ## The assumptions -/

/-- The bound on the attacker's size matters: a large enough circuit looks a preimage up. -/
theorem large_circuits_invert [NeZero n] (P : Str k → F2) :
    ∃ S, ¬OneWayFamily (unif (Tuples n m k)) (localFunction P) S (1 / 2) := by
  let attacker (shown : Tuples n m k × Str m) : Str n := Function.invFun (localFunction P shown.1) shown.2
  refine ⟨_, fun h => absurd (h attacker (.table attacker)) ?_⟩
  have always (a : Tuples n m k) :
      ((unif (Str n)).pr fun x => localFunction P a (attacker (a, localFunction P a x)) = localFunction P a x) = 1 :=
    Law.pr_eq_one _ fun x => Function.invFun_eq ⟨x, rfl⟩
  simp only [always, Law.ex_const]
  norm_num

/-- Gaussian elimination on the equations `∑ j, a j * x (G i j) = y i` has polynomial size. -/
theorem exists_elimination [NeZero n] (a : Str k) : ∃ (A : Tuples n m k → Matrix (Fin m) (Fin n) F2),
    (∀ G x, (A G).mulVec x = fun i => ∑ j, a j * x (G i j)) ∧ ∀ c : Str m,
      HasCirc (fun shown : Tuples n m k × Str m => (Noise.generalizedInverse (A shown.1)).mulVec (shown.2 - c))
        (30 * (n + m + k) ^ 5) := by
  refine ⟨fun G => Matrix.of fun i v => ∑ j, if G i j = v then a j else 0, fun G x => ?_, fun c => ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  have p := IsProj.id (α := Tuples n m k × Str m)
  have short : len (Fin n) ≤ n := by
    simpa [len, Bits.Idx] using Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have entry (i v j) : HasCirc (fun shown : Tuples n m k × Str m => if shown.1 i j = v then a j else 0) (n * (n + 2)) :=
    ((HasCirc.table fun w : Fin n => if w = v then a j else 0).comp_proj (by fun_prop)).mono (by
      simp only [Fintype.card_fin, len_F2]; gcongr)
  have matrix := Noise.hasCirc_matrix (f := fun shown : Tuples n m k × Str m => Matrix.of fun i v => ∑ j, if shown.1 i j = v then a j else 0)
    fun i v => ringCirc_F2.sum Finset.univ (entry i v)
  refine (ringCirc_F2.mulVec ((Noise.hasCirc_generalizedInverse (n := n + m + k) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id)
    (by simp; omega) (by simp; omega)).comp matrix)
    (ringCirc_F2.subVec (p.snd.hasCirc (s := 0)) ((IsProj.const c).hasCirc (s := 0)))).mono ?_
  simp only [Fintype.card_fin, Finset.card_univ]
  obtain ⟨N, hN⟩ : ∃ N, N = n + m + k := ⟨_, rfl⟩
  have pos := NeZero.pos n
  have one : 1 ≤ N := by omega
  have up (i : ℕ) (h : i ≤ 5) : N ^ i ≤ N ^ 5 := Nat.pow_le_pow_right one h
  have h₁ : m * (n * (k * (n * (n + 2) + 1))) ≤ N * (N * (N * (N * (N + 2) + 1))) := by gcongr <;> omega
  have h₂ : n * m ≤ N * N := by gcongr <;> omega
  have := up 1 (by omega); have := up 2 (by omega); have := up 3 (by omega); have := up 4 (by omega)
  rw [← hN]
  nlinarith

/-- An affine predicate is inverted by circuits of polynomial size. -/
theorem affine_predicate_inverted [NeZero n] (a : Str k) (c : F2) (large : 30 * (n + m + k) ^ 5 ≤ S) :
    ¬OneWayFamily (unif (Tuples n m k)) (localFunction fun z => ∑ j, a j * z j + c) S (1 / 2) := fun h => by
  obtain ⟨A, equations, circuit⟩ := exists_elimination (n := n) (m := m) a
  have output (G : Tuples n m k) (x : Str n) : localFunction (fun z => ∑ j, a j * z j + c) G x = (A G).mulVec x + fun _ => c := by
    rw [equations]; rfl
  have := h _ ((circuit fun _ => c).mono large)
  simp only [output, add_sub_cancel_right, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Noise.mul_generalizedInverse_mul] at this
  rw [funext fun _ => Law.pr_eq_one _ fun _ => trivial, Law.ex_const] at this
  norm_num at this

/-- So the hypothesis of Theorem 1.1 fails for an affine predicate. -/
theorem not_hardToInvert_affine {ε : ℕ → ℝ} {m : ℕ → ℕ} (stretch : HasStretch ε m) (a : Str k) (c : F2) :
    ¬HardToInvert (fun z => ∑ j, a j * z j + c) m QuasiPolynomially := fun hard => by
  obtain ⟨v, hard, ⟨-, few⟩, large⟩ := ((hard_at_two_pow hard 2).and ((at_two_pow stretch).and (eventually_ge_atTop (k + 20)))).exists
  refine affine_predicate_inverted a c ?_ hard
  have : k < 2 ^ v := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have : 2 ^ v ≤ (2 ^ v) ^ 2 := Nat.le_self_pow two_ne_zero _
  calc 30 * (2 ^ v + m (2 ^ v) + k) ^ 5 ≤ 2 ^ 5 * (2 ^ 2 * (2 ^ v) ^ 2) ^ 5 := by gcongr <;> omega
    _ = 2 ^ (10 * v + 15) := by ring
    _ ≤ 2 ^ v ^ 2 := Nat.pow_le_pow_right two_pos (by nlinarith)

/-- For even k, the complement of the key has the same parities. -/
theorem noisyXor_complement (even : Even k) (z : Str k) : noisyXor η (z + 1) = noisyXor η z := by
  simp [noisyXor, Finset.sum_add_distrib, ZMod.natCast_eq_zero_iff_even.2 even]

theorem guess_rarely_right (two : 2 ≤ n) (guess : Str n) :
    ((unif (Str n)).pr fun key => guess = key ∨ Even k ∧ guess = key + 1) ≤ 1 / 2 := by
  have quarter (y : Str n) : (unif (Str n)).pr (· = y) ≤ 1 / 4 := by
    have four : 4 ≤ Fintype.card (Str n) := by simpa using Nat.pow_le_pow_right two_pos two
    rw [pr_unif_eq]
    exact one_div_le_one_div_of_le four_pos (mod_cast four)
  calc _ ≤ (unif (Str n)).pr fun key => key = guess ∨ key = guess - 1 :=
        Law.pr_mono _ fun key => Or.imp Eq.symm fun h => eq_sub_of_add_eq h.2.symm
    _ ≤ 1 / 2 := (Law.pr_or_le ..).trans (by linarith [quarter guess, quarter (guess - 1)])

/-- Sparse LPN is not broken by an attacker that looks only at the positions. -/
theorem blind_guess_misses_key [NeZero n] (two : 2 ≤ n) (guess : Tuples n m k → Str n) :
    ((plantedLocal (unif _) (noisyXor η)).pr fun (shown, key) =>
      guess shown.1 = key ∨ Even k ∧ guess shown.1 = key + 1) ≤ 1 / 2 := by
  rw [plantedLocal, Law.pr_bind]
  refine Law.ex_le_const _ fun a => le_of_eq_of_le ?_ (guess_rarely_right (k := k) two (guess a))
  rw [Law.pr_bind, Law.pr_eq]
  refine Law.ex_congr _ fun key => ?_
  rw [Law.pr_map, Law.pr_eq]
  exact Law.ex_const _ (if guess a = key ∨ Even k ∧ guess a = key + 1 then 1 else 0)

/-- At the noise rate 1/2 the key is hidden from circuits of any size. The assumption excludes this rate. -/
theorem keyHidden_of_pure_noise [NeZero n] (two : 2 ≤ n) : KeyHidden n m k (1 / 2) S := fun attacker _ => by
  have uniform (z : Str k) : noisyXor (1 / 2) z = unif F2 := by
    rw [noisyXor, bernoulliBit_half]
    exact law_bijective (AddGroup.addLeft_bijective _)
  simp only [plantedLocal, uniform]
  rw [Law.pr_bind]
  refine Law.ex_le_const _ fun a => ?_
  exact (Law.pr_prod' _ _ fun (key, y) => attacker (a, y) = key ∨ Even k ∧ attacker (a, y) = key + 1).trans_le
    (Law.ex_le_const _ fun y => guess_rarely_right two _)

/-- Parities of no bits hide the key from circuits of any size. The statements exclude them. -/
theorem keyHidden_of_no_bits [NeZero n] (two : 2 ≤ n) : KeyHidden n m 0 η S := fun attacker _ => by
  have noise (z : Str 0) : noisyXor η z = noisyXor η (0 : Str 0) := congrArg _ (Subsingleton.elim ..)
  simp only [plantedLocal, fun (G : Tuples n m 0) (x : Str n) i => noise fun j => x (G i j)]
  rw [Law.pr_bind]
  refine Law.ex_le_const _ fun a => ?_
  exact (Law.pr_prod' _ _ fun (key, y) => attacker (a, y) = key ∨ Even 0 ∧ attacker (a, y) = key + 1).trans_le
    (Law.ex_le_const _ fun y => guess_rarely_right two _)

/-- Without noise, circuits of polynomial size read the key from samples of single bits, once every position is likely to occur. -/
theorem noiseless_bits_show_key [NeZero n] (many : n * (1 - 1 / n : ℝ) ^ m < 1 / 2) (large : 30 * (n + m + 1) ^ 5 ≤ S) :
    ¬KeyHidden n m 1 0 S := fun h => by
  classical
  obtain ⟨A, equations, circuit⟩ := exists_elimination (n := n) (m := m) (1 : Str 1)
  refine absurd (h _ ((circuit 0).mono large)) (not_le.2 ?_)
  have exact (z : Str 1) : noisyXor 0 z = .pure (z 0) := Law.ext' fun φ => by
    rw [noisyXor, Law.ex_map, ex_bernoulliBit le_rfl zero_le_one]
    simp [Law.pure]
  have missed (j : Fin n) : ((unif (Tuples n m 1)).pr fun G => ∀ i, ¬G i 0 = j) = (1 - 1 / n : ℝ) ^ m := by
    have one : ((unif (Fin 1 → Fin n)).pr fun t => t 0 = j) = 1 / Fintype.card (Fin n) :=
      (pr_unif_equiv (Equiv.funUnique (Fin 1) (Fin n)) (· = j)).trans (pr_unif_eq j)
    rw [pr_unif_forall (E := fun t : Fin 1 → Fin n => ¬t 0 = j), Law.pr_not, one, Fintype.card_fin, Fintype.card_fin]
  have covered : 1 / 2 < (unif (Tuples n m 1)).pr fun G => ¬∃ j, ∀ i, ¬G i 0 = j := by
    have := Law.pr_exists_le_card_mul_const (unif (Tuples n m 1)) fun j => (missed j).le
    rw [Law.pr_not]
    rw [Fintype.card_fin] at this
    linarith
  rw [funext exact, plantedLocal_pure, Law.pr_bind]
  refine covered.trans_le ?_
  rw [Law.pr_eq]
  refine Law.ex_mono _ fun G => ?_
  split_ifs with all
  · exact Law.pr_nonneg ..
  · have read (x : Str n) : (A G).mulVec x = fun i => x (G i 0) := by simp [equations]
    refine (Law.pr_eq_one (unif (Str n)) fun x => .inl ?_).ge
    have := Noise.generalizedInverse_mulVec (A := A G) (fun s zero => funext fun j => ?_) x
    · rw [read] at this
      exact (congrArg _ (sub_zero _)).trans this
    obtain ⟨i, rfl⟩ : ∃ i, G i 0 = j := by simpa using not_exists.1 all j
    exact congrFun ((read s).symm.trans zero) i

/-- Subexponential hardness is more than the assumptions ask. -/
theorem quasiPolynomially_of_subexponentially {claim : ℕ → ℕ → ℝ → Prop} (h : Subexponentially claim) (mono : Monotonic claim) :
    QuasiPolynomially claim := fun A => by
  obtain ⟨q, hard⟩ := (subexponentially_iff mono).1 h
  filter_upwards [hard, eventually_exists_log (A * q) 0, eventually_ne_atTop 0] with n hard ⟨l, _, above, below⟩ ne
  refine hard _ (le_trans ?_ below)
  rw [← pow_mul]
  exact Nat.pow_le_pow_left ((Nat.log_mono_right above).trans_eq (Nat.log_pow one_lt_two l)) _

/-! ## The conclusion -/

/-- The conclusion includes the usual security against chosen ciphertexts, for attackers of polynomial size. -/
theorem conclusion_includes_polynomial_security (h : CCAEncryptionExists QuasiPolynomially) : CCAEncryptionExists Polynomially := by
  obtain ⟨p, s, c, E, fast, secure⟩ := h
  refine ⟨p, s, c, E, fast, fun i => ?_⟩
  filter_upwards [secure 2, eventually_ge_atTop (2 ^ (2 * i)), eventually_gt_atTop 0] with t ⟨correct, cca⟩ large pos
  have big := Nat.le_log_of_pow_le one_lt_two large
  have le : t ^ i ≤ 2 ^ Nat.log 2 t ^ 2 := (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two t).le i).trans <| by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.le_mul_self i])
  have inverse := one_div_le_one_div_of_le (by positivity) ((Nat.cast_le (α := ℝ)).2 le)
  exact ⟨correct.mono inverse, cca.mono le inverse⟩

/-! ## Arrays that split -/

section
open Pke Pke.Keys Finset
variable {X : Type} [Fintype X] [DecidableEq X]

/-- An empty column makes every table thin. -/
theorem thin_eq_top (G : Partitioned X) (k : Fin G.columns) (empty : ∀ x ∈ G.set, G.column x ≠ k) : Thin G = ⊤ :=
  eq_top_iff.2 fun T _ => Submodule.mem_iSup_of_mem k fun x x' same =>
    congrArg T (funext fun c => same c fun mem => empty c (mem_filter.1 mem).1 (mem_filter.1 mem).2)

/-- If the thin tables are few, then not every array splits. -/
theorem exists_not_splits {A B : Type} [Fintype A] [Fintype B] (Y : Finset X) (Θ : Submodule (ZMod 2) (Table X)) {n : ℕ}
    (few : n * (Fintype.card A + Fintype.card B) * 2 ^ Fintype.card X + Fintype.card A * Fintype.card B * Module.finrank (ZMod 2) Θ <
      Fintype.card A * Fintype.card B * 2 ^ Fintype.card X) : ∃ F : A → B → Table X, ¬Splits Y Θ n F := by
  classical
  by_contra! all
  choose P Q _ _ rest using fun F => all F fun _ => ∅
  have inj : Function.Injective fun F : A → B → Table X => (P F, Q F, fun α β => (⟨_, rest F α β⟩ : Θ)) := fun F F' same => by
    obtain ⟨hP, hQ, hθ⟩ : P F = P F' ∧ Q F = Q F' ∧ _ := by simpa only [Prod.mk.injEq] using same
    funext α β
    have := congrArg Subtype.val (congrFun (congrFun hθ α) β)
    simpa only [hP, hQ, add_left_inj] using this
  have count := Nat.card_le_card_of_injective _ inj
  have thin : Nat.card Θ = 2 ^ Module.finrank (ZMod 2) Θ := by rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have tables : Nat.card (Table X) = 2 ^ 2 ^ Fintype.card X := by simp [Table]
  simp only [Nat.card_prod, Nat.card_fun, thin, tables] at count
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, ← pow_add] at count
  have := (Nat.pow_le_pow_iff_right one_lt_two).1 count
  nlinarith

/-- Large columns leave few thin tables. -/
theorem thin_few (G : Partitioned X) {w : ℕ} (large : ∀ k, w ≤ #{x ∈ G.set | G.column x = k}) :
    SpanLE (G.columns * (2 ^ Fintype.card X / 2 ^ w)) (Thin G) := by
  have column (k) : SpanLE (2 ^ Fintype.card X / 2 ^ w) (Bl {x ∈ G.set | G.column x = k}) :=
    .of_finrank_le <| (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).2 <|
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (large k))).trans_eq (finrank_Bl _)
  have := SpanLE.iSup column
  rw [Fintype.card_fin] at this
  convert this
  unfold Thin
  convert rfl

/-- There are wide families whose columns all have 24 ℓ coordinates. -/
theorem exists_wide_with_large_columns {c ℓ N : ℕ} (pos : 0 < ℓ) (room : Scheme.start 1 c ℓ 8 ≤ N) :
    ∃ G : Fin 8 → Partitioned (Fin N), IsWide c ℓ ∅ G ∧ ∀ i k, 24 * ℓ ≤ #{x ∈ (G i).set | (G i).column x = k} := by
  let n := Scheme.start 1 c ℓ
  let K (i : ℕ) := (ℓ + n i) ^ (c + 1)
  have step (i) : n (i + 1) = n i + 24 * ℓ * K i := by simp only [n, K, Scheme.start, pow_one]
  have mono : Monotone n := Scheme.start_mono 1 c ℓ
  have posK (i) : 0 < K i := Nat.pow_pos (by omega)
  have inside (i : Fin 8) : ∀ x ∈ Ico (n i) (n (i + 1)), x < N := fun x hx =>
    (mem_Ico.1 hx).2.trans_le ((mono (show i.1 + 1 ≤ 8 by omega)).trans room)
  have card (i : Fin 8) : #((Ico (n i) (n (i + 1))).attachFin (inside i)) = 24 * ℓ * K i := by
    rw [card_attachFin, Nat.card_Ico, step, Nat.add_sub_cancel_left]
  refine ⟨fun i => ⟨(Ico (n i) (n (i + 1))).attachFin (inside i), K i, fun x => ⟨(x - n i) % K i, Nat.mod_lt _ (posK i)⟩⟩,
    ⟨fun _ => disjoint_empty_left _, fun i j ne => disjoint_left.2 fun x hi hj => ?_, fun i => ?_, fun i => ?_⟩, fun i k => ?_⟩
  · rw [mem_attachFin, mem_Ico] at hi hj
    rcases lt_or_gt_of_ne ne with h | h
    · have := mono (show i.1 + 1 ≤ j from h); omega
    · have := mono (show j.1 + 1 ≤ i from h); omega
  · have before : ∑ j ∈ Iio i, 24 * ℓ * K j = n i := by
      have (r : ℕ) : ∑ j ∈ range r, 24 * ℓ * K j = n r := by
        induction r with
        | zero => rfl
        | succ r ih => rw [sum_range_succ, ih, step]
      rw [← this, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, sum_map]
      rfl
    simp only [card, before, card_empty, add_zero]
    exact Nat.pow_le_pow_right (by omega) c.le_succ
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans (card i).ge
  · have fits (t : Fin (24 * ℓ)) : n i + (t * K i + k) ∈ Ico (n i) (n (i + 1)) := by
      have := Nat.mul_le_mul_right (K i) (show t.1 + 1 ≤ 24 * ℓ from t.2)
      have : k.1 < K i := k.2
      rw [mem_Ico, step]
      rw [add_one_mul] at *
      omega
    refine (card_fin _).ge.trans (card_le_card_of_injOn (fun t => ⟨_, inside i _ (fits t)⟩) (fun t _ => ?_) fun t _ t' _ same => ?_)
    · refine mem_coe.2 (mem_filter.2 ⟨(mem_attachFin _).2 (fits t), Fin.ext ?_⟩)
      show (n i + (t * K i + k) - n i) % K i = k
      rw [Nat.add_sub_cancel_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2]
    · have : n i + (t * K i + k) = n i + (t' * K i + k) := congrArg Fin.val same
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (posK i) (by omega))

/-- (Split) is not free. At every large scale it fails at some level, so it rests on the bound on the attacker's size. -/
theorem split_fails_at_some_level (c : ℕ) : ∀ᶠ g : ℕ in atTop, ∀ᶠ z : ℕ in atTop, ∃ L, ¬Split c g z L := by
  classical
  obtain ⟨e, he⟩ := Scheme.start_le_pow 1 c 8
  filter_upwards [eventually_ge_atTop (6 * e)] with g hg
  have columns : ∀ᶠ z : ℕ in atTop, 16 * z ^ g ≤ 2 ^ (24 * z ^ 6) := by growth
  filter_upwards [columns, eventually_ge_atTop 2] with z columns two
  have room := he (z ^ 6) (le_trans (by decide) (Nat.pow_le_pow_left two 6))
  rw [← pow_mul] at room
  obtain ⟨G, wide, large⟩ := exists_wide_with_large_columns (N := z ^ g) (Nat.pow_pos (by omega))
    (((Nat.le_add_left ..).trans room).trans (Nat.pow_le_pow_right (by omega) hg))
  have thin := (SpanLE.iSup fun i => (thin_few (G i) (large i)).mono (Nat.mul_le_mul_right _
    ((wide.few i).trans ((card_le_univ _).trans_eq (Fintype.card_fin _)))) le_rfl).finrank_le
  have half : 2 * Module.finrank (ZMod 2) (⨆ i, Thin (G i) : Submodule (ZMod 2) _) ≤ 2 ^ z ^ g := by
    simp only [Fintype.card_fin] at thin
    have := (Nat.mul_le_mul_right (2 ^ z ^ g / 2 ^ (24 * z ^ 6)) columns).trans (Nat.mul_div_le ..)
    nlinarith
  have products : 2 ^ z ^ 4 * 8 ≤ 2 ^ (4 * z ^ 6) := by
    have := Nat.pow_le_pow_right (show 0 < z by omega) (show 4 ≤ 6 by decide)
    have := Nat.pow_pos (n := 6) (show 0 < z by omega)
    exact (pow_add 2 _ 3).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨F₀, apart⟩ := exists_not_splits (A := Pke.V (4 * z ^ 6)) (B := Pke.V (4 * z ^ 6)) ∅ (⨆ i, Thin (G i)) (n := 2 ^ z ^ 4) (by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    generalize Module.finrank (ZMod 2) (⨆ i, Thin (G i) : Submodule (ZMod 2) _) = d at half
    have := Nat.two_pow_pos (4 * z ^ 6)
    have := Nat.two_pow_pos (z ^ g)
    generalize 2 ^ (4 * z ^ 6) = a at *
    generalize 2 ^ z ^ g = T at *
    generalize 2 ^ z ^ 4 = n at *
    have := Nat.mul_le_mul_right (a * T) products
    have := Nat.mul_le_mul_left (a * a) half
    have : 0 < a * a * T := by positivity
    nlinarith)
  obtain ⟨S, test⟩ : ∃ S, Pke.HasCirc (fun F => if F = F₀ then (1 : Pke.F2) else 0) S := ⟨_, .table _⟩
  refine ⟨S + Fintype.card (Pke.V (4 * z ^ 6) → Pke.V (4 * z ^ 6) → Table (Fin (z ^ g))), fun split => ?_⟩
  obtain ⟨Ω, _, _, F, random, splits⟩ := split ∅ G wide
  have gap := random _ (test.mono ((Nat.le_add_right ..).trans Nat.lt_two_pow_self.le))
  have never (ω) : F ω ≠ F₀ := fun h => apart (h ▸ splits ω)
  simp only [Pke.pr_law, ite_eq_left_iff, zero_ne_one, imp_false, not_not, never, Pke.pr_unif_eq] at gap
  rw [show (Pke.unif Ω).pr (fun _ => False) = 0 by simp [Pke.Law.pr], zero_sub, abs_neg, abs_of_nonneg (by positivity)] at gap
  exact absurd gap (not_le.2 (one_div_lt_one_div_of_lt (by positivity) (mod_cast (Nat.le_add_left ..).trans_lt Nat.lt_two_pow_self)))

/-! ## Rounds -/

/-- A round that shortens nothing needs no assumption. -/
theorem idle_round (L : Layout) (R : Type) [Finite R] (Λ d q S t : ℕ) : Nonempty (Rounds.Round L R Λ d d q S t 0) :=
  ⟨{ Pub := Unit
     Secret := Pke.V d → ZMod 2
     θ := fun _ σ => σ
     error := fun _ _ _ => 0
     ζ := fun _ α _ => α
     pseudorandom := .of_law_eq (Pke.law_bijective ⟨fun ω ω' same => Prod.ext rfl (funext₂ fun r α => congrFun (congrArg Prod.snd same) (α, r)),
       fun y => ⟨((), fun r α => y.2 (α, r)), rfl⟩⟩)
     rare := fun _ _ => by simp [Pke.Law.pr]
     rewrites := fun _ σ => ⟨fun α y => σ y α, 0, ⟨0, Filtration.zero _, 0, zero_mem _, by simp⟩, fun _ _ => by simp⟩
     circuit := fun α _ lookup => (Pke.IsProj.const (lookup α)).hasCirc }⟩

end

end NearLinearGoldreich
