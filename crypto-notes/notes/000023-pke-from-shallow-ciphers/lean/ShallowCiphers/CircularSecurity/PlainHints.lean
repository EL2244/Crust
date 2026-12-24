import ShallowCiphers.CircularSecurity.LongerLabels
import ShallowCiphers.Formulas.Universal

/-! # From the generalized hint problem to the plain one

A public parameter can be made part of the hidden bits: its bits get the label 0, and the reduction, which knows them,
writes their entries itself. This leaves more hidden bits than a label has, which Definition 3.1 does not allow. So the
labels are first made longer, with the table of a pseudorandom formula as the generator. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter Function

/-- **Hiding the parameter.** -/
theorem exists_map_without_parameter {R I : Type} [AddCommGroup R] [Bits R] [LinearBits R] [Fintype I] {m L T : ℕ}
    {ψ : R × (I → F2) → I → Str L} (size : HasCirc ψ T) (total : len R + Fintype.card I = m) :
    ∃ φ : Str m → Fin m → Str L, HasCirc φ T ∧ ∀ q Z, HasSolver φ Z → HintSolved ψ q (Z + m * (2 * L)) (1 / Z) := by
  subst total
  obtain ⟨write, write_free, read_free, -⟩ := exists_isRenaming R
  -- The parameter comes first, and the old hidden bit i is at the position e i.
  let e : I ↪ Fin (len R + Fintype.card I) := (Fintype.equivFin I).toEmbedding.trans (Fin.natAddEmb _)
  have parameter (hidden : I → F2) (x : Str (len R)) : left (extend e hidden (Fin.append x 0)) = x := funext fun j =>
    (extend_apply' _ _ _ (by simp [e, Fin.ext_iff]; omega)).trans (Fin.append_left ..)
  refine ⟨fun hidden => extend e (ψ (write.symm (left hidden), fun i => hidden (e i))) 0,
    IsProj.comp_circ (g := fun y : I → Str L => extend e y 0) (by fun_prop) (size.comp_proj (by fun_prop)),
    fun q Z solver => ?_⟩
  refine (solver (e q)).of_reduction (unif _) (fun noise x => extend e x.2 (plant 0 (Fin.append (write x.1) 0) noise))
    (fun noise => ?size) (fun p => extend e p.2 (Fin.append (write p.1) 0)) (fun _ => e.injective.extend_apply ..)
    fun p => ?law
  case size =>
    have cheap : IsShift (plant 0 · noise) := .pi fun j => .pi fun b =>
      (IsShift.of_F2 fun x => if b = x then 0 else noise j b).comp (.apply j)
    simpa using HasCirc.share (g := fun y => extend e y.1.2 y.2) (cheap.hasCirc.comp_proj
      (f := fun x : R × (I → F2 → Str L) => Fin.append (write x.1) 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
  case law =>
    simp only [parameter, Equiv.symm_apply_apply, e.injective.extend_apply, planted_extend _ _ e.injective, Law.map_map]

/-- Both steps, at one length. A small map ψ with labels of l bits, and a generator from l bits to L bits, give a map as in
Definition 3.1 whose solvers solve ψ. Here "small" means at most B, where B³ ≤ L. -/
theorem exists_plain_map {r v l B L Z : ℕ} {ψ : Str r × Str v → Fin v → Str l} {G : Str l → Str L} {keys : Law (Str l)}
    (large : 8 ≤ B) (root : B ^ 3 ≤ L) (Z_pos : 0 < Z) (r_le : r ≤ B) (v_le : v ≤ B) (l_le : l ≤ B) (size : HasCirc ψ B)
    (G_size : HasCirc G (L * B)) (generator : Pseudorandom (keys.map G) (L ^ 3 * Z) (1 / (L ^ 3 * Z : ℕ))) :
    ∃ m ≤ L, ∃ φ : Str m → Fin m → Str L, HasCirc φ (L ^ 3) ∧
      (HasSolver φ Z → ∀ q, HintSolved ψ q (L ^ 3 * Z) (1 / (L ^ 3 * Z : ℕ))) := by
  have B_le : B ≤ L := (Nat.le_self_pow three_ne_zero B).trans root
  have L_large : 8 ≤ L := large.trans B_le
  obtain ⟨m, total, few⟩ : ∃ m, r + v * (2 * l) + v = m ∧ m ≤ L := ⟨_, rfl, le_trans (by monomial_bound large) root⟩
  obtain ⟨φ, φ_size, solves⟩ :=
    exists_map_without_parameter (m := m) (hasCirc_withLongLabels size G_size) (by simpa using total)
  refine ⟨m, few, φ, φ_size.mono ?_, fun solver q => ?_⟩
  · calc _ ≤ B + B * (L * B + 4 * B) := by rw [Fintype.card_fin]; gcongr
      _ = B + B ^ 2 * (L + 4) := by ring
      _ ≤ L + L * (L + 4) := by gcongr; exact le_trans (by monomial_bound large) root
      _ ≤ L ^ 3 := by monomial_bound L_large
  have cost : Z + m * (2 * L) + m ≤ L ^ 3 * Z := by monomial_bound L_large
  -- The solver has the advantage 1/Z, which is at least v + 1 times that of the generator.
  have advantage : (v + 1) * (1 / (L ^ 3 * Z : ℕ) : ℝ) ≤ 1 / Z := by
    have room : v + 1 ≤ L ^ 3 := le_trans (b := L + 1) (by omega) (by monomial_bound L_large)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.mul_le_mul_right Z room
  exact ((solves q Z solver).of_long_labels (Indist.mono generator (by omega) le_rfl)).mono
    (le_trans (by simp; omega) cost) (by rw [Fintype.card_fin]; linarith)

/-- The description of a pseudorandom formula is a key of polylogarithmic length for L pseudorandom bits. -/
theorem PseudorandomFormulasExist.stretch (formulas : PseudorandomFormulasExist) (c : ℕ) :
    ∃ d, ∀ᶠ L : ℕ in atTop, ∃ l ≤ (L.log2 + 1) ^ d, ∃ (keys : Law (Str l)) (G : Str l → Str L),
      HasCirc G (L * (L.log2 + 1) ^ d) ∧ Pseudorandom (keys.map G) (2 ^ (L.log2 + 1) ^ c) (1 / 2 ^ (L.log2 + 1) ^ c) := by
  obtain ⟨d, keyed⟩ := formulas_have_short_keys formulas c
  have grows : Tendsto (fun L : ℕ => L.log2 + 1) atTop atTop := by growth
  refine ⟨d, (grows.eventually keyed).mono fun L ⟨l, short, Φ, shallow, keys, random⟩ => ?_⟩
  obtain ⟨point, distinct⟩ := exists_code (Fin L) (k := L.log2 + 1) (by simpa using Nat.lt_log2_self.le)
  have size := shallow.hasCirc.mono ((Nat.sub_le ..).trans (two_pow_mul_log2_le (Nat.succ_ne_zero _) d))
  refine ⟨l, short, keys, fun κ j => Φ (κ, point j), ?_,
    random.map_proj (f := fun table j => table (point j)) (by fun_prop) (law_restrict distinct)⟩
  simpa using HasCirc.pi_const fun j => size.comp_proj (f := fun κ => (κ, point j)) (by fun_prop)

/-- If the generalized hint problem is hard, then so is the plain one, at every smaller exponent. The hard map is taken at
the length m = L^δ, for a small δ. -/
theorem GeneralizedHintProblemIsHard.plain {γ γ' : ℝ} (hard : GeneralizedHintProblemIsHard γ')
    (formulas : PseudorandomFormulasExist) (one_lt : 1 < γ) (gap : γ < γ') : HintProblemIsHard γ := by
  obtain ⟨c, hard⟩ := hard
  obtain ⟨k, γ_lt⟩ := exists_nat_gt γ
  obtain ⟨d, generators⟩ := formulas.stretch k
  obtain ⟨δ, δ_pos, δ_small⟩ := exists_pos_mul_lt one_pos (3 * (c + 1) : ℝ)
  have grows : Tendsto (fun L : ℕ => ⌊(L : ℝ) ^ δ⌋₊) atTop atTop := by growth
  have lengths : ∀ᶠ L : ℕ in atTop, (L.log2 + 1) ^ d ≤ ⌊(L : ℝ) ^ δ⌋₊ ∧ (⌊(L : ℝ) ^ δ⌋₊ ^ (c + 1)) ^ 3 ≤ L := by growth
  have levels : ∀ᶠ L : ℕ in atTop, L ^ 3 * expSize γ L.log2 ≤ expSize γ' ⌊(L : ℝ) ^ δ⌋₊.log2 ∧
      L ^ 3 * expSize γ L.log2 ≤ 2 ^ (L.log2 + 1) ^ k := by growth
  filter_upwards [grows.eventually hard, grows.eventually_ge_atTop 8, generators, lengths, levels, eventually_gt_atTop 0]
    with L ⟨r, v, ψ, q, _, r_le, v_le, size, hard⟩ large ⟨l, short, keys, G, G_size, generator⟩ ⟨fits, root⟩
      ⟨map_is_harder, generator_is_harder⟩ L_pos
  generalize ⌊(L : ℝ) ^ δ⌋₊ = m at *
  have Z_pos := expSize_pos γ L.log2
  have base : m ≤ m ^ (c + 1) := Nat.le_self_pow c.succ_ne_zero m
  have poly : m ^ c ≤ m ^ (c + 1) := Nat.pow_le_pow_right (by omega) c.le_succ
  -- Cut each label to the length of a key.
  let cut (y : Str m) (j : Fin l) : F2 := y (j.castLE (short.trans fits))
  have free : IsProj cut := .pi fun _ => .apply _
  obtain ⟨n, few, φ, φ_size, solves⟩ := exists_plain_map (large.trans base) root Z_pos (r_le.trans poly) (v_le.trans poly)
    (by omega) (IsProj.comp_circ (g := fun y i => cut (y i)) (.pi fun i => free.comp (.apply i)) (size.mono poly))
    (G_size.mono (Nat.mul_le_mul_left L (fits.trans base)))
    (Indist.mono generator generator_is_harder (by gcongr; exact_mod_cast generator_is_harder))
  exact ⟨n, few, φ, φ_size, fun solver => hard <|
    ((solves solver q).of_cut free (law_restrict (Fin.castLE_injective _))).mono map_is_harder (by gcongr)⟩

end ShallowCiphers
