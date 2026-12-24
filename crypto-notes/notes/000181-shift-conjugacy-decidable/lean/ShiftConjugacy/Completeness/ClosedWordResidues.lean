import ShiftConjugacy.Completeness.Unwinding
import ShiftConjugacy.Completeness.Residues
/-!
# The residues miss nothing (Proposition 12.6)

A closed word lies in EL(t^q) exactly when its residues modulo 1, …, q are 0. Every list of residues occurs, so the
closed words modulo those in EL(t^q) form the group ℤ/2 ⊕ ⋯ ⊕ ℤ/q, and κ_k has order exactly k modulo EL(t^k).
-/
namespace ShiftConjugacy
open PowerSeries Matrix Filter WordGroups
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {β : Matrix ι ι 𝒮 → ∀ k, ZMod k} {U P : Matrix ι ι 𝒮}
  {i j : ι} {q d k : ℕ}

/-- EL(t^q), the normal closure in EL of the letters whose entries are divisible by t^q. -/
abbrev InLevel (q : ℕ) (P : Matrix ι ι 𝒮) : Prop := JoinEL (· = 1) (tIdeal q) P

theorem normal_inLevel (q : ℕ) : NormalWordGroup (InLevel (ι := ι) q) :=
  NormalWordGroup.joinEL (N := fun P : Matrix ι ι 𝒮 => P = 1)
    { word := fun h => by rw [h]; exact .one
      one := rfl
      mul := fun h h' => by rw [h, h', mul_one]
      inv := fun h => by rw [h, inv_one]
      conj := fun hP h => by rw [h, mul_one, hP.mul_inv] } _

theorem InLevel.joinEL {K : Matrix ι ι 𝒮 → Prop} (h : InLevel q P) (one : K 1) : JoinEL K (tIdeal q) P := by
  induction h with
  | base h => exact .base (h ▸ one)
  | conj hP hij ha => exact .conj hP hij ha
  | mul _ _ ih ih' => exact ih.mul ih'

/-- The letters of a word of small weight are divisible by t^q. -/
theorem light_inLevel (q : ℕ) : ∀ᶠ P in light, InLevel (ι := ι) q P := by
  have letters {P : Matrix ι ι 𝒮} {w : ℝ} (h : WeightLE P w) (hw : w < r ^ q) : InLevel q P := by
    induction h with
    | one => exact .base rfl
    | @step i j a P u v w hij ha hP sum ih =>
      exact (JoinEL.letter hij (mem_tIdeal.2 ((pow_dvd_pow X q.le_succ).trans
        (ha.dvd (n := q) (by linarith [hP.nonneg]))))).mul (ih (by linarith [ha.nonneg]))
  exact ⟨_, half_pos (r_pow_pos q), fun P h => letters h (half_lt_self (r_pow_pos _))⟩

/-- A quotient by EL(t^q), in which the letters divisible by t^k vanish for all k ≥ q. -/
theorem exists_levelQuotient (q : ℕ) : ∃ (G : Type) (_ : Group G) (φ : Matrix ι ι 𝒮 → G), WordHom φ ∧
    (∀ {P}, InEL P → (φ P = 1 ↔ InLevel q P)) ∧ ∀ k, q ≤ k → Kills φ (𝒮.mod k · = 0) := by
  obtain ⟨G, _, φ, hφ, ker⟩ := (normal_inLevel (ι := ι) q).exists_quotient
  exact ⟨G, inferInstance, φ, hφ, ker, fun k hk i j a hij ha => (ker (inEL_letter hij)).2
    (.letter hij (mem_tIdeal.2 ((pow_dvd_pow X hk).trans (𝒮.mod_eq_zero.1 ha))))⟩

/-- The longer rotations lie in EL(t^q). -/
theorem inLevel_rotation (hij : i ≠ j) (hd : q < d) : InLevel q (rotation i j d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  obtain ⟨G, _, φ, hφ, ker, kills⟩ := exists_levelQuotient (ι := ι) q
  rw [← ker (closed_rotation hij (by omega)).word, rotation_eq_symbol hφ (kills _ hd.le) hij]
  exact symbol_eq_one (kills k (by omega)) hij (.inr (𝒮.mod_eq_zero.2 (by simp)))

variable [ThreeIndices ι] [Nonempty ι]

/-- The residue modulo k ≤ q vanishes on the closed words in EL(t^q), since longer rotations and small loops generate
them. -/
theorem ResidueMap.eq_zero_of_inLevel (hβ : ResidueMap β) (hU : Closed U) (level : InLevel q U) (hk : 0 < k)
    (le : k ≤ q) : β U k = 0 := by
  have group : ContainsSmallLoops fun P : Matrix ι ι 𝒮 => Closed P ∧ β P k = 0 :=
    { word := fun h => h.1.word
      one := ⟨.one, hβ.one hk⟩
      mul := fun h h' => ⟨h.1.mul h'.1, by rw [hβ.mul hk h.1 h'.1, h.2, h'.2, add_zero]⟩
      inv := fun h => ⟨h.1.inv, by rw [hβ.inv hk h.1, h.2, neg_zero]⟩
      closed := And.left
      small := (hβ.small hk).mono fun _ h hP => ⟨hP, h⟩ }
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨i, hij, -⟩ := third j j
  exact (group.level (by omega) (fun d hd => ⟨i, j, hij, closed_rotation hij (by omega),
    hβ.rotation_other hij (by omega) hk (by omega)⟩) (level.joinEL group.one) hU).2

/-- **Proposition 12.6.** A closed word lies in EL(t^q) if and only if its residues modulo 1, …, q are 0. -/
theorem ResidueMap.inLevel_iff (hβ : ResidueMap β) (hU : Closed U) :
    InLevel q U ↔ ∀ k, 0 < k → k ≤ q → β U k = 0 := by
  refine ⟨fun level k => hβ.eq_zero_of_inLevel hU level, fun zero => ?_⟩
  have normal := normal_inLevel (ι := ι) q
  have group : ContainsSmallLoops fun P : Matrix ι ι 𝒮 => Closed P ∧ InLevel q P :=
    { word := fun h => h.1.word
      one := ⟨.one, normal.one⟩
      mul := fun h h' => ⟨h.1.mul h'.1, normal.mul h.2 h'.2⟩
      inv := fun h => ⟨h.1.inv, normal.inv h.2⟩
      closed := And.left
      small := (light_inLevel q).mono fun _ h hP => ⟨hP, h⟩ }
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨i, hij, -⟩ := third j j
  refine (group.unwind (q := q) hβ hU fun d hd => ?_).2
  obtain le | gt := le_or_gt d q
  · exact .inr ⟨le, zero d (by omega) le, fun P h => hβ.eq_zero_of_inLevel h.1 h.2 (by omega) le⟩
  · exact .inl ⟨i, j, hij, closed_rotation hij (by omega), inLevel_rotation hij gt⟩

/-- The residues are invariant under conjugation, because closed words are central modulo EL(t^k) (Lemma 12.3). -/
theorem ResidueMap.conj (hβ : ResidueMap β) (hU : Closed U) (hP : InEL P) (hk : 0 < k) :
    β (P * U * P⁻¹) k = β U k := by
  obtain ⟨G, _, φ, hφ, ker, kills⟩ := exists_levelQuotient (ι := ι) k
  have word := hU.word
  have closed : Closed (P * U * P⁻¹) :=
    ⟨by in_EL, by rw [Matrix.map_mul, Matrix.map_mul, hU.lim, mul_one, ← Matrix.map_mul, hP.mul_inv, map_one_matrix]⟩
  have level : InLevel k (P * U * P⁻¹ * U⁻¹) := (ker (by in_EL)).1 (by
    rw [hφ.mul (by in_EL) word.inv, hφ.conj hP word, hφ.inv word,
      ← (hφ.central (𝒮.mod k) (kills k le_rfl) word (hU.map_mod k) hP).eq]; simp)
  have zero := hβ.eq_zero_of_inLevel (closed.mul hU.inv) level hk le_rfl
  rwa [hβ.mul hk closed hU.inv, hβ.inv hk hU, add_neg_eq_zero] at zero

/-- **Every list of residues occurs.** -/
theorem ResidueMap.exists_closed (hβ : ResidueMap β) (q : ℕ) (c : ∀ k, ZMod k) :
    ∃ U : Matrix ι ι 𝒮, Closed U ∧ ∀ k, 0 < k → k ≤ q → β U k = c k := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨i, hij, -⟩ := third j j
  induction q with
  | zero => exact ⟨1, .one, fun k _ _ => by omega⟩
  | succ q ih =>
    obtain ⟨U, hU, same⟩ := ih
    obtain rfl | pos := q.eq_zero_or_pos
    · refine ⟨1, .one, fun k _ _ => ?_⟩
      obtain rfl : k = 1 := by omega
      exact Subsingleton.elim (α := Fin 1) ..
    have hγ := closed_rotation (d := q + 1) hij (by omega)
    refine ⟨_, hU.mul (hγ.pow (c (q + 1) - β U (q + 1)).val), fun k hk le => ?_⟩
    rw [hβ.mul_pow hk hU hγ]
    obtain rfl | ne := eq_or_ne k (q + 1)
    · rw [hβ.rotation_self hij (by omega), ZMod.natCast_zmod_val, mul_one, add_sub_cancel]
    · rw [hβ.rotation_other hij (by omega) hk ne, mul_zero, add_zero, same k hk (by omega)]

/-- **κ_k = [e_ij(t), e_ji(t^(k-1))] has order exactly k modulo EL(t^k)**, here for k = d + 1 ≥ 2. -/
theorem commutator_pow_inLevel_iff (hij : i ≠ j) (hd : 1 ≤ d) (n : ℕ) :
    InLevel (d + 1) ((𝐞 i j 𝒮.t * 𝐞 j i (𝒮.t ^ d) * (𝐞 i j 𝒮.t)⁻¹ * (𝐞 j i (𝒮.t ^ d))⁻¹) ^ n) ↔ d + 1 ∣ n := by
  have hβ := residueMap_lateResidues (Function.Embedding.refl ι)
  have hγ := closed_rotation (d := d + 1) hij (by omega)
  have hji := hij.symm
  obtain ⟨G, _, φ, hφ, ker, kills⟩ := exists_levelQuotient (ι := ι) (d + 1)
  have word : InEL (𝐞 i j 𝒮.t * 𝐞 j i (𝒮.t ^ d) * (𝐞 i j 𝒮.t)⁻¹ * (𝐞 j i (𝒮.t ^ d))⁻¹) := by in_EL
  have pow : InEL ((𝐞 i j 𝒮.t * 𝐞 j i (𝒮.t ^ d) * (𝐞 i j 𝒮.t)⁻¹ * (𝐞 j i (𝒮.t ^ d))⁻¹) ^ n) :=
    WordGroup.pow (N := InEL) ⟨id, .one, .mul, .inv⟩ word n
  rw [← ker pow, hφ.pow word, hφ.mul (by in_EL) (by in_EL), hφ.conj (by in_EL) (by in_EL), hφ.inv (by in_EL)]
  change symbol φ i j 𝒮.t (𝒮.t ^ d) ^ n = 1 ↔ _
  rw [← rotation_eq_symbol hφ (kills _ le_rfl) hij, ← hφ.pow hγ.word, ker (hγ.pow n).word, hβ.inLevel_iff (hγ.pow n)]
  have value (k) (hk : 0 < k) := (one_mul (rotation i j (d + 1) ^ n)) ▸ hβ.mul_pow hk .one hγ n
  refine ⟨fun zero => ?_, fun dvd k hk le => ?_⟩
  · simpa [value _ d.succ_pos, hβ.one, hβ.rotation_self hij (show 2 ≤ d + 1 by omega), ZMod.natCast_eq_zero_iff]
      using zero _ d.succ_pos le_rfl
  · rw [value k hk, hβ.one hk, zero_add]
    obtain rfl | ne := eq_or_ne k (d + 1)
    · rw [(ZMod.natCast_eq_zero_iff ..).2 dvd, zero_mul]
    · rw [hβ.rotation_other hij (by omega) hk ne, mul_zero]

/-- **The closed words modulo those in EL(t^q) form the group ℤ/2 ⊕ ⋯ ⊕ ℤ/q.** The residues of the late terms are an
additive map onto it, and its kernel is EL(t^q). -/
theorem closed_words_modulo_level (q : ℕ) :
    let ρ (U : Matrix ι ι 𝒮) (k : Finset.Icc 2 q) : ZMod k := lateResidues (.refl ι) U k
    (∀ U V, Closed U → Closed V → ρ (U * V) = ρ U + ρ V) ∧ (∀ c, ∃ U, Closed U ∧ ρ U = c) ∧
      ∀ U, Closed U → (ρ U = 0 ↔ InLevel q U) := by
  have hβ := residueMap_lateResidues (Function.Embedding.refl ι)
  have range (k : Finset.Icc 2 q) : 0 < k.1 ∧ k.1 ≤ q := by have := Finset.mem_Icc.1 k.2; omega
  refine ⟨fun U V hU hV => funext fun k => hβ.mul (range k).1 hU hV, fun c => ?_, fun U hU => ?_⟩
  · obtain ⟨U, hU, same⟩ := hβ.exists_closed q fun k => if h : k ∈ Finset.Icc 2 q then c ⟨k, h⟩ else 0
    exact ⟨U, hU, funext fun k => (same k (range k).1 (range k).2).trans (dite_eq_left k.2)⟩
  · rw [hβ.inLevel_iff hU]
    refine ⟨fun zero k hk le => ?_, fun zero => funext fun k => zero k (range k).1 (range k).2⟩
    obtain rfl | two : k = 1 ∨ 2 ≤ k := by omega
    · exact Subsingleton.elim (α := Fin 1) ..
    · exact congrFun zero ⟨k, Finset.mem_Icc.2 ⟨two, le⟩⟩

omit [Radius] [ThreeIndices ι] [Nonempty ι] in
open Companion in
/-- A conjugate of a letter that is divisible by t^(k+2) does not change the number modulo k of a polynomial word. With
`turn_congr`, this is the part of Proposition 12.2 that concerns rows. -/
theorem turn_conj_letter_mul {V P N : SeriesMatrix ι} {x : Series} (hV : Word polys V) (hP : Word polys P)
    (hN : Normal N) (hij : i ≠ j) (hx : x ∈ polys) (deep : X ^ (k + 2) ∣ x) :
    turn (V * 𝐞 i j x * V⁻¹ * P) N k = turn P N k := by
  have hE : Word polys (𝐞 i j x) := .letter hij hx
  have near : Agree (k + 2) (𝐞 i j x) 1 := fun a b => by
    rw [Matrix.sub_apply, letter_apply, Matrix.one_apply, add_sub_cancel_left]
    split_ifs; exacts [deep, dvd_zero _]
  have hM := (hN.act hP).act hV.inv
  have letter : turn (𝐞 i j x) (act V⁻¹ (act P N)) k = 0 := by
    rw [turn_of_congruent hE near hM, ← neg_eq_zero]; exact congrFun (winding_letter hij hx) k
  have same : Agree (k + 2) (act (𝐞 i j x) (act V⁻¹ (act P N))) (act V⁻¹ (act P N)) := by
    have const : atZero (𝐞 i j x)⁻¹ = 1 := by
      rw [letter_inv hij, atZero_letter, map_neg, X_dvd_iff.1 ((dvd_pow_self X (by omega)).trans deep)]; simp
    simpa only [act, const, mul_one, one_mul] using near.mul 1 (act V⁻¹ (act P N))
  have cancel := congrFun (turn_mul hV hV.inv (hN.act hP)) k
  rw [hV.mul_inv, turn_one (hN.act hP)] at cancel
  rw [turn_mul ((hV.mul hE).mul hV.inv) hP hN, turn_mul (hV.mul hE) hV.inv (hN.act hP), turn_mul hV hE hM]
  simp only [Pi.add_apply, Pi.zero_apply] at cancel ⊢
  rw [letter, turn_congr hV (hM.act hE) hM same, add_zero, ← cancel, zero_add]

end ShiftConjugacy
