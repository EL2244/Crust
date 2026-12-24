import ThreeXors.Paper.General.PadStatements
import ThreeXors.Paper.General.Translation.Probability
import ThreeXors.Paper.Translation.LocalMaps
import ThreeXors.ThreeObjects

/-! # Local generators and lookup matrices in the form of the proof

The long proof makes a lookup matrix from local generators. It names the seed bits and the outputs of a generator by
strings, and writes positions as indicator vectors. This file hands it the generators of the statements, and takes the
matrix back. -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography Shared
variable {k d c v n K b b' L L' S S' : ℕ} {ε : ℝ}

theorem pseudorandom_iff_foundations {Ω ι : Type} [_root_.Finite Ω] [Nonempty Ω] [_root_.Finite ι] (G : Ω → ι → F2) :
    Pseudorandom (law G) S ε ↔ Pke.Pseudorandom S ε G := by
  rw [Pseudorandom, ← law_id, indist_iff_foundations, Pke.law_id, Pke.Pseudorandom]

/-! ## Generators -/

theorem LocalGeneratorAt.mono (h : LocalGeneratorAt k d c v S ε) (smaller : S' ≤ S) : LocalGeneratorAt k d c v S' ε :=
  let ⟨p, F, circuit, secure⟩ := h
  ⟨p, F, circuit, Indist.mono secure smaller le_rfl⟩

/-- A generator stays pseudorandom when its seed bits and its outputs are given other names. -/
theorem pseudorandom_renamed {p m : ℕ} {A B : Type} [_root_.Finite A] [_root_.Finite B] {F : Str p → Str n → Str m}
    (h : circuits.Pseudorandom F S ε) (seed : Fin n ≃ A) (output : B ≃ Fin m) :
    Pke.Pseudorandom S ε fun q : Str p × (A → F2) => (q.1, F q.1 (q.2 ∘ seed) ∘ output) := by
  let split := Equiv.sumArrowEquivProdArrow (Fin p) (Fin m) F2
  let rename (y : Fin p ⊕ Fin m → F2) := (fun i => y (.inl i), fun i => y (.inr (output i)))
  -- The two notions of pseudorandomness agree on plain strings.
  have joined := Indist.map_proj h (f := fun q : Str p × Str m => Sum.elim q.1 q.2) (by fun_prop)
  have join : Function.Bijective fun q : Str p × Str m => Sum.elim q.1 q.2 := split.symm.bijective
  rw [law_map, unif_map, law_bijective join] at joined
  have outputs : rename.Bijective := (split.trans (.prodCongr (.refl _) (output.symm.arrowCongr (.refl F2)))).bijective
  have seeds : Function.Bijective fun q : Str p × (A → F2) => (q.1, q.2 ∘ seed) :=
    ((Equiv.refl _).prodCongr (seed.symm.arrowCongr (.refl F2))).bijective
  have renamed := (((pseudorandom_iff_foundations _).1 joined).map_proj (f := rename) (by fun_prop)
    (Pke.law_bijective outputs)).comp_key (Pke.law_bijective seeds)
  exact renamed

/-- Name the seed bits and the outputs by strings, and write the positions as indicator vectors. -/
theorem hasLocalGenerator_of_localMaps {p m u s : ℕ} {F : Str p → LocalMap k (2 ^ v) m} (power : m = 2 ^ u)
    (circuit : HasCirc F s) (secure : circuits.Pseudorandom (fun w => (F w).run) S ε) :
    Pke.LocalGenerators.HasLocalGenerator k v u p S (m * (k * 2 ^ v + 2 ^ k) * (2 ^ v + s)) ε := by
  classical
  subst power
  have number (a : ℕ) : Str a ≃ Fin (2 ^ a) := Fintype.equivFinOfCardEq (by simp)
  let arrange (y : Fin (2 ^ u) × (Fin k × Fin (2 ^ v) ⊕ Str k) → F2) :=
    (fun i a x => y (number u i, .inl (a, number v x)), fun i x => y (number u i, .inr x))
  have proj : Pke.IsProj arrange := by fun_prop
  refine ⟨fun w i a => (number v).symm ((F w (number u i)).1 a), fun w i => (F w (number u i)).2, ?_,
    pseudorandom_renamed secure (number v).symm (number u)⟩
  exact (proj.comp_circ (Split.circ_iff.1 (hasCircuit_indexMap circuit))).congr fun w =>
    Prod.ext (funext₃ fun i a x => if_congr (number v).symm_apply_eq rfl rfl) rfl

/-- The generators of the statements are those of the proof, with a polynomially larger index map. -/
theorem exists_hasLocalGenerator (k d c : ℕ) : ∃ c', ∀ {v S ε}, 0 < v → LocalGeneratorAt k d c v S ε →
    ∃ p, Pke.LocalGenerators.HasLocalGenerator k v (v + v / d) p S (2 ^ (c' * v)) ε := by
  obtain ⟨c', bound⟩ := PolyBounded.exists_le_pow (f := fun n => n ^ 2 * (k * n + 2 ^ k) * (n + n ^ c)) (by fun_prop)
  refine ⟨c', fun {v S ε} pos ⟨p, F, circuit, secure⟩ => ?_⟩
  refine ⟨p, (hasLocalGenerator_of_localMaps (outputs_two_pow d v) circuit secure).mono le_rfl le_rfl ?_ le_rfl⟩
  rw [pow_mul']
  exact le_trans (by gcongr; exact outputs_le_sq d v) (bound (2 ^ v) (Nat.le_self_pow pos.ne' 2))

/-! ## Lookup matrices -/

theorem LookupMatrixExists.mono (h : LookupMatrixExists n K b b' L) (le : L' ≤ L) : LookupMatrixExists n K b b' L' := by
  obtain ⟨ν, few, Φ, Key, _, _, θ, lookups, secure⟩ := h
  exact ⟨ν, few, Φ, Key, ‹_›, ‹_›, θ, lookups,
    Indist.mono secure (Nat.pow_le_pow_right two_pos le) (one_div_pow_le_one_div_pow_of_le one_le_two le)⟩

/-- A lookup matrix of the proof is one of the statements, once its entries are arranged in rows. -/
theorem lookupMatrixExists_of_hasLookupMatrix (h : Pke.LookupMatrices.HasLookupMatrix n K b b b' L) :
    LookupMatrixExists n K b b' L := by
  obtain ⟨a, ν, pointer, index, Φ, table, few, secure⟩ := h
  let inRows := Equiv.curry (Str n × Str n) (Str n) F2
  refine ⟨ν, few, Φ, Str a, inferInstance, inferInstance,
    fun key r x => ∑ i, Φ (index key i x) (table key i r ∘ pointer key i x),
    fun key => ⟨index key, pointer key, table key, fun _ _ => rfl⟩, ?_⟩
  have proj : IsProj inRows := fun ⟨r, x, _⟩ => .inl ⟨⟨(r, x), ()⟩, rfl⟩
  have arranged := Indist.map_proj ((pseudorandom_iff_foundations _).2 secure) proj
  rw [law_map, unif_map, law_bijective inRows.bijective] at arranged
  exact arranged.mono le_rfl (by simp)

end ThreeXors.Paper
