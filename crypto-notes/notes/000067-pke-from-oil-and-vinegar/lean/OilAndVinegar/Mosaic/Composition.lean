import OilAndVinegar.Mosaic.Encoding

/-!
# Tiles made of tiles (Sections 3.3 and 7.1)

The tiles of a mosaic are uniform matrices, so each can be replaced by a noisy mosaic of smaller tiles without the
change being detected. The sides of the grids multiply, and so do the numbers of colors. The noise of all the small
mosaics lies in the same two spaces, so the relative ranks only add.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Matrix Kronecker
open Fintype (card)

section OneLength
variable {F L P G G' Color Color' : Type} [Field F]

/-- However tiles with shared spaces are arranged in a grid, the spaces of the whole are the same fraction of its
side. -/
theorem SharedSpaces.mosaic [Fintype G] {E : L × Color → Matrix P P F} {r : ℝ} (h : SharedSpaces E r)
    (pattern : G → G → Color) : SharedSpaces (fun l => OilAndVinegar.mosaic pattern fun c => E (l, c)) (r * card G) := by
  classical
  obtain ⟨I, _, A, B, small, factors⟩ := h
  choose Γ H factors using factors
  refine ⟨I × G, inferInstance, A ⊗ₖ (1 : Matrix G G F), B ⊗ₖ (1 : Matrix G G F), ?_, fun l =>
    ⟨of fun r c => Γ (l, pattern r.2 c.2) r.1 c.1, of fun r c => H (l, pattern r.2 c.2) r.1 c.1, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    gcongr
  · ext r c
    simp [factors, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- Mosaics whose tiles `Y` are themselves grids, with the noise `E` added, seen as grids of the small tiles. -/
def nest (pattern : G → G → Color) (Y : L × Color → Tiled F P G') (E : L → Tiled F (P × G') G) (l : L) :
    Tiled F P (G' × G) :=
  (mosaic pattern (fun c => Y (l, c)) + E l).submatrix (fun (i, a', a) => ((i, a'), a)) fun (j, b', b) => ((j, b'), b)

/-- The color of a small tile: the color of the large tile around it, and its own color inside that tile. -/
def nestedPattern (pattern : G → G → Color) (pattern' : G' → G' → Color') : G' × G → G' × G → Color × Color'
  | (a', a), (b', b) => (pattern a b, pattern' a' b')

variable [Finite F] [Finite L] [Finite P] [Finite Color] (pattern : G → G → Color) (noise : Law (L → Tiled F (P × G') G))

/-- With noisy mosaics as the large tiles, the result is a noisy mosaic of the small tiles. -/
theorem nest_real [Finite Color'] (pattern' : G' → G' → Color') (noise' : Law (L × Color → Tiled F P G')) :
    ((noisyMosaics pattern' noise').bind fun Y => noise.map (nest pattern Y)) =
      noisyMosaics (nestedPattern pattern pattern') (noise'.bind fun E' => noise.map (nest pattern E')) := by
  have regroup : (law fun (Y : L → Color × Color' → Matrix P P F) (p : L × Color) c' => Y p.1 (p.2, c')) = unif _ :=
    law_eq_unif_of_inverse (fun Y l c => Y (l, c.1) c.2) (fun _ => rfl) fun _ => rfl
  rw [noisyMosaics, ← regroup]
  ext ψ
  refine Law.ex_congr (unif _) fun Y => noise'.ex_congr fun E' => noise.ex_congr fun E => congrArg ψ ?_
  ext l r c
  exact add_assoc ..

/-- With uniform large tiles, the result is a noisy mosaic of the large tiles. -/
theorem nest_uniform [Finite G'] : ((unif _).bind fun Y => noise.map (nest pattern Y)) =
    (noisyMosaics pattern noise).map fun U l => reindex (.prodAssoc ..) (.prodAssoc ..) (U l) := by
  rw [noisyMosaics, ← law_bijective (Equiv.curry L Color (Tiled F P G')).bijective]
  rfl

end OneLength

variable {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] {δ δ' : ℕ → ℝ}

section Types
variable {L P G G' Color Color' : ℕ → Type} [∀ n, Fintype (L n)] [∀ n, Coded (L n)] [∀ n, Fintype (P n)]
  [∀ n, Coded (P n)] [∀ n, Fintype (G n)] [∀ n, Coded (G n)] [∀ n, Fintype (G' n)] [∀ n, Coded (G' n)]
  [∀ n, Fintype (Color n)] [∀ n, Coded (Color n)] [∀ n, Fintype (Color' n)] [∀ n, Coded (Color' n)]

/-- **The trivial encoding:** every place has a color of its own, and there is no noise. -/
theorem HasEncodingOn.trivial (hG : Listed enc G) (hP : Listed enc P) (hL : Listed enc L) :
    HasEncodingOn F G (fun n => G n × G n) (fun _ => 0) P L := by
  refine ⟨fun _ a b => (a, b), fun _ => .pure 0, by polytime, by polytime, .of_forall fun n E zero => ?_,
    .of_eq fun n => ?_⟩
  · obtain rfl : E = 0 := by simpa using zero
    exact ⟨Fin 0, inferInstance, 0, 0, by simp, by simp⟩
  · simp only [noisyMosaics, Law.map_pure, Pi.zero_apply, add_zero]
    exact law_eq_unif_of_inverse (fun U l c => (U l).submatrix (·, c.1) (·, c.2)) (fun _ => rfl) fun _ => rfl

/-- **Composition.** The outputs of the inner encoding are the tiles of the outer one. -/
theorem HasEncodingOn.comp [Faithful F] (outer : HasEncodingOn F G Color δ (fun n => P n × G' n) L)
    (inner : HasEncodingOn F G' Color' δ' P fun n => L n × Color n) (hG : Listed enc G := by polytime)
    (hG' : Listed enc G' := by polytime) (hC : Listed enc Color := by polytime) (hP : Listed enc P := by polytime)
    (hL : Listed enc L := by polytime) :
    HasEncodingOn F (fun n => G' n × G n) (fun n => Color n × Color' n) (fun n => δ' n + δ n) P L := by
  obtain ⟨pattern, noise, _, _, shared, random⟩ := outer
  obtain ⟨pattern', noise', _, _, shared', random'⟩ := inner
  refine ⟨fun n => nestedPattern (pattern n) (pattern' n),
    fun n => (noise' n).bind fun E' => (noise n).map (nest (pattern n) E'), by polytime, by polytime, ?_, ?_⟩
  · filter_upwards [shared, shared'] with n shared shared'
    simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨E', hE', E, hE, rfl⟩
    refine ((((shared' E' hE').mosaic (pattern n)).add (shared E hE)).submatrix id _).mono (le_of_eq ?_)
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  · simp only [← nest_real]
    calc (fun n => (noisyMosaics (pattern' n) (noise' n)).bind fun Y => (noise n).map (nest (pattern n) Y))
      _ ≋ fun n => (noisyMosaics (pattern n) (noise n)).map fun U l => reindex (.prodAssoc ..) (.prodAssoc ..) (U l) := by
        -- Replace the outputs of the inner encoding by uniform matrices,
        simpa only [nest_uniform] using reduction random' noise (fun n => nest (pattern n)) (by polytime)
      _ ≋ fun n => unif _ :=
        -- and then use the outer one.
        random.rewire (fun n U l => reindex (.prodAssoc ..) (.prodAssoc ..) (U l))
          (fun n => by simp only [reindex_apply]; fun_prop)
          fun n => law_pi_unif fun _ => law_bijective (reindex ..).bijective

end Types

/-! ## The same with numbers -/

variable {μ μ' k k' p p' L L' P : ℕ → ℕ}

theorem HasEncoding.congr (h : HasEncoding F μ k δ p L) (same : ∀ n, μ' n = μ n ∧ k' n = k n ∧ p' n = p n ∧ L' n = L n)
    (le : ∀ᶠ n in atTop, δ n ≤ δ' n) : HasEncoding F μ' k' δ' p' L' := by
  simp only [forall_and, ← funext_iff] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  obtain ⟨pattern, noise, computable, drawn, shared, random⟩ := h
  refine ⟨pattern, noise, computable, drawn, ?_, random⟩
  filter_upwards [shared, le] with n shared le E hE using (shared E hE).mono (by gcongr)

/-- **A constant number of rounds.** Start from the trivial encoding with a grid of side `P` and tiles of side `n`.
Round `i` uses the mosaics made so far as its tiles, and makes the `k ^ j` mosaics that the `j` later rounds need. -/
theorem HasEncoding.rounds [Faithful F] (hμ : PTime enc μ) (hk : PTime enc k) (hP : PTime enc P) {T : ℕ}
    (round : ∀ i j, i + j < T → HasEncoding F μ k δ (fun n => P n * (μ n ^ i * n)) fun n => k n ^ j) (i j : ℕ)
    (total : i + j = T) : HasEncoding F (fun n => P n * μ n ^ i) (fun n => P n ^ 2 * k n ^ i) (fun n => i * δ n)
      (fun n => n) fun n => k n ^ j := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact (HasEncodingOn.trivial (.fin hP) (.fin .self) (.fin (hk.powConst j))).rename (by simp) (by simp [sq])
      (fun _ => rfl) fun _ => rfl
  | succ i previous =>
    have outer : HasEncodingOn F (fun n => Fin (μ n)) (fun n => Fin (k n)) δ (fun n => Fin n × Fin (P n * μ n ^ i))
        fun n => Fin (k n ^ j) :=
      (round i j (by omega)).rename (fun _ => rfl) (fun _ => rfl) (by simp [mul_comm, mul_left_comm]) fun _ => rfl
    have inner : HasEncodingOn F (fun n => Fin (P n * μ n ^ i)) (fun n => Fin (P n ^ 2 * k n ^ i)) (fun n => i * δ n)
        (fun n => Fin n) fun n => Fin (k n ^ j) × Fin (k n) :=
      (previous (j + 1) (by omega)).rename (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by simp [pow_succ])
    simp only [Nat.cast_succ, add_one_mul]
    exact (outer.comp inner).rename (by simp [pow_succ, mul_assoc]) (by simp [pow_succ' _ i, mul_left_comm])
      (fun _ => rfl) fun _ => rfl

end OilAndVinegar
