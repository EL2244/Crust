import OilAndVinegar.Operators.Sizes

/-!
# The public key and the ciphertext look random (Section 6.4)

Alice's operator has had few inputs, so her second mosaic looks unrelated to the first. With noise, both then look like
uniform matrices. So Bob's operator is applied to a few random inputs, and its outputs look random and hide his bit.
-/

noncomputable section
namespace OilAndVinegar.Scheme
open Complexity Cryptography Filter Matrix

variable {F : Type} [Field F] [Fintype F] (ops : Operators F) (M : Mosaics F)

/-! ## The public key -/

/-- A random mosaic plus noise. -/
def noisyMosaic (ℓ : ℕ) : Law (Tiled F (Fin ℓ) (Fin (M.grid ℓ))) :=
  (unif _).bind fun Y => (M.noise ℓ).map fun E => mosaic (M.pattern ℓ) Y + E

/-- The public key that is made from a large and a small tile for each color, and from two noise matrices. -/
def publish (ℓ : ℕ) (tiles : Fin (M.colors ℓ) → Matrix (Fin ℓ) (Fin ℓ) F × Matrix (Fin (ops.t ℓ)) (Fin (ops.t ℓ)) F)
    (noise : TwoGrids F ℓ ℓ (M.grid ℓ)) : TwoGrids F ℓ (ops.t ℓ) (M.grid ℓ) :=
  (mosaic (M.pattern ℓ) (fun c => (tiles c).1) + noise.1,
    mosaic (M.pattern ℓ) (fun c => (tiles c).2) + crop (ops.t_le ℓ) noise.2)

/-- In the real key, the pairs of tiles are samples of Alice's operator. -/
theorem publish_real (ℓ : ℕ) : (scheme ops M ℓ).gen.map Prod.fst =
    ((ops.keys ℓ).bind fun fA => samples _ fA.apply).bind fun tiles =>
      ((M.noise ℓ).prod (M.noise ℓ)).map (publish ops M ℓ tiles) := by
  simp only [scheme, insideTiles_mosaic]
  rfl

/-- With uniform pairs of tiles, the key is a noisy mosaic and the corner of an independent one. -/
theorem publish_uniform (ℓ : ℕ) :
    ((unif _).bind fun tiles => ((M.noise ℓ).prod (M.noise ℓ)).map (publish ops M ℓ tiles)) =
      (noisyMosaic M ℓ).prod ((noisyMosaic M ℓ).map (crop (ops.t_le ℓ))) := by
  have corner := Fin.castLE_injective (ops.t_le ℓ)
  rw [unif_fun, ← unif_prod_unif, ← law_submatrix_eq_unif corner corner, law, Law.iid, Law.pi_prod, Law.pi_map]
  ext ψ
  simp only [noisyMosaic, unif_fun, Law.ex_bind, Law.ex_map, Law.ex_prod]
  exact Law.ex_congr _ fun Y => Law.ex_comm ..

/-! ## The ciphertext -/

section Positions
variable {P Q G : Type}

/-- Two grids, given by one matrix for each position inside a tile. These matrices are Bob's inputs and outputs. -/
def byPositions (X : P × P ⊕ Q × Q → Matrix G G F) : Tiled F P G × Tiled F Q G :=
  (of fun (i, a) (j, b) => X (.inl (i, j)) a b, of fun (i, a) (j, b) => X (.inr (i, j)) a b)

theorem law_byPositions [Finite P] [Finite Q] [Finite G] : law byPositions = unif (Tiled F P G × Tiled F Q G) :=
  law_eq_unif_of_inverse
    (fun (U, V) => Sum.elim (fun (i, j) => U.submatrix (i, ·) (j, ·)) fun (i, j) => V.submatrix (i, ·) (j, ·))
    (fun X => by ext (_ | _) <;> rfl) fun _ => rfl

end Positions

/-- The public key and the ciphertext that are made from Bob's inputs and outputs, and from what he adds for his bit. -/
def assemble {ℓ t m m' : ℕ}
    (pairs : Fin ℓ × Fin ℓ ⊕ Fin t × Fin t → Matrix (Fin m) (Fin m) F × Matrix (Fin m') (Fin m') F)
    (added : TwoGrids F ℓ t m') : TwoGrids F ℓ t m × TwoGrids F ℓ t m' :=
  (byPositions fun p => (pairs p).1, (byPositions fun p => (pairs p).2) + added)

/-- Under a uniform public key, what an eavesdropper sees consists of samples of Bob's operator. -/
theorem assemble_real (ℓ : ℕ) (b : F2) :
    (((ops.keys (M.grid ℓ)).bind fun fB => samples _ fB.apply).map (assemble · (0, if b = 0 then 0 else 1))) =
      (unif _).bind fun key => ((scheme ops M ℓ).enc key b).map fun c => (key, c) := by
  ext ψ
  simp only [samples, scheme, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, ex_law, Law.ex_pure]
  rw [← ex_unif_comp law_byPositions, Law.ex_comm]
  exact Law.ex_congr _ fun X => Law.ex_congr _ fun fB => congrArg ψ (Prod.ext rfl (Prod.ext (add_zero _) rfl))

/-- Uniform outputs remain uniform when the bit is added. -/
theorem assemble_uniform {ℓ t m m' : ℕ} (added : TwoGrids F ℓ t m') : law (assemble (m := m) · added) = unif _ :=
  law_family_pair law_byPositions ((law_comp law_byPositions (· + added)).trans (law_add_right added))

/-! ## The hybrid argument -/

variable [Coded F] [Bits F] [Faithful F] {ops M} {γ c₀ : ℝ}

/-- **The public key looks random.** -/
theorem key_looksRandom (hops : ops.Suitable γ c₀) (hM : M.Suitable γ c₀) :
    LooksRandom fun ℓ => (scheme ops M ℓ).gen.map Prod.fst := by
  obtain ⟨_, _, _⟩ := hM.computable
  have := hops.computable
  have alice := hops.looksRandom_at (s := fun ℓ => ℓ) (.of_forall fun _ => le_rfl) (fun ℓ => Fin (M.colors ℓ))
    (by simpa only [Nat.card_fin] using hM.few_colors)
  have whole : LooksRandom (noisyMosaic M) := hM.look_random
  have cropped : LooksRandom fun ℓ => (noisyMosaic M ℓ).map (crop (ops.t_le ℓ)) :=
    let corner (ℓ : ℕ) : Fin (ops.t ℓ) × Fin (M.grid ℓ) → _ := Prod.map (Fin.castLE (ops.t_le ℓ)) id
    have distinct (ℓ : ℕ) : Function.Injective (corner ℓ) := (Fin.castLE_injective _).prodMap Function.injective_id
    whole.rewire (fun ℓ => crop (ops.t_le ℓ)) (fun ℓ => IsProj.id.submatrix (corner ℓ) (corner ℓ))
      fun ℓ => law_submatrix_eq_unif (distinct ℓ) (distinct ℓ)
  calc (fun ℓ => (scheme ops M ℓ).gen.map Prod.fst)
    _ ≋ fun ℓ => (noisyMosaic M ℓ).prod ((noisyMosaic M ℓ).map (crop (ops.t_le ℓ))) := by
      -- Alice's operator looks random on one input for each color.
      simpa only [publish_real, publish_uniform] using
        reduction alice (fun ℓ => (M.noise ℓ).prod (M.noise ℓ)) (publish ops M) (by polytime)
    _ ≋ fun ℓ => unif _ :=
      -- The noise hides both mosaics.
      whole.prod cropped

/-- **Security.** The public key and the ciphertext together look random. -/
theorem secure (hops : ops.Suitable γ c₀) (hM : M.Suitable γ c₀) (large : ∀ᶠ ℓ in atTop, ℓ ≤ M.grid ℓ) (b : F2) :
    LooksRandom fun ℓ => (scheme ops M ℓ).view fun _ => b := by
  obtain ⟨_, -, -⟩ := hM.computable
  have := hops.computable
  have bob := hops.looksRandom_at large (fun ℓ => Fin ℓ × Fin ℓ ⊕ Fin (ops.t ℓ) × Fin (ops.t ℓ)) <|
    hM.large_grid.mono fun ℓ grid => by
      have : (ops.t ℓ * ops.t ℓ : ℝ) ≤ ℓ * ℓ := by exact_mod_cast Nat.mul_self_le_mul_self (ops.t_le ℓ)
      simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.cast_add, Nat.cast_mul]
      linarith [grid.1]
  calc (fun ℓ => (scheme ops M ℓ).view fun _ => b)
    _ ≋ fun ℓ => (unif _).bind fun key => ((scheme ops M ℓ).enc key b).map fun c => (key, c) :=
      -- The key looks random, and encryption is efficient.
      reduction (key_looksRandom hops hM) (fun ℓ => ops.keys (M.grid ℓ))
        (fun _ key fB => (key, acrossTiles fB key.1, acrossTiles fB key.2 + if b = 0 then 0 else 1)) (by polytime)
    _ ≋ fun ℓ => unif _ :=
      -- Bob's operator looks random on one input for each position inside a tile.
      bob.reduction (fun _ => .pure (0, if b = 0 then 0 else 1)) (fun _ => assemble) (by polytime)
        (assemble_real ops M · b) fun _ => assemble_uniform _

end OilAndVinegar.Scheme
