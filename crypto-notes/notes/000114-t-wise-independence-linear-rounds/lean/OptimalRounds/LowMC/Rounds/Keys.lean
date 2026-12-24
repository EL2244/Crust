import OptimalRounds.General.LowerBounds
import OptimalRounds.LowMC.Pairs
import OptimalRounds.LowMC.Rounds.Collisions

/-!
# The round keys of LowMC

Three simple facts. The first and last keys absorb translations. A random affine key schedule gives independent round
keys to two different master keys. And the key bits in the identity part can be postponed to the last key, so they add
no entropy.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Function AESIndependence
open scoped Matrix

variable (L : LowMC) {r K : ℕ}

theorem card_block : Fintype.card L.Block = 2 ^ L.n := by simp [n, mul_comm]

/-- The cipher as a permutation. -/
def cipher : (r : ℕ) → L.Matrices r → (Fin (r + 1) → L.Block) → Perm L.Block
  | 0, M, u => affineMap (M 0) (u 0)
  | r + 1, M, u => affineMap (M (Fin.last _)) (u (Fin.last _)) * L.sboxPerm * cipher r (Fin.init M) (Fin.init u)

theorem encrypt_eq : L.encrypt r = fun M u => ⇑(L.cipher r M u) := by
  induction r with
  | zero => rfl
  | succ r ih => funext M u x; simp only [encrypt, cipher, Perm.mul_apply, affineMap_apply, coe_sboxPerm, ih]

theorem withMatrices_eq (M : L.Matrices r) : L.withMatrices M = law fun u => ⇑(L.cipher r M u) := by
  rw [withMatrices, encrypt_eq]

theorem encrypt_bijective (M : L.Matrices r) (u : Fin (r + 1) → L.Block) : Bijective (L.encrypt r M u) := by
  rw [encrypt_eq]
  exact Equiv.bijective _

theorem absorbsKeys (M : L.Matrices r) : AbsorbsKeys (L.cipher r M) := fun v => by
  refine ⟨⟨.addRight fun j => if j = 0 then (M 0).val *ᵥ v else 0, fun u => ?_⟩,
    .addRight fun j => if j = Fin.last r then v else 0, fun u => ?_⟩
  · induction r with
    | zero =>
      refine Equiv.ext fun x => ?_
      show (M 0).val *ᵥ x + (u 0 + (M 0).val *ᵥ v) = (M 0).val *ᵥ (x + v) + u 0
      rw [Matrix.mulVec_add, add_assoc, add_comm (u 0)]
    | succ r ih =>
      rw [cipher, cipher, mul_assoc _ (L.cipher r _ _), ← ih]
      refine congrArg₂ (fun last init => affineMap _ last * _ * L.cipher r _ init) ?_ (funext fun j => ?_) <;>
        simp [Fin.init]
  · obtain _ | r := r
    · exact Equiv.ext fun x => (add_assoc ((M 0).val *ᵥ x) (u 0) v).symm
    have init : Fin.init (u + fun j => if j = Fin.last (r + 1) then v else 0) = Fin.init u :=
      funext fun j => by simp [Fin.init]
    exact Equiv.ext fun x => by simp [cipher, init, add_assoc]

/-- The round keys that the schedule `G` derives from the master key `z`. -/
def roundKeys (G : L.Schedule r K) (z : Word K) : Fin (r + 1) → L.Block := fun j => (G j).1 *ᵥ z + (G j).2

theorem withSchedule_eq (M : L.Matrices r) (G : L.Schedule r K) :
    L.withSchedule M G = law fun z => ⇑(L.cipher r M (L.roundKeys G z)) := by
  rw [withSchedule, encrypt_eq]
  rfl

/-- Over the choice of the schedule, the round keys of two different master keys are independent and uniform. -/
theorem law_roundKeys {z z' : Word K} (ne : z' ≠ z) :
    (law fun G : L.Schedule r K => (L.roundKeys G z, L.roundKeys G z')) = unif _ := by
  have additive (G G' : L.Schedule r K) (z) : L.roundKeys (G + G') z = L.roundKeys G z + L.roundKeys G' z :=
    funext fun j => (congrArg (· + _) (Matrix.add_mulVec (G j).1 (G' j).1 z)).trans (add_add_add_comm _ _ _ _)
  refine law_of_surjective (.mk' (fun G : L.Schedule r K => (L.roundKeys G z, L.roundKeys G z'))
    fun G G' => Prod.ext (additive G G' z) (additive G G' z')) fun (u, u') => ?_
  obtain ⟨i, differ⟩ := ne_iff.1 ne
  have flip : z' i = z i + 1 := (by decide : ∀ p q : ZMod 2, p ≠ q → p = q + 1) _ _ differ
  refine ⟨fun j => (.of fun bit k => if k = i then u' j bit - u j bit else 0,
      fun bit => u j bit - (u' j bit - u j bit) * z i),
    Prod.ext ?_ ?_⟩ <;> funext j bit
  · simp [roundKeys, Matrix.mulVec, dotProduct]
  · simp [roundKeys, Matrix.mulVec, dotProduct, flip]
    ring

/-- Up to a last translation, the cipher depends on only `3 g` bits for each round. -/
theorem exists_few_maps (M : L.Matrices r) : ∃ maps : Finset (L.Block → L.Block),
    #maps ≤ 2 ^ (3 * L.g * r) ∧ ∀ u, ∃ f ∈ maps, ∃ v, L.encrypt r M u = (f · + v) := by
  induction r with
  | zero => exact ⟨{((M 0).val *ᵥ ·)}, by simp, fun u => ⟨_, mem_singleton_self _, u 0, rfl⟩⟩
  | succ r ih =>
    obtain ⟨maps, few, covers⟩ := ih (Fin.init M)
    refine ⟨(maps ×ˢ univ).image fun (p : (L.Block → L.Block) × (Fin L.g × Fin 3 → ZMod 2)) x =>
      (M (Fin.last _)).val *ᵥ L.sboxLayer (p.1 x + Sum.elim p.2 0), card_image_le.trans ?_, fun u => ?_⟩
    · rw [card_product, Nat.mul_succ _ r, pow_add]
      exact Nat.mul_le_mul few (by simp [mul_comm])
    obtain ⟨f, mem, v, same⟩ := covers (Fin.init u)
    have postponed (y : L.Block) :
        L.sboxLayer (y + v) = L.sboxLayer (y + Sum.elim (v ∘ .inl) 0) + Sum.elim (fun _ => 0) (v ∘ .inr) := by
      funext bit
      rcases bit with ⟨box, j⟩ | i <;> simp [sboxLayer]
    refine ⟨_, mem_image.2 ⟨(f, v ∘ .inl), by simpa using mem, rfl⟩,
      (M (Fin.last _)).val *ᵥ Sum.elim (fun _ => 0) (v ∘ .inr) + u (Fin.last _), funext fun x => ?_⟩
    rw [encrypt, same, postponed, Matrix.mulVec_add, add_assoc]

theorem rounds_ge {t : ℕ} {ε : ℝ} {M : L.Matrices r} (pos : 0 < t) (ht : t ≤ 2 ^ L.n) (hε : ε < 1)
    (close : SeparationAtMost (L.withMatrices M) t ε) : (L.n - 1.45) * t ≤ (L.n + 3 * L.g * r : ℝ) := by
  obtain ⟨maps, few, covers⟩ := L.exists_few_maps M
  have count := descFactorial_le_card (L.card_block ▸ ht) hε close
    ((univ ×ˢ maps).image fun (p : L.Block × (L.Block → L.Block)) x => p.2 x + p.1) fun u => by
      obtain ⟨f, mem, v, same⟩ := covers u
      exact mem_image.2 ⟨(v, f), by simpa using mem, same.symm⟩
  replace count := count.trans card_image_le
  rw [card_product, card_univ, card_block] at count
  exact (bits_ge pos ht ((count.trans (Nat.mul_le_mul_left _ few)).trans_eq (pow_add 2 L.n _).symm)).trans_eq
    (by push_cast; rfl)

end OptimalRounds.LowMC
