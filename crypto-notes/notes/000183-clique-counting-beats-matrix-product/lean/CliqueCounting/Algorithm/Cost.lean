import CliqueCounting.Algorithm.Identity
import CliqueCounting.Batching.Computing
import CliqueCounting.Model.Products

/-!
# Computing the main term and the correction (Sections 4.2 and 4.3)

Two differences from the paper. A batch, like a set `I(u, v)`, is handled as a matrix of zeros and ones and not as a list. This
takes one more matrix product of the same size each time. And to allow for Remark 5.1, a vertex may stand for `j` vertices, and
`x` may have `r` vertices more. Section 4 is the case `j = 1`, `r = 0`.
-/

namespace CliqueCounting

open Complexity.WordRAM Finset Model
open scoped Classical

/-- The sizes of the groups. The tuple `y` is divided into its first `K - 2` vertices and its last vertex. -/
structure Sizes (α j K r : ℝ) (U X Y₁ Y₂ Z : ℕ → Type) [∀ n, Stored (U n)] [∀ n, Stored (X n)] [∀ n, Stored (Y₁ n)]
    [∀ n, Stored (Y₂ n)] [∀ n, Stored (Z n)] [∀ n, Fintype (U n)] [∀ n, Fintype (X n)] [∀ n, Fintype (Y₁ n)]
    [∀ n, Fintype (Y₂ n)] [∀ n, Fintype (Z n)] : Prop where
  u : Dim α U j
  x : Dim α X (j * K + r)
  y₁ : Dim α Y₁ (j * (K - 2))
  y₂ : Dim α Y₂ j
  z : Dim α Z (j * (K - 1))
  extra : 0 ≤ r

variable {α τ j K r δ η : ℝ} {R U X Y₁ Y₂ Z L : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, Stored (U n)] [∀ n, Stored (X n)]
  [∀ n, Stored (Y₁ n)] [∀ n, Stored (Y₂ n)] [∀ n, Stored (Z n)] [∀ n, Stored (L n)]

/-- The model has all the weights, and `[x, y]` is a product of two factors, one for each piece of `y`. -/
structure Model.HasWeights (M : Model α R) (W : ∀ n, Weights (R n) (U n) (X n) (Y₁ n × Y₂ n) (Z n)) : Prop where
  x : M.Has fun n => (W n).x
  y : M.Has fun n => (W n).y
  z : M.Has fun n => (W n).z
  xz : M.Has₂ fun n => (W n).xz
  yz : M.Has₂ fun n => (W n).yz
  uv : M.Has₂ fun n => (W n).uv
  ux : M.Has₂ fun n => (W n).ux
  vx : M.Has₂ fun n => (W n).vx
  uy : M.Has₂ fun n => (W n).uy
  vy : M.Has₂ fun n => (W n).vy
  uz : M.Has₂ fun n => (W n).uz
  vz : M.Has₂ fun n => (W n).vz
  split : ∃ (xy₁ : ∀ n, X n → Y₁ n → R n) (xy₂ : ∀ n, X n → Y₂ n → R n), M.Has₂ xy₁ ∧ M.Has₂ xy₂ ∧
    ∀ n x y, (W n).xy x y = xy₁ n x y.1 * xy₂ n x y.2

variable {M : Model α R} {W : ∀ n, Weights (R n) (U n) (X n) (Y₁ n × Y₂ n) (Z n)} {P : ∀ n, Batching (U n) (L n)}

theorem Model.HasWeights.xy (w : M.HasWeights W) : M.Has₂ fun n => (W n).xy := by
  obtain ⟨xy₁, xy₂, h₁, h₂, split⟩ := w.split
  simp only [Has₂, split]
  exact .mul h₁.entry h₂.entry

variable [∀ n, Fintype (U n)] [∀ n, Fintype (X n)] [∀ n, Fintype (Y₁ n)] [∀ n, Fintype (Y₂ n)] [∀ n, Fintype (Z n)]
  [∀ n, Fintype (L n)]

theorem Sizes.y (size : Sizes α j K r U X Y₁ Y₂ Z) : Dim α (fun n => Y₁ n × Y₂ n) (j * (K - 1)) :=
  (size.y₁.prod size.y₂).mono (by linarith)

/-- `n ≤ n ^ (K - 1)`. -/
theorem Sizes.u_le (size : Sizes α j K r U X Y₁ Y₂ Z) : Dim α U (j * (K - 1)) := size.u.mono (by linarith [size.y₁.nonneg])

variable (mul : M.Multiplies τ) (hτ : 2 ≤ τ) (size : Sizes α j K r U X Y₁ Y₂ Z) (w : M.HasWeights W)
  (hP : Computed α P (j * (2 - η)) (j * (1 + δ)))
include mul hτ size w hP

/-- **Lemma 4.3.** The main term takes a few small products for each batch. -/
theorem has_mainTerm (cost : j * ((K - 1) * τ + 2 + δ) + r ≤ α) : M.Has₀ fun n => (W n).mainTerm (P n) := by
  have longer : j * (K - 1) ≤ j * K + r := by linarith [size.u.nonneg, size.extra]
  -- There is time for a small product in every batch.
  have small {I J J' : ℕ → Type} [∀ n, Stored (I n)] [∀ n, Stored (J n)] [∀ n, Stored (J' n)] [∀ n, Fintype (I n)]
      [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)] (hI : Dim α I (j * K + r)) (hJ : Dim α J (j * (K - 1)))
      (hJ' : Dim α J' (j * (K - 1))) : M.Product L I J J' :=
    mul.product hτ hP.batches hI hJ hJ' _ ⟨hJ.nonneg, longer, le_rfl, le_rfl⟩ (by linarith)
  have member : M.Has₃ fun n ℓ u v => if (P n).In ℓ (u, v) then 1 else 0 :=
    .ite ((hP.isKept.comp Lookup.self.snd).not.and
      (hP.batches.listed.eq (hP.label.comp Lookup.self.snd) Lookup.self.fst)) M.has_one
  -- `A_M`: first sum over the partner `v` of `u` in the batch, and then over `u`.
  have hA : M.Has₃ fun n ℓ => ∑ p with (P n).In ℓ p, (W n).A p := by
    have partner : M.Has₃ fun n ℓ u y => ∑ v, (if (P n).In ℓ (u, v) then 1 else 0) * (W n).vy v y :=
      small (size.u_le.mono longer) size.u_le size.y _ _ member w.vy.entry
    refine Has.congr (small size.x size.u_le size.y (fun n _ x u => (W n).ux u x)
      (fun n ℓ u y => (W n).uy u y * ∑ v, (if (P n).In ℓ (u, v) then 1 else 0) * (W n).vy v y)
      w.ux.entry (.mul w.uy.entry partner)) fun n _ => ?_
    simp only [Finset.sum_apply]
    simp [sum_filter, Fintype.sum_prod_type, mul_sum, Weights.A, mul_assoc]
  -- `B_M`: the same with `u` and `v` exchanged.
  have hB : M.Has₃ fun n ℓ => ∑ p with (P n).In ℓ p, (W n).B p := by
    have partner : M.Has₃ fun n ℓ v z => ∑ u, (if (P n).In ℓ (u, v) then 1 else 0) * (W n).uv u v * (W n).uz u z :=
      small (size.u_le.mono longer) size.u_le size.z _ _ (.mul member.entry w.uv.entry) w.uz.entry
    refine Has.congr (small size.x size.u_le size.z (fun n _ x v => (W n).vx v x)
      (fun n ℓ v z => (W n).vz v z * ∑ u, (if (P n).In ℓ (u, v) then 1 else 0) * (W n).uv u v * (W n).uz u z)
      w.vx.entry (.mul w.vz.entry partner)) fun n _ => ?_
    simp only [Finset.sum_apply]
    simp [sum_filter, Fintype.sum_prod_type_right, mul_sum, Weights.B, mul_assoc, mul_comm, mul_left_comm]
  -- The triangle count `⟨A_M, B_M⟩`.
  have hH : M.Has₃ fun n ℓ x z => ∑ y, (W n).xy x y * (∑ p with (P n).In ℓ p, (W n).A p) x y * ((W n).y y * (W n).yz y z) :=
    small size.x size.y size.z _ _ (.mul w.xy.entry hA) (.mul w.y.entry w.yz.entry)
  have rest : M.Has₃ fun n ℓ x z => (W n).x x * (W n).z z * (W n).xz x z * (∑ p with (P n).In ℓ p, (W n).B p) x z :=
    .mul (.mul (.mul w.x.entry w.z.entry) w.xz.entry) hB
  refine Has.congr ((Has.mul rest hH).total (hP.batches.prod (size.x.prod size.z))
    (by linarith [mul_le_mul_of_nonneg_left hτ size.z.nonneg])) fun n _ => ?_
  exact (sum_congr rfl fun ℓ _ => (W n).triangles_eq ..).trans (Fintype.sum_prod_type' _).symm

/-- Step 1 of Lemma 4.4. In `Q`, the vertex `v'` is checked only against `y` and `u'` only against `z`, so it is a matrix product. -/
theorem has_Q (cost : j * ((K - 1) * τ + 2) ≤ α) : M.Has₃ fun n => (W n).Q (P n) := by
  have square {J : ℕ → Type} [∀ n, Stored (J n)] [∀ n, Fintype (J n)] (hJ : Dim α J (j * (K - 1))) :
      M.Product (fun n => U n × U n) (fun n => Y₁ n × Y₂ n) U J :=
    mul.product hτ (size.u.prod size.u) size.y size.u_le hJ _ ⟨hJ.nonneg, le_rfl, le_rfl, le_rfl⟩ (by linarith)
  have together : M.Has₂ fun n p q => if (P n).Together p q then 1 else 0 :=
    .ite ((hP.isKept.comp Lookup.self.fst).not.and <| (hP.isKept.comp Lookup.self.snd).not.and <|
      (hP.batches.listed.eq (hP.label.comp Lookup.self.fst) (hP.label.comp Lookup.self.snd)).and
      ((size.u.prod size.u).listed.eq Lookup.self.fst Lookup.self.snd).not) M.has_one
  have partner : M.Has₃ fun n (s : U n × U n) y u' =>
      ∑ v', (W n).vy v' y * if (P n).Together (s.1, v') (u', s.2) then 1 else 0 :=
    square size.u_le _ _ w.vy.entry together.entry
  have cross := square size.z _ (fun n s u' z => (W n).uv u' s.2 * (W n).uz u' z) partner (.mul w.uv.entry w.uz.entry)
  have own : M.Has₃ fun n (s : U n × U n) y z => (W n).uv s.1 s.2 * (W n).vy s.2 y * (W n).uz s.1 z :=
    .mul (.mul w.uv.entry w.vy.entry) w.uz.entry
  refine (Has.sub cross own).congr fun n _ => ?_
  simp only [Weights.Q, sub_left_inj, sum_filter, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring

/-- **Lemma 4.4.** The correction needs only the kept rows of the big product. -/
theorem has_correction (hη : 0 ≤ η) (cost₁ : j * ((K - 1) * τ + 2) ≤ α) (cost₂ : j * (K * τ - η * (τ - 2)) + r ≤ α) :
    M.Has₀ fun n => (W n).correction (P n) := by
  obtain ⟨xy₁, xy₂, hxy₁, hxy₂, split⟩ := w.split
  have dropped := mul_nonneg size.u.nonneg hη
  have rows := hP.kept.prod size.y₁
  -- Step 2: the sum over `x`.
  have big : M.Has₃ fun n (_ : Unit) (row : {p // (P n).Kept p} × Y₁ n) (col : Y₂ n × Z n) =>
      ∑ x, (W n).x x * (W n).ux row.1.1.1 x * (W n).vx row.1.1.2 x * xy₁ n x row.2 * (xy₂ n x col.1 * (W n).xz x col.2) :=
    mul.product hτ .unit rows size.x (size.y₂.prod size.z) _ ⟨rows.nonneg, le_rfl, by linarith [size.extra], by linarith⟩
      (by linarith) _ _ (.mul (.mul (.mul w.x.entry w.ux.entry) w.vx.entry) hxy₁.entry) (.mul hxy₂.entry w.xz.entry)
  -- Step 3: the remaining sum.
  have rest : M.Has₃ fun n (s : {p // (P n).Kept p}) y z =>
      (W n).y y * (W n).z z * (W n).yz y z * (W n).uy s.1.1 y * (W n).vz s.1.2 z * (W n).Q (P n) s.1 y z :=
    .mul (.mul (.mul (.mul (.mul w.y.entry w.z.entry) w.yz.entry) w.uy.entry) w.vz.entry) (has_Q mul hτ size w hP cost₁).entry
  refine Has.congr ((Has.mul rest (big.entry (i := fun _ _ => ()) (j := fun _ t => (t.1, t.2.1.1))
    (k := fun _ t => (t.2.1.2, t.2.2)) (.const .unit))).total (hP.kept.prod (size.y.prod size.z))
    (by linarith [mul_le_mul_of_nonneg_left hτ size.z.nonneg])) fun n _ => ?_
  dsimp only [Weights.correction]
  rw [sum_subtype (p := (P n).Kept) (F := inferInstance) _ (by simp), Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type (α₂ := Z n), sum_comm]
  refine sum_congr rfl fun y _ => sum_comm.trans (sum_congr rfl fun z _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by simp only [Weights.G, Weights.T, split]; ring

end CliqueCounting
