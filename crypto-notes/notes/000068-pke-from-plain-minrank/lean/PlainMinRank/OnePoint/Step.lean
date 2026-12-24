import PlainMinRank.Rules.FamilyPads

/-!
# One step of the recursion (Lemma 9.3)

Cut each of `v` noisy codewords with a common column space into `J` slices of columns. The `v` slices with index `j`, side by
side, form member `j` of a pad. Its blow-up consumes `K` uniform matrices that are wide, and produces `J` matrices that are
tall.
-/

noncomputable section
namespace PlainMinRank.Tests
open Complexity Cryptography Matrix

variable {𝒟 : Tests} {ε ε' θ θ' : ℝ} {n J c K K' r v H H' C a w : ℕ}

/-- Member `j` consists of slice `j` of each matrix. -/
def slices : (Fin v → Mat n (J * c)) →+ (Fin J → Matrix (Fin n) (Fin v × Fin c) F2) :=
  .mk' (fun W j => .of fun x y => W y.1 x (finProdFinEquiv (j, y.2))) fun _ _ => rfl

theorem slices_apply (W : Fin v → Mat n (J * c)) (j x y) : slices W j x y = W y.1 x (finProdFinEquiv (j, y.2)) := rfl

/-- The public families of the sliced instance: one for each public matrix and each noisy codeword. -/
def slicedCode (v : ℕ) (A : Fin K → Mat n (J * c)) (k : Fin v × Fin K) := slices fun i => if k.1 = i then A k.2 else 0

/-- A sliced instance of support learning is a product pad. -/
theorem Near.hides_slices (hard : 𝒟.Near ε (supportLearning n (J * c) K r v) (unif _)) :
    𝒟.Hides ε (law (slicedCode (K := K) v)) (law fun x : Mat n r × (Fin v → Mat r (J * c)) => slices fun i => x.1 * x.2 i) := by
  have words : 𝒟.Pseudorandom ε (unif ((Fin K → Mat n (J * c)) × (Fin v → Str K) × Mat n r × (Fin v → Mat r (J * c))))
      (fun x => x.1) fun x i => codeword x.1 (x.2.1 i) + x.2.2.1 * x.2.2.2 i :=
    hard.congr (by unfold supportLearning; same_law) (by same_law)
  have onto : Function.Surjective (slices (n := n) (J := J) (c := c) (v := v)) := fun T =>
    ⟨fun i => .of fun x y => T (finProdFinEquiv.symm y).1 x (i, (finProdFinEquiv.symm y).2), by
      ext j x y; simp only [slices_apply, of_apply, Equiv.symm_apply_apply]⟩
  refine ((words.image slices onto).given (σ' := fun x => slicedCode v x.1) (by unfold slicedCode; affine)).of_eq ?_
  simp only [← unif_prod_unif]
  rw [← law_bijective (Equiv.curry (Fin v) (Fin K) F2).bijective]
  same_law A s L R
  refine Prod.ext rfl ?_
  ext j x y
  simp only [slicedCode, codeword, slices_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_apply, Matrix.sum_apply,
    Pi.smul_apply, Matrix.smul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y.1 (fun i _ ne => by simp [ne]) (by simp)]
  simp

/-- **Lemma 9.3.** A pad for the `K` matrices that are consumed gives a pad for the `J` that are produced. -/
theorem FamilyPad.step (pad : 𝒟.FamilyPad ε' H K (H' * v) K' a w) (hard : 𝒟.Near ε (supportLearning n (J * c) K r v) (unif _))
    (tiling : HasTiling H' C) (wide : H ≤ H') :
    𝒟.FamilyPad (ε' + (H * H' : ℕ) * ε) (H * n) J (H' * v * c) K' (a * n + C * r) (w * c) := by
  obtain ⟨t⟩ := tiling.tiling (Fin H) (Fin H') (Fin C) (by simpa using wide) (by simp) (by simp)
  obtain ⟨ν, noise, big⟩ := hard.hides_slices.blowUp_family (a := r) (w := 0) (fun E hE => by
    obtain ⟨⟨L, R⟩, rfl⟩ := mem_support_law.1 hE
    exact left_mem_compression L (slices R) (by simp)) t
  simp only [Fintype.card_fin] at noise big
  -- The `v` uniform matrices that go with one public matrix are the blocks of one wide matrix.
  let blocks : (Fin K → Matrix (Fin H) (Fin H' × Fin v) F2) →+ (Fin v × Fin K → Mat H H') :=
    .mk' (fun T k => .of fun u u' => T k.2 u (u', k.1)) fun _ _ => rfl
  have blocks_apply (T k u u') : blocks T k u u' = T k.2 u (u', k.1) := rfl
  have small := (Pad.reshape pad le_rfl le_rfl (by simp)).image blocks
    (fun U => ⟨fun k => .of fun u y => U (y.2, k) u y.1, rfl⟩) fun _ => Set.mem_image_of_mem blocks
  refine (small.substitute (σ := Prod.fst) (fun x => kroneckerFamily x.1) Prod.snd big ?_
    (AffineIn.refl _).kroneckerFamily).reshape le_rfl (by simp) (by simp [mul_assoc])
  rintro ⟨Γ, E⟩ hx _ ⟨T, hT, rfl⟩
  obtain ⟨hΓ, hE⟩ := Law.mem_support_prod.1 hx
  obtain ⟨A, rfl⟩ := mem_support_law.1 hΓ
  refine add_mem_compression (w := w * c) ?_ (noise E hE)
  have := submatrix_mem_compression (kroneckerFamily_mem_compression hT fun k j => (A k).submatrix id (finProdFinEquiv ⟨j, ·⟩))
    id id fun y : Fin H' × Fin v × Fin c => ((y.1, y.2.1), y.2.2)
  simp only [Fintype.card_fin] at this
  convert this using 1
  ext j x y
  simp only [kroneckerFamily_apply, Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, slicedCode, slices_apply,
    Fintype.sum_prod_type, blocks_apply]
  rw [Finset.sum_eq_single y.2.1 (fun i _ ne => by simp [ne]) (by simp)]
  simp

/-- There is a pad whose noise is a compression family of relative inner dimension `θ`. -/
def RelativePad (𝒟 : Tests) (ε θ : ℝ) (p J m K : ℕ) : Prop :=
  ∃ a w : ℕ, a ≤ θ * p ∧ w ≤ θ * m ∧ 𝒟.FamilyPad ε p J m K a w

namespace RelativePad
variable {p m J' : ℕ}

theorem transpose (h : 𝒟.RelativePad ε θ p J m K) : 𝒟.RelativePad ε θ m J p K :=
  let ⟨a, w, ha, hw, h⟩ := h
  ⟨w, a, hw, ha, Pad.transpose h⟩

theorem mono (h : 𝒟.RelativePad ε θ p J m K) (hε : ε ≤ ε') (hθ : θ ≤ θ') (hJ : J' ≤ J) : 𝒟.RelativePad ε' θ' p J' m K :=
  let ⟨a, w, ha, hw, h⟩ := h
  ⟨a, w, ha.trans (by gcongr), hw.trans (by gcongr), h.mono hε le_rfl hJ le_rfl le_rfl le_rfl le_rfl⟩

/-- In a step, the relative inner dimensions add up. -/
theorem step (pad : 𝒟.RelativePad ε' θ' H K (H' * v) K') (hard : 𝒟.Near ε (supportLearning n (J * c) K r v) (unif _))
    (tiling : HasTiling H' C) (wide : H ≤ H') (hθ : 0 ≤ θ) (thin : (C * r : ℕ) ≤ θ * (H * n : ℕ)) :
    𝒟.RelativePad (ε' + (H * H' : ℕ) * ε) (θ' + θ) (H * n) J (H' * v * c) K' := by
  obtain ⟨a, w, ha, hw, pad⟩ := pad
  refine ⟨_, _, ?_, ?_, pad.step hard tiling wide⟩ <;> push_cast at hw thin ⊢
  · linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)]
  · have : 0 ≤ θ * (H' * v * c) := by positivity
    linarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg c)]

end RelativePad
end PlainMinRank.Tests
