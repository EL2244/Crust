import PlainMinRank.Region.Forms
import PlainMinRank.Region.Nest

/-!
# The steps of the recursion on families (Definition 15.1, Lemmas 15.2, 16.1 and 16.8)

An *arrow* expresses a pseudorandom family, up to a compression family, by a few forms. Pads for the arguments of the forms then
give a pad for the family. All these pads have a public part, and support matrices that do not depend on it.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix Noise

variable {J J' R R' C C' H H' : Type} [Fintype J] [Fintype J'] [Fintype R] [Fintype R'] [Fintype C] [Fintype C'] [Fintype H]
  [Fintype H'] {𝒟 : Tests} {ε ε' θ θ' : ℝ} {π : PublicPart} {n a w K K' : ℕ} {shape shape' : ℕ → ℕ → ℕ → Prop}

namespace Tests

/-- A pseudorandom family is the sum of a codeword with `K` public families, a compression family of relative inner dimension
`θ`, and an element of `rest`. This is the state of an arrow in which some of the forms have been dealt with, and the others are
left. The noise is a compression family in the public part and the member jointly, so its support matrices depend on the coins
alone. -/
def Leaves (𝒟 : Tests) (ε : ℝ) (π : PublicPart) (K : ℕ) (θ : ℝ) (rest : π.Ω → Set (J → Matrix R C F2)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : π.Ω → ι → J → Matrix R C F2) (Ω : Type) (μ : Law Ω)
    (T E : π.Ω → Ω → J → Matrix R C F2) (a w : ℕ), (Fintype.card ι ≤ K ∧ a ≤ θ * Fintype.card R ∧ w ≤ θ * Fintype.card C) ∧
    AffineIn π.view P ∧ (∀ ω, AffineIn π.view fun x => E x ω) ∧ (∀ ω, (fun p : π.Ω × J => E p.1 ω p.2) ∈ compression a w) ∧
    𝒟.Fools ε π μ T ∧ ∀ x ω, ∃ y ∈ rest x, T x ω + E x ω + y ∈ code (P x)

/-- There is a common-support pad with a public part, with `K` public families and relative inner dimension `θ`. -/
def CommonPad (𝒟 : Tests) (ε : ℝ) (R J C : Type) [Fintype R] [Fintype J] [Fintype C] (K : ℕ) (θ : ℝ) : Prop :=
  ∃ π, 𝒟.Leaves ε π K θ fun _ => {T : J → Matrix R C F2 | T = 0}

/-- **Definition 15.1,** with noise of inner dimensions `(a, w)`, and `n` smaller families of the given shape. -/
def Arrow (𝒟 : Tests) (ε : ℝ) (R J C : Type) [Fintype R] [Fintype J] [Fintype C] (a w n : ℕ) (shape : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ (π : PublicPart) (𝒮 : π.Ω → Set (J → Matrix R C F2)) (Ω : Type) (μ : Law Ω) (T : π.Ω → Ω → J → Matrix R C F2)
    (E : Ω → J → Matrix R C F2),
    π.Expands shape n 𝒮 ∧ (∀ ω, E ω ∈ compression a w) ∧ 𝒟.Fools ε π μ T ∧ ∀ x ω, T x ω + E ω ∈ 𝒮 x

namespace CommonPad

/-- **Lemma 15.2(a),** deleting members. -/
theorem mono (h : 𝒟.CommonPad ε R J C K θ) (hε : ε ≤ ε') (rows : Fintype.card R' = Fintype.card R)
    (members : Fintype.card J' ≤ Fintype.card J) (columns : Fintype.card C' = Fintype.card C) (hK : K ≤ K') (hθ : θ ≤ θ') :
    𝒟.CommonPad ε' R' J' C' K' θ' := by
  obtain ⟨π, ι, _, P, Ω, μ, T, E, a, w, ⟨card, ha, hw⟩, hP, hE, noise, fools, mem⟩ := h
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le rows.le
  obtain ⟨member⟩ := Function.Embedding.nonempty_of_card_le members
  obtain ⟨column⟩ := Function.Embedding.nonempty_of_card_le columns.le
  let φ := restrict member row column
  refine ⟨π, ι, inferInstance, fun x k => φ (P x k), Ω, μ, _, fun x ω => φ (E x ω), a, w,
    ⟨card.trans hK, ha.trans (by rw [rows]; gcongr), hw.trans (by rw [columns]; gcongr)⟩, by affine, by affine,
    fun ω => submatrix_mem_compression (noise ω) (Prod.map id member) row column,
    (fools.image φ (restrict_onto _ _ _) (map_add φ)).mono hε, fun x ω => ⟨0, rfl, ?_⟩⟩
  obtain ⟨_, rfl, mem⟩ := mem x ω
  exact map_mem_of_mem_code φ (self_mem_code fun k => φ (P x k)) mem

/-- **Lemma 15.2(a),** transposing. -/
theorem transpose (h : 𝒟.CommonPad ε R J C K θ) : 𝒟.CommonPad ε C J R K θ := by
  obtain ⟨π, ι, _, P, Ω, μ, T, E, a, w, ⟨card, ha, hw⟩, hP, hE, noise, fools, mem⟩ := h
  let φ : (J → Matrix R C F2) →+ (J → Matrix C R F2) := .mk' (fun T j => (T j)ᵀ) fun _ _ => rfl
  refine ⟨π, ι, inferInstance, fun x k => φ (P x k), Ω, μ, _, fun x ω => φ (E x ω), w, a, ⟨card, hw, ha⟩, by affine, by affine,
    fun ω => transpose_mem_compression (noise ω), fools.image φ fun T => ⟨fun j => (T j)ᵀ, rfl⟩, fun x ω => ⟨0, rfl, ?_⟩⟩
  obtain ⟨_, rfl, mem⟩ := mem x ω
  exact map_mem_of_mem_code φ (self_mem_code fun k => φ (P x k)) mem

/-- The rule (Entries-as-secret). -/
theorem of_entries : 𝒟.CommonPad 0 R J C (Fintype.card (J × R × C)) 0 := by
  classical
  refine ⟨.uniform F2, J × R × C, inferInstance, fun _ k j => .of fun r c => if k = (j, r, c) then 1 else 0, _, unif _,
    fun _ T => T, fun _ _ => 0, 0, 0, by simp, .const _, fun _ => .const _, fun _ => zero_mem_compression,
    Pseudorandom.of_uniform _ _ fun _ _ => rfl, fun _ T => ⟨0, rfl, fun k => T k.1 k.2.1 k.2.2, ?_⟩⟩
  ext j r c
  simp [codeword, Finset.sum_apply, Matrix.sum_apply]

/-- One member of such a pad is a pad on matrices. -/
theorem hasPublicPad (h : 𝒟.CommonPad ε R J C K θ) (j : J) (rank : θ * Fintype.card R + θ * Fintype.card C ≤ w) :
    𝒟.HasPublicPad ε R C K w := by
  obtain ⟨π, ι, _, P, Ω, μ, T, E, a, b, ⟨card, ha, hb⟩, hP, hE, noise, fools, mem⟩ := h
  choose L Q Y X eq using noise
  -- Generalized inverses of the support matrices recover coordinate matrices that are affine in the noise.
  choose G hG using fun ω => exists_mul_mul_eq_self (L ω)
  choose G' hG' using fun ω => exists_mul_mul_eq_self (X ω)
  have low := (PublicPart.LowRank.of_left (π := π) L fun x ω => G ω * E x ω j).add (PublicPart.LowRank.of_left (π := π)
    (fun ω => (X ω)ᵀ) fun x ω => ((E x ω j + L ω * G ω * E x ω j) * G' ω)ᵀ).transpose
  refine .of (fun x k => P x k j) (by affine) card ⟨Ω, μ, _, fun x ω => E x ω j, fools.image (· j) fun T => ⟨fun _ => T, rfl⟩,
    (low.mono ?_).congr fun x ω => ?_, fun x ω => ?_⟩
  · simp only [Fintype.card_fin]
    exact_mod_cast (add_le_add ha hb).trans rank
  · have outside : E x ω j + L ω * G ω * E x ω j = (Y ω (x, j) + L ω * G ω * Y ω (x, j)) * X ω := by
      simp only [show E x ω j = _ from eq ω (x, j), Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hG]
      cancel_pairs
    rw [← transpose_mul, transpose_transpose, outside, Matrix.mul_assoc _ (X ω), Matrix.mul_assoc _ (X ω * _), hG', ← outside,
      Matrix.mul_assoc]
    cancel_pairs
  · obtain ⟨_, rfl, mem⟩ := mem x ω
    rw [add_zero] at mem
    exact map_mem_of_mem_code (Pi.evalAddMonoidHom (fun _ => Matrix R C F2) j) (self_mem_code fun k => P x k j) mem

end CommonPad

/-- **Lemma 15.2(b).** A pad is substituted for the argument of one form. -/
theorem Leaves.substitute {𝒮 rest : π.Ω → Set (J → Matrix R C F2)} (h : 𝒟.Leaves ε π K θ 𝒮) (t : KroneckerForm π J R C)
    (split : ∀ x, ∀ T ∈ 𝒮 x, ∃ U, ∃ T' ∈ rest x, T = t.map x U + T') (pad : 𝒟.CommonPad ε' t.R₀ t.F t.C₀ K' θ') :
    ∃ π', 𝒟.Leaves (ε' + ε) (π.prod π') (K + K') (θ + θ') fun x => rest x.1 := by
  obtain ⟨ι, _, P, Ω, μ, T, E, a, w, ⟨card, ha, hw⟩, hP, hE, noise, fools, mem⟩ := h
  obtain ⟨π', ι', _, P', Ω', μ', T', E', a', w', ⟨card', ha', hw'⟩, hP', hE', noise', fools', mem'⟩ := pad
  choose y hy mem using mem
  choose U z hz sum using fun x ω => split x _ (hy x ω)
  have known := t.map_known
  -- The argument of the form is first made uniform, and then replaced by the pad.
  have fresh := fools.fresh t.map (fun x ω => T x ω + t.map x (U x ω)) known fun x ω => ⟨U x ω, (add_add_cancel_left _ _).symm⟩
  have substituted := fresh.subst fools'
  have compressed (ω : Ω × Ω') : (fun p : (π.Ω × π'.Ω) × J => (E p.1.1 ω.1 + t.map p.1.1 (E' p.1.2 ω.2)) p.2) ∈
      compression (a + a' * Fintype.card t.R₁) (w + w' * Fintype.card t.C₁) :=
    add_mem_compression (E := fun p : (π.Ω × π'.Ω) × J => E p.1.1 ω.1 p.2)
      (submatrix_mem_compression (noise ω.1) (fun p : (π.Ω × π'.Ω) × J => (p.1.1, p.2)) id id)
      (t.map_mem_compression (E := fun x => E' x ω.2) (noise' ω.2))
  refine ⟨π', ι ⊕ ι', inferInstance, fun x => Sum.elim (P x.1) fun k => t.map x.1 (P' x.2 k), Ω × Ω', μ.prod μ', _,
    fun x ω => E x.1 ω.1 + t.map x.1 (E' x.2 ω.2), a + a' * Fintype.card t.R₁, w + w' * Fintype.card t.C₁,
    ⟨Fintype.card_sum.trans_le (add_le_add card card'), ?_, ?_⟩, by biaffine, fun ω => by biaffine, compressed, substituted,
    fun x ω => ⟨_, hz x.1 ω.1, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (Fintype.card t.R₁))
    simp only [Fintype.card_congr t.row, Fintype.card_prod, Nat.cast_add, Nat.cast_mul] at ha ⊢
    linarith
  · have := mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (Fintype.card t.C₁))
    simp only [Fintype.card_congr t.column, Fintype.card_prod, Nat.cast_add, Nat.cast_mul] at hw ⊢
    linarith
  · obtain ⟨s, hs⟩ := mem x.1 ω.1
    obtain ⟨_, rfl, s', hs'⟩ := mem' x.2 ω.2
    refine ⟨Sum.elim s s', ?_⟩
    simp only [codeword_sumElim, Sum.elim_inl, Sum.elim_inr, ← map_codeword, hs, hs', sum, map_add, map_zero]
    abel

/-- Substituting pads for the arguments of all the forms leaves nothing. -/
theorem Leaves.commonPad {𝒮 : π.Ω → Set (J → Matrix R C F2)} (h : 𝒟.Leaves ε π K θ 𝒮) (expands : π.Expands shape n 𝒮)
    (pads : ∀ r k c, shape r k c → 𝒟.CommonPad ε' (Fin r) (Fin k) (Fin c) K' θ') :
    𝒟.CommonPad (ε + n * ε') R J C (K + n * K') (θ + n * θ') := by
  induction n generalizing π ε K θ with
  | zero =>
    obtain ⟨ι, _, P, Ω, μ, T, E, a, w, sizes, hP, hE, noise, fools, mem⟩ := h
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨π, ι, inferInstance, P, Ω, μ, T, E, a, w, sizes, hP, hE, noise, fools,
      fun x ω => (mem x ω).imp fun y h => ⟨expands x y h.1, h.2⟩⟩
  | succ n ih =>
    obtain ⟨t, ht, rest, expands, split⟩ := expands
    obtain ⟨π', h⟩ := h.substitute t split ((pads _ _ _ ht).mono le_rfl (by simp) (by simp) (by simp) le_rfl le_rfl)
    refine (ih h (expands.comap (π' := π.prod π') Prod.fst fun f hf => by biaffine)).mono ?_ rfl le_rfl rfl ?_ ?_ <;>
      apply le_of_eq <;> push_cast <;> ring

namespace Arrow

theorem mono (h : 𝒟.Arrow ε R J C a w n shape) (le : ε ≤ ε') : 𝒟.Arrow ε' R J C a w n shape :=
  let ⟨π, 𝒮, Ω, μ, T, E, expands, noise, fools, mem⟩ := h
  ⟨π, 𝒮, Ω, μ, T, E, expands, noise, fools.mono le, mem⟩

/-- Pads for the smaller families give a pad for the large one. -/
theorem commonPad (h : 𝒟.Arrow ε R J C a w n shape) (ha : a ≤ θ * Fintype.card R) (hw : w ≤ θ * Fintype.card C)
    (pads : ∀ r k c, shape r k c → 𝒟.CommonPad ε' (Fin r) (Fin k) (Fin c) K θ') :
    𝒟.CommonPad (ε + n * ε') R J C (n * K) (θ + n * θ') := by
  obtain ⟨π, 𝒮, Ω, μ, T, E, expands, noise, fools, mem⟩ := h
  rw [← zero_add (n * K)]
  exact Leaves.commonPad ⟨Empty, inferInstance, fun _ => 0, Ω, μ, T, fun _ => E, a, w, ⟨by simp, ha, hw⟩, .const _,
    fun _ => .const _, fun ω => submatrix_mem_compression (noise ω) Prod.snd id id, fools,
    fun x ω => ⟨_, mem x ω, by rw [ZModModule.add_self]; exact zero_mem _⟩⟩ expands pads

/-- The blow-up of an arrow. The smaller families grow in proportion. -/
theorem blowUp {Cl : Type} [Fintype Cl] (h : 𝒟.Arrow ε R J C a w n shape) (tiling : Tiling H H' Cl)
    (larger : ∀ r k c, shape r k c → shape' (Fintype.card H * r) k (Fintype.card H' * c)) :
    𝒟.Arrow ((Fintype.card H * Fintype.card H' : ℕ) * ε) (H × R) J (H' × C) (Fintype.card Cl * a) (Fintype.card Cl * w)
      n shape' := by
  classical
  obtain ⟨π, 𝒮, Ω, μ, T, E, expands, noise, fools, mem⟩ := h
  obtain ⟨ι, _, P, hP, sub, expands⟩ := expands.exists_list
  choose α β eq using fun ω => mem_compression_iff.1 (noise ω)
  obtain ⟨coins, grid⟩ := PlainMinRank.blowUp tiling (compressionProduct a w) P (fun _ => α) (fun _ => β) hP (fun _ _ => .const _)
    (fools.fresh_secret (E := fun _ ω => compressionProduct a w (α ω) (β ω)) hP fun x ω => eq ω ▸ sub x _ (mem x ω))
  have grid := Fools.image (π := π) (μ := (coins.map fun ω => (fun u c => (ω.1 u c).elim 0 α, fun u c => (ω.2 u c).elim 0 β)).prod
      (unif (ι → Matrix H H' F2)))
    (T := fun x p u u' => codeword (P x) (fun k => p.2 k u u') + ∑ c, compressionProduct a w (p.1.1 u c) (p.1.2 u' c))
    grid (fun T j => Matrix.of fun (r : H × R) (c : H' × C) => T r.1 c.1 j r.2 c.2)
    fun T => ⟨fun u u' j => blocks (T j) (u, u'), rfl⟩
  refine ⟨π, fun x => {T | ∀ u, (fun j => blocks (T j) u) ∈ code (P x)}, _, _, _, _,
    expands.grid (.refl _) (.refl _) larger fun x T hT u u' => hT (u, u'),
    fun p => mem_compression (A := Cl × Fin a) (W := Cl × Fin w) (.of fun r c => (p.1.1 r.1 c.1).1 r.2 c.2)
      (fun j => .of fun c k => (p.1.2 k.1 c.1).1 j c.2 k.2) (fun j => .of fun r c => (p.1.1 r.1 c.1).2 j r.2 c.2)
      (.of fun c k => (p.1.2 k.1 c.1).2 c.2 k.2) (by simp) (by simp) fun _ => rfl,
    grid, fun x p u => ⟨fun k => p.2 k u.1 u.2, ?_⟩⟩
  ext j r c
  simp only [blocks_apply, Pi.add_apply, Matrix.add_apply, of_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply,
    compressionProduct_apply, Finset.sum_add_distrib, Fintype.sum_prod_type, add_add_cancel_right]

/-- **Lemma 16.1,** before the blow-up: a MinRank instance, cut into slices of columns. -/
theorem of_instance {κ : Type} [Fintype κ] (hard : 𝒟.HidesCode ε K (uniformProduct R κ (C × J))) (h : shape 1 K 1) :
    𝒟.Arrow ε R J C (Fintype.card κ) 0 1 shape := by
  let slices : Matrix R (C × J) F2 →+ (J → Matrix R C F2) := .mk' (fun T j => T.submatrix id (·, j)) fun _ _ => rfl
  have fools : 𝒟.Fools ε (.uniform (Fin K → Matrix R (C × J) F2))
      ((unif (Fin K → F2)).prod (unif (Matrix R κ F2 × Matrix κ (C × J) F2))) fun A ω => codeword A ω.1 + ω.2.1 * ω.2.2 :=
    hides_unif_iff.2 hard
  obtain ⟨t, ht, eq⟩ := KroneckerForm.exists_of_list (π := .uniform (Fin K → Matrix R (C × J) F2))
    (shape := shape) (fun A k => slices (A k)) (by dsimp only; affine) (by simpa using h)
  refine ⟨.uniform (Fin K → Matrix R (C × J) F2), codes fun A k => slices (A k), _, _, _, fun ω => slices (ω.2.1 * ω.2.2),
    .single t ht fun A _ ⟨s, hs⟩ => hs ▸ eq A s,
    fun ω => left_mem_compression ω.2.1 (fun j => ω.2.2.submatrix id (·, j)) le_rfl,
    fools.image slices fun T => ⟨.of fun r c => T c.2 r c.1, rfl⟩, fun A ω => ⟨ω.1, ?_⟩⟩
  rw [map_add, add_add_cancel_right, map_codeword]

/-- **Lemma 16.8.** Several members are stacked into one. -/
theorem of_stacking : 𝒟.Arrow 0 (R × H) J C 0 0 1
    fun r k c => r = Fintype.card R ∧ k = Fintype.card (J × H) ∧ c = Fintype.card C := by
  classical
  refine ⟨.uniform F2, fun _ => Set.univ, _, unif _, fun _ T => T, fun _ => 0,
    .single ⟨J × H, R, C, H, Unit, .refl _, (Equiv.prodPUnit C).symm, fun _ f j r _ => if f = (j, r) then 1 else 0,
      fun _ _ _ _ => .const _⟩ ⟨rfl, rfl, rfl⟩ fun _ T _ => ⟨fun f r c => T f.1 (r, f.2) c, ?_⟩,
    fun _ => zero_mem_compression, Pseudorandom.of_uniform _ _ fun _ _ => rfl, fun _ _ => trivial⟩
  ext j r c
  change _ = ∑ f : J × H, T f.1 (r.1, f.2) c * if f = (j, r.2) then 1 else 0
  simp

end Arrow
end Tests

end PlainMinRank
