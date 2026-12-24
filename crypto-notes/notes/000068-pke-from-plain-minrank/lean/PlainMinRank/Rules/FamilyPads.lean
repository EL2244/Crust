import PlainMinRank.Rules.Compression
import PlainMinRank.Stages
import PlainMinRank.BlowUp

/-!
# Changing the shape of a common-support pad

The paper's relation `φ →θ φ'` (Definition 15.1) is used only to turn a pad on `φ'`-families into one on `φ`-families. So the
steps are stated here directly as rules for pads.
-/

noncomputable section
namespace PlainMinRank.Tests
open Complexity Matrix
open scoped Kronecker

variable {𝒟 : Tests} {ε ε' : ℝ} {K K' a a' w w' : ℕ}

section Types
variable {J F p m H H' : Type} [Fintype J] [Fintype F] [Fintype p] [Fintype m] [Fintype H] [Fintype H']

/-- Deleting and renaming members, rows and columns. -/
theorem Pad.reshape (h : 𝒟.Pad (V := J → Matrix p m F2) ε K (compression a w)) {J' p' m' : Type} [Fintype J'] [Fintype p']
    [Fintype m'] (members : Fintype.card J' ≤ Fintype.card J) (rows : Fintype.card p' ≤ Fintype.card p)
    (columns : Fintype.card m' ≤ Fintype.card m) : 𝒟.Pad (V := J' → Matrix p' m' F2) ε K (compression a w) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le members
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le rows
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le columns
  refine h.image (.mk' (fun T i => (T (j i)).submatrix r c) fun _ _ => rfl) (fun T => ?_)
    fun _ hE => submatrix_mem_compression hE j r c
  obtain ⟨T', eq⟩ : ∃ T' : J × p × m → F2, ∀ z : J' × p' × m', T' (j z.1, r z.2.1, c z.2.2) = T z.1 z.2.1 z.2.2 :=
    ⟨_, (j.prodMap (r.prodMap c)).injective.extend_apply (fun z => T z.1 z.2.1 z.2.2) 0⟩
  exact ⟨fun i => .of fun x y => T' (i, x, y), funext fun i => Matrix.ext fun x y => eq (i, x, y)⟩

theorem Pad.transpose (h : 𝒟.Pad (V := J → Matrix p m F2) ε K (compression a w)) :
    𝒟.Pad (V := J → Matrix m p F2) ε K (compression w a) :=
  h.image (.mk' (fun T j => (T j)ᵀ) fun _ _ => rfl) (fun T => ⟨fun j => (T j)ᵀ, rfl⟩) fun _ => transpose_mem_compression

omit [Fintype J] [Fintype p] [Fintype m] [Fintype H] [Fintype H'] in
theorem _root_.PlainMinRank.AffineIn.kroneckerFamily {Ω A : Type} [AddCommGroup A] {σ : Ω → A} {B : Ω → F → J → Matrix p m F2}
    (h : AffineIn σ B) (T : F → Matrix H H' F2) : AffineIn σ fun ω => kroneckerFamily (B ω) T :=
  h.additive (PlainMinRank.kroneckerFamily · T) fun _ _ => by rw [kroneckerFamily_add]; rfl

/-- **Lemma 8.3(b) and (c).** The blow-up of a product pad whose noise is a compression family. -/
theorem Hides.blowUp_family {C : Type} [Fintype C] {ρ : Law (F → J → Matrix p m F2)} {ν : Law (J → Matrix p m F2)}
    (pad : 𝒟.Hides ε ρ ν) (noise : ∀ E ∈ ν.support, E ∈ compression a w) (tiling : Tiling H H' C) :
    ∃ ν' : Law (J → Matrix (H × p) (H' × m) F2), (∀ E ∈ ν'.support, E ∈ compression (Fintype.card C * a) (Fintype.card C * w)) ∧
      𝒟.Pseudorandom ((Fintype.card H * Fintype.card H' : ℕ) * ε) ((ρ.prod ν').prod (unif (F → Matrix H H' F2)))
        (fun x => x.1.1) fun x => kroneckerFamily x.1.1 x.2 + x.1.2 := by
  classical
  obtain ⟨factors, h⟩ := pad.blowUp tiling (compressionProduct a w) fun E hE => mem_compression_iff.1 (noise E hE)
  let join : (H → H' → J → Matrix p m F2) →+ (J → Matrix (H × p) (H' × m) F2) :=
    .mk' (fun T j => .of fun x y => T x.1 y.1 j x.2 y.2) fun _ _ => rfl
  have entry (T j x y) : join T j x y = T x.1 y.1 j x.2 y.2 := rfl
  refine ⟨factors.map fun f => ∑ c, join fun u u' => compressionProduct a w (f.1 u c) (f.2 u' c), fun E hE => ?_,
    (h.image join fun T => ⟨fun u u' j => .of fun x y => T j (u, x) (u', y), rfl⟩).of_eq ?_⟩
  · obtain ⟨f, -, rfl⟩ := Law.mem_support_map.1 hE
    exact sum_mem_compression Finset.univ fun c _ => ⟨.of fun x => (f.1 x.1 c).1 x.2,
      fun j => .of fun i y => (f.2 y.1 c).1 j i y.2,
      fun j => .of fun x => (f.1 x.1 c).2 j x.2, .of fun i y => (f.2 y.1 c).2 i y.2, fun _ => rfl⟩
  · same_law P f U
    refine Prod.ext rfl ?_
    ext j x y
    simp [entry, kroneckerFamily_apply, codeword, Finset.sum_apply, Matrix.sum_apply]

end Types

namespace FamilyPad
variable {p p' J J' m m' : ℕ}

theorem mono (h : 𝒟.FamilyPad ε p J m K a w) (hε : ε ≤ ε') (hp : p' ≤ p) (hJ : J' ≤ J) (hm : m' ≤ m) (hK : K ≤ K') (ha : a ≤ a')
    (hw : w ≤ w') : 𝒟.FamilyPad ε' p' J' m' K' a' w' :=
  Pad.mono (Pad.reshape h (by simpa using hJ) (by simpa using hp) (by simpa using hm)) hε hK (compression_mono ha hw)

/-- The rule (Entries-as-secret). -/
theorem of_entries (hε : 0 ≤ ε) (h : p * J * m ≤ K) : 𝒟.FamilyPad ε p J m K a w := by
  refine (Pad.of_covers (fun (i : Fin J × Fin p × Fin m) j => Matrix.of fun x y => if i = (j, x, y) then (1 : F2) else 0)
    (K := K) (by simpa [mul_comm p J, mul_assoc] using h) fun T => ⟨0, zero_mem_compression, fun i => T i.1 i.2.1 i.2.2, ?_⟩).mono
    hε le_rfl subset_rfl
  ext j x y
  simp [codeword, Finset.sum_apply, Matrix.sum_apply]

/-- A family with few rows in all is a compression family outright. -/
theorem of_few_rows (hε : 0 ≤ ε) (h : J * p ≤ w) : 𝒟.FamilyPad ε p J m K a w :=
  (Pad.of_covers (0 : Fin K → _) (K := K) (by simp) fun T : Fin J → Mat p m => ⟨T,
    transpose_mem_compression (mem_compression_of_rank_le (fun j => (T j)ᵀ.rank_le_width) (by simpa using h)),
    by rw [ZModModule.add_self]; exact zero_mem _⟩).mono hε le_rfl subset_rfl

/-- **Lemma 16.8.** Stacking the members in groups of `c`. -/
theorem stack {c : ℕ} (h : 𝒟.FamilyPad ε p (J * c) m K a w) : 𝒟.FamilyPad ε (p * c) J m K (a * c) w := by
  have h := Pad.reshape h (J' := Fin J × Fin c) (by simp) le_rfl le_rfl
  refine Pad.reshape (h.image (.mk' (fun T j => Matrix.of fun x : Fin p × Fin c => T (j, x.2) x.1) fun _ _ => rfl)
    (fun T => ⟨fun j => .of fun x => T j.1 (x, j.2), rfl⟩) ?_) le_rfl (by simp) le_rfl
  rintro E ⟨L, R, Y, X, eq⟩
  refine mem_compression (L ⊗ₖ (1 : Mat c c)) (fun j => .of fun i => R (j, i.2) i.1) (fun j => .of fun x => Y (j, x.2) x.1) X
    (by simp) (by simp) fun j => ?_
  ext x y
  refine (congrFun₂ (eq (j, x.2)) x.1 y).trans ?_
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

end FamilyPad
end PlainMinRank.Tests
