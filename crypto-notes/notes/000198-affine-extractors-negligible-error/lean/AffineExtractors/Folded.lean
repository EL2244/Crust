import AffineExtractors.Folded.Field
import AffineExtractors.Folded.Wronskian

/-!
# The candidates for shortening the source

Each string `z` of `χ` bits, read as an element of the field `𝕂`, names a linear map `folded e z`. Almost all of these
maps keep `e` dimensions of a given subspace (Lemma 9.2, the lossless condenser of Forbes and Shpilka). Among a few of
them one keeps half of the dimension (Lemma A.2, the subspace design of Guruswami and Kopparty).
-/

noncomputable section

namespace AffineExtractors

open Complexity Finset Module

variable {χ l e : ℕ} {U : Submodule 𝔽₂ (BitString l)}

/-- The element of `𝕂` that a string of `χ` bits stands for. -/
def toField (z : BitString χ) : smallField χ := (smallField χ).ofBits (resize _ z)

/-- The bits of an element of `𝕂`. -/
def ofField : smallField χ →ₗ[𝔽₂] BitString χ := resize χ ∘ₗ (smallField χ).ofBits.symm.toLinearMap

theorem toField_injective : Function.Injective (toField (χ := χ)) :=
  (smallField χ).ofBits.injective.comp (resize_injective (le_max_left χ 1))

theorem toField_ofField (pos : 0 < χ) (z : smallField χ) : toField (ofField z) = z := by
  simp [toField, ofField, resize_resize (max_le le_rfl pos)]

/-- The map `Ev_{z,e}` of (9.1), with its `e` values written one after another. -/
def folded (e : ℕ) (z : BitString χ) : BitString l →ₗ[𝔽₂] BitString (e * χ) :=
  LinearMap.pi (fun j => .proj j.modNat ∘ₗ ofField ∘ₗ .proj j.divNat) ∘ₗ Ev (generator χ) (toField z) e

theorem ker_folded_le (pos : 0 < χ) (z : BitString χ) :
    LinearMap.ker (folded (l := l) e z) ≤ LinearMap.ker (Ev (generator χ) (toField z) e) := fun x hx =>
  funext fun b => Function.LeftInverse.injective (toField_ofField pos) <| funext fun i => by
    obtain ⟨j, hj⟩ := finProdFinEquiv.symm.surjective (b, i)
    cases hj
    exact (congrFun hx j).trans (by simp)

/-- What `folded` does not keep of a subspace, it loses. -/
theorem finrank_le_kept_add_lost {V : Submodule 𝔽₂ (BitString l)} {z : BitString χ}
    (h : LinearMap.ker (folded e z) ≤ V) :
    finrank 𝔽₂ U ≤ finrank 𝔽₂ (U.map (folded e z)) + finrank 𝔽₂ (U ⊓ V : Submodule 𝔽₂ _) :=
  (Submodule.finrank_map_add_finrank_inf_ker _ U).ge.trans <|
    Nat.add_le_add_left (Submodule.finrank_mono (inf_le_inf_left U h)) _

theorem generator_pow_injective (hl : l < 2 ^ χ) : Function.Injective fun i : Fin l => generator χ ^ i.val :=
  fun i j h => Fin.ext (generator_pow_inj (by omega) (by omega) h)

/-- **Lemma 9.2.** All but `e l` candidates keep `e` dimensions of a subspace that has so many. -/
theorem card_lossy_le (hl : l < 2 ^ χ) {U : Submodule 𝔽₂ (BitString l)} (he : e ≤ finrank 𝔽₂ U) :
    #{z : BitString χ | finrank 𝔽₂ (U.map (folded e z)) < e} ≤ e * l := by
  obtain rfl | pos := χ.eq_zero_or_pos
  · obtain rfl : e = 0 := by have := he.trans (U.finrank_le_card.trans (Fintype.card_fin l).le); omega
    simp
  obtain ⟨W, le, dim⟩ := U.exists_le_finrank_eq he
  rw [← card_map ⟨_, toField_injective⟩, card_eq_sum_ones]
  refine le_trans (sum_le_sum ?_) (sum_loss_le (generator_pow_injective hl) dim _)
  refine forall_mem_map.2 fun z hz => Nat.pos_of_ne_zero fun zero => (mem_filter.1 hz).2.not_ge ?_
  calc e ≤ _ := dim.ge.trans (finrank_le_kept_add_lost (ker_folded_le (e := e) pos z))
    _ ≤ finrank 𝔽₂ (U.map (folded e z)) + 0 := Nat.add_le_add (Submodule.finrank_mono (Submodule.map_mono le)) zero.le

/-- The values of a string at the `i`-th run of `e` consecutive powers of the generator. -/
def window (χ e i : ℕ) : BitString l →ₗ[𝔽₂] BitString (e * χ) := folded e (ofField (generator χ ^ (e * i)))

/-- **Lemma A.2.** If `K` windows together have four times the length of the input, one of them keeps half of the
dimension. What a window loses is lost again at each point in its first half. -/
theorem exists_window {K w : ℕ} (hl : 4 * l < 2 ^ χ) (cover : K * e = 4 * l) (dim : finrank 𝔽₂ U = w) (pos : 0 < w)
    (long : 2 * w ≤ e) : ∃ i < K, w ≤ 2 * finrank 𝔽₂ (U.map (window χ e i)) := by
  by_contra! lossy
  have w_le : w ≤ l := dim.ge.trans (U.finrank_le_card.trans (Fintype.card_fin l).le)
  have χ_pos : 0 < χ := Nat.pos_of_ne_zero (by rintro rfl; omega)
  let point : Fin K × Fin (e - w + 1) ↪ smallField χ :=
    ((Function.Embedding.prodMap (.refl _) (Fin.castLEEmb (by omega))).trans finProdFinEquiv.toEmbedding).trans
      ⟨_, generator_pow_injective (cover.trans_lt hl)⟩
  have loss (p) : w + 1 ≤ 2 * finrank 𝔽₂ (U ⊓ LinearMap.ker (Ev (generator χ) (point p) w) : Submodule 𝔽₂ _) := by
    have inside : LinearMap.ker (window (l := l) χ e p.1) ≤ LinearMap.ker (Ev (generator χ) (point p) w) := fun x hx =>
      mem_ker_Ev.2 fun b hb => by
        have := mem_ker_Ev.1 (ker_folded_le χ_pos _ hx) (b + p.2) (by omega)
        rwa [toField_ofField χ_pos, pow_add, mul_assoc, ← pow_add] at this
    have : _ ≤ finrank 𝔽₂ (U.map (window χ e p.1)) + _ := finrank_le_kept_add_lost inside
    have := lossy p.1 p.1.2
    omega
  have total : K * (e - w + 1) * (w + 1) ≤ 2 * (w * l) := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (sum_loss_le (generator_pow_injective (by omega)) dim (univ.map point)))
    rw [sum_map, mul_sum]
    exact le_of_eq_of_le (by simp) (sum_le_sum fun p _ => loss p)
  have many : 2 * l ≤ K * (e - w + 1) := by
    have := Nat.mul_le_mul_left K (show e ≤ (e - w + 1) * 2 by omega)
    rw [← mul_assoc] at this
    omega
  linarith [Nat.mul_le_mul_right (w + 1) many]

/-! ## Running time -/

section Time

variable {α : Type*} {c : α → Tree} {χ l e i : α → ℕ} {z : ∀ a, BitString (χ a)} {x : ∀ a, BitString (l a)}

theorem ptime_ofField {y : ∀ a, smallField (χ a)} (hχ : PTime c χ) (hy : PTime c y) :
    PTime c fun a => ofField (y a) := by
  have bits : PTime c fun a => (smallField (χ a)).ofBits.symm (y a) := hy
  exact ptime_resize hχ bits

@[ptime] theorem ptime_folded (small : PBound c fun a => 2 ^ χ a) (he : PTime c e) (hz : PTime c z) (hx : PTime c x) :
    PTime c fun a => folded (e a) (z a) (x a) := by
  have hχ := PTime.of_listed_fin hz.listed
  have hl := PTime.of_listed_fin hx.listed
  have size := PTime.powNat (.const 2) hχ small
  have ⟨_, _, _, _⟩ := pfield_smallField size
  have hθ := ptime_generator size
  have point : PTime c fun a => toField (z a) :=
    PTime.congr (g := fun a => (smallField (χ a)).ofBits.symm (toField (z a))) (ptime_resize (by polytime) hz)
      fun _ => LinearEquiv.symm_apply_apply ..
  show PTime c fun a (j : Fin (e a * χ a)) =>
    ofField (∑ i, x a i • (generator (χ a) ^ j.divNat.val * toField (z a)) ^ i.val) j.modNat
  polytime [ptime_ofField]

@[ptime] theorem ptime_window (size : PTime c fun a => 2 ^ χ a) (hχ : PTime c χ) (he : PTime c e) (hi : PTime c i)
    (hx : PTime c x) : PTime c fun a => window (χ a) (e a) (i a) (x a) :=
  ptime_folded size.pbound he
    (ptime_ofField hχ (.pow (pfield_smallField size).mul (ptime_generator size) (by polytime))) hx

end Time

end AffineExtractors
