import AESIndependence.AnySBox.Steps

/-!
# Root subgroups

Single out one word `o`. The root subgroup `X₊` adds to it the multiples of a form `ψ` in the other words, and `X₋` adds
its multiples to the other words along a vector `v`. If `ψ` and `v` involve all the other words, then the linear maps of
the words spread `X₊` over all of `Z₊`, and `X₋` over all of `Z₋`. This is Lemma 11.2(a).
-/

noncomputable section
namespace AESIndependence.AnySBox
open Equiv Function

variable {ι F : Type} [Field F]

/-- The multiples of the map `x ↦ ψ x • u`. -/
def multiples (u : ι → F) (ψ : (ι → F) →ₗ[F] F) : Set ((ι → F) → ι → F) := {h | ∃ c, h = fun x => (c * ψ x) • u}

/-- The elements of a root subgroup are transvections. -/
def root (u : ι → F) (ψ : (ι → F) →ₗ[F] F) (h : ψ u = 0) (c : F) : Perm (ι → F) :=
  (LinearEquiv.transvection (f := c • ψ) (v := u) (by simp [h])).toEquiv

section
variable {u : ι → F} {ψ : (ι → F) →ₗ[F] F} (h : ψ u = 0)

theorem root_apply (c : F) (x : ι → F) : root u ψ h c x = x + (c * ψ x) • u := rfl

theorem root_add (c d : F) : root u ψ h (c + d) = root u ψ h c * root u ψ h d := by
  ext x i
  simp [root_apply, h]
  ring

theorem mem_adding_multiples {g : Perm (ι → F)} : g ∈ adding (multiples u ψ) ↔ ∃ c, root u ψ h c = g := by
  have zero : root u ψ h 0 = 1 := Equiv.ext fun x => by simp [root_apply]
  let X : Subgroup (Perm (ι → F)) :=
    { carrier := Set.range (root u ψ h)
      one_mem' := ⟨0, zero⟩
      mul_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨_, root_add h c d⟩
      inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, eq_inv_of_mul_eq_one_left (by simp [← root_add, zero])⟩ }
  refine ⟨fun hg => adding_le (X := X) ?_ hg, fun ⟨c, e⟩ => e ▸ mem_adding ⟨c, rfl⟩ fun _ => rfl⟩
  rintro _ ⟨c, rfl⟩ g e
  exact ⟨c, (Equiv.ext e).symm⟩

end

variable [DecidableEq ι]

variable (ι F) in
/-- The data of (11.2): a word `o`, and a vector and a form whose entries are zero at `o` and nowhere else. -/
structure Roots where
  o : ι
  v : ι → F
  ψ : (ι → F) →ₗ[F] F
  v_zero : v o = 0
  ψ_zero : ψ (Pi.single o 1) = 0
  v_ne : ∀ i, i ≠ o → v i ≠ 0
  ψ_ne : ∀ i, i ≠ o → ψ (Pi.single i 1) ≠ 0

theorem smul_single_one (c : F) (i : ι) : c • (Pi.single i 1 : ι → F) = Pi.single i c := by
  rw [← Pi.single_smul', smul_eq_mul, mul_one]

namespace Roots

variable (R : Roots ι F)

/-- The root subgroup `X₊`. -/
def plus : Subgroup (Perm (ι → F)) := adding (multiples (Pi.single R.o 1) R.ψ)

/-- The root subgroup `X₋`. -/
def minus : Subgroup (Perm (ι → F)) := adding (multiples R.v (.proj R.o))

theorem ψ_supported {u : ι → F} (hu : u ∈ supported F {R.o}) : R.ψ u = 0 := by
  have single : u = u R.o • Pi.single R.o 1 := funext fun i => by
    obtain rfl | ne := eq_or_ne i R.o
    exacts [by simp, by simp [hu i ne, ne]]
  rw [single, map_smul, R.ψ_zero, smul_zero]

theorem plus_le : R.plus ≤ adding (across F {R.o}) := adding_le <| by
  rintro _ ⟨c, rfl⟩ g e
  exact mem_adding ⟨by simp [mul_add, add_smul], fun x j (hj : j ≠ _) => by simp [hj],
    fun x u hu => by simp [R.ψ_supported hu]⟩ e

theorem minus_le : R.minus ≤ adding (across F {R.o}ᶜ) := adding_le <| by
  rintro _ ⟨c, rfl⟩ g e
  exact mem_adding ⟨by simp [mul_add, add_smul], fun x j hj => by simp [show j = R.o from not_not.1 hj, R.v_zero],
    fun x u hu => by simp [hu R.o (not_not.2 rfl)]⟩ e

variable [Fintype ι] [Fintype F] [DecidableEq F] [Module (ZMod 2) F]

/-- **Lemma 11.2(a)** for `X₊`. -/
theorem covers_plus : Covers (multiples (Pi.single R.o 1) R.ψ) (across F {R.o}) (1 - 2 / Fintype.card F) := by
  let g (i : ι) (γ : linearGroup F) : linearGroup F := if i = R.o then 1 else γ
  refine .of_escape (supported F {R.o}) (fun i γ => g i γ) (fun i γ => (g i γ).2) (fun _ h => h.2) fun χ h hh ne => ?_
  obtain ⟨i, (rfl : i = R.o), j, (hj : j ≠ R.o), α, w, ne⟩ := exists_rank_one hh ne
  -- The character on the maps from word `j` to word `o`
  let χ' : Character (F → F) := χ.comp <| .mk' (fun A x => A (x j) • Pi.single R.o 1) fun _ _ =>
    funext fun _ => add_smul _ _ _
  have ne' : χ' (fun x => α x • w) ≠ 0 := fun zero =>
    ne ((congrArg χ (funext fun x => ((smul_single_one _ _).trans (Pi.single_smul' _ _ _)).symm)).trans zero)
  refine ⟨j, fun γ => (Law.pr_mono _ fun δ escapes c => eq_neg_of_add_eq_zero_left ?_).trans
    (pr_scale_after_le ne' fun c =>
      -χ fun x => (c / R.ψ (Pi.single j 1) * R.ψ (update (fun i => (g i (γ i)).1 (x i)) j 0)) • Pi.single R.o 1)⟩
  refine (χ.map_add _ _).symm.trans <| (congrArg χ (funext fun x => ?_)).trans <| escapes
    (fun x => (c / R.ψ (Pi.single j 1) * R.ψ fun i => (g i (update γ j δ i)).1 (x i)) • Pi.single R.o 1)
    ⟨fun x k (hk : k ≠ _) => by simp [hk], fun x u hu => ?_⟩ _ ⟨c / R.ψ (Pi.single j 1), rfl⟩ fun x k => ?_
  · refine (add_smul (c * δ.1 (x j)) _ _).symm.trans (congrArg (· • _) ?_)
    rw [split_word fun i γ => (g i γ).1 (x i), map_add, mul_add, ← smul_single_one ((g j δ).1 (x j)), map_smul,
      show g j δ = δ from ite_eq_right hj, smul_eq_mul, mul_comm (δ.1 _), ← mul_assoc, div_mul_cancel₀ _ (R.ψ_ne j hj)]
  · dsimp only
    congr 2
    rw [← sub_eq_zero, ← map_sub]
    exact R.ψ_supported fun k hk => by simp [hu k hk]
  · obtain rfl | hk := eq_or_ne k R.o
    · exact congrArg (fun g : linearGroup F => g.1 _) (ite_eq_left rfl)
    · simp [hk, linear_zero (g k _).2]

/-- **Lemma 11.2(a)** for `X₋`. -/
theorem covers_minus : Covers (multiples R.v (.proj R.o)) (across F {R.o}ᶜ) (1 - 2 / Fintype.card F) := by
  let g (i : ι) (γ : linearGroup F) : linearGroup F := if i = R.o then 1 else γ
  refine .of_escape (supported F {R.o}ᶜ) (fun i γ => (g i γ).1⁻¹) (fun i γ => inv_mem (g i γ).2) (fun _ h => h.2)
    fun χ h hh ne => ?_
  obtain ⟨i, (hi : i ≠ R.o), j, hj, α, w, ne⟩ := exists_rank_one hh ne
  obtain rfl : j = R.o := not_not.1 hj
  -- The character on the maps from word `o` to word `i`
  let χ' : Character (F → F) := χ.comp <| .mk' (fun A x => (Block.word F i).incl (A (x R.o))) fun _ _ =>
    funext fun _ => map_add _ _ _
  have ne' : χ' (fun x => α x • w) ≠ 0 := fun zero =>
    ne ((congrArg χ (funext fun x => (Pi.single_smul' _ _ _).symm)).trans zero)
  refine ⟨i, fun γ => (Law.pr_mono _ fun δ escapes c => eq_neg_of_add_eq_zero_left ?_).trans
    (pr_scale_before_le ne' fun c => -χ fun x => update (fun k => (g k (γ k)).1 (c / R.v i * x R.o * R.v k)) i 0)⟩
  refine (χ.map_add _ _).symm.trans <| (congrArg χ (funext fun x => ?_)).trans <| escapes
    (fun x k => (g k (update γ i δ k)).1 (c / R.v i * x R.o * R.v k))
    ⟨fun x k hk => by simp [show k = R.o from not_not.1 hk, R.v_zero, g], fun x u hu => by simp [hu R.o hj]⟩
    _ ⟨c / R.v i, rfl⟩ fun x k => by simp [show ∀ γ, g R.o γ = 1 from fun _ => ite_eq_left rfl]
  rw [split_word fun k γ => (g k γ).1 (c / R.v i * x R.o * R.v k), show g i δ = δ from ite_eq_right hi,
    mul_right_comm _ _ (R.v i), div_mul_cancel₀ _ (R.v_ne i hi)]
  rfl

end Roots
end AESIndependence.AnySBox
