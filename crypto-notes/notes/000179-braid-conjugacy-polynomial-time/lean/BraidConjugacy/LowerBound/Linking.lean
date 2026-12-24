import BraidConjugacy.Braids.ExponentSum
import BraidConjugacy.Braids.CompareFrames

/-!
# Linking numbers

The strands of a tube all wind in the same way around a strand outside it. So linking numbers can show that a braid has
no large tubes.
-/

noncomputable section

namespace BraidConjugacy

open Finset

variable {β γ f : Braid} {A C C' : Finset ℕ} {T : Frame} {i lo hi n x y : ℕ}

/-- The signed number of crossings of the strands that start at `x` and `y`. -/
def link (β : Braid) (x y : ℕ) : ℤ := exponentSum (delete {x, y} β)

theorem link_comm (β : Braid) (x y : ℕ) : link β x y = link β y x := by rw [link, pair_comm, link]

@[simp] theorem link_one : link 1 x y = 0 := by simp [link]

theorem link_mul (β γ : Braid) (x y : ℕ) : link (β * γ) x y = link β (perm γ x) (perm γ y) + link γ x y := by
  simp only [link, delete_mul, exponentSum_mul, smul_strands, image_insert, image_singleton]

theorem link_σ : link (σ i) x y = if x = i ∧ y = i + 1 ∨ y = i ∧ x = i + 1 then 1 else 0 := by
  rw [link, delete_σ, apply_ite exponentSum, exponentSum_σ, exponentSum_one]
  exact if_congr (by simp only [mem_insert, mem_singleton]; omega) rfl rfl

theorem link_of_outside (hβ : β ∈ Br lo hi) (hx : x < lo ∨ hi ≤ x) (y : ℕ) : link β x y = 0 := by
  induction hβ using Subgroup.closure_induction generalizing y with
  | mem _ h => obtain ⟨i, ⟨_, _⟩, rfl⟩ := h; rw [link_σ, ite_eq_right (by omega)]
  | one => exact link_one
  | mul β γ _ hγ h h' => rw [link_mul, perm_of_outside hγ hx, h, h', add_zero]
  | inv β hβ h =>
    have := link_mul β β⁻¹ x y
    rwa [mul_inv_cancel, link_one, perm_of_outside (inv_mem (show β ∈ Br lo hi from hβ)) hx, h, zero_add,
      eq_comm] at this

/-- The full twist links all pairs of strands equally. -/
theorem link_fullTwist (lt : x < y) (hy : y < n) : link (fullTwist n) x y = link (fullTwist n) 0 1 := by
  have swap (i x y : ℕ) (h : i + 1 < n) :
      link (fullTwist n) x y = link (fullTwist n) (Equiv.swap i (i + 1) x) (Equiv.swap i (i + 1) y) := by
    have := congrArg (link · x y) (commute_fullTwist (σ_mem_Br i.zero_le h)).eq
    simp only [link_mul, perm_fullTwist, Equiv.Perm.one_apply, perm_σ] at this
    omega
  induction x with
  | succ x ih =>
    rw [swap x _ _ (by omega), Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      ih (by omega)]
  | zero =>
    induction y, lt using Nat.le_induction with
    | base => rfl
    | succ y _ ih =>
      rw [swap y _ _ hy, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ih (by omega)]

/-- The signed number of crossings between two sets of strands. -/
def linkSets (β : Braid) (C C' : Finset ℕ) : ℤ := ∑ x ∈ C, ∑ y ∈ C', link β x y

theorem linkSets_comm (β : Braid) (C C' : Finset ℕ) : linkSets β C C' = linkSets β C' C :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => link_comm ..)

theorem linkSets_mul (β : Braid) (h : γ • C = C) (h' : γ • C' = C') :
    linkSets (β * γ) C C' = linkSets β C C' + linkSets γ C C' := by
  have moved : linkSets β (γ • C) (γ • C') = ∑ x ∈ C, ∑ y ∈ C', link β (perm γ x) (perm γ y) := by
    simp only [linkSets, smul_strands]
    rw [sum_image (perm γ).injective.injOn]
    exact sum_congr rfl fun _ _ => sum_image (perm γ).injective.injOn
  rw [h, h'] at moved
  rw [moved]
  simp only [linkSets, link_mul, sum_add_distrib]

theorem linkSets_zpow (h : γ • C = C) (h' : γ • C' = C') (k : ℤ) : linkSets (γ ^ k) C C' = k * linkSets γ C C' := by
  induction k using Int.induction_on with
  | zero => simp [linkSets]
  | succ k ih => rw [zpow_add_one, linkSets_mul _ h h', ih]; ring
  | pred k ih =>
    have := linkSets_mul (γ ^ (-(k : ℤ) - 1)) h h'
    rw [← zpow_add_one, sub_add_cancel, ih] at this
    linarith

/-- In the coordinates of a frame, a braid inside the tubes does not cross strands of different tubes. -/
theorem Frame.Valid.link_inside (hT : T.Valid n) (hγ : γ ∈ T.inside n) (hA : A ∈ T.tubes) (hx : x ∈ A) (hy : y ∉ A) :
    link ((braid T.1)⁻¹ * γ) x y = link (braid T.1)⁻¹ x y := by
  have stays {γ : Braid} (h : γ ∈ T.inside n) (x : ℕ) : perm γ x ∈ A ↔ x ∈ A := by
    rw [← perm_mem_smul (β := γ) (i := x), Frame.smul_tube h hA]
  let H : Subgroup Braid :=
    { carrier := {γ | γ ∈ T.inside n ∧ ∀ x ∈ A, ∀ y ∉ A, link ((braid T.1)⁻¹ * γ) x y = link (braid T.1)⁻¹ x y}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun {β γ} a b => ⟨mul_mem a.1 b.1, fun x hx y hy => by
        rw [← mul_assoc, link_mul, a.2 _ ((stays b.1 x).2 hx) _ ((stays b.1 y).not.2 hy), ← link_mul, b.2 x hx y hy]⟩
      inv_mem' := fun {β} a => ⟨inv_mem a.1, fun x hx y hy => by
        rw [link_mul, ← a.2 _ ((stays (inv_mem a.1) x).2 hx) _ ((stays (inv_mem a.1) y).not.2 hy), ← link_mul,
          mul_inv_cancel_right]⟩ }
  refine ((hT.inside_le_iff (H := H)).2 (fun i lt cut => ?_) hγ).2 x hx y hy
  have inside := hT.inside_le_iff.1 le_rfl i lt cut
  refine ⟨inside, fun x hx y hy => ?_⟩
  rw [mul_assoc, inv_mul_cancel_left, link_mul, link_σ, ite_eq_right, zero_add]
  intro h
  have swapped : perm (σ i) (perm (braid T.1)⁻¹ x) = perm (braid T.1)⁻¹ y := by
    rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> simp
  have := (stays inside x).2 hx
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, swapped] at this
  exact hy (by simpa using this)

/-- A braid inside the tubes does not link two invariant sets that share no tube. -/
theorem Frame.Valid.linkSets_inside (hT : T.Valid n) (hγ : γ ∈ T.inside n) (h : γ • C = C) (h' : γ • C' = C')
    (apart : ∀ x ∈ C, ∀ y ∈ C', ∃ A ∈ T.tubes, x ∈ A ∧ y ∉ A) : linkSets γ C C' = 0 := by
  have same : linkSets ((braid T.1)⁻¹ * γ) C C' = linkSets (braid T.1)⁻¹ C C' :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => let ⟨_, hA, a, b⟩ := apart x hx y hy; hT.link_inside hγ hA a b
  rw [linkSets_mul _ h h'] at same
  omega

/-- If `f` permutes the tubes, then the strands of an invariant set in one tube contribute equally to its linking number
with an invariant set outside. -/
theorem Frame.Valid.card_dvd_linkSets (hT : T.Valid n) (hf : f ∈ T.preserving n) (hA : A ∈ T.tubes) (h : f • C = C)
    (h' : f • C' = C') (inside : ∀ x ∈ C, x ∈ A) (outside : ∀ y ∈ C', y ∉ A) : (#C : ℤ) ∣ linkSets f C C' := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · simp [linkSets]
  let χ := (braid T.1)⁻¹
  -- A braid `p` inside the tube takes `x₀` to `x`. Neither `p` nor its conjugate by `f` crosses that strand with `y`.
  have equal (x : ℕ) (hx : x ∈ C) (y : ℕ) (hy : y ∈ C') :
      link (χ * f) x y - link χ x y = link (χ * f) x₀ y - link χ x₀ y := by
    obtain ⟨p, hp, px, py⟩ : ∃ p ∈ T.inside n, perm p x₀ = x ∧ perm p y = y := by
      obtain ⟨lo, hi, block, rfl⟩ := Frame.mem_tubes.1 hA
      obtain ⟨γ, hγ, e⟩ := exists_perm_eq (mem_smul_strands.1 (inside _ h₀)) (mem_smul_strands.1 (inside _ hx))
      have out := perm_of_outside (i := perm (braid T.1)⁻¹ y) hγ
        (by have := outside y hy; rw [mem_smul_strands, mem_Ico] at this; omega)
      refine ⟨_, hT.conj_mem_inside block hγ, ?_⟩
      simp only [map_mul, Equiv.Perm.mul_apply, e, out]
      simp
    have h₁ := hT.link_inside hp hA (inside _ h₀) (outside y hy)
    have h₂ := hT.link_inside ((Frame.MapsTubes.conj_mem hf p).2 hp) hA (inside (perm f x₀) (h ▸ perm_mem_smul.2 h₀))
      (outside (perm f y) (h' ▸ perm_mem_smul.2 hy))
    have h₃ := link_mul (χ * (f * p * f⁻¹)) f x₀ y
    rw [h₂, ← link_mul, show χ * (f * p * f⁻¹) * f = χ * f * p by simp [mul_assoc]] at h₃
    rw [link_mul _ p, px, py] at h₁ h₃
    simp only [χ] at h₃ ⊢
    omega
  have total : linkSets f C C' = ∑ x ∈ C, ∑ y ∈ C', (link (χ * f) x y - link χ x y) := by
    have := linkSets_mul χ h h'
    simp only [sum_sub_distrib, linkSets] at this ⊢
    omega
  rw [total, sum_congr rfl fun x hx => sum_congr rfl (equal x hx), sum_const, nsmul_eq_mul]
  exact dvd_mul_right ..

end BraidConjugacy
