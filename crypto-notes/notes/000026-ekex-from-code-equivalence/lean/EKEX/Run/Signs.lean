import EKEX.Run.Moves
import EKEX.Run.Uniform
import EKEX.Hiding

/-! # The signs of a mask

The assumption speaks of permutations only, but a mask also changes signs. Multiply each coordinate of the code by the sign of
the opening there, before and after the mask: the two normalised codes differ by the permutation alone, and the new signs of
the opening are uniform and independent of it. -/

noncomputable section
namespace EKEX.Run
open Matrix
variable {p : ℕ} [Modulus p] {I J K : Type}

@[simp] theorem sign_false : (sign false : ZMod p) = 1 := rfl
@[simp] theorem sign_true : (sign true : ZMod p) = -1 := rfl
@[simp] theorem sign_twice (b : Bool) (x : ZMod p) : sign b * (sign b * x) = x := by cases b <;> simp
theorem sign_xor (a b : Bool) : (sign (a ^^ b) : ZMod p) = sign a * sign b := by cases a <;> cases b <;> simp

/-- A signed permutation of any set of coordinates. -/
abbrev Signed (I : Type) : Type := Equiv.Perm I × (I → Bool)

def signed (g : Signed I) : (I → ZMod p) →ₗ[ZMod p] I → ZMod p where
  toFun z i := sign (g.2 i) * z (g.1 i)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

@[simp] theorem signed_apply (g : Signed I) (z : I → ZMod p) (i : I) : signed g z i = sign (g.2 i) * z (g.1 i) := rfl

/-- Signs on the unmarked coordinates, and none on the marked coordinates `K`. -/
def signsAfter (K : Type) (s : I → Bool) : K ⊕ I → Bool := Sum.elim (fun _ => false) s

/-- The signed permutation that leaves the further coordinates `K` alone. -/
def after (K : Type) (g : Signed I) : Signed (K ⊕ I) := ((Equiv.refl K).sumCongr g.1, signsAfter K g.2)

theorem mask_eq {n : ℕ} (g : Mask n) (z : K ⊕ Fin n → ZMod p) : g.apply z = signed (after K g) z := by
  ext (k | i) <;> simp [Mask.apply, after, signsAfter]

/-- The mask with the permutation `π` that turns the signs `w` into `w'`. -/
def carrying (π : Equiv.Perm I) (w w' : I → Bool) : Signed I := (π, fun i => w' i ^^ w (π i))

theorem carrying_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (v : K → ZMod p) (w w' : Fin n → Bool) :
    Mask.apply (carrying π w w') (opening v w) = opening v w' := by
  ext (k | i) <;> simp [Mask.apply, carrying, opening, ← sign_xor]

theorem after_carrying (π : Equiv.Perm I) (w w' : I → Bool) :
    after K (carrying π w w') = carrying ((Equiv.refl K).sumCongr π) (signsAfter K w) (signsAfter K w') :=
  Prod.ext rfl (by ext (k | i) <;> rfl)

/-- The code with each coordinate multiplied by a sign. -/
def flip (s : I → Bool) (C : Code p I) : Code p I := Submodule.comap (signed (1, s)) C

variable {C : Code p I} {s : I → Bool} {x : I → ZMod p}

theorem mem_flip : x ∈ flip s C ↔ (fun i => sign (s i) * x i) ∈ C := Iff.rfl

@[simp] theorem flip_flip : flip s (flip s C) = C := by ext x; simp [mem_flip]

theorem mem_restrict_equiv {e : J ≃ I} {x : J → ZMod p} : x ∈ C.restrict e ↔ (fun i => x (e.symm i)) ∈ C :=
  LinearCode.mem_restrict.trans ⟨by rintro ⟨c, hc, rfl⟩; simpa using hc, fun h => ⟨_, h, by ext; simp⟩⟩

@[simp] theorem restrict_symm (e : J ≃ I) : (C.restrict e).restrict e.symm = C := by
  ext x; simp [mem_restrict_equiv]

theorem negateOn_eq [DecidableEq I] (A : Finset I) : negateOn A C = flip (· ∈ A) C := by
  ext x
  exact ⟨by rintro ⟨c, hc, rfl⟩; simpa [mem_flip] using hc, fun h => ⟨_, h, by ext; simp⟩⟩

theorem mem_keptBy {q : ℕ} {pair : Fin q × Bool ↪ I} :
    x ∈ keptBy pair C ↔ x ∈ C ∧ ∀ k, x (pair (k, false)) + ι * x (pair (k, true)) = 0 :=
  Submodule.mem_inf.trans (and_congr_right' (LinearMap.mem_ker.trans funext_iff))

theorem keptBy_flip {q : ℕ} {pair : Fin q × Bool ↪ I} (h : ∀ k, s (pair k) = false) :
    keptBy pair (flip s C) = flip s (keptBy pair C) := by
  ext x; simp [mem_keptBy, mem_flip, h]

variable [Fintype I]

theorem push_signed (g : Signed I) : push (signed g) C = flip g.2 (C.restrict g.1) := by
  ext c
  rw [mem_flip, mem_restrict_equiv]
  exact mem_push fun x => Fintype.sum_equiv g.1 _ _ fun i => by simp; ring

/-- A mask permutes the normalised code. -/
theorem push_carrying (π : Equiv.Perm I) (w w' : I → Bool) :
    push (signed (carrying π w w')) (flip w C) = flip w' (C.restrict π) := by
  ext c
  simp only [push_signed, mem_flip, mem_restrict_equiv, carrying, Equiv.apply_symm_apply, sign_xor, mul_assoc,
    mul_left_comm (sign (w' _) : ZMod p), sign_twice]

/-- Uniform signs outside `A`. -/
def signsOff (A : Finset I) : Law (I → Bool) := uniformOn fun s => ∀ i ∈ A, s i = false

/-- A uniform mask may be drawn as a permutation and the new signs of the opening. -/
theorem masks_eq (A : Finset I) {w : I → Bool} (hw : ∀ i ∈ A, w i = false) :
    (uniformOn fun g : Signed I => ∀ i ∈ A, g.1 i = i ∧ g.2 i = false) =
      (signsOff A).bind fun w' => (shuffle A).map fun π => carrying π w w' := by
  have perms : ∃ π : Equiv.Perm I, ∀ i ∈ A, π i = i := ⟨1, fun _ _ => rfl⟩
  have signs : ∃ s : I → Bool, ∀ i ∈ A, s i = false := ⟨fun _ => false, fun _ _ => rfl⟩
  refine (uniformOn_congr fun g => forall₂_and).trans <| (uniformOn_prod perms signs).symm.trans <|
    (Law.bind_congr_support _ fun π hπ => ?_).trans (Law.bind_comm ..)
  have fixed := (mem_support_uniformOn perms).1 hπ
  have : ((signsOff A).map fun w' i => w' i ^^ w (π i)) = signsOff A := by
    refine uniformOn_map signs (fun s => ⟨fun h => ⟨fun i => s i ^^ w (π i), ?_, by simp⟩, ?_⟩) fun a b _ _ h => ?_
    · intro i hi; simp [h i hi, fixed i hi, hw i hi]
    · rintro ⟨a, h, rfl⟩ i hi; simp [h i hi, fixed i hi, hw i hi]
    · ext i; simpa using congrFun h i
  exact (congrArg (Law.map · (Prod.mk π)) this).symm

theorem unif_masks (w : I → Bool) : unif (Signed I) = (unif _).bind fun w' => law fun π => carrying π w w' := by
  have := masks_eq (w := w) ∅ (by simp)
  rwa [uniformOn_of_all (by simp), signsOff, uniformOn_of_all (by simp), shuffle, uniformOn_of_all (by simp)] at this

/-- Further marked coordinates do not change a shuffle. -/
theorem shuffle_after [Fintype K] (A : Finset I) :
    shuffle ((Finset.univ : Finset K).disjSum A) = (shuffle A).map (Equiv.refl K).sumCongr := by
  refine (uniformOn_map ⟨1, fun _ _ => rfl⟩ (fun σ => ⟨fun h => ?_, ?_⟩) fun a b _ _ h => ?_).symm
  · have left (k : K) : σ (.inl k) = .inl k := h _ (by simp)
    obtain ⟨⟨κ, π⟩, rfl⟩ := σ.mem_sumCongrHom_range_of_perm_mapsTo_inl (Set.mapsTo_range_iff.2 fun k => ⟨k, (left k).symm⟩)
    exact ⟨π, fun i hi => Sum.inr_injective (h (.inr i) (by simpa)), Equiv.ext (Sum.rec (fun k => (left k).symm) fun _ => rfl)⟩
  · rintro ⟨π, h, rfl⟩ (k | i) hi
    exacts [rfl, congrArg Sum.inr (h i (by simpa using hi))]
  · exact Equiv.ext fun i => Sum.inr_injective (Equiv.congr_fun h (.inr i))

end EKEX.Run
