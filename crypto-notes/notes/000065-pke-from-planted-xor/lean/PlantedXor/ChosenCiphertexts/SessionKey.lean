import PlantedXor.ChosenCiphertexts.Hiding

/-!
# The session key looks uniform beside the punctured key

Once the sealed seed is hidden, the seed occurs only in the planted XOR that makes the tag and the session key.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset

set_option synthInstance.maxSize 2048

namespace Shape
variable (S : Shape) (M L : ℕ) (secret : Law (Str S.J))

/-- The public key, the punctured key and an encapsulation with the tag `τ`, made without a seed. -/
def withoutSeed (H : Fin M → S.Tag × Str L) (τ : S.Tag) :=
  (unif (S.Parts × S.Sealed)).bind fun y =>
    (S.complete secret τ y.1 y.2).map fun v => (((H, v.1.1), (H, v.1.1), v.1.2), τ, v.2)

/-- All of the ideal view except its session key. -/
def known := (unif (Fin M → S.Tag × Str L)).bind fun H => (unif S.Tag).bind fun τ => S.withoutSeed M L secret H τ

end Shape

/-- An isomorphism of the strings takes planted instances to planted instances. -/
theorem plantedSum_map {V W : Type} [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup W] [Module F2 W] [Finite W]
    (φ : V ≃ₗ[F2] W) (M t : ℕ) : ((plantedSum V M t).map fun x => (fun i => φ (x.1 i), φ x.2)) = plantedSum W M t := by
  rw [plantedSum, plantedSum, ← law_bijective ((Equiv.refl (Fin M)).arrowCongr φ.toEquiv).bijective]
  simp only [Law.bind_map, Law.map_map, law_bind, map_sum, map_smul]
  rfl

variable {D : ℕ} {α : Type} [Setting D α] {g L M t : α → ℕ}

/-- The scheme does not know which number of summands is hard, so it uses more strings and more summands. -/
theorem largerTable_alike {w : ℕ} (hg : Sized (fun a => Fin (g a)) w) (hL : Sized (fun a => Fin (L a)) w)
    (admissible : w < longest α) (hM : PTime code M) (ht : PTime code t)
    (more : ∀ a, q a ≤ t a ∧ q a ^ (D * (w + 1)) + t a ≤ M a) :
    (fun a => plantedSum (Str (g a) × Str (L a)) (M a) (t a)) ≈ₕ fun _ => unif _ := by
  have tags : PTime code g := .of_listed_fin hg.listed
  have keys : PTime code L := .of_listed_fin hL.listed
  have hard : (fun a => plantedSum (Str (g a) × Str (L a)) (strings (w + 1) a) (summands (w + 1) a)) ≈ₕ fun _ => unif _ :=
    Hybrid.use (plantedSum_alike (hg.sum hL) ⟨w.succ_pos, admissible⟩)
      (fun _ _ x => .pure (fun i => (fun k => x.1 i (.inl k), fun k => x.1 i (.inr k)),
        fun k => x.2 (.inl k), fun k => x.2 (.inr k)))
      (.of_forall fun a _ => (plantedSum_map (.sumArrowLequivProdArrow (Fin (g a)) (Fin (L a)) F2 F2) _ _).symm)
      (.of_forall fun a _ =>
        (law_bijective (((Equiv.refl (Fin (strings (w + 1) a))).arrowCongr (Equiv.sumArrowEquivProdArrow _ _ F2)).prodCongr
          (Equiv.sumArrowEquivProdArrow _ _ F2)).bijective).symm)
  have room (a : α) := (Nat.add_le_add_right (strings_le (w + 1) a) (t a)).trans (more a).2
  refine Hybrid.use hard (fun a _ x => enlarge (M a) (t a - summands (w + 1) a) x) (.of_forall fun a _ => ?_)
    (.of_forall fun a _ => (unif_bind_enlarge ((Nat.le_add_right _ _).trans (room a))).symm)
  beta_reduce
  rw [plantedSum_bind_enlarge (summands_le_strings _ a) (by have := room a; omega),
    Nat.add_sub_cancel' ((summands_le _ a).trans (more a).1)]

/-- **The session key looks uniform,** even to someone who holds the secret key punctured at the tag. -/
theorem kem_alike {S : α → Shape} {secret : ∀ a, Law (Str (S a).J)} {seed : ∀ a, Law (S a).Seed}
    {unpack : ∀ a, (S a).Seed → Str (M a)} (hS : PTime code S) (hM : PTime code M) (hL : PTime code L)
    (hsecret : PSample code secret) (hseed : PSample code seed) (hunpack : Fast unpack)
    (secrets : ∀ a, Close (1 / 2 ^ q a) (secret a) (fixedWeight (S a).J (S a).t))
    (seeds : ∀ᶠ a in large α, Close (1 / 2 ^ q a) ((seed a).map (unpack a)) (fixedWeight (M a) (S a).t))
    (rows : ∀ m : α → ℕ, PTime code m → (∀ a, m a ≤ Fintype.card (S a).Rows) →
      (fun a => noisyRows (S a).n (S a).J (m a) (S a).t (S a).r) ≈ₕ fun _ => unif _)
    (pad : (fun a => plantedSum ((S a).Tag × Str (L a)) (M a) (S a).t) ≈ₕ fun _ => unif _) :
    let K a := (S a).kem (L a) (secret a) (seed a) (unpack a)
    (fun a => (K a).view) ≈ₕ fun a => ((S a).known (M a) (L a) (secret a)).prod (unif _) := by
  -- The secrets and the seeds are only close to the right laws.
  have rows (m : α → ℕ) (hm : PTime code m) (le : ∀ a, m a ≤ Fintype.card (S a).Rows) :
      (fun a => (S a).rowsWith (secret a) (m a)) ≈ₕ fun _ => unif _ := by
    refine Hybrid.trans (.statistical (.const 1) (.of_forall fun a _ => ?_)) (rows m hm le)
    simp only [Nat.cast_one, noisyRows_eq, Shape.rowsWith, Law.bind_map]
    exact Close.bind _ fun _ => (secrets a).bind_left _
  have pad : (fun a => (unif (Fin (M a) → (S a).Tag × Str (L a))).bind fun H =>
      ((seed a).map (unpack a)).map fun z => (H, ∑ i, z i • H i)) ≈ₕ fun _ => unif _ := by
    refine Hybrid.trans (.statistical (.const 1) (seeds.mono fun a close _ => ?_)) pad
    rw [Nat.cast_one]
    exact Close.bind _ fun _ => close.map _
  have sealed := sealedView_alike hS hsecret (rows _ (by ptime) fun a => by simp; omega) (rows _ (by ptime) fun _ => le_rfl)
  have approx := hseed.approx
  refine Hybrid.trans (sealed.reduce (fun a _ => (unif (Fin (M a) → (S a).Tag × Str (L a))).prod (seed a))
    (fun a _ z => ((∑ i, unpack a z.2 i • z.1 i).1, z.2))
    (fun a _ z v => let y := ∑ i, unpack a z.2 i • z.1 i; .pure ((((z.1, v.1.1), (z.1, v.1.1), v.1.2), y.1, v.2), y.2))
    (.of_forall fun a _ => ?_) (.of_forall fun _ _ => rfl)) ?_
  · simp only [TagKEM.view, TagKEM.run, TagKEM.viewOf, Shape.kem, Shape.sealedView, Law.prod_bind, Law.bind_bind,
      Law.map_bind, Law.bind_map]
    exact Law.bind_congr _ fun H => Law.bind_comm _ _ _
  refine Hybrid.use pad (fun a _ y => ((S a).withoutSeed (M a) (L a) (secret a) y.1 y.2.1).map fun v => (v, y.2.2))
    (.of_forall fun _ _ => rfl) (.of_forall fun a _ => ?_) (PSample.approx (by polytime [PSpace.matrix]))
  beta_reduce
  rw [unif_prod (Ξ := Fin (M a) → _), unif_prod (Ξ := (S a).Tag)]
  simp only [Shape.known, Law.prod, Law.bind_bind, Law.map_bind]
  exact Law.bind_congr _ fun H => Law.bind_congr _ fun τ => Law.bind_comm _ _ _

end PlantedXor
