import BeyondAlekhnovich.Rewriting.Packing
import BeyondAlekhnovich.Conventions.Families
import BeyondAlekhnovich.Conventions.Sums
import BeyondAlekhnovich.Conventions.Rules
import BeyondAlekhnovich.Conventions.Hybrid

/-!
# A secret for every tile (Steps 1 and 2 of the proof of Lemma 17.2)

This is the rewriting rule once more, with whole families of thin noise in place of the blocks of LPN errors.
-/

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity Cryptography Filter Shared

/-- The two arms of thin noise can be packed separately. -/
theorem packing_families (D J R C : Type) [Fintype D] [DecidableEq D] [Fintype J] [Fintype R] [Fintype C] (n : ℕ) {w : ℝ}
    (hw : 0 ≤ w) : ∃ cross : ((D → Fin n) × (D → Fin n) → Fam J R C) → (D → Fin n) × (D → Fin n) → Fam J R C,
      (∀ E E' b, (∀ b', sqDist b.1 b.2 < sqDist b'.1 b'.2 → E b' = E' b') → cross E b = cross E' b) ∧
      ∀ E w', (∀ b, Thin w (E b)) → classes (Fintype.card D) n * w ≤ w' * Fintype.card (D → Fin n) →
        Thin w' fun j (r : R × (D → Fin n)) (c : C × (D → Fin n)) => E (r.2, c.2) j r.1 c.1 + cross E (r.2, c.2) j r.1 c.1 := by
  have arms (E : Fam J R C) : Thin w E → ∃ (A : R → J × C → F2) (B : C → J × R → F2),
    Narrow w A ∧ Narrow w B ∧ ∀ j r c, E j r c = A r (j, c) + B c (j, r) := id
  choose! A B narrowA narrowB split using arms
  obtain ⟨crossA, higherA, lowA⟩ := packing (fun r : R × (D → Fin n) => r.2) (fun p : J × C × (D → Fin n) => p.2.2)
    (ℓ := w * Fintype.card R) (by positivity)
  obtain ⟨crossB, higherB, lowB⟩ := packing (fun p : J × R × (D → Fin n) => p.2.2) (fun c : C × (D → Fin n) => c.2)
    (ℓ := w * Fintype.card C) (by positivity)
  refine ⟨fun E b j r c => crossA (fun b r p => A (E b) r.1 (p.1, p.2.1)) (r, b.1) (j, c, b.2) +
    crossB (fun b p c => B (E b) c.1 (p.1, p.2.1)) (j, r, b.1) (c, b.2), fun E E' b same => ?_, fun E w' thin le => ?_⟩
  · funext j r c
    exact congrArg₂ (· + ·) (higherA _ _ _ _ fun b' far => by rw [same b' far])
      (higherB _ _ _ _ fun b' far => by rw [same b' far])
  have fits (X : Type) [Fintype X] : classes (Fintype.card D) n * (w * Fintype.card X) ≤
      w' * Fintype.card (X × (D → Fin n)) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (Fintype.card X))]
  have left := (lowA (fun b r p => A (E b) r.1 (p.1, p.2.1)) fun b => RankLE.submatrix (narrowA _ (thin b)) _ _).mono (fits R)
  have right := (lowB (fun b p c => B (E b) c.1 (p.1, p.2.1)) fun b =>
    (RankLE.submatrix (narrowB _ (thin b)) _ _).transpose).transpose.mono (fits C)
  exact ⟨_, _, left, right, fun j r c => (congrArg (· + _) (split _ (thin (r.2, c.2)) j r.1 c.1)).trans (add_add_add_comm ..)⟩

/-- The strings of `h` digits. -/
abbrev box (h : ℕ) : Index h := ⟨fun n => Fin h → Fin n, fun _ => by simp⟩

/-- Let every tile of a family be a noisy combination of one list `T`, with its own secret and noise. The noise of all
tiles can be packed into one border that is hardly wider, whatever the number `n ^ h` of tiles on a side. The family `U`
holds the secrets. -/
theorem tiles {k d m : ℕ} (K : Index k) (J : Index d) (N : Index m) (h : ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {lists : ∀ n, Law (K n → Fam (J n) (N n) (N n))} {noise : ∀ n, Law (Fam (J n) (N n) (N n))} (hides : Hides lists noise)
    (thin : ∀ᶠ n in atTop, ∀ E ∈ (noise n).support, Thin (w n) E) :
    CanLookUniform fun n (T : K n → Fam (J n) (N n) (N n)) (Y : Fam (J n) (N n × (Fin h → Fin n)) (N n × (Fin h → Fin n))) =>
      ∃ U F, Thin (n ^ 3 * w n) F ∧ Y = kron (fun j k => T k j) U + F := by
  choose cross higher packed using fun n => packing_families (Fin h) (J n) (N n) (N n) n (hw n)
  have one : LooksUniformGiven fun n => (lists n).bind fun T =>
    ((unif (K n → F2)).prod (noise n)).map fun a => (T, combine T a.1 + a.2) := hides
  have all := LooksUniformGiven.triangular_shared (ι := fun n => (Fin h → Fin n) × (Fin h → Fin n)) one (d := 1)
    (fun n a => degLE_of_affine (.add (.sum _ fun i => .const_smul _ (.apply i)) (.const _))) (fun _ b => sqDist b.1 b.2)
    (fun n a => cross n fun b => (a b).2) fun n a a' b same => higher n _ _ b fun b' far => congrArg Prod.snd (same b' far)
  let assemble (n : ℕ) : ((Fin h → Fin n) × (Fin h → Fin n) → Fam (J n) (N n) (N n)) →ₗ[F2]
      Fam (J n) (N n × (Fin h → Fin n)) (N n × (Fin h → Fin n)) :=
    F2.linearMap (.mk' (fun Y j r c => Y (r.2, c.2) j r.1 c.1) fun _ _ => rfl)
  refine ⟨_, all.transform (d := 1) (fun _ T => T) (fun _ _ => 0) assemble (fun _ => degLE_of_affine .id) (fun _ => .const 0)
    (.of_forall fun n Y => ⟨fun b j r c => Y j (r, b.1) (c, b.2), rfl⟩), ?_⟩
  filter_upwards [thin, classes_le h] with n thin few z hz
  simp only [Law.mem_support_map, Law.mem_support_bind] at hz
  obtain ⟨_, ⟨T, -, a, ha, rfl⟩, rfl⟩ := hz
  refine ⟨fun k u v => (a (u, v)).1 k, _,
    packed n (fun b => (a b).2) _ (fun b => thin _ (Law.mem_support_prod.1 (Law.mem_support_pi.1 ha b)).2) ?_, ?_⟩
  · have : classes h n ≤ n ^ (h + 3) := le_trans (by unfold classes; gcongr <;> omega) few
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (hw n)).trans_eq (by push_cast; ring)
  · funext j r c
    simp [assemble, F2.linearMap_apply, combine, mul_comm, add_assoc]

end BeyondAlekhnovich.MinRank
