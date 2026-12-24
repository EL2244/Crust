import ConstantNoise.Decoding.Shuffle

/-!
# The hybrids of a key experiment

In hybrid J, the matrix Σ has J uniform rows, and its other rows are syndromes. The rows of A and of Σ are shuffled
before the experiment sees them, so it does not matter where the solver puts its own rows.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Finset Equiv
variable {n k L J m : ℕ} (w : ℕ) (E : (Fin (n + L) → Str k) → Law Bool)

/-- Run the experiment on the rows of A and of Σ, each in a random order. -/
def shuffled (A : Fin n → Str k) (S : Fin L → Str k) : Law Bool :=
  (shuffle A).bind fun A => (shuffle S).bind fun S => E (Fin.append A S)

/-- The sum of a uniform set of `w` rows of A. -/
def randomSyndrome (A : Fin n → Str k) : Law (Str k) := (uniformSet n w).map (syndrome · A)

/-- Run the experiment with the given first rows of Σ. -/
def withSums (A : Fin n → Str k) (G : Fin J → Str k) : Law Bool :=
  ((randomSyndrome w A).iid (Fin L)).bind fun S => shuffled E A (overlay G S)

/-- Run the experiment with the given first rows of A and of Σ. -/
def present (I : Fin m → Str k) (G : Fin J → Str k) : Law Bool :=
  (unif (Fin n → Str k)).bind fun rest => withSums w E (overlay I rest) G

/-- The output of the experiment in hybrid `J`. -/
def hybrid (J : ℕ) : Law Bool := (unif (Fin n → Str k)).bind fun A => (unif (Fin J → Str k)).bind (withSums w E A)

variable {w}

/-- A random syndrome is the syndrome of a fixed set after a shuffle. -/
theorem randomSyndrome_eq {x : Finset (Fin n)} (hx : x.card = w) (A : Fin n → Str k) :
    randomSyndrome w A = (shuffle A).map (syndrome x) := by
  rw [randomSyndrome, ← hx, uniformSet_eq_image, shuffle, law_map, law_map]
  exact law_congr fun π => sum_image fun _ _ _ _ h => π.injective h

theorem randomSyndrome_comp (le : w ≤ n) (A : Fin n → Str k) (π : Perm (Fin n)) :
    (randomSyndrome w fun i => A (π i)) = randomSyndrome w A := by
  obtain ⟨x, -, hx⟩ := (le_card_iff_exists_subset_card (s := (univ : Finset (Fin n))) (n := w)).1 (by simpa using le)
  rw [randomSyndrome_eq hx, randomSyndrome_eq hx, shuffle_comp]

theorem unif_bind_shuffle {β : Type} (f : (Fin n → Str k) → Law β) :
    ((unif (Fin n → Str k)).bind fun A => (shuffle A).bind f) = (unif (Fin n → Str k)).bind f := by
  rw [← Law.bind_bind, unif_fun (Fin n) (Str k), iid_bind_shuffle]

/-- In the last hybrid the input is uniform. -/
theorem hybrid_last : hybrid w E L = (unif _).bind E := by
  have all (G S : Fin L → Str k) : overlay G S = G := funext fun j => dite_eq_left j.2
  have append : (law fun p : (Fin n → Str k) × (Fin L → Str k) => Fin.append p.1 p.2) = unif _ :=
    law_bijective (Fin.appendEquiv n L).bijective
  unfold hybrid withSums shuffled
  simp only [all, Law.bind_const]
  rw [← append, law_prod, Law.bind_bind]
  refine Eq.trans (Law.bind_congr _ fun A => ?_) (unif_bind_shuffle _)
  rw [Law.bind_comm]
  exact Law.bind_congr _ fun A => unif_bind_shuffle _

/-- In the first hybrid the input is an honest key. -/
theorem hybrid_zero (le : w ≤ n) : hybrid w E 0 = (unif (Fin n → Str k)).bind fun A =>
    ((uniformSet n w).iid (Fin L)).bind fun x => E (Fin.append A fun j => syndrome (x j) A) := by
  have none (G : Fin 0 → Str k) (S : Fin L → Str k) : overlay G S = S := rfl
  have sets (A : Fin n → Str k) : (((uniformSet n w).iid (Fin L)).bind fun x => E (Fin.append A fun j => syndrome (x j) A)) =
      ((randomSyndrome w A).iid (Fin L)).bind fun S => E (Fin.append A S) := by
    simp only [randomSyndrome, Law.iid, Law.pi_map, Law.map_bind]
  unfold hybrid withSums shuffled
  simp only [none, sets, Law.bind_const]
  refine Eq.trans (Law.bind_congr _ fun A => ?_) (unif_bind_shuffle _)
  rw [Law.bind_comm, shuffle, law_bind, law_bind]
  refine Law.bind_congr _ fun π => ?_
  rw [← Law.bind_bind, iid_bind_shuffle, randomSyndrome_comp le]

/-- If one of J + 1 uniform rows of Σ is replaced by a random syndrome, then J are left. -/
theorem withSums_update (lt : J < L) (A : Fin n → Str k) (j : Fin (J + 1)) :
    ((unif (Fin (J + 1) → Str k)).bind fun G => (randomSyndrome w A).bind fun u => withSums w E A (Function.update G j u)) =
      (unif (Fin J → Str k)).bind (withSums w E A) := by
  let rows (J : ℕ) (i : Fin L) := if i.val < J then unif (Str k) else randomSyndrome w A
  let σ := swap (j.castLE lt) ⟨J, lt⟩
  have swapped : Function.update (rows (J + 1)) (j.castLE lt) (randomSyndrome w A) = fun i => rows J (σ i) := by
    funext i
    have := j.2
    simp only [Function.update_apply, rows, σ, swap_apply_def, Fin.ext_iff, apply_ite Fin.val, Fin.val_castLE]
    split_ifs <;> first | rfl | omega
  calc _ = (Law.pi (Function.update (rows (J + 1)) (j.castLE lt) (randomSyndrome w A))).bind (shuffled E A) := by
        rw [Law.pi_update, ← law_overlay lt]
        simp only [withSums, overlay_update lt, Law.bind_bind, Law.map_bind]
        exact Law.bind_congr _ fun G => Law.bind_comm _ _ _
    _ = (Law.pi (rows J)).bind (shuffled E A) := by
        rw [swapped, ← Law.pi_map_comp (rows J) σ.injective, Law.map_bind]
        exact Law.bind_congr _ fun S => by rw [shuffled, shuffle_comp S σ, shuffled]
    _ = _ := by rw [← law_overlay lt.le]; rfl

/-- The same holds for the syndrome of any fixed set, because A is shuffled. -/
theorem withSums_planted (lt : J < L) {x : Finset (Fin n)} (hx : x.card = w) (j : Fin (J + 1)) :
    ((unif (Fin n → Str k)).bind fun A => (unif (Fin (J + 1) → Str k)).bind fun G =>
      withSums w E A (Function.update G j (syndrome x A))) = hybrid w E J := by
  have le : w ≤ n := by simpa [hx] using card_le_univ x
  have symmetric (A : Fin n → Str k) (π : Perm (Fin n)) (G : Fin (J + 1) → Str k) :
      withSums w E (fun i => A (π i)) G = withSums w E A G := by
    simp only [withSums, shuffled, randomSyndrome_comp le, shuffle_comp]
  rw [← unif_bind_shuffle]
  refine Law.bind_congr _ fun A => ?_
  rw [← withSums_update E lt A j, Law.bind_comm, randomSyndrome_eq hx]
  simp only [shuffle, law_bind, Law.map_bind, symmetric]

theorem unif_bind_overlay (le : m ≤ n) {β : Type} (f : (Fin n → Str k) → Law β) :
    ((unif (Fin m → Str k)).bind fun I => (unif (Fin n → Str k)).bind fun rest => f (overlay I rest)) =
      (unif (Fin n → Str k)).bind f := by
  have := congrArg (·.bind f) (law_overlay le (unif (Str k)))
  simp only [ite_self] at this
  rw [unif_fun (Fin n) (Str k)]
  exact this

/-- Uniform rows give hybrid J. -/
theorem present_uniform (le : m ≤ n) :
    ((unif ((Fin m → Str k) × (Fin J → Str k))).bind fun p => present w E p.1 p.2) = hybrid w E J := by
  rw [hybrid, ← unif_bind_overlay le, ← unif_prod_unif, Law.prod_bind]
  exact Law.bind_congr _ fun I => Law.bind_comm _ _ _

/-- If one of the rows for Σ is a sum of `w` of the rows for A, then they give the hybrid before. -/
theorem present_planted (le : m ≤ n) (lt : J < L) {hidden : Fin w → Fin m} (inj : hidden.Injective) (j : Fin (J + 1)) :
    ((unif ((Fin m → Str k) × (Fin (J + 1) → Str k))).bind fun p =>
      present w E p.1 (Function.update p.2 j (∑ i, p.1 (hidden i)))) = hybrid w E J := by
  let place : Fin w ↪ Fin n := ⟨fun i => (hidden i).castLE le, (Fin.castLE_injective le).comp inj⟩
  have sum (I : Fin m → Str k) (rest) : syndrome (univ.map place) (overlay I rest) = ∑ i, I (hidden i) := by
    rw [syndrome, sum_map]
    exact sum_congr rfl fun i _ => dite_eq_left (hidden i).2
  rw [← withSums_planted E lt (x := univ.map place) (by simp) j, ← unif_bind_overlay le, ← unif_prod_unif, Law.prod_bind]
  simp only [sum]
  exact Law.bind_congr _ fun I => Law.bind_comm _ _ _

end ConstantNoise.Decoding
