import ShallowCiphers.CircularSecurity.HintingGenerators
import Shared.Complexity.Circuit.Gates
import Shared.Probability.Birthday
import Shared.Probability.Concentration.Hoeffding

/-! # Circular security can be met

If their size is not restricted, then a map for which the hint problem is hard, a hinting generator and schemes for
key-dependent messages all exist, against size 2^(m/4). There are too few small circuits to notice a random choice. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-- The size Z is far below 2^m and far above m. -/
private structure Room (m Z : ℕ) : Prop where
  above : 57 * (m + 1) ^ 2 ≤ Z
  below : Z ^ 4 ≤ 2 ^ m

private theorem room : ∀ᶠ m in atTop, Room m (2 ^ (m / 4)) :=
  (show ∀ᶠ m : ℕ in atTop, 57 * (m + 1) ^ 2 ≤ 2 ^ (m / 4) by growth).mono fun _ above =>
    ⟨above, (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self ..))⟩

/-- In the experiment j, let `sample j x a` follow the law `D j` when a is uniform, for each x. Then some fixed value for
each x fools all small circuits on average over x, in every experiment. -/
private theorem Room.exists_values_that_fool {m Z : ℕ} (room : Room m Z) {J X P : Type} {Y : J → Type} [Fintype J]
    [Fintype X] [Nonempty X] [Finite P] [Nonempty P] [∀ j, Bits (Y j)] (sample : ∀ j, X → P → Law (Y j))
    {D : ∀ j, Law (Y j)} (exact : ∀ j x, (unif P).bind (sample j x) = D j) (points : Fintype.card X = 2 ^ m)
    (short : ∀ j, len (Y j) ≤ Z) (experiments : Fintype.card J ≤ 2 ^ (Z * (2 * m + 2))) :
    ∃ G : X → P, ∀ j, ((unif X).bind fun x => sample j x (G x)) ≈[Z, 1 / (4 * Z)] D j := by
  classical
  obtain ⟨above, below⟩ := room
  replace above : 40 * m + 57 ≤ Z := le_trans (by nlinarith) above
  let _ (j) := Fintype.ofFinite (Idx (Y j))
  let Wire (j) := Idx (Y j) ⊕ F2 ⊕ Fin Z
  let Code (j) := (Fin Z → F2 → F2 → F2) × (Fin Z → Wire j) × (Fin Z → Wire j) × (Unit → Wire j)
  let _ (j) : Fintype (Code j) := inferInstance
  let accepts {j} (c : Code j) (y : Y j) : Prop := (Gates.mk c.1 c.2.1 c.2.2.1 c.2.2.2).run (bits y) () = 1
  have codes (j) : Fintype.card (Code j) ≤ 2 ^ (Z * (2 * m + 4) + m) := by
    have wire : Fintype.card (Wire j) ≤ 2 ^ m := by
      have : len (Y j) + 2 + Z ≤ Z ^ 4 := by nlinarith [short j, Nat.pow_le_pow_right (by omega : 0 < Z) (by omega : 2 ≤ 4)]
      simpa [Wire, len, Nat.card_eq_fintype_card, add_assoc] using this.trans below
    calc _ = 16 ^ Z * (Fintype.card (Wire j) ^ Z * (Fintype.card (Wire j) ^ Z * Fintype.card (Wire j))) := by
          simp [Code, -Fintype.card_sum]
      _ ≤ (2 ^ 4) ^ Z * ((2 ^ m) ^ Z * ((2 ^ m) ^ Z * 2 ^ m)) := by gcongr; norm_num
      _ = _ := by
          simp only [← pow_mul, ← pow_add]
          congr 1
          ring
  let l := Z * (2 * m + 2) + (Z * (2 * m + 4) + m)
  have tests : Fintype.card (Σ j, Code j) ≤ 2 ^ l := by
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => codes j).trans (Nat.mul_le_mul_right _ experiments)
  have many : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have pos : 0 < Z := by omega
  have few : ((l + 1 : ℕ) : ℝ) < 2 * (Fintype.card X * (1 / (4 * Z))) ^ 2 / ∑ _ : X, ((1 : ℝ) - 0) ^ 2 := by
    have : (l + 1) * (4 * Z) ^ 2 < 2 * Fintype.card X := by
      have : 8 * (l + 1) < Z * Z := by simp only [l]; nlinarith
      nlinarith [Nat.mul_lt_mul_of_pos_right this (show 0 < 2 * Z ^ 2 by positivity)]
    refine ((lt_div_iff₀ (by positivity)).2 (by exact_mod_cast this : _ * (4 * (Z : ℝ)) ^ 2 < 2 * Fintype.card X)).trans_eq ?_
    simp
    field_simp
  -- For one experiment and one circuit, the average over x is rarely far from its mean.
  have rare (c : Σ j, Code j) := Law.hoeffding_abs (fun _ : X => unif P) Finset.univ
    (fun x a => (sample c.1 x a).pr (accepts c.2)) (l := fun _ => 0) (u := fun _ => 1) (t := Fintype.card X * (1 / (4 * Z)))
    (fun _ _ _ _ => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩) (by positivity)
  obtain ⟨G, -, good⟩ := Law.exists_not_of_pr_lt_one _ <| (Law.pr_exists_le_card_mul_const _ rare).trans_lt <| by
    have two : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1 : ℕ) := by
      rw [← Real.exp_one_pow]
      gcongr
      linarith [Real.add_one_le_exp 1]
    have tests : (Fintype.card (Σ j, Code j) : ℝ) ≤ 2 ^ l := by exact_mod_cast tests
    rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [pow_succ (2 : ℝ) l, Real.exp_lt_exp.2 few]
  refine ⟨G, fun j test size => ?_⟩
  obtain ⟨⟨op, left, right, out⟩, computes⟩ := hasCirc_iff_gates.1 size
  have same : accepts (op, left, right, out) = fun y => test y = 1 :=
    funext fun y => congrArg (· = 1) (congrFun (computes y) ())
  have close := not_le.1 (not_exists.1 good ⟨j, op, left, right, out⟩)
  simp only [same, ← Law.pr_bind, exact, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at close
  rw [Law.pr_bind, ex_unif, div_sub' many.ne', abs_div, abs_of_pos many, div_le_iff₀' many]
  exact close.le

private theorem planted_looks_uniform {I P : Type} [Finite I] [Finite P] [Nonempty P] (hidden : I → F2) :
    ((unif (I → P)).bind fun labels => planted labels hidden) = unif _ := by
  simpa using planted_uniform_labels hidden fun (_ : I → P) Y => Y

theorem exists_map_without_solver : ∀ᶠ m : ℕ in atTop,
    ∃ φ : Str (m + 1) → Fin (m + 1) → Str (m + 1), ¬HasSolver φ (2 ^ (m / 4)) := by
  filter_upwards [room] with m room
  -- Whatever the first hidden bit is, the instance looks uniform.
  choose G fools using fun b : F2 => room.exists_values_that_fool
    (fun (_ : Unit) (x : Str m) (labels : Fin (m + 1) → Str (m + 1)) => planted labels (Fin.cons b x))
    (fun _ _ => planted_looks_uniform _) (by simp) (fun _ => le_trans (by simp; nlinarith) room.above) Nat.one_le_two_pow
  refine ⟨fun y => G (y 0) (Fin.tail y), fun solved => ?_⟩
  have nothing := (Solved.of_mixture (solved 0) (fun _ => unif (Str m)) (fun b x => Fin.cons b x) (fun _ _ => rfl)
    (fools · ())).advantage_nonpos
  have pos : (0 : ℝ) < 1 / (2 ^ (m / 4) : ℕ) := by positivity
  rw [← one_div_mul_one_div] at nothing
  linarith

theorem exists_hinting_map : ∀ᶠ m : ℕ in atTop,
    ∃ G : Str 0 × Str m → Str m × (Fin m → Str m), IsHinting G (2 ^ (m / 4)) := by
  filter_upwards [room] with m room
  obtain ⟨G, fools⟩ := room.exists_values_that_fool (D := fun _ => unif _)
    (fun (_ : Unit) (z : Str 0 × Str m) (a : Str m × (Fin m → Str m)) => (planted a.2 z.2).map fun Y => (z.1, a.1, Y))
    (fun _ z => by
      rw [← law_bijective (e := Prod.mk z.1) ⟨Prod.mk_right_injective _, fun y => ⟨y.2, Prod.ext (Subsingleton.elim ..) rfl⟩⟩,
        law, ← unif_prod_unif, ← unif_prod_unif, ← planted_looks_uniform z.2]
      simp only [Law.prod, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map])
    (by simp) (fun _ => le_trans (by simp; nlinarith) room.above) Nat.one_le_two_pow
  exact ⟨G, (fools ()).mono le_rfl
    (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num)))⟩

/-- The scheme adds a random function of the key to the message. -/
theorem exists_projection_kdm_scheme : ∀ᶠ m : ℕ in atTop,
    ∃ T, ∃ S : BlockScheme m T, S.ProjectionKDM (2 ^ (m / 4)) := by
  filter_upwards [room] with m room
  let write := (blocks (m + 1) m).symm
  obtain ⟨G, fools⟩ := room.exists_values_that_fool (D := fun _ => unif _)
    (fun (f : (Fin (m + 1) → Fin m → Fin m) × (Fin (m + 1) → Fin m → F2 → F2)) (z : Str m × Str 0)
      (pad : Str ((m + 1) * m)) => .pure (write (fun i j => f.2 i j (z.1 (f.1 i j))) + pad))
    (fun _ _ => law_bijective (Equiv.addLeft _).bijective) (by simp) (fun _ => le_trans (by simp; nlinarith) room.above)
    (calc _ = (m * 2 ^ 2) ^ (m * (m + 1)) := by simp [mul_pow, ← pow_mul]
      _ ≤ (2 ^ m * 2 ^ 2) ^ (m * (m + 1)) := by gcongr; exact Nat.lt_two_pow_self.le
      _ ≤ _ := by
          rw [← pow_add, ← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (le_trans (by nlinarith) room.above) (by omega)))
  let dec (z : Str m × Str ((m + 1) * m)) := blocks (m + 1) m (z.2 - G (z.1, 0))
  refine ⟨_, ⟨0, (m + 1) * m, fun k message r => write message + G (k, r), dec, fun k message r => ?_,
    le_max_left .., (HasCirc.table dec).mono (le_max_right ..)⟩, fun position f => ?_⟩
  · simp [dec, write, Subsingleton.elim r 0]
  · have pos : (0 : ℝ) < 1 / (2 ^ (m / 4) : ℕ) := by positivity
    exact ((fools (position, f)).trans (fools (position, 0)).symm).mono le_rfl (by rw [← one_div_mul_one_div]; linarith)

/-- The scheme sends its coins, and adds a random function of the key and the coins to the message. -/
theorem exists_affine_kdm_scheme : ∀ᶠ m : ℕ in atTop,
    ∃ T, ∃ S : SecretKeyScheme T, S.keyLength = m ∧ S.AffineKDM (2 ^ (m / 4)) := by
  filter_upwards [room] with m room
  generalize 2 ^ (m / 4) = Z at room ⊢
  have two : 2 ≤ Z := le_trans (Nat.le_mul_of_pos_right 57 (by positivity) |>.trans' (by norm_num)) room.above
  -- An experiment fixes the queries and distinct coins for them.
  obtain ⟨G, fools⟩ := room.exists_values_that_fool (D := fun _ => unif _)
    (fun (e : Σ q : Fin (Z + 1), (Fin q → Str m) × Str q × (Fin q ↪ Str m)) k (pad : Str m → F2) =>
      .pure fun i => e.2.1 i ⬝ᵥ k + e.2.2.1 i + pad (e.2.2.2 i))
    (fun e k => (law_comp (law_restrict e.2.2.2.injective) ((fun i => e.2.1 i ⬝ᵥ k + e.2.2.1 i) + ·)).trans
      (law_bijective (AddGroup.addLeft_bijective _)))
    (by simp) (fun e => by simpa using Nat.le_of_lt_succ e.1.2)
    (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ (2 ^ (Z * (2 * m + 1))) fun q _ => ?_).trans ?_
      · calc _ = (2 ^ m) ^ q.val * (2 ^ q.val * (2 ^ m).descFactorial q) := by simp
          _ ≤ (2 ^ m) ^ q.val * (2 ^ q.val * (2 ^ m) ^ q.val) := by gcongr; exact Nat.descFactorial_le_pow ..
          _ = 2 ^ (q * (2 * m + 1)) := by
              simp only [← pow_mul, ← pow_add]
              congr 1
              ring
          _ ≤ _ := by gcongr; exact Nat.le_of_lt_succ q.2
      · rw [show Z * (2 * m + 2) = Z + Z * (2 * m + 1) by ring, pow_add]
        exact Nat.mul_le_mul_right _ (by simpa using Nat.lt_two_pow_self))
  let dec (z : Str m × Str (m + 1)) := z.2 0 - G z.1 (Fin.tail z.2)
  refine ⟨_, ⟨m, m, m + 1, fun k b r => Fin.cons (b + G k r) r, dec, fun k b r => by simp [dec],
    m.le_succ.trans (le_max_left ..), le_max_left .., (HasCirc.table dec).mono (le_max_right ..)⟩, rfl, fun q le a b => ?_⟩
  have pos : (0 : ℝ) < Z := by positivity
  have collision : (unif (Fin q → Str m)).pr (¬Function.Injective ·) ≤ 1 / (2 * Z) := by
    refine pr_not_injective.trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), one_mul]
    have : q ^ 2 * (2 * Z) ≤ 2 ^ m := (Nat.mul_le_mul (Nat.pow_le_pow_left le 2) (Nat.mul_le_mul_right Z two)).trans
      (room.below.trans_eq' (by ring))
    exact_mod_cast (by simpa using this : Fintype.card (Fin q) ^ 2 * (2 * Z) ≤ Fintype.card (Str m))
  simp only [SecretKeyScheme.encryptions]
  rw [law_prod', law_prod']
  refine (Indist.bind_bad _ (ε := 1 / (4 * Z) + 1 / (4 * Z)) (by positivity) fun r distinct => ?_).mono (Nat.sub_le ..)
    ((add_le_add le_rfl collision).trans_eq (by field_simp; norm_num))
  let experiment (a : Fin q → Str m) (b : Str q) := fools ⟨⟨q, Nat.lt_succ_of_le le⟩, a, b, r, not_not.1 distinct⟩
  simpa [law, Law.map] using ((experiment a b).trans (experiment 0 0).symm).map_proj
    (f := fun y i => (Fin.cons (y i) (r i) : Str (m + 1))) (by fun_prop)

end ShallowCiphers
