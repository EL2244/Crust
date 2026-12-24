import MinRankToLPN.Garbling.Labels.Planted
import MinRankToLPN.Garbling.Labels.Generator

/-!
# A quadratic generator with almost quadratic stretch (Lemma 9.6)

Uniform forms together with their values at a hidden point are the same thing as forms that vanish there, with uniform constants added.
-/

noncomputable section
namespace MinRankToLPN.Labels
open Complexity Cryptography PlainMinRank Conditioning

variable {J : Type} [Fintype J] {v : ℕ}

/-- The value of a form at the two halves of `x`. -/
abbrev valueAt (x : Str (v + v)) : Form v →ₗ[F2] F2 := value (fun i => x (Fin.castAdd v i)) fun i => x (Fin.natAdd v i)

theorem value_eq (y s : Str v) (Q : Form v) : value y s Q = ∑ i, (∑ k, Q i k * withOne s k) * withOne y i := rfl

/-- The random quadratic map: a uniform form for each output bit. -/
def quadratic (v : ℕ) (J : Type) [Fintype J] : Law (Str (v + v) → J → F2) := law fun (Q : J → Form v) x j => valueAt x (Q j)

theorem degLE_valueAt (Q : Form v) : DegLE (fun x => valueAt x Q) 2 := by
  have half (e : Fin v → Fin (v + v)) (i : Option (Fin v)) : DegLE (fun x : Str (v + v) => withOne (fun i => x (e i)) i) 1 :=
    i.rec (DegLE.const 1) fun i => DegLE.apply (e i)
  simp only [value_eq]
  exact .sum _ fun i _ => DegLE.mul (d := 1) (e := 1)
    (.sum _ fun k _ => DegLE.mul (d := 0) (e := 1) (.const (Q i k)) (half (Fin.natAdd v) k)) (half (Fin.castAdd v) i)

theorem exists_monomial (i k : Option (Fin v)) : ∃ Q : Form v, ∀ y s, value y s Q = withOne s k * withOne y i :=
  ⟨fun i' k' => if k' = k then if i' = i then 1 else 0 else 0, fun y s => by simp [value_eq]⟩

theorem exists_one (v : ℕ) : ∃ Q : Form v, ∀ y s, value y s Q = 1 :=
  (exists_monomial none none).imp fun _ h y s => (h y s).trans (mul_one _)

/-- The linear and constant terms of the map are uniform. -/
theorem quadratic_add (i : J → Fin (v + v)) (a c : J → F2) :
    ((quadratic v J).map fun f x j => f x j + (a j * x (i j) + c j)) = quadratic v J := by
  obtain ⟨one, constant⟩ := exists_one v
  have (i : Fin (v + v)) : ∃ Q : Form v, ∀ x, valueAt x Q = x i := by
    induction i using Fin.addCases with
    | left i => exact (exists_monomial (some i) none).imp fun _ h _ => (h _ _).trans (one_mul _)
    | right i => exact (exists_monomial none (some i)).imp fun _ h _ => (h _ _).trans (mul_one _)
  choose var linear using this
  refine Eq.trans (law_congr fun Q => ?_) (law_comp (law_add_right fun j => a j • var (i j) + c j • one) _)
  simp [linear, constant]

/-- The map with the forms `Q` and the constants `c` added to them, together with these constants. -/
abbrev withConstants (Q : J → Form v) (c : J → F2) : (Str (v + v) → J → F2) × (J → F2) := (fun x j => valueAt x (Q j) + c j, c)

/-- From planted forms this makes a uniform map and its value at a uniform point. -/
theorem planted_withConstants :
    ((planted v J).bind fun Q => law (withConstants Q)) = (quadratic v J).bind fun f => law fun x => (f, f x) := by
  obtain ⟨one, constant⟩ := exists_one v
  have halves : (law fun x : Str (v + v) => (fun i => x (Fin.castAdd v i), fun i => x (Fin.natAdd v i))) = unif _ :=
    law_bijective (Fin.appendEquiv v v).symm.bijective
  have point : planted v J = (unif _).bind fun x => (coset (LinearMap.ker (valueAt x)) 0).iid J :=
    congrArg (·.bind fun p => (coset (LinearMap.ker (value p.1 p.2)) 0).iid J) (halves.trans unif_prod).symm
  rw [point, Law.bind_bind, quadratic, law_bind]
  refine Eq.trans (Law.bind_congr _ fun x => ?_) (Law.bind_comm (unif (Str (v + v))) (unif (J → Form v)) _)
  -- Every form is a constant plus a form that vanishes at `x`.
  let join : (J → LinearMap.ker (valueAt x)) × (J → F2) →+ (J → Form v) :=
    .mk' (fun p j => p.1 j + p.2 j • one) fun _ _ => funext fun j => by simp [add_smul, add_add_add_comm]
  have onto : Function.Surjective join := fun Q =>
    ⟨(fun j => ⟨Q j - valueAt x (Q j) • one, by simp [constant]⟩, fun j => valueAt x (Q j)), funext fun j => sub_add_cancel _ _⟩
  refine Eq.trans ?_ (law_comp (law_of_surjective join onto) fun Q => (fun x j => valueAt x (Q j), fun j => valueAt x (Q j)))
  rw [coset, Law.iid, ← law_pi_eq_pi, law_prod, law_bind]
  exact Law.bind_congr _ fun Q => law_congr fun c => by simp [join, constant]

/-- From uniform forms it makes a uniform map and an independent uniform string. -/
theorem unif_withConstants : ((unif (J → Form v)).bind fun Q => law (withConstants Q)) = (quadratic v J).prod (unif _) := by
  obtain ⟨one, constant⟩ := exists_one v
  refine (Law.bind_comm _ _ _).trans (Eq.trans (Law.bind_congr _ fun c => ?_) (Law.bind_comm (unif _) (quadratic v J) _))
  refine Eq.trans (law_congr fun Q => ?_) (law_comp (law_add_right fun j => c j • one) fun Q => (fun x j => valueAt x (Q j), c))
  simp [constant]

theorem isGenerator_quadratic {𝒟 : Tests} {ε : ℝ} (h : 𝒟.Near ε (planted v J) (unif _)) :
    IsGenerator 𝒟 ε 2 (quadratic v J) where
  degree f hf := by
    obtain ⟨Q, rfl⟩ := mem_support_law.1 hf
    exact degLE_pi.2 fun j => degLE_valueAt (Q j)
  near := (h.process' (unif (J → F2)) withConstants fun c => by unfold withConstants; affine).congr
    planted_withConstants unif_withConstants

variable {l l' : Filter Scale} [Regime l] [Regime l']

/-- MinRank is hard with `v` unknowns, rank `v`, `2v` rows and `2v² / q²` columns, for `v = q ^ (a + 3)`. -/
theorem wide_minRank (hard : SupportLearningIsHard l) (a : ℕ) : ∀ᶠ s in l,
    s.tests.Near s.ε (supportLearning (2 * s.q ^ (a + 3)) (2 * s.q ^ (2 * a + 4)) (s.q ^ (a + 3)) (s.q ^ (a + 3)) 1) (unif _) := by
  filter_upwards [hard (2 * a + 5), Regime.large (l := l) 4]
  rintro ⟨𝒟, q, ε⟩ hard large
  dsimp only at *
  have le {a b : ℕ} (h : a ≤ b) : q ^ a ≤ q ^ b := Nat.pow_le_pow_right (by omega) h
  have spare {a b c : ℕ} (hc : c ≤ q) (h : a < b) : c * q ^ a ≤ q ^ b :=
    (Nat.mul_le_mul_right _ hc).trans ((pow_succ' q a).ge.trans (le h))
  refine hard _ _ _ _ _ (spare (by omega) (by omega)) (spare (by omega) (by omega)) (le (by omega)) (le (Nat.zero_le _))
    (Nat.le_self_pow (by omega) q) le_rfl ?_ ?_
  · calc _ = 2 * q ^ (a + 4) := by ring
      _ ≤ q ^ (2 * a + 6) := spare (by omega) (by omega)
      _ = _ := by ring
  · calc _ = 4 * q ^ (3 * a + 8) := by ring
      _ ≤ q ^ (3 * a + 9) := spare large (by omega)
      _ = _ := by ring

/-- **Lemma 9.6.** A random quadratic map stretches `2v` bits to `v² / q³`, for `v = q ^ (a + 3)`. The conditioning costs a square root
in the advantage. -/
theorem quadratic_generator (root : SquareRoot l l') (hard : SupportLearningIsHard l) (a : ℕ) :
    ∀ᶠ s in l', ∀ (J : Type) [Fintype J], Fintype.card J ≤ s.q ^ (2 * a + 3) →
      IsGenerator s.tests s.ε 2 (quadratic (s.q ^ (a + 3)) J) := by
  refine Regime.absorb (2 * a + 3 + 1) ?_
  filter_upwards [root.twice (wide_minRank hard a), root.twice (Regime.small (l := l)), Regime.small (l := l'), Regime.pos l',
    Regime.large (l := l') 6]
  rintro ⟨𝒟, q, ε⟩ minRank tiny small pos large J _ card
  dsimp only at *
  have many : (1 : ℝ) ≤ (q ^ (2 * a + 3) : ℕ) := Nat.one_le_cast.2 (Nat.pow_pos (by omega))
  have rare {x : ℝ} (h : 1 / 2 ^ q ≤ x) : (Fintype.card J : ℝ) / 2 ^ q ≤ (q ^ (2 * a + 3) : ℕ) * x := by
    rw [← mul_one_div]
    exact mul_le_mul (Nat.cast_le.2 card) h (by positivity) (Nat.cast_nonneg _)
  refine isGenerator_quadratic ((near_planted (q := q) (δ := 5 * (q ^ (2 * a + 3) : ℕ) * ε) minRank
    (by linarith [Nat.pow_pos (n := a + 3) (show 0 < q by omega)])
    ((Nat.mul_le_mul card (show q + 2 ≤ 2 * q by omega)).trans_eq (by ring)) (by positivity) ?_).mono ?_)
  · have := rare tiny
    generalize ((q ^ (2 * a + 3) : ℕ) : ℝ) = N at *
    linarith [mul_nonneg (sq_nonneg ε) (mul_nonneg (sub_nonneg.2 many) (show 0 ≤ 25 * N + 13 by linarith)), sq_nonneg ε]
  · have six : (6 : ℝ) ≤ q := by exact_mod_cast large
    rw [pow_succ q (2 * a + 3), Nat.cast_mul]
    linarith [rare small, mul_le_mul_of_nonneg_left six (mul_nonneg (zero_le_one.trans many) pos.le)]

end MinRankToLPN.Labels
