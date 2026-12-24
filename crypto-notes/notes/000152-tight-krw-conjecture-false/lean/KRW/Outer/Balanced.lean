import KRW.Outer.Encrypted
import KRW.Outer.Tower
import KRW.Inversion.Step
import KRW.Towers.Deep

/-!
# An outer function that is as deep as a puzzle, and no deeper on top of puzzles (Lemma 13.3)

Lift a deep tower to larger and larger matrices. Its cost is bounded, so some enlargement hardly raises it, and at that size
encryption is almost free.
-/

noncomputable section

namespace KRW

open Complexity Filter Measure

variable {M : Measure} {V : Version} {k h n r : ℕ} {d : ℝ} {f : BoolFn (Fin n)}

/-- An outer function `F` and a size of puzzle for which `F`, inversion and `F ⋄ Rec` all cost about `d`. The number `k`,
which will be a small fraction of `d`, bounds the error, the logarithms of the lengths, and the depth of a certificate for the
value of `F`. -/
structure Balanced (M : Measure) (k : ℕ) (d : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  F : BoolFn ι
  (u t : ℕ)
  two_le : 2 ≤ t
  pow_le : 2 ^ u ≤ t
  card_le : Fintype.card ι ≤ t
  lg_le : lg t ≤ k
  le_of : d ≤ M.of F
  le_Δ : d ≤ Δ M u
  evaluates : M.Evaluates (2 ^ u) t (d + 2 * k) F
  certifiable : ∀ b, Certifiable (4 * k) (F · = b)

attribute [instance] Balanced.fintype

theorem computes_layer (hk : 2 ≤ k) (hr : 2 ≤ r) (small : 24 * (lg k * lg r) ≤ k) (f : BoolFn (Fin k)) :
    M.Computes (5 / 2 * k) (lift (A := Matrix (Fin r) (Fin r) F2) f) :=
  (computes_lift (b := lg r) (by simp) f).mono (by
    linarith [one_le_lg hk, one_le_lg hr, mul_nonneg (sub_nonneg.2 (one_le_lg hk)) (sub_nonneg.2 (one_le_lg hr))])

theorem isProj_matrices :
    IsProj fun (x : Fin n × Bool × Fin r × Fin r → Bool) i a => Matrix.of fun p q => toF2 (x (i, a, p, q)) :=
  .pi fun i => .pi fun a => isProj_matrix fun p q => isProj_toF2 (.apply (i, a, p, q))

theorem IsTower.of_matrixFn_le (tower : IsTower k h f) (hk : 2 ≤ k) (hr : 2 ≤ r) (small : 24 * (lg k * lg r) ≤ k) (p q : Fin r) :
    M.of (matrixFn f p q) ≤ h * (5 / 2 * k) :=
  have lifted := (tower.computes_lift (computes_layer (M := M) hk hr small)).comp_proj _ isProj_matrices
  of_le_iff.2 (((lifted.apply true).entry p q).eq_one.congr fun _ => decide_eq_true_iff.symm)

theorem IsTower.certifiable_matrixFn (tower : IsTower k h f) (hk : 2 ≤ k) (hr : 2 ≤ r) (small : 24 * (lg k * lg r) ≤ k)
    (p q : Fin r) (b : Bool) : Certifiable (3 * k + h * (lg k + 2) + 1) (matrixFn f p q · = b) := by
  let X := (Fin n × Bool × Fin r × Fin r → Bool) × (Bool → Matrix (Fin r) (Fin r) F2)
  have x := IsProj.id (α := X)
  have size : lg (len (Bool → Matrix (Fin r) (Fin r) F2)) ≤ (3 : ℕ) * lg r :=
    lg_le_of_le_pow (by simpa [pow_three] using Nat.mul_le_mul_right (r * r) hr)
  have room : 6 * lg r + 6 ≤ k := by linarith [one_le_lg hr, mul_le_mul_of_nonneg_right (one_le_lg hk) (lg_nonneg r)]
  have k0 : (0 : ℝ) ≤ 5 / 2 * k := by positivity
  have compare {d : ℝ} (hd : d ≤ 5 / 2 * k) : d + (3 : ℕ) * lg r + 3 ≤ 3 * k := by
    rw [Nat.cast_ofNat]
    linarith only [hd, room]
  have value := tower.certifiable_lift (w := 3 * k) (d := 3 * k)
    (fun f => (Decides.eq size ((computes_layer hk hr small f).comp_proj _ IsProj.id.fst)
      ((Computes.proj IsProj.id.snd).mono k0)).mono (compare le_rfl)) le_rfl
    (fun (x : Fin n × Bool × Fin r × Fin r → Bool) i a => Matrix.of fun p q => toF2 (x (i, a, p, q)))
    fun i => ((Decides.eq size (.proj ((IsProj.apply i).comp (isProj_matrices.comp x.fst))) (.proj x.snd)).mono
      (compare k0)).certifiable
  have entry := (Computes.proj (M := depth) (isProj_entry ((IsProj.apply true).comp x.snd) p q)).eq_one
  have output : depth.Decides 0 fun x : X => decide (x.2 true p q = 1) = b := by
    cases b
    exacts [entry.not.congr (by simp), entry.congr (by simp)]
  exact (value.and (output.certifiable.mono (by positivity))).guess.congr fun x => by
    simp only [exists_eq_left', matrixFn]

/-- If enlarging the matrices from `r` to `r⁴` adds at most `k`, and `Δ(u)` is close, then the lifted tower is balanced. -/
theorem IsTower.balanced {u r' : ℕ} {p q : Fin r} (tower : IsTower k h f) (hk : 2 ≤ k) (hh : 1 ≤ h) (large : n * 2 * 2 ^ u < r)
    (small : 63 * (lg n * lg r) ≤ k) (hr' : r ^ 4 ≤ r') (costly : d ≤ M.of (matrixFn f p q))
    (cheap : ∀ p q : Fin r', M.of (matrixFn f p q) ≤ d + k) (lower : d ≤ Δ M u) (upper : Δ M u ≤ d + k) :
    Nonempty (Balanced M k d) := by
  have kn : k ≤ n := tower.arity ▸ Nat.le_self_pow (by omega) k
  have l1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have hr : 2 ≤ r := by have := Nat.le_mul_of_pos_right (n * 2) l1; omega
  have rr : 1 ≤ r * r := Nat.mul_pos (by omega) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, t = n * (2 * (r * r) * 2 ^ u) := ⟨_, rfl⟩
  have inputs : n * (2 * (r * r)) ≤ t := ht ▸ Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right _ l1)
  have pow_le : 2 ^ u ≤ t := ht ▸ (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have two : 2 ≤ t := (hk.trans kn).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans inputs)
  have cube : t + 1 ≤ r ^ 3 := by linarith [Nat.mul_le_mul_right (r * r) (Nat.add_one_le_of_lt large)]
  have lgt : lg t ≤ 3 * lg r := by exact_mod_cast lg_le_of_le_pow (Nat.le_of_succ_le cube)
  have lgn := one_le_lg (hk.trans kn)
  have lgr := one_le_lg hr
  have both := mul_nonneg (sub_nonneg.2 lgn) (sub_nonneg.2 lgr)
  refine ⟨_, matrixFn f p q, u, t, two, pow_le, by simpa using inputs, by linarith, costly, lower, ?_, fun b => ?_⟩
  · exact (evaluates_matrixFn (hk.trans kn) two ht.ge ((Nat.mul_le_mul_left r cube).trans (by rwa [← pow_succ'])) cheap p q).mono
      (by linarith [max_le upper le_rfl, mul_le_mul_of_nonneg_left lgt (lg_nonneg n)])
  · have arity : lg n = h * lg k := by rw [tower.arity, lg_pow]
    exact (tower.certifiable_matrixFn hk hr (by linarith [mul_le_mul_of_nonneg_right (lg_mono kn) (lg_nonneg r)]) p q b).mono
      (by linarith [mul_le_mul_of_nonneg_left (one_le_lg hk) h.cast_nonneg])

theorem exists_first_step {P : ℕ → Prop} {J : ℕ} (start : ¬ P 0) (stop : P J) : ∃ j < J, ¬ P j ∧ P (j + 1) :=
  (Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun j => P j ∧ j ≤ J) (start ·.1) ⟨J, stop, le_rfl⟩).imp (by grind)

/-- **Lemma 13.3.** Under (Self-composition) there are balanced functions whose cost is any multiple of `k`. -/
theorem SelfComposition.balanced (hyp : SelfComposition M V) {K : ℝ} (hK : 0 ≤ K) :
    ∃ K' : ℝ, ∀ᶠ k : ℕ in atTop, ∃ d, K * k ≤ d ∧ d ≤ K' * k ∧ Nonempty (Balanced M k d) := by
  obtain ⟨θ, θ0, θ1, secure⟩ := hyp.secure
  obtain ⟨h, hh, towers⟩ := hyp.exists_tower (K + 1)
  obtain ⟨C, near⟩ := exists_Δ_near
  refine ⟨K + 3 * h, ?_⟩
  filter_upwards [towers, secure (K + 3 * h), eventually_negligible θ0 θ1 one_pos C,
    eventually_negligible θ0 θ1 one_pos (63 * h * 4 ^ (3 * h) * (h + 3))] with k
  generalize ⌈(k : ℝ) ^ θ⌉₊ = u₀
  rintro ⟨n, f, tower, deep⟩ inversion ⟨hk, lgk, steps⟩ ⟨-, -, negligible⟩
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have one := one_le_lg hk
  have kn : k ≤ n := tower.arity ▸ Nat.le_self_pow (by omega) k
  have arity : lg n = h * lg k := by rw [tower.arity, lg_pow]
  -- The sizes of the matrices: each is the fourth power of the one before, and all are `2^O(u₀)`.
  let r (j : ℕ) := (n * 2 ^ (u₀ + 2)) ^ 4 ^ j
  have large (j : ℕ) : n * 2 * 2 ^ u₀ < r j :=
    lt_of_lt_of_le (by rw [pow_add]; nlinarith [Nat.two_pow_pos u₀]) (Nat.le_self_pow (by positivity) _)
  have small (j : ℕ) (hj : j ≤ 3 * h) : 63 * (lg n * lg (r j)) ≤ k := by
    have base : lg (n * 2 ^ (u₀ + 2)) ≤ (h + 3) * u₀ := (lg_mul_le _ _).trans (by
      rw [lg_two_pow, arity]; push_cast; linarith [mul_le_mul_of_nonneg_left lgk h.cast_nonneg])
    have : lg (r j) ≤ 4 ^ (3 * h) * ((h + 3) * u₀) := (lg_pow _ _).trans_le
      (mul_le_mul (by exact_mod_cast Nat.pow_le_pow_right four_pos hj) base (lg_nonneg _) (by positivity))
    have := mul_le_mul_of_nonneg_left this (lg_nonneg n)
    rw [arity] at this ⊢
    linarith
  obtain ⟨j, hj, costly, cheap⟩ :=
    exists_first_step (P := fun j => ∀ p q : Fin (r j), M.of (matrixFn f p q) ≤ (K + j) * k) (J := 3 * h)
    (fun cheap => by have := of_le_of_matrixFn (Nat.zero_lt_of_lt (large 0)) cheap; push_cast at this; linarith)
    fun p q => (tower.of_matrixFn_le hk (by nlinarith [large (3 * h), Nat.two_pow_pos u₀])
      (by linarith [small _ le_rfl, mul_le_mul_of_nonneg_right (lg_mono kn) (lg_nonneg (r (3 * h)))]) p q).trans
      (by push_cast; linarith [mul_nonneg hK k0.le, mul_nonneg h.cast_nonneg k0.le])
  have below : (K + j) * k ≤ (K + 3 * h) * k := by gcongr; exact_mod_cast hj.le
  obtain ⟨u, hu, lower, upper⟩ :=
    near M u₀ ((K + j) * k) (by exact_mod_cast one.trans lgk) (by positivity) (below.trans inversion)
  simp only [not_forall, not_le] at costly
  obtain ⟨p, q, costly⟩ := costly
  refine ⟨(K + j) * k, by linarith [mul_nonneg j.cast_nonneg k0.le], below, ?_⟩
  exact tower.balanced (r' := r (j + 1)) hk hh ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hu)).trans_lt (large j))
    (small j hj.le) (pow_mul _ (4 ^ j) 4).ge costly.le (fun p q => (cheap p q).trans (by push_cast; linarith)) lower
    (by linarith [mul_le_mul_of_nonneg_right one (show (0 : ℝ) ≤ C * u₀ by positivity)])

end KRW
