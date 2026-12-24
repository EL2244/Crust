import NoAdvice.Inverter.Assumptions
import NoAdvice.Translation.Attacks

/-! # The assumptions on local functions, in working form

The noise is rounded to that of a die, so finely that all the outputs together hardly change. -/

noncomputable section
namespace NoAdvice.Paper
open Filter Complexity Cryptography
open NoisyPredicate (mean)

variable {k c : ℕ} {m T : ℕ → ℕ} {distinct : Bool} {D : Type} [Finite D] [Nonempty D]

theorem PolynomialStretch.stretches (h : PolynomialStretch m) : Stretches m := by
  obtain ⟨σ, above, long⟩ := h
  obtain ⟨d, large⟩ := exists_nat_gt (1 / (σ - 1))
  rw [div_lt_iff₀ (sub_pos.2 above)] at large
  refine ⟨d, (long.and (eventually_ge_atTop 1)).mono fun n ⟨long, pos⟩ => (Nat.cast_le (α := ℝ)).1 ?_⟩
  calc ((n ^ (d + 1) : ℕ) : ℝ) = (n : ℝ) ^ ((d + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
    _ ≤ (n : ℝ) ^ (σ * d) := Real.rpow_le_rpow_of_exponent_le (mod_cast pos) (by push_cast; linarith)
    _ ≤ (m n ^ d : ℕ) := by rw [Real.rpow_mul_natCast n.cast_nonneg, Nat.cast_pow]; gcongr

theorem hypergraph_eq (u m : ℕ) :
    hypergraph distinct (2 ^ (u + k)) m k = law fun (G : Fin m → Edges distinct (2 ^ (u + k)) k) i => (G i).1 := by
  rw [law_pi_eq_pi fun _ (S : Edges distinct _ k) => S.1]
  refine Eq.trans ?_ (congrArg (Law.iid · (Fin m)) (unif_cond_eq_law _))
  cases distinct
  · simp only [Bool.false_eq_true, false_imp_iff, Law.cond_true]
    exact unif_pi _
  · simp only [forall_const]
    rfl

/-- The success of an attack changes by at most δ for each output. -/
theorem success_near {u m T : ℕ} {P : Str k → Law F2} {P' : Str k → D → F2} {δ : ℝ}
    (near : ∀ z, Close δ (P z) (law (P' z))) (A : Str T × Outputs (2 ^ (u + k)) m k → Word) (wins : Word → _ → Prop) :
    |((plantedLocal (hypergraph distinct _ m k) P).ex fun s => (unif _).pr fun coins => wins (A (coins, s.1)) s.2) -
      success P' distinct u A wins| ≤ m * δ := by
  have exact : success P' distinct u A wins = (plantedLocal (hypergraph distinct _ m k) fun z => law (P' z)).ex
      fun s => (unif _).pr fun coins => wins (A (coins, s.1)) s.2 := by
    rw [success, pr_unif_same, Law.pr, ex_unif_pair, Law.ex_comm]
    simp only [plantedLocal, hypergraph_eq, ← law_pi_eq_pi, ex_unif_pair]
    rfl
  rw [exact]
  exact Close.abs_ex_sub_le (.bind _ fun _ => .bind _ fun _ => ((Close.pi fun _ => near _).map _).mono (by simp))
    (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..

/-- The bound 1 - 1/n^c leaves room for ten errors of size 2^-(2c + 4)u. -/
theorem eventually_room (k c : ℕ) :
    ∀ᶠ u in atTop, 10 * (1 / 2 ^ ((2 * c + 4) * u) : ℝ) ≤ 1 / ((2 ^ (u + k) : ℕ) : ℝ) ^ c :=
  (eventually_gt_atTop k).mono fun u large => by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using mul_one_div_two_pow_le (X := 10) (x := 4)
      (a := (u + k) * c) (b := (2 * c + 4) * u) (by decide) (by linarith [Nat.mul_le_mul_left c large.le, k.zero_le])

variable {Die : ℕ → Type} [∀ u, Finite (Die u)] [∀ u, Nonempty (Die u)] {P : ℕ → Str k → Law F2}
  {P' : ∀ u, Str k → Die u → F2}

/-- At the length 2^u, the dice of P' change the law of all the outputs by at most 2^-(2c + 4)u. -/
def RoundsTo (P : ℕ → Str k → Law F2) (P' : ∀ u, Str k → Die u → F2) (m : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ u, ∃ δ : ℝ, m (2 ^ u) * δ ≤ 1 / 2 ^ ((2 * c + 4) * u) ∧ ∀ z, Close δ (P (2 ^ u) z) (law (P' u z))

theorem RoundsTo.of_eq (same : ∀ u z, P (2 ^ u) z = law (P' u z)) : RoundsTo P P' m c :=
  fun u => ⟨0, by simp, fun z => same u z ▸ .refl _⟩

theorem KeyHidden.working (h : KeyHidden P distinct m c T) (rounds : RoundsTo P P' m c)
    (symmetric : ∀ u z z', mean (P' u) z = mean (P' u) z' → P (2 ^ u) z = P (2 ^ u) z') :
    NoAdvice.KeyHidden P' distinct m (2 * c + 4) fun u => T (2 ^ u) := fun A => by
  obtain ⟨B, time, eq⟩ := exists_finder (X := fun n => Outputs n (m n) k) A T
  filter_upwards [(tendsto_add_atTop_nat k).eventually (h B time), eventually_room k c] with u fails room
  obtain ⟨δ, small, near⟩ := rounds (u + k)
  have close := (abs_le.1 (success_near (distinct := distinct) near (A.run (u + k, T (2 ^ (u + k))))
    fun w x => SameKey (P (2 ^ (u + k))) (readBits _ w) x)).1
  simp only [eq, pr_law] at fails
  have less := one_div_two_pow_le (Nat.mul_le_mul_left (2 * c + 4) (u.le_add_right k))
  refine le_trans (b := success (P' (u + k)) distinct u (A.run (u + k, T (2 ^ (u + k))))
    fun w x => SameKey (P (2 ^ (u + k))) (readBits _ w) x)
    (Pke.Law.pr_mono _ fun _ => Or.imp_right (And.imp_left fun same z => symmetric _ _ _ (same z))) ?_
  linarith [show (0 : ℝ) < 1 / 2 ^ ((2 * c + 4) * u) by positivity]

theorem OutputsHidden.working {p : ℝ} (h : OutputsHidden P p distinct m c T) (rounds : RoundsTo P P' m c) {Q : D → F2}
    (rate : noiseRate Q = p) : NoAdvice.OutputsHidden P' Q distinct m (2 * c + 4) fun u => T (2 ^ u) := fun A => by
  obtain ⟨B, time, eq⟩ := exists_distinguisher (X := fun n => Outputs n (m n) k) A T
  filter_upwards [(tendsto_add_atTop_nat k).eventually (h B time), eventually_room k c] with u fails room
  obtain ⟨δ, small, near⟩ := rounds (u + k)
  have real := (abs_le.1 (success_near (distinct := distinct) near (A.run (u + k, T (2 ^ (u + k))))
    fun w _ => w = [true])).1
  have null := (abs_le.1 (success_near (distinct := distinct) (P' := fun _ => Q) (fun _ => .refl _)
    (A.run (u + k, T (2 ^ (u + k)))) fun w _ => w = [true])).2
  simp only [plantedLocal, Law.ex_bind, Law.ex_map, Law.ex_const, law_eq_bernoulliBit, rate] at null
  replace fails := (abs_le.1 fails).2
  simp only [Law.pr_bind, eq, Law.ex_map, Law.ex_prod, bernoulliBits, Law.iid] at fails
  linarith [one_div_two_pow_le (Nat.mul_le_mul_left (2 * c + 4) (u.le_add_right k)),
    show (0 : ℝ) < 1 / 2 ^ ((2 * c + 4) * u) by positivity]

/-- Real noise rates can be rounded down finely enough. -/
theorem exists_roundsTo (f : Str k → F2) {η : ℕ → ℝ} (range : ∀ n, η n ∈ Set.Icc 0 1) (m : ℕ → ℕ) (c : ℕ) :
    ∃ (N : ℕ → ℕ) (ν : ∀ u, Fin (N u + 1) → F2), (∀ u, noiseRate (ν u) ≤ η (2 ^ u)) ∧
      RoundsTo (fun n => flipped f (η n)) (fun u => withNoise f (ν u)) m c := by
  choose ν below near using fun u => exists_rounding (range (2 ^ u)) (m (2 ^ u) * 2 ^ ((2 * c + 4) * u))
  refine ⟨_, ν, below, fun u => ⟨_, ?_, fun z => (near u).map (f z + ·)⟩⟩
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simp

/-! ## One-wayness -/

variable {f : Str k → F2}

/-- Finding the key finds a preimage. -/
theorem HardToInvert.keyHidden (h : HardToInvert f distinct m c T) : KeyHidden (fun _ => flipped f 0) distinct m c T :=
  fun A time => (h A time).mono fun u fails => le_trans (by
    have noiseless (z) : flipped f 0 z = .pure (f z) := Law.ext' fun φ => by simp [flipped, ex_bernoulliBit]
    simp only [plantedLocal, noiseless, Law.pi_pure]
    refine Law.ex_mono _ fun G => Law.ex_mono (unif _) fun x => Law.pr_mono (A _ _) ?_
    rintro _ (rfl | ⟨symmetric, rfl⟩)
    · rfl
    · exact funext fun i => by_contra fun ne => by
        simpa [noiseless, Law.pr, show f ((fun j => x (G i j)) + 1) ≠ f fun j => x (G i j) from ne] using
          congrArg (·.pr (· = f fun j => x (G i j))) (symmetric fun j => x (G i j))) fails

/-- A constant predicate is not one-way, since every string is a preimage. -/
theorem HardToInvert.varies (h : HardToInvert f distinct m c T) : ∃ z z', f z ≠ f z' := by
  by_contra! constant
  have time : RunsIn T fun n (_ : Tuples n (m n) k × Str (m n)) => law fun _ : Str (T n) => (0 : Str n) :=
    ⟨fun _ _ => 0, efficient_iff.2 (.lam (.fin Pke.Unif.ptree_ext) (.const 0)), fun _ _ => rfl⟩
  obtain ⟨u, fails⟩ := (h _ time).exists
  have always (G : Tuples (2 ^ u) (m (2 ^ u)) k) (x' x) : (localFunction f G x' = localFunction f G x) = True :=
    eq_true (funext fun _ => constant ..)
  simp only [always, Law.pr, ite_true, Law.ex_const] at fails
  linarith [show (0 : ℝ) < 1 / ((2 ^ u : ℕ) : ℝ) ^ c by positivity]

end NoAdvice.Paper
