import CollisionMemory.Reaction
import CollisionMemory.Loss
import CollisionMemory.ManyCollisions.FewQueries
import CollisionMemory.ManyCollisions.Segments

/-!
# Finding many collisions (Theorem 7.2)

As long as the `k` collisions would fit in the memory, the bound on `G_k` makes the probability of finding them fall
exponentially in `k`. That is small enough to absorb a guess of the memory, so a longer output can be cut into pieces.
-/

noncomputable section
namespace CollisionMemory
open Finset Shared.Quantum Filter

section Programs
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {k : ℕ} {q : ℝ}

omit [DecidableEq X] in
theorem manyCollisionsProb_le {A : Algorithm X Y (Finset (X × X))}
    (h : ∀ P ∈ Law.support A, (unif (X → Y)).ex (fun f => Program.prob P f (AreCollisions k f)) ≤ q) :
    manyCollisionsProb k A ≤ q :=
  (Law.ex_comm _ _ _).trans_le (Law.ex_le_const_support A h)

variable (X Y) in
/-- No algorithm with `t` queries and a memory of dimension `D` finds `k` disjoint collisions with probability above `q`. -/
def FindsAtMost (t D k : ℕ) (q : ℝ) : Prop :=
  ∀ (E : Type) [Fintype E] (G : (X → Y) → Ket E) (out : E → Finset (X × X)), QueryState t D G →
    (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => AreCollisions k f (out e)) ≤ q

omit [DecidableEq X] in
theorem FindsAtMost.program {t D : ℕ} (h : FindsAtMost X Y t D k q) (P : Program X Y (Finset (X × X))) (queries : P.queries ≤ t)
    (space : Fintype.card P.Memory ≤ D) : (unif (X → Y)).ex (fun f => P.prob f (AreCollisions k f)) ≤ q := by
  obtain ⟨E, _, G, out, state, prob⟩ := P.exists_queryState
  simp only [prob]
  exact h E G out (state.mono queries space)

/-- An algorithm with write-only output, cut into `u + 1` segments of `t` queries. -/
theorem FindsAtMost.writeOnly {t s S u : ℕ} (h : FindsAtMost X Y t (2 ^ S) s q) (nonneg : 0 ≤ q)
    {A : Algorithm X Y (Finset (X × X))} (writeOnly : A.WriteOnly) (within : A.Within ((u + 1) * t) S) (many : (u + 1) * s ≤ k) :
    manyCollisionsProb k A ≤ (u + 1) * (2 ^ S * q) := by
  classical
  refine manyCollisionsProb_le fun P mem => ?_
  obtain ⟨pairs, measurement⟩ := writeOnly P mem
  refine le_trans (Law.ex_mono _ fun f => ?_) ((P.printed_le (fun i => if lt : i < P.queries + 1 then pairs ⟨i, lt⟩ else fun _ => ∅)
    (fun E _ G out state => h E G out (state.mono le_rfl (within.2 P mem))) u P.queries (within.1 P mem)).trans ?_)
  · have prob : P.prob f (AreCollisions k f) =
        outcomeProb (P.state P.queries f) fun z => AreCollisions k f (univ.biUnion fun t => pairs t (z.2 t)) := by
      simp only [Program.prob, measurement, ← normSq_projection_mulVec (isProjection_proj _), ← outcomeProb_eq_normSq]
      exact (outcomeProb_comp _ _ _).symm
    rw [prob]
    refine outcomeProb_mono _ fun z ⟨all, position, inj, printed⟩ => ?_
    simp only [Computation.printed, Fin.is_lt, dite_true, Fin.eta]
    exact ⟨all, _, inj.comp ((Fin.castLE_injective many).prodMap Function.injective_id), fun _ => printed _⟩
  · have space : (Fintype.card P.Memory : ℝ) ≤ 2 ^ S := by exact_mod_cast within.2 P mem
    calc _ ≤ 2 ^ S * q + u * (2 ^ S * q) :=
          add_le_add (le_mul_of_one_le_left nonneg (one_le_pow₀ one_le_two)) (by gcongr)
      _ = _ := by ring

/-- **Steps 3 and 4.** Suppose that Theorem 7.2(a) holds with the loss `z`. Then success above `q` needs `64 s T² z > q k² N`. -/
theorem manyCollisionsProb_le_of_loss {N T s : ℕ} {z : ℝ} (z_ge : 1 ≤ z) (q_le : q ≤ 1) (k_pos : 1 ≤ k) (s_pos : 1 ≤ s)
    (N_pos : 1 ≤ N) (short : ∀ j t, 1 ≤ j → j ≤ s → j ≤ t → t ≤ N → FindsAtMost X Y t (2 ^ s) j ((s * t ^ 2 * z / (j ^ 2 * N)) ^ j))
    {A : Algorithm X Y (Finset (X × X))} (within : A.Within T s) (writeOnly : s < k → A.WriteOnly) (enough : k ≤ T)
    (union : k ≤ q * 2 ^ s) (few : 64 * (s * T ^ 2 * z) ≤ q * (k ^ 2 * N)) : manyCollisionsProb k A ≤ q := by
  have k_ge : (1 : ℝ) ≤ k := by exact_mod_cast k_pos
  have s_ge : (1 : ℝ) ≤ s := by exact_mod_cast s_pos
  have N_ge : (1 : ℝ) ≤ N := by exact_mod_cast N_pos
  have z_pos : 0 < z := by linarith
  -- Theorem 7.2(a), for a run whose bound is below 1.
  have apply {j t : ℕ} {r : ℝ} (j_pos : 1 ≤ j) (js : j ≤ s) (jt : j ≤ t) (r_le : r ≤ 1) (base : s * t ^ 2 * z ≤ r * (j ^ 2 * N)) :
      FindsAtMost X Y t (2 ^ s) j (r ^ j) := fun E _ G out state => by
    have small : s * t ^ 2 ≤ j ^ 2 * N := by
      exact_mod_cast (le_mul_of_one_le_right (by positivity) z_ge).trans (base.trans (mul_le_of_le_one_left (by positivity) r_le))
    have tN : t ≤ N := Nat.le_of_mul_le_mul_left (c := s * t)
      (by rw [mul_assoc, ← sq]; exact small.trans (Nat.mul_le_mul_right _ (sq j ▸ Nat.mul_le_mul js jt)))
      (Nat.mul_pos s_pos (by omega))
    have j_real : (0 : ℝ) < j := by exact_mod_cast j_pos
    exact (short j t j_pos js jt tN E G out state).trans
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (mul_pos (by positivity) (by linarith))).2 base) j)
  have total : (0 : ℝ) ≤ s * T ^ 2 * z := by positivity
  have q_pos : 0 < q := pos_of_mul_pos_left (by linarith : 0 < q * 2 ^ s) (by positivity)
  rcases le_or_gt k s with fits | long
  · refine le_trans (manyCollisionsProb_le fun P mem =>
      (apply k_pos fits enough q_le (by linarith)).program P (within.1 P mem) (within.2 P mem)) ?_
    exact pow_le_of_le_one q_pos.le q_le (by omega)
  · -- Cut the run into `k / s` segments, each of which has to find `s` collisions.
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.div_pos long.le s_pos).ne'
    have many : (u + 1) * s ≤ k := hu ▸ Nat.div_mul_le_self k s
    have k_lt : k < s * (u + 1 + 1) := hu ▸ Nat.lt_mul_div_succ k s_pos
    obtain ⟨t, covers, tight⟩ : ∃ t, T ≤ (u + 1) * t ∧ (u + 1) * t ≤ T + (u + 1) :=
      ⟨T / (u + 1) + 1, (Nat.lt_mul_div_succ T u.succ_pos).le, Nat.add_le_add_right (Nat.mul_div_le T _) _⟩
    have u_le : u + 1 ≤ k := (Nat.le_mul_of_pos_right _ s_pos).trans many
    have length : (t * k : ℝ) ≤ 4 * s * T := by
      have : t * k ≤ 4 * s * T :=
        calc t * k ≤ t * (s * (2 * (u + 1))) := Nat.mul_le_mul_left _ (k_lt.le.trans (Nat.mul_le_mul_left _ (by omega)))
          _ = 2 * s * ((u + 1) * t) := by ring
          _ ≤ 2 * s * (2 * T) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      exact_mod_cast this
    have base : s * t ^ 2 * z ≤ 1 / 4 * (s ^ 2 * N : ℝ) := le_of_mul_le_mul_right (a := (k : ℝ) ^ 2)
      (calc _ = s * z * (t * k : ℝ) ^ 2 := by ring
        _ ≤ s * z * (4 * s * T : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) length 2) (by positivity)
        _ = s ^ 2 / 4 * (64 * (s * T ^ 2 * z)) := by ring
        _ ≤ s ^ 2 / 4 * (k ^ 2 * N : ℝ) :=
          mul_le_mul_of_nonneg_left (few.trans (mul_le_of_le_one_left (by positivity) q_le)) (by positivity)
        _ = _ := by ring) (pow_pos (by linarith) 2)
    refine ((apply s_pos le_rfl (Nat.le_of_mul_le_mul_left (many.trans (enough.trans covers)) u.succ_pos) (by norm_num)
      base).writeOnly (by positivity) (writeOnly long) ⟨fun P mem => (within.1 P mem).trans covers, within.2⟩ many).trans ?_
    have segments : (u + 1 : ℝ) ≤ q * 2 ^ s := le_trans (by exact_mod_cast u_le) union
    refine (mul_le_mul_of_nonneg_right segments (by positivity)).trans_eq ?_
    rw [mul_assoc, ← mul_pow, ← mul_pow]
    norm_num

end Programs

/-- **Theorem 7.2(a).** -/
theorem many_collisions_bound : ManyCollisionsBound := by
  intro M N T S h ℓ k _ p pos le A fits
  refine manyCollisionsProb_le fun P mem => ?_
  obtain ⟨E, _, G, out, state, prob⟩ := P.exists_queryState
  simp only [prob]
  exact FinalState.collisions_le ⟨_, fun lt => fits.2 lt P mem, state.mono (fits.1 P mem) le_rfl⟩ p (Fintype.card_fin M).le
    (Fintype.card_fin N).le pos le out |>.trans_eq (by rw [Fintype.card_fin])

/-- **Theorem 7.2(b).** -/
theorem many_collisions_tradeoff : ManyCollisionsTradeoff := by
  intro p p_pos ε ε_pos
  obtain ⟨q, q_pos, q_le, q_lt⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q < p :=
    ⟨min 1 (p / 2), lt_min one_pos (half_pos p_pos), min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self p_pos)⟩
  obtain ⟨η, η_pos, rfl⟩ : ∃ η : ℝ, 0 < η ∧ ε = η * (3 : ℕ) := ⟨ε / 3, by linarith, by push_cast; ring⟩
  obtain ⟨δ, δ_pos, loss⟩ := exists_small_loss 1 η_pos
  have large (C a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ a := by growth
  refine ⟨min δ η, lt_min δ_pos η_pos, ?_⟩
  filter_upwards [loss, large (1024 / q) η η_pos, large (64 / q) (1 / 2) (by norm_num), eventually_ge_atTop 2]
    with N loss z_large root_large N_two _ M log_le k k_pos T _ S S_pos A within writeOnly success
  have N_ge : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have log_δ := log_le.trans (Real.rpow_le_rpow_of_exponent_le N_ge (min_le_left δ η))
  have log_η := log_le.trans (Real.rpow_le_rpow_of_exponent_le N_ge (min_le_right δ η))
  have z_ge := Real.one_le_rpow N_ge η_pos.le
  rw [Real.rpow_sub (by linarith), Real.rpow_one, Real.rpow_mul (by linarith), Real.rpow_natCast]
  generalize (N : ℝ) ^ η = z at loss z_large log_η z_ge ⊢
  rw [div_le_iff₀' q_pos] at z_large root_large
  have z_pos : 0 < z := by linarith
  refine le_of_not_gt fun few => not_le.2 (q_lt.trans_le success) ?_
  -- There must be room for the collisions.
  rcases lt_or_ge M (2 * k) with no_room | room
  · refine manyCollisionsProb_le fun P _ => Law.ex_le_const _ fun f => le_trans (le_of_eq (sum_eq_zero fun o _ => ?_)) q_pos.le
    refine ite_eq_right fun ⟨_, position, inj, _⟩ => ?_
    have := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  -- Step 1: each collision needs a query.
  rcases le_or_gt (2 * T) k with guess | enough
  · rw [← Real.sqrt_eq_rpow, ← div_le_iff₀ (Real.sqrt_pos.2 (by linarith))] at root_large
    refine manyCollisionsProb_le fun P mem => FindsAtMost.program (fun E _ G out state => ?_) P (within.1 P mem) le_rfl
    refine (Reaction.success_le_of_few_queries state guess out).trans ?_
    rw [Fintype.card_fin]
    exact (pow_le_of_le_one (by positivity) (root_large.trans q_le) (by omega)).trans root_large
  -- Step 2: enlarge the memory, so that `2⁻ˢ` can pay for a union bound over the segments.
  obtain ⟨s, S_le, s_ge, s_le⟩ : ∃ s : ℕ, S ≤ s ∧ 2 * ⌈z⌉₊ ≤ s ∧ s ≤ 4 * z * S := by
    refine ⟨2 * ⌈z⌉₊ * S, Nat.le_mul_of_pos_left _ (by positivity), Nat.le_mul_of_pos_right _ S_pos, ?_⟩
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one z_pos.le]) (Nat.cast_nonneg S)
  refine manyCollisionsProb_le_of_loss (N := N) (T := 2 * T) (s := s) z_ge q_le k_pos (by omega) (by omega)
    (fun j t j_pos js jt tN E _ G out state => ?_) ⟨fun P mem => (within.1 P mem).trans (by omega),
      fun P mem => (within.2 P mem).trans (Nat.pow_le_pow_right two_pos S_le)⟩ (fun _ => writeOnly (by omega)) enough.le ?_ ?_
  · obtain ⟨h, ℓ, parameters, W_le⟩ := loss M N t (min s t) (by omega) N_two (by omega) (by omega) log_δ (by simp) (by simpa)
    refine (FinalState.collisions_le ⟨_, fun _ => Nat.pow_le_pow_right two_pos (by omega), state⟩ parameters
      (Fintype.card_fin M).le (Fintype.card_fin N).le j_pos (by omega) out).trans ?_
    have W_le : W t (min s t) h ℓ ≤ s * t ^ 2 * z := W_le.trans (by gcongr; exact min_le_left s t)
    rw [Fintype.card_fin]
    exact pow_le_pow_left₀ (div_nonneg (W_nonneg ..) (by positivity)) (div_le_div_of_nonneg_right W_le (by positivity)) j
  · have M_le : (M : ℝ) ≤ 2 ^ ⌈z⌉₊ := by
      simpa using (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 (by omega))).1 (log_η.trans (Nat.le_ceil z))
    have z_le : z ≤ 2 ^ ⌈z⌉₊ := (Nat.le_ceil z).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    calc (k : ℝ) ≤ 1 * M := by rw [one_mul]; exact_mod_cast (by omega : k ≤ M)
      _ ≤ q * 2 ^ ⌈z⌉₊ * 2 ^ ⌈z⌉₊ :=
        mul_le_mul (by linarith [mul_le_mul_of_nonneg_left z_le q_pos.le]) M_le (Nat.cast_nonneg M) (by positivity)
      _ ≤ q * 2 ^ s := by
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) q_pos.le
  · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at few
    push_cast
    calc _ ≤ 64 * (4 * z * S * (2 * T) ^ 2 * z) := by gcongr
      _ = 1024 * (T ^ 2 * S * z ^ 2) := by ring
      _ ≤ q * z * (T ^ 2 * S * z ^ 2) := mul_le_mul_of_nonneg_right z_large (by positivity)
      _ = q * (T ^ 2 * S * z ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left few.le q_pos.le

end CollisionMemory
