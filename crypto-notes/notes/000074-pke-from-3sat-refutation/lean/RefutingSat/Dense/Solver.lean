import RefutingSat.Dense.Locks

/-!
# From a solver to a refutation (Proposition 10.2)

Make locks from the system, and let the solver find their key. If the system is solvable, then with noticeable probability
it finds an assignment that satisfies most equations. If there is no such assignment, it comes back with nothing.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Filter

/-- A small circuit tells good assignments from bad ones. -/
theorem Explicit.exists_check {X I : Type} [Bits X] [Faithful X] [Fintype I] {n N d : ℕ} [NeZero n]
    {H : X → System (Fin n) I} (explicit : Explicit N d H) {N' : ℕ} (room : 2 * N + 8 ≤ N') :
    ∃ check : X × Str n → Prop, Easy N' (d + 3 + 6) check ∧
      ∀ Φ z, ((H Φ).error z ≤ 1 / 8 → check (Φ, z)) ∧ (check (Φ, z) → (H Φ).error z < 1 / 4) := by
  have value (a : Fin n) : Easy N' d fun p : X × Str n => p.2 a := .bit ((IsProj.apply a).comp IsProj.id.snd)
  have sampled : Sampled (Easy N' (d + 3)) fun p : X × Str n =>
      (unif (Fin n)).bind fun a => ((H p.1).equation a).map fun e => p.2 a + p.2 e.1 + p.2 e.2.1 = e.2.2 :=
    .coins _ fun a _ => ((explicit.equation a).comp (R := Easy N' (d + 2)) Prod.fst fun _ h =>
      (h.of_le (budget_mono (by omega) (by omega))).comp_proj IsProj.id.fst).map
        (g := fun (p : X × Str n) (e : Fin n × Fin n × F2) => p.2 a + p.2 e.1 + p.2 e.2.1 = e.2.2) fun _ h =>
          h.bind (g := fun (e : Fin n × Fin n × F2) (p : X × Str n) => p.2 a + p.2 e.1 + p.2 e.2.1 = e.2.2) fun e =>
            (value a).map₃ (value e.1) (value e.2.1) (· + · + · = e.2.2)
  obtain ⟨check, easy, separates⟩ := sampled.exists_separator (by
    have := explicit.short
    have := explicit.few_variables
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
    omega) (by omega) (3 / 4)
  refine ⟨check, easy, fun Φ z => ?_⟩
  have gap : (1 : ℝ) / N' ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 8 ≤ N'))
  have both := separates (Φ, z)
  simp only [Law.pr_bind, Law.pr_map, id] at both
  simp only [System.error, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const]
  exact ⟨fun _ => both.1 (by linarith), fun h => by linarith [both.2 h]⟩

/-- **If solvable systems are hard to recognize, then the hint problem is hard.** -/
theorem hintIsHard_of_hardToTell (s d : ℕ) : ∃ C d' : ℕ, ∀ᶠ Λ : ℕ in atTop,
    ∀ {X I : Type} [Bits X] [Faithful X] [Fintype I] {n N u L : ℕ} [NeZero n] {H : X → System (Fin n) I},
      Explicit N d H → Λ ≤ N → n ≤ Λ ^ s → budget N d' ≤ 2 ^ u → C * (L + 1 + u) ≤ Λ →
      HardToTell Λ (budget (2 ^ (L + 1 + u)) d') H → HintIsHard u L := by
  classical
  obtain ⟨C, e, locks⟩ := exists_locks s d
  obtain ⟨f, finder⟩ := exists_finder e
  refine ⟨C * (C + 2), d + e + f + 10 + 6, ?_⟩
  filter_upwards [locks, eventually_gt_atTop 0] with Λ locks pos X I _ _ _ n N u L _ H explicit le few room short hard
  by_contra solved
  obtain ⟨Text, _, unlock, locks, cheap, sampled, works⟩ := locks explicit le few (L + 2 * u + 2 + C)
    (le_trans (by rw [mul_assoc]; gcongr; nlinarith [Nat.zero_le (C * L), Nat.zero_le (C * u)]) short)
  have large : (N + 2) ^ 4 ≤ 2 ^ (L + 1 + u) := (pow_le_budget N 0).trans <|
    (budget_mono le_rfl (Nat.zero_le _)).trans (room.trans (Nat.pow_le_pow_right two_pos (by omega)))
  replace large : 2 * N ^ 2 + 2 * N + 8 ≤ 2 ^ (L + 1 + u) :=
    le_trans (by nlinarith [Nat.zero_le (N ^ 4), Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) large
  obtain ⟨check, easy_check, checks⟩ := explicit.exists_check (N' := 2 ^ (L + 1 + u)) (by omega)
  -- For each choice of locks, the solver gives a circuit that finds their key.
  choose! find easy finds using fun lock mem => finder lock unlock solved explicit.short explicit.few_variables
    ((budget_mono le_rfl (by omega)).trans room) cheap (sampled lock mem)
  have attempt : Sampled (Easy (2 ^ (L + 1 + u)) (d + e + f + 10)) fun Φ =>
      locks.map fun lock => check (Φ, (find lock · Φ)) :=
    .coins locks (k := fun lock Φ => .pure (check (Φ, (find lock · Φ)))) fun lock mem => .pure <|
      easy_check.mono.comp_bitwise (.pair (.proj .id) (.pi fun p => (easy lock mem p).bitwise.mono))
  obtain ⟨A, easy_A, separates⟩ := attempt.exists_separator (explicit.short.trans (by omega)) (by omega) 0
  obtain ⟨Φ, accepted, far⟩ := hard (fun Φ => truth (A Φ)) (easy_A.decide id) fun Φ solvable => by
    refine truth_eq_one.2 ((separates Φ).1 (le_trans ?_ ((works Φ solvable).trans (locks.pr_mono_support ?_))))
    · rw [zero_add, div_div]
      have := Nat.pow_le_pow_left le 2
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : Λ ^ 2 * 2 ≤ 2 ^ (L + 1 + u)))
    · rintro lock mem ⟨z, solves, key⟩
      have tight : (C : ℝ) / 2 ^ (L + 2 * u + 2 + C) ≤ 1 / 2 ^ (L + 2 * u + 2) := by
        rw [pow_add _ _ C, mul_comm, ← div_div]
        gcongr
        exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.lt_two_pow_self.le)
      have found : (find lock · Φ) = z := funext fun p => finds lock mem p Φ z (key.mono tight)
      exact (checks Φ _).1 (found ▸ solves)
  obtain ⟨lock, passes⟩ := locks.exists_of_pr_pos ((separates Φ).2 (truth_eq_one.1 accepted))
  exact (far _).not_ge ((checks Φ _).2 passes).le

end RefutingSat.Dense
