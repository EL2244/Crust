import AnyHardCode.Codes.RandomCopy
import AnyHardCode.LargeField.Babai
import AnyHardCode.LargeField.Sampled.Coordinate
import AnyHardCode.LargeField.Sampled.Estimates
import AnyHardCode.LargeField.Sampled.Trials

/-! # Sampled codes: Corollary 6.2(b)

Alice samples many codes, the parties run the protocol of each, and they add the keys. If Eve breaks the sum, then there is a
place in the tuple at which nearly every code has a fair share of completions on which she does well. Each of these gives an
eavesdropper on the protocol of that code, and so a solver.

The paper estimates her advantage on many completions and keeps the best. We simply run the solver on all of them, which stays
within the same bound. -/

noncomputable section
namespace AnyHardCode.Sampled
open Complexity Cryptography LargeField Filter Shared

variable {P : (Σ s : Shape, s.Code) → BitAgreement}

/-- If Eve has advantage `3 ε` on the sum, then for some place `k` and all but a fraction `β` of the codes, a trial succeeds
with probability `2 ε / 3 R`. -/
theorem exists_place {M : ∀ i : Challenge, Solver i.1.Code} {D : Law (Σ s : Shape, s.Code)} {E : Eve} {R L N : ℕ} {ε β : ℝ}
    (pos : 0 < ε) (miss : (1 - β) ^ R < ε)
    (advantage : 3 * ε ≤ (D.iid (Fin R)).ex fun ω => advantageGiven ω (fun j => P (ω j)) L E)
    (solves : ∀ c ∈ D.support, ∀ E : Eve, ε ≤ E.advantage (P c) →
      ∀ iso, Solves c.2 fun x' => (M ⟨c.1, c.2, x', ⟨N⟩⟩).run E iso N) :
    ∃ k : Fin R, (D.pr fun c => ¬(c ∈ D.support ∧ ∀ iso x', (∃ h, Unmasks c.2 x' h) →
      ε / R * (2 / 3) ≤ (D.iid (Fin R)).ex fun ω => (trial P M E iso L N k c.2 x' ω).pr (Unmasks c.2 x'))) < β := by
  let Good (ω : Fin R → Σ s : Shape, s.Code) : Prop := ε < advantageGiven ω (fun j => P (ω j)) L E
  have likely := (D.iid (Fin R)).ex_le_add_pr (bad := Good) pos.le (fun ω => advantageGiven_le ω (fun j => P (ω j)) L E)
    fun _ => not_lt.1
  have share : R * (ε / R) ≤ ε := by grw [mul_div_left_comm, div_self_le_one, mul_one]
  obtain ⟨k, few⟩ := exists_coordinate D Good (ε := ε / R) (β := β) (by positivity) (by linarith)
  refine ⟨k, few.trans_le' (D.pr_mono_support fun c mem bad => not_le.1 fun often => bad ⟨mem, fun iso x' copy => ?_⟩)⟩
  grw [often, Law.pr_eq, ← Law.ex_mul_const]
  gcongr with ω
  split_ifs with good
  · have same := advantage_among (Function.update ω k c) (fun j => P (Function.update ω k c j)) L k E
    rw [Function.update_self] at same
    exact (one_mul _).trans_le (solves c mem _ ((le_of_lt good).trans same.ge) iso x' copy)
  · exact (zero_mul _).trans_le (Law.pr_nonneg ..)

/-- Codes are not weakly hard if nearly all of them are good, and circuits rarely fail on the good ones. -/
theorem not_weaklyHard {D : Law (Σ s : Shape, s.Code)} {T : ℕ} {δ : ℝ} {Good : (Σ s : Shape, s.Code) → Prop}
    (most : (D.pr fun c => ¬Good c) < δ / 2)
    (circuits : ∀ s x₀, Good ⟨s, x₀⟩ → ∃ f : s.Code × s.Code → Law s.Code, HasRandomCirc f T ∧
      ∀ x x', Good ⟨s, x⟩ → (∃ h, Unmasks x x' h) → ((f (x, x')).pr fun h => ¬Unmasks x x' h) ≤ δ / 2) :
    ¬WeaklyHard D T δ := fun hard => by
  choose f circuit fails using fun s => (em (∃ x, Good ⟨s, x⟩)).elim (fun h => circuits s _ h.choose_spec) fun none =>
    ⟨_, .pure IsProj.id.fst.hasCirc, fun x _ good => (none ⟨x, good⟩).elim⟩
  have := (hard f circuit).trans <| D.ex_le_add_pr (bad := fun c => ¬Good c) ((D.pr_nonneg _).trans most.le)
    (fun c => Law.ex_le_const _ fun _ => Law.pr_le_one ..) fun c good =>
      Law.ex_le_const_support _ fun x' copy => fails c.1 c.2 x' (not_not.1 good) (exists_unmasks_of_mem_randomCopy copy)
  linarith

variable (hP : IsUniform P) (reduction : Statements.MachineReduction P)
include hP reduction

/-- An eavesdropper of size `S` and advantage `3 / 4u` on the sum gives circuits of size `S poly(n) u³` plus a quasi-polynomial
that unmask nearly all the sampled codes. -/
theorem lt_of_weaklyHard (babai : Babai) {D : ℕ → Law (Σ s : Shape, s.Code)} (hD : PSample enc D) {R L : ℕ → ℕ}
    (hR : PTime enc R) (hL : PTime enc L) (b : ℕ) :
    ∃ q G : ℕ → ℕ, PolyBounded q ∧ QuasiPolyBounded G ∧ ∀ (n u S T : ℕ) (E : Eve), 1 ≤ n → 1 ≤ u → u ≤ 2 ^ n → 1 ≤ S →
      E.HasSize S → (1 - 1 / n ^ b / 2 : ℝ) ^ R n < 1 / (4 * u) →
      3 * (1 / (4 * u : ℝ)) ≤ (((D n).iid (Fin (R n))).ex fun ω => advantageGiven ω (fun j => P (ω j)) (L n) E) →
      WeaklyHard (D n) T (1 / n ^ b) → T < S * q n * u ^ 3 + G n := by
  obtain ⟨C, M, uniform, few, solves⟩ := reduction
  obtain ⟨G, hG, graphs⟩ := babai.exists_bound
  -- The sampler writes its primes in unary, so they are at most a polynomial `B n`.
  obtain ⟨B, hB, short⟩ := exists_short_outcomes (e := enc) (X := fun _ => Unit) (fun n _ => (D n).map fun c => c.1.p)
    (by polytime) (.const Unit)
  have primes {n c} (mem : c ∈ (D n).support) : c.1.p ≤ B n := by
    have := short n () _ (Law.mem_support_map.2 ⟨c, mem, rfl⟩)
    rw [codeLength_eq, size_enc_nat] at this
    omega
  -- The circuits make about `12 R n^b u` trials, with `16 B^C u²` steps in each.
  obtain ⟨q, hq, circuits⟩ :=
    exists_circuits hP uniform few (N₀ := fun n => 16 * B n ^ C * (2 ^ n) ^ 2) hD hB hL (by polytime) hR
  have := polyBounded_of_pbound hR.pbound
  have polyB := polyBounded_of_pbound hB.pbound
  refine ⟨fun n => (12 * R n * n ^ b + 1) * (16 * B n ^ C + 2) * (q n + 1) + (12 * R n * n ^ b + 1) ^ 2 + 1, _, by fun_prop,
    (hG.comp polyB.quasiPolyBounded).pow (.const 2), fun n u S T E hn hu tiny hS eve miss advantage hard =>
      (size_lt _ _ _ _ hu hS).trans_le' (not_lt.1 fun fits => ?_)⟩
  obtain ⟨k, most⟩ := exists_place (M := M) (N := 16 * B n ^ C * u ^ 2) (by positivity) miss advantage fun c mem E wins iso =>
    solves c.1 c.2 E _ (by positivity) wins iso _ (by grw [primes mem]; push_cast; exact le_of_eq (by field))
  refine not_weaklyHard most (fun s _ ⟨mem, _⟩ => ?_) hard
  obtain ⟨iso, f, circuit, fails⟩ := circuits n s k E (16 * B n ^ C * u ^ 2) S _ (12 * R n * n ^ b * u) (primes mem)
    (by gcongr) eve (graphs s _ (primes mem) _ le_rfl)
  refine ⟨f, circuit.mono fits.le, fun x x' ⟨_, often⟩ copy => ?_⟩
  have places := k.pos
  specialize often iso x' copy
  grw [fails, Real.one_sub_pow_le_inv (often.trans' (by positivity)) (Law.ex_le_const _ fun _ => Law.pr_le_one ..)]
  calc _ ≤ (0 + (12 * R n * n ^ b * u : ℕ) * (1 / (4 * u) / R n * (2 / 3)) : ℝ)⁻¹ := by gcongr (?_ + ?_ * ?_)⁻¹ <;> simp
    _ = _ := by push_cast; field

/-- **Corollary 6.2(b),** from the protocol and the solver of Theorem 6.1. -/
theorem sampledCodes_of_reduction (error : ∀ x, (P x).error ≤ 1 / 2 ^ x.1.n) : Statements.SampledCodes := by
  intro D b hD lengths
  rw [samplable_iff] at hD
  have hR : PTime enc fun n : ℕ => 2 * n ^ (b + 1) - 1 := by polytime
  obtain ⟨Q, L, uniform, hL, close⟩ := hP.exists_sampled hD hR (t := fun n => n + 2) (by polytime)
  have quarter (n : ℕ) : (1 : ℝ) / 2 ^ (n + 2) = 1 / 2 ^ n / 4 := by ring
  refine ⟨Q, uniform, ?_, fun babai => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n two
    have sum := (error_le_of_close (close n)).trans (add_le_add (pr_fails_combined _ _ _ (ε := 1 / 2 ^ n) fun ω mem k =>
      (error (ω k)).trans_eq (by rw [lengths n two _ (Law.mem_support_pi.1 mem k)])) (quarter n).le)
    rw [Nat.cast_pred (by positivity)] at sum
    push_cast at sum
    rw [div_eq_mul_one_div]
    linarith [show (0 : ℝ) ≤ 1 / 2 ^ n by positivity]
  obtain ⟨q, G, hq, hG, bound⟩ := lt_of_weaklyHard hP reduction babai hD hR hL b
  obtain ⟨c, poly⟩ := (hq.mul (.const 8)).exists_le_pow
  obtain ⟨C, quasi, larger⟩ := (hG.le_two_rpow.and (eventually_ge_atTop c)).exists
  use C
  filter_upwards [eventually_ge_atTop 3, eventually_miss_lt b] with n three miss T hard S η ⟨hS, pos, E, size, wins⟩ visible
  -- We round the advantage down to `1 / u`.
  set u := ⌈1 / η⌉₊
  have hu : 0 < u := by positivity
  have tiny : u ≤ 2 ^ n := Nat.ceil_le.2 ((one_div_le pos (by positivity)).2 (mod_cast visible))
  have upper : u ≤ 2 * (1 / η) := Nat.ceil_le_two_mul (by grw [wins.trans (E.advantage_le _)]; norm_num)
  have lower : 1 / (4 * u : ℝ) ≤ η / 4 := by grw [← show 1 / η ≤ u from Nat.le_ceil _]; exact le_of_eq (by field)
  have advantage : 3 * (1 / (4 * u : ℝ)) ≤ ((D n).iid (Fin (2 * n ^ (b + 1) - 1))).ex fun ω =>
      advantageGiven ω (fun j => P (ω j)) (L n) E := by
    simp only [advantageGiven, Law.ex_sub, Law.ex_const]
    exact le_trans (by linarith [quarter n]) (sub_le_iff_le_add.2 (E.advantage_le_of_close (close n)))
  calc (T : ℝ) < S * q n * u ^ 3 + G n :=
        mod_cast bound n u S T E (by omega) hu tiny hS size (miss.trans_le (by gcongr; exact mod_cast tiny)) advantage hard
    _ ≤ S * q n * (2 * (1 / η)) ^ 3 + G n := by gcongr
    _ = S * (q n * 8 : ℕ) / η ^ 3 + G n := by push_cast; field
    _ ≤ _ := by grw [poly n (by omega), Nat.pow_le_pow_right (by omega) larger, quasi n three, Nat.cast_pow]

end AnyHardCode.Sampled
