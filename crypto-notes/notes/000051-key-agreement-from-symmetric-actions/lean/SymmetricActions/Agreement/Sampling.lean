import SymmetricActions.Agreement.Sampled
import SymmetricActions.Agreement.Yao
import SymmetricActions.Solver.Costs
import Shared.Complexity.Circuit.PPoly

/-! # Removing the common input (Lemma 13.9)

An eavesdropper on the sum of the keys does well on a noticeable fraction of all tuples of samples. By Yao's argument, a few
fixed ways to fill the other positions then make her do well on most single objects. Each of these gives a solver, and we run
them all. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Cryptography

/-- Eve can be run on a simulated view, and her answer corrected, for a polynomial number of further gates. -/
theorem exists_simulation {α : Type} {e : α → Tree} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Bits (X a)]
    [∀ a, Bits (Y a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (Idx (Y a))] {sim : ∀ a, X a → Law (Y a × F2)}
    (h : PSample (ext e X) fun p => sim p.1 p.2) (hX : PSpace e X) (hY : PSpace e Y) :
    ∃ s, PBound e s ∧ ∀ a (Q : QuantumModel) (eve : Y a → Law F2) S, Q.Computes eve S →
      Q.Computes (fun x => (sim a x).bind fun y => (eve y.1).map (· + y.2)) (S + s a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (Z := fun a _ => Y a × F2) (f := sim) h hX.toBounded
  obtain ⟨t, ht, draw⟩ := PTime.hasCirc (e := e) (f := fun a (p : X a × Str (r a)) => g a p.1 p.2)
    hg⟪fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩⟫ (hX.prod (.cube hr)) (hY.prod (.const F2))
  obtain ⟨u, hu, correct⟩ := PTime.hasCirc (e := e) (f := fun a (p : (X a × Y a × F2) × F2) => p.2 + p.1.2.2) (by ptime)
    ((hX.prod (hY.prod (.const F2))).prod (.const F2)) (.const F2)
  refine ⟨fun a => 2000 * (r a + t a + u a + len (X a) + len (Y a) + len F2),
    (PBound.const _).mul (((((hr.pbound.add ht).add hu).add hX.idx.pbound_card).add hY.idx.pbound_card).add (.const _)),
    fun a Q eve S computes => ?_⟩
  refine ((QuantumModel.Computes.of_hasRandomCirc (s := r a + t a) ⟨r a, by omega, _, (draw a).mono (by omega), eq a⟩).bind
    ((computes.comp (IsProj.hasCirc (s := 0) (f := fun p : X a × Y a × F2 => p.2.1) (by fun_prop))).map (correct a))).mono ?_
  simp only [len_prod]
  push_cast
  linarith [(r a).cast_nonneg (α := ℝ), (t a).cast_nonneg (α := ℝ), (u a).cast_nonneg (α := ℝ), (len (X a)).cast_nonneg (α := ℝ),
    (len (Y a)).cast_nonneg (α := ℝ), (len F2).cast_nonneg (α := ℝ)]

/-- Lemma 13.9 at one length. Simulating the other sessions, and checking an answer, take `T` gates each. -/
theorem KeyOrAttack.secure_sampled {A : Action} {n k r q : ℕ} {M : Type} [Bits M] {Q : QuantumModel} {P : Parties (A.Object n) M}
    {μ : Law (A.Object n)} {draw : Str r → Fin k → A.Object n × Str P.coins} {B S T ε : ℝ} (h : KeyOrAttack Q P B)
    (fair : law draw = (μ.prod (unif _)).iid (Fin k))
    (simulate : ∀ (eve : (P.sampled draw).Eavesdropper) i xs, Q.Computes eve S → Q.Computes (P.single eve i xs) (S + T))
    (combine : ∀ N Z (solvers : Fin N → Solver A n), (∀ j, Q.Computes (solvers j) Z) →
      ∃ best, Q.Computes best (N * (Z + T) + T) ∧ ∀ x x' j, success (solvers j) x x' ≤ success best x x')
    (hk : k = 2 * q * (n + 2)) (hq : 0 < q ∧ 4 * q ≤ 2 ^ n) (hB : 1 ≤ B) (hS : 1 ≤ S) (hT : 0 ≤ T) (hε : 1 / 2 ^ n ≤ ε / 2 ∧ ε ≤ 1)
    (oneWay : WeaklyOneWay Q μ ((8 * k * (n + 2) + 1) * (4 + 6 * T) * (B * S / ε ^ 3)) (1 / q)) :
    (P.sampled draw).Secure Q () S ε := fun eve computes => by
  by_contra! large
  have tiny : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have pos : 0 < ε := by linarith
  have q_pos : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
  have k_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk ▸ Nat.mul_pos (by omega) (by omega)
  obtain ⟨adv, bounded, mean, single⟩ := P.advantage_sampled fair eve
  -- A tuple of samples is weak if Eve keeps half her advantage on it.
  have often : k * (ε / (8 * k)) + (1 - 1 / q / 2) ^ k < (μ.iid (Fin k)).pr (ε / 2 ≤ adv ·) := by
    have weak := (μ.iid (Fin k)).ex_le_add_pr (bad := (ε / 2 ≤ adv ·)) (c := ε / 2) (by linarith) bounded fun _ h => (not_le.1 h).le
    have none := one_sub_pow_le (x := 1 / q / 2) (k := k) (n := n) (by linarith [div_le_self zero_le_one q_pos])
      (le_of_eq (by rw [hk]; push_cast; field_simp))
    linarith [show k * (ε / (8 * k)) = ε / 8 by field_simp]
  have small : ε / (8 * k) ≤ 1 := (div_le_self pos.le (by linarith)).trans hε.2
  obtain ⟨i, others, few⟩ := exists_completions μ _ (by positivity) small often ⌈8 * k * (n + 2) / ε⌉₊
  have missed := one_sub_pow_le (k := ⌈8 * k * (n + 2) / ε⌉₊) (n := n) small
    (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)))
  choose solvers sizes solves using fun j =>
    h.2 _ _ (ε / 2) (show 1 ≤ S + T by linarith) hε.1 (by linarith) (simulate eve i (others j) computes)
  simp only [add_zero] at sizes
  obtain ⟨best, size, better⟩ := combine _ _ solvers sizes
  refine (oneWay best (size.mono ?_)).not_gt ?_
  · have hU : 1 ≤ B * S / ε ^ 2 :=
      (one_le_div (by positivity)).2 ((pow_le_one₀ pos.le hε.2).trans (one_le_mul_of_one_le_of_one_le hB hS))
    have inv : 1 ≤ 1 / ε := (one_le_div pos).2 hε.2
    have base : 0 ≤ 8 * k * (n + 2) / ε := by positivity
    have hB₀ : 0 < B := by linarith
    have hS₀ : 0 < S := by linarith
    have hN := (Nat.ceil_lt_add_one base).le.trans (add_le_add le_rfl inv)
    calc _ ≤ (8 * k * (n + 2) / ε + 1 / ε) * (B * (S + T * S) / (ε / 2) ^ 2 + T * (B * S / ε ^ 2)) +
          T * ((8 * k * (n + 2) / ε + 1 / ε) * (B * S / ε ^ 2)) := by
            gcongr <;> apply le_mul_of_one_le_right hT
            exacts [hS, hU, one_le_mul_of_one_le_of_one_le (by linarith) hU]
      _ = _ := by field_simp; ring
  · have fails := μ.ex_le_add_pr (φ := fun x => 1 - (unif (Perm (Fin n))).ex fun g => success best x (g • x))
      (bad := fun x => ∀ j, ¬ε / 2 ≤ adv (Function.update (others j) i x)) tiny.le
      (fun _ => sub_le_self _ (Law.const_le_ex _ fun _ => Law.pr_nonneg ..)) fun x good => by
        obtain ⟨j, weak⟩ := not_forall.1 good
        exact sub_le_comm.1 (Law.const_le_ex _ fun g => (solves j x (single .. ▸ not_not.1 weak) g).trans (better ..))
    have : (1 : ℝ) / 2 ^ n ≤ 1 / q / 4 := by
      rw [div_div, mul_comm]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq.2)
    rw [Law.ex_sub, Law.ex_const] at fails
    linarith

variable {A : Action} {e : ℕ → Tree} {M : ℕ → Type} [∀ n, Coded (M n)] [∀ n, Bits (M n)] [∀ n, Coded (Idx (M n))]
  {P : ∀ n, Parties (A.Object n) (M n)} {μ : ∀ n, Law (A.Object n)} {q : ℕ → ℕ}

/-- **Lemma 13.9.** The loss `s` is polynomial in the time of the parties. -/
theorem Timed.exists_sampled (h : Timed e P) (hA : A.IsEfficient) (hn : PTime e fun n => n) (hM : PSpace e M) (hμ : PSample e μ)
    (hX : PSpace e A.Object) (hq : PTime e q) :
    ∃ (m s : ℕ → ℕ) (P' : ∀ n, Parties Unit (Str (m n))), PTime e m ∧ PBound e s ∧ Timed e P' ∧
      ∀ n Q B, KeyOrAttack Q (P n) B → ((P' n).on ()).error ≤ s n * (1 / 2 ^ n) ∧
        ∀ S ε : ℝ, 0 < q n ∧ 4 * q n ≤ 2 ^ n → 1 ≤ B → 1 ≤ S → 1 / 2 ^ n ≤ ε / 2 ∧ ε ≤ 1 →
          WeaklyOneWay Q (μ n) (s n * (B * S / ε ^ 3)) (1 / q n) → (P' n).Secure Q () S ε := by
  classical
  obtain ⟨k, hk, samples⟩ : ∃ k : ℕ → ℕ, PTime e k ∧ ∀ n, k n = 2 * q n * (n + 2) := ⟨fun n => 2 * q n * (n + 2), by ptime, fun _ => rfl⟩
  obtain ⟨r, draw, hr, hdraw, fair⟩ := (hμ.prod (.unif (.cube h.coins))).iid (.fin hk)
  have message := PSpace.arrow (.fin hk) (hX.prod (pspace_option hM))
  obtain ⟨m, w, P', hm, hw, timed, same⟩ := (h.sampled hk hr hdraw hX.toBounded).exists_strings .self .size (.const Unit) message
  obtain ⟨t, ht, simulate⟩ := exists_simulation (e := ext e fun n => Fin (k n) × (Fin (k n) → A.Object n))
    (sim := fun p => (P p.1).playOthers p.2.1 p.2.2) (h.playOthers hk)
    ((hX.prod (.arrow (.fin h.messages) hM)).pull _ ptree_ext)
    (((PSpace.const Unit).prod (.arrow (.fin h.messages.succ) message)).pull _ ptree_ext)
  obtain ⟨t', ht', uniform⟩ := ht.exists_forall_le ((Listed.fin hk).bounded.prod (PSpace.arrow (.fin hk) hX).toBounded)
  obtain ⟨u, hu, check⟩ := PTime.hasCirc (e := e)
    (f := fun n (p : (A.Object n × A.Object n) × Perm (Fin n)) => if p.2 • p.1.1 = p.1.2 then (1 : F2) else 0)
    (by ptime [hA.ptime_smul]) ((hX.prod hX).prod (pspace_perm hn)) (.const F2)
  obtain ⟨T, hT, overhead⟩ : ∃ T, PBound e T ∧ ∀ n, T n = t' n + 1000 * (u n + len (A.Object n × A.Object n) + len (Perm (Fin n))) :=
    ⟨_, ht'.add ((PBound.const 1000).mul ((hu.add (hX.prod hX).idx.pbound_card).add (pspace_perm hn).idx.pbound_card)), fun _ => rfl⟩
  refine ⟨m, fun n => (8 * k n * (n + 2) + 1) * (4 + 6 * T n) * (1 + w n) + k n, P', hm, by ptime, timed,
    fun n Q B attack => ⟨?_, fun S ε range hB hS hε oneWay => (same n ()).2 Q S ε ?_⟩⟩
  · rw [(same n ()).1]
    exact ((P n).error_sampled (fair n).symm attack.1).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left ..)) (by positivity))
  have overhead := overhead n
  refine attack.secure_sampled (T := T n) (fair n).symm (fun eve i xs computes => ?_) (fun N Z solvers sizes => ?_) (samples n) range hB
    (le_add_of_le_of_nonneg hS (by positivity)) (by positivity) hε fun solver size => oneWay solver (size.mono ?_)
  · exact (simulate ⟨n, i, xs⟩ Q eve _ computes).mono (add_le_add le_rfl (Nat.cast_le.2 ((uniform _).trans (by dsimp only; omega))))
  · obtain ⟨best, size, better⟩ := Solver.exists_best (good := fun (p : A.Object n × A.Object n) (g : Perm (Fin n)) => g • p.1 = p.2)
      (check n) sizes .univ
    refine ⟨best, size.mono ?_, fun x x' j => better (x, x') j (Finset.mem_univ j)⟩
    rw [Finset.card_univ, Fintype.card_fin]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by norm_cast; omega)) N.cast_nonneg) (by norm_cast; omega)
  · have : 0 < ε := by linarith [show (0 : ℝ) < 1 / 2 ^ n by positivity]
    have : 0 < B := by linarith
    have : 0 < S := by linarith
    calc _ ≤ (8 * k n * (n + 2) + 1) * (4 + 6 * T n) * (B * (S + w n * S) / ε ^ 3) + k n * (B * S / ε ^ 3) :=
          le_add_of_le_of_nonneg (by gcongr; exact le_mul_of_one_le_right (by positivity) hS) (by positivity)
      _ = _ := by push_cast; ring

end SymmetricActions
