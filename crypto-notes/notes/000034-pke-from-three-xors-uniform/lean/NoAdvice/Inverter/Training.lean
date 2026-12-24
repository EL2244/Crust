import NoAdvice.Inverter.HardParities
import NoAdvice.Inverter.RunningTime
import NoAdvice.Inverter.Solvers
import ThreeXors.AnyPredicate.ToParities.ParityInsidePredicate

/-! # The inverter trains before it looks

Suppose that noisy parities are not hard: some finder, at some security parameters, sometimes outputs a predictor. The
solver draws many such candidates and selects one on practice problems. Only then does it read the outputs that it has
to invert. In effect, it first builds an inverting circuit and then uses it. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif NoisyPredicate Classical

variable {r d : ℕ} {N : Type} [Finite N] [Nonempty N] {ν : N → F2} {T : ℕ → ℕ}

/-- If parities are not hard, then at infinitely many lengths an algorithm almost always finds a good predictor. -/
theorem exists_trained (hT : Regime T) (easy : ¬ParitiesHard r ν d T) :
    ∃ (D : Test) (C : ℕ × ℕ → Type) (_ : ∀ p, Coded (C p)) (_ : ∀ p, Finite (C p)) (_ : ∀ p, Nonempty (C p))
      (train : ∀ p, C p → Unif.Tree), Coins runCode C ∧ PTime (ext runCode C) (fun q => train q.1 q.2) ∧
      ∀ u₀, ∃ u ≥ u₀, ∀ B ≥ T u, Rare (2 ^ u) fun c : C (u, B) =>
        ((unif (ParityProblem r N d u)).pr fun ω => D.guess (train (u, B) c) (question ν ω) = answer ω) <
          1 / 2 + 1 / (2 * 2 ^ (u / d) : ℕ) := by
  let score (D : Test) (u : ℕ) (s : Unif.Tree) : ℝ :=
    (unif (ParityProblem r N d u)).pr fun ω => D.guess s (question ν ω) = answer ω
  let θ (u : ℕ) : ℝ := 1 / 2 + 1 / (2 * 2 ^ (u / d) : ℕ)
  by_contra none
  refine easy fun α _ e u hu budget => ?_
  have log : PBound e u := hu.pbound.of_le fun _ => Nat.lt_two_pow_self.le
  have low (D : Test) : Negligible (ext e fun _ => Unif.Tree) fun p => score D (u p.1) p.2 - θ (u p.1) := by
    by_contra high
    obtain ⟨Ξ, _, _, _, draw, k, hΞ, time, hk, often⟩ := exists_sampler_of_not_negligible (score D) θ hT
      (u := fun p : Σ _ : α, Unif.Tree => u p.1) (fun p => budget p.1) (log.pull _ ptree_ext) PTime.var high
    let _ := Coded.ofFinite N
    have hn := ptime_runLength
    have hq := ptime_runRoot d
    obtain ⟨C, _, _, _, pick, hC, hpick, rare⟩ :=
      exists_selection (e := runCode) (Ω := fun p => ParityProblem r N d p.1)
        (fun p ξ ω => D.guess (draw p ξ) (question ν ω) = answer ω) hΞ (by ptime)
        (by unfold question answer noisyParity; ptime [ptime_parity]) hk hn
    exact none ⟨D, C, inferInstance, inferInstance, inferInstance, fun p c => draw p (pick p c), hC, by ptime,
      fun u₀ => (often u₀).imp fun v h => ⟨h.1, fun B le => rare (v, B) _ (h.2 B le)⟩⟩
  exact .of_pr fun D => (low D).mono fun p => sub_le_sub_left (le_of_eq (by simp only [θ]; push_cast; field_simp)) _

/-- **If its parities are not hard, a noisy predicate can be inverted** at infinitely many lengths, with overwhelming
probability (Proposition 12.3). -/
theorem exists_solver {k : ℕ} {Die : Type} [Finite Die] [Nonempty Die] {P : V k → Die → F2} (reads : Reads P) :
    ∃ (r : ℕ) (N : Type) (_ : Finite N) (_ : Nonempty N) (ν : N → F2), ((unif N).pr fun n => ν n = 1) < 1 / 2 ∧
      ∀ distinct d T, 2 ≤ d → Regime T → ¬ParitiesHard r ν d T → Achievable k d T (·.FindsKey P distinct d) := by
  obtain ⟨r, kept, T', N, _, _, _, _, g, ν, proj, rate⟩ := fourSt k Die P reads
  let _ := Coded.ofFinite Die
  let _ := Coded.ofFinite T'
  have le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  let A : Inverter P r T' ν (Fin (2 ^ k)) := ⟨kept, g, fun b i => Equiv.swap ((kept 0).castLE le) b (i.castLE le),
    reads, proj, fun _ => (Equiv.injective _).comp (Fin.castLE_injective le), fun _ => Equiv.swap_apply_left ..⟩
  refine ⟨r, N, inferInstance, inferInstance, ν, rate, fun distinct d T two hT easy c => ?_⟩
  obtain ⟨D, C, _, _, _, train, hC, htrain, good⟩ := exists_trained hT easy
  have hn : PTime (fun u : ℕ => enc (2 ^ u)) fun u => 2 ^ u := PTree.self
  have hu : PTime (fun u : ℕ => enc (2 ^ u)) fun u => u := hn.log2.congr fun _ => Nat.log2_two_pow.symm
  obtain ⟨I, Ξ, _, _, _, _, _, invert, loss, hI, hΞ, time, ⟨c₀, poly⟩, count, fails⟩ :=
    A.exists_algorithm (n := fun u => 2 ^ u) (size := fun u => 2 ^ (u + k)) D
      ((PTime.const 2).powNat (hu.divNat (.const d)) (hn.pbound.two_pow_of_le fun _ => Nat.div_le_self ..))
      ((PTime.const 2).powNat (hu.subNat (hu.divNat (.const d))) (hn.pbound.two_pow_of_le fun _ => Nat.sub_le ..))
      (fun u => by rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self ..)]) fun u => by simp [pow_add, mul_comm]
  have code : PTree runCode fun p => enc (2 ^ p.1) := ptime_runLength
  have arguments : PTime (ext runCode fun p => (C p × Ξ p.1) × (I p.1 → (Fin k → Fin (2 ^ (p.1 + k))) × F2))
    fun q => (train q.1 q.2.1.1, q.2.1.2, q.2.2) := by ptime
  refine ⟨⟨fun p => I p.1, fun p => C p × Ξ p.1, fun p y => wordOf (invert p.1 (train p y.1.1, y.1.2, y.2)),
    hI.pull _ code, hC.prod (hΞ.pull _ code),
    ptime_wordOf (ptime_runKey k).weaken (PTime.substAlong (f := invert) time _ (code.pull _ ptree_ext) arguments)⟩,
    4 * Nat.card (Fin (2 ^ k)) ^ k + 4 * Nat.card Die ^ 4 * Nat.card (Fin (2 ^ k)) * (8 * (k + 1)) ^ k, fun u₀ => ?_⟩
  obtain ⟨u₁, root⟩ := exists_linear_le_root (c + 2 * c₀ + 1) (show 0 < d by omega)
  obtain ⟨u, large, rare⟩ := good (u₀ + u₁ + 8 * (k + 1))
  refine ⟨u, by omega, fun B enough => ⟨(count u).trans_le
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)))), ?_⟩⟩
  have margin : c * u + 1 + (u + 2) * c₀ ≤ 2 ^ (u / d) :=
    le_trans (by nlinarith [Nat.zero_le (c₀ * u)]) (root u (by omega))
  have small : loss u ≤ 2 ^ ((u + 2) * c₀) :=
    (poly u).trans ((Nat.pow_le_pow_left (by have := Nat.two_pow_pos u; rw [size_enc_nat, pow_add]; omega) c₀).trans_eq
      (pow_mul ..).symm)
  have room : 4 * (k + 1) ≤ 2 ^ (u - u / d) := by
    have := Nat.div_le_div_left (a := u) two two_pos
    exact le_trans (by omega) Nat.lt_two_pow_self.le
  -- Either the training fails, or the inverter fails with a good predictor.
  let σ : C (u, B) × V (2 ^ (u + k)) × Ξ u × (I u → Edges distinct (2 ^ (u + k)) k × Die) ≃
      (C (u, B) × Ξ u) × V (2 ^ (u + k)) × (I u → Edges distinct (2 ^ (u + k)) k × Die) :=
    ⟨fun ω => ((ω.1, ω.2.2.1), ω.2.1, ω.2.2.2), fun ω => (ω.1.1, ω.2.1, ω.1.2, ω.2.2), fun _ => rfl, fun _ => rfl⟩
  have untrained : Rare (c * u + 1) _ :=
    (pr_unif_fst (Ξ := V (2 ^ (u + k)) × Ξ u × (I u → Edges distinct (2 ^ (u + k)) k × Die)) _).trans_le
      ((rare B enough).of_le (le_trans (by omega) (Nat.pow_le_pow_right two_pos (Nat.div_le_self u d))))
  have unlucky := Rare.prod (T := c * u + 1) (Q := fun (t : C (u, B))
    (ω : V (2 ^ (u + k)) × Ξ u × (I u → Edges distinct (2 ^ (u + k)) k × Die)) => 1 / 2 + 1 / (2 * 2 ^ (u / d) : ℕ) ≤
    ((unif (ParityProblem r N d u)).pr fun ω => D.guess (train (u, B) t) (question ν ω) = answer ω) ∧
    ¬(Mixed (2 * 2 ^ (u / d)) ω.1 ∧
      Equivalent P (invert u (train (u, B) t, ω.2.1, fun i => output P Subtype.val ω.1 (ω.2.2 i))) ω.1)) fun t =>
        (Classical.em _).elim (fun trained => (Law.pr_mono _ fun _ => And.right).trans
          ((fails u _ trained room (isEdges_val ..)).trans (mul_one_div_two_pow_le small margin)))
        fun no => rare_of_forall_not _ fun _ h => no h.1
  show 1 - _ ≤ _
  rw [sub_le_comm, Solver.success, ← Law.pr_not, ← law_bijective σ.bijective, pr_law]
  exact (untrained.or unlucky).mono fun ω wrong => (lt_or_ge ..).imp id fun trained => ⟨trained, by
    simp only [readBits_wordOf] at wrong
    exact wrong⟩

end NoAdvice
