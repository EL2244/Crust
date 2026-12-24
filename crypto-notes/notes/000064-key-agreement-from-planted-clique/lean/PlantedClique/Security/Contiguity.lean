import PlantedClique.Security.Reduction
import PlantedClique.Security.Tame
import PlantedClique.Contiguity.Weakening

/-!
# Signs with tame means keep rare events rare (Step 3 in the proof of Lemma 11.5)

Let signs have random means that are tame, with a small norm. A reduction makes such signs from any planted hypergraph,
up to a polynomial factor, and makes uniform signs from a random one. So a test that often accepts these signs gives a
test that accepts every planted hypergraph fairly often, and by Lemma 10.4 it cannot accept noise too rarely.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Filter Finset

/-- Let `μ` be at most `c` times the law of `x ω`, and take one more step on each side. The two steps need only be close
for good `ω`, and only where `μ` has mass. -/
theorem Below.bind_of_close {X Y Ω : Type} {μ : Law X} {G : Law Ω} {x : Ω → X} {c ε δ : ℝ} (h : Below c 0 μ (G.map x))
    (hc : 0 ≤ c) (hε : 0 ≤ ε) {good : Ω → Prop} (rare : G.pr (¬ good ·) ≤ δ) {step : X → Law Y} {step' : Ω → Law Y}
    (close : ∀ ω, good ω → x ω ∈ μ.support → Close ε (step (x ω)) (step' ω)) :
    Below c (c * (ε + δ)) (μ.bind step) (G.bind step') := fun F low high => by
  classical
  -- Apply the comparison to the mean of `F` after the step, taken to be 0 where `μ` has no mass.
  let after (a : X) := if a ∈ μ.support then (step a).ex F else 0
  have at_most_one (a) : after a ≤ 1 := ite_le_one (Law.ex_le_const _ high) zero_le_one
  have nonneg (ω : Ω) := (step' ω).ex_nonneg F low
  have usual (ω : Ω) (ok : good ω) : after (x ω) ≤ (step' ω).ex F + ε := by
    unfold after
    split_ifs with mem
    exacts [by linarith [Below.of_close (close ω ok mem) F low high], add_nonneg (nonneg ω) hε]
  have always (ω : Ω) : after (x ω) - ((step' ω).ex F + ε) ≤ 1 := by linarith [at_most_one (x ω), nonneg ω]
  calc _ = μ.ex after := μ.ex_congr_support fun a mem => (ite_eq_left mem).symm
    _ ≤ c * (G.map x).ex after + 0 := h after (fun _ => ite_nonneg (Law.ex_nonneg _ _ low) le_rfl) at_most_one
    _ ≤ c * ((G.ex fun ω => (step' ω).ex F + ε) + 1 * δ) + 0 := by
        grw [Law.ex_map, ex_le_add_mul_pr (fun ω _ => usual ω) fun ω _ => always ω, rare]
    _ = _ := by rw [Law.ex_add, Law.ex_const, Law.ex_bind]; ring

namespace Params

/-- Draw one of the readouts of a tame law, and produce it. This turns uniform signs into nearly uniform signs. And up
to a polynomial factor in the probabilities, it turns every instance into signs whose means have that law. -/
theorem Tame.exists_circuit {L : Params} {I : Type} [Fintype I] {μ : Law (I → ℝ)} {j q size : ℕ} {θ ε : ℝ}
    (h : L.Tame j (1 / L.n ^ 2) μ) (small : ∀ x ∈ μ.support, ∀ i, |x i| ≤ 1 / 4)
    (reduce : ∀ g : L.HiddenSets → I → ℝ, ∃ Φ, L.Produces (j := j) (q := q) θ ε size Φ g) :
    ∃ Ψ, RandomCirc size Ψ ∧ Close ε ((unif _).bind Ψ) (unif _) ∧
      ∀ S, Below (L.n ^ j) (L.n ^ j * (ε + j * L.tiny)) (μ.bind signs) ((L.plantedBox j q θ S).bind Ψ) := by
  obtain ⟨G, mostly, above⟩ := h
  choose Φ produces using reduce
  refine ⟨fun y => G.bind (Φ · y), .mix G fun g => (produces g).circuit, ?_, fun S => ?_⟩ <;> rw [Law.bind_comm]
  · simpa using Close.bind G fun g => (produces g).null
  · exact (above S).bind_of_close (by positivity) (produces 0).null.nonneg mostly fun g short mem =>
      ((produces g).planted short S (small _ mem)).symm

/-- **Lemma 11.5,** for any tame law in place of a spike. Signs whose means are tame, with a small norm, are contiguous
to uniform signs. The cost does not depend on the size of the tests. -/
theorem contiguous_of_tame (assumption : PlantedCliqueAssumption) (j C : ℕ) : ∀ᶠ L in large,
    ∀ (I : Type) [Fintype I] (μ : Law (I → ℝ)), Fintype.card I ≤ L.n ^ C → L.Tame j (1 / L.n ^ 2) μ →
      (∀ x ∈ μ.support, ∀ i, |x i| ≤ 1 / 4) → Contiguous ((L.n : ℝ) ^ (2 * j + 6)) (L.n ^ C) (μ.bind signs) := by
  -- All errors will be at most about ε = 1 / n ^ E, which is small even when it is multiplied by the cost.
  obtain ⟨E, hE⟩ := exists_gt (C + 2 * j + 6)
  obtain ⟨q, hq, c, reduce⟩ := exists_reduction j (E * 2)
  have size : ∀ᶠ n : ℕ in atTop, (2 * n ^ C + 1) * (n ^ c + 1) ≤ n ^ (c + E) := by growth
  have errors : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ (2 * j + 6) + (j + 2) * n ^ j) * (1 / n ^ E) ≤ 1 / n ^ C := by growth
  filter_upwards [reduce, rare_events_box assumption j hq (c + E), eventually_tiny_le E, eventually_n (size.and errors)]
    with L ⟨θ, weak, reduce⟩ rare negligible ⟨size, errors⟩ I _ μ few tame small f test nonneg
  have := L.one_le_n
  set ε := 1 / (L.n : ℝ) ^ E with hε
  have le_ε {D : ℕ} (le : E ≤ D) : 1 / (L.n : ℝ) ^ D ≤ ε := by rw [hε]; gcongr
  have at_most_one (y) := le_of_abs_le (test.bounded y)
  -- Run the test after the reduction. That gives a test `g` on instances.
  obtain ⟨Ψ, circuit, null, planted⟩ :=
    tame.exists_circuit small (reduce I (few.trans (Nat.pow_le_pow_right L.n_pos (by omega))))
  let g y := (Ψ y).ex f
  have efficient : Tossable (L.n ^ (c + E)) g := (Tossable.ex circuit (test.rewire IsProj.id.snd)).mono size
  -- It accepts uniform signs about as rarely as `f` does.
  have on_noise : √((unif _).ex g) ≤ √((unif _).ex f) + ε :=
    calc _ ≤ √(1 * (unif _).ex f + 1 / L.n ^ (E * 2)) := Real.sqrt_le_sqrt (Below.of_close null f nonneg at_most_one)
      _ ≤ √((unif _).ex f) + √(ε ^ 2) := by grw [one_mul, Real.sqrt_add_le, hε, one_div_pow, ← pow_mul]
      _ = _ := by rw [Real.sqrt_sq (by positivity)]
  -- So, by Lemma 10.4, there is an instance that it rarely accepts. But every instance yields our signs often enough.
  obtain ⟨S, seldom⟩ := rare θ weak g efficient fun y => Law.ex_nonneg _ _ nonneg
  calc (μ.bind signs).ex f
    _ ≤ L.n ^ j * (L.plantedBox j q θ S).ex g + L.n ^ j * (1 / L.n ^ (E * 2) + j * L.tiny) :=
        planted S f nonneg at_most_one
    _ ≤ L.n ^ j * (L.n ^ (j + 6) * √((unif _).ex g) + ε) + L.n ^ j * (ε + j * ε) := by
        grw [seldom, le_ε (D := c + E) (by omega), le_ε (D := E * 2) (by omega), negligible]
    _ ≤ L.n ^ j * (L.n ^ (j + 6) * (√((unif _).ex f) + ε) + ε) + L.n ^ j * (ε + j * ε) := by gcongr
    _ = L.n ^ (2 * j + 6) * √((unif _).ex f) + (L.n ^ (2 * j + 6) + (j + 2) * L.n ^ j) * ε := by ring
    _ ≤ _ := by rw [Nat.cast_pow]; gcongr

/-- With one more factor `n` to spare, such signs are faint: the cost drops to a constant. -/
theorem faint_of_tame (assumption : PlantedCliqueAssumption) (v j D C : ℕ) : ∀ᶠ L in large, L.v = v →
    ∀ (I : Type) [Fintype I] (μ : Law (I → ℝ)), Fintype.card I ≤ L.m ^ D → L.Tame j (1 / L.n ^ 3) μ →
      (∀ x ∈ μ.support, ∀ i, |x i| ≤ 1 / L.n ^ 3) → Faint (L.m ^ C) (μ.bind signs) := by
  obtain ⟨p, hp⟩ := exists_p v
  obtain ⟨C', weakened⟩ := faint_of_contiguous (2 * j + 6) (p * C)
  have sizes : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ 1 / Real.log n ∧ n * (1 / (n : ℝ) ^ 3) ≤ 1 / 4 := by growth
  filter_upwards [eventually_n weakened, contiguous_of_tame assumption j (C' + p * D), eventually_n sizes]
    with L weakened contiguous ⟨weak, quarter⟩ nodes I _ μ few tame small
  have n_pos := L.n_pos
  rw [m, ← hp L nodes, ← pow_mul] at few ⊢
  -- The signs are still contiguous when their means are `n` times as large.
  have bounded (x) (mem : x ∈ μ.support) (i) : |L.n * x i| ≤ 1 / 4 := by
    grw [abs_mul, Nat.abs_cast, small x mem i, quarter]
  have still_tame : L.Tame j (1 / L.n ^ 2) (μ.map fun x i => L.n * x i) :=
    (tame.scale L.n.cast_nonneg fun _ => (Nat.abs_cast _).le).mono le_rfl (le_of_eq (by field_simp))
  have still_contiguous := contiguous I _ (few.trans (Nat.pow_le_pow_right n_pos (by omega))) still_tame
    (by simpa only [Law.mem_support_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂])
  -- Weakening them by that factor makes them faint, and gives back our signs.
  have share : |1 / (L.n : ℝ)| = 1 / L.n := abs_of_nonneg (by positivity)
  have same : μ.bind signs = weaken (1 / L.n) ((μ.map fun x i => L.n * x i).bind signs) := by
    have divided (x : I → ℝ) : (fun i => 1 / (L.n : ℝ) * (L.n * x i)) = x := funext fun i => by field_simp
    rw [Law.map_bind, weaken_bind_signs (share.trans_le L.one_div_n_le_one) fun x mem i =>
      (bounded x mem i).trans (by norm_num)]
    exact μ.bind_congr fun x => by rw [divided]
  rw [same]
  exact weakened I _ _ (still_contiguous.mono le_rfl (Nat.pow_pos n_pos) (Nat.pow_le_pow_right n_pos (by omega)))
    (share.trans_le weak)

end Params

end PlantedClique
