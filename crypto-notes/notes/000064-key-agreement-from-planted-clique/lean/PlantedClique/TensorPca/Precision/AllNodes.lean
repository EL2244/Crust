import PlantedClique.TensorPca.Precision.Node
import PlantedClique.TensorPca.Signals

/-!
# Lemma 14.16, at all nodes

The nodes share the edge vectors of the two signals, so we couple these first. After that the conversations at the nodes
are independent, and their statistical distances add up.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix Rounded

variable {k n : ℕ} {Λ δ r : ℝ}

/-! ## The rounding of an exact run -/

/-- The exact messages at all nodes, rounded. -/
def roundView (o : Outcomes k n) : Law (View k n) := Law.pi fun u => roundMessages (lostPlaces k n) (o u)

/-- What the exchange in finite precision should give: at each node, the rounded messages of the exact exchange and the
signs of the two last numbers. -/
def idealExchange (H : Network k) (n : ℕ) (r : ℝ) (a b : Fin k → Bool) : Law (Fin k → NodeView k n × Bool × Bool) :=
  (exchange H n r a b).mixture fun o => Law.pi fun u => roundOutcome (lostPlaces k n) (o u)

/-- This leads to the rounded transcript, and to the outputs of the exact run. -/
theorem ex_idealExchange (hk : 1 ≤ k) (H : Network k) (F : View k n → ℝ → ℝ → ℝ) (τ : Bool) (a b : Fin k → Bool) :
    (((idealExchange H n r a b).map (conclude τ a b)).ex fun o => F o.1 (sgn o.2.1) (sgn o.2.2))
      = (exchange H n r a b).ex fun o => (roundView o).ex fun v =>
          F v (sgn τ * (∏ u, sgn (a u)) * productOfSigns fun u => (o u).α)
            ((∏ u, sgn (b u)) * productOfSigns fun u => (o u).β) := by
  rw [idealExchange, ← Random.mixture_map _ _, Random.ex_mixture_of_measurable _ (by fun_prop)]
  refine Random.ex_congr _ fun o => ?_
  -- Alice speaks last, so her sign comes first.
  have signs (u) : roundOutcome (lostPlaces k n) (o u) =
      (roundMessages _ (o u)).map fun v => (v, decide (0 ≤ (o u).α), decide (0 ≤ (o u).β)) := by
    rw [roundOutcome, lastSigns_of_odd (turnCount_odd hk)]; rfl
  simp only [signs, roundView, conclude, Law.pi_map, Law.ex_map]
  simp only [sgn_beq, sgn_signProduct, prod_mul_distrib, productOfSigns, mul_assoc]

/-! ## Coupling the signals -/

/-- The tensors of a signal are computed from its rounded edge vectors. -/
private theorem near_nodeTensor {m S : ℕ} (H : Network k) {x x' : H.Edge → Fin m → ℝ}
    (few : Fintype.card (Triple m) ≤ Λ) (near : ∀ e, NearVector Λ S 10 (x e) (x' e)) (u : Fin k) :
    NearVector Λ S 32 (nodeTensor H x u) (nodeTensor H x' u) := by
  refine ⟨few, fun i => ?_⟩
  simp only [nodeTensor, Fin.prod_univ_three]
  exact (((near _).entry _).mul ((near _).entry _)).mul ((near _).entry _)

/-- The edge vectors can be coupled so that, nearly always, every computed tensor is near an exact one of length 1. -/
private theorem Stable.coupled_edgeVectors (stable : Stable n (turnCount k) Λ δ) (large : 24 ≤ Λ) (hk : 1 ≤ k)
    (H : Network k) (S : ℕ) :
    Coupled (3 * k * δ)
      (fun x x' => ∀ u, l2Norm (nodeTensor H x u) = 1 ∧
        NearVector Λ S 32 (nodeTensor H x u) (nodeTensor H (fun e => entries (x' e)) u))
      ((sphere (Fin (side k n))).iid H.Edge) ((Rounded.sphere S (Fin (side k n))).iid H.Edge) := by
  have : NeZero (side k n) := ⟨(pow_pos stable.pos _).ne'⟩
  have cells : Fintype.card (Triple (side k n)) ≤ Λ := by
    simpa only [Fintype.card_fun, Fintype.card_fin, side_pow_three hk] using stable.rows
  have indices : Fintype.card (Fin (side k n)) ≤ Λ :=
    le_trans (Nat.cast_le.2 (by simpa using Nat.le_self_pow three_ne_zero _)) cells
  have count : (Fintype.card H.Edge : ℝ) = k * 3 / 2 := eq_div_of_mul_eq two_ne_zero (by exact_mod_cast H.card_edge)
  refine ((coupled_sphere large indices (le_refl S)).iid H.Edge).mono ?_ fun x x' edges u =>
    ⟨l2Norm_nodeTensor H (fun e => (edges e).1) u, near_nodeTensor H cells (fun e => (edges e).2) u⟩
  rw [count]
  linarith [mul_le_mul_of_nonneg_left stable.small k.cast_nonneg]

/-! ## Adding up -/

private theorem abs_bobStrength_le (hk : 1 ≤ k) (pos : 0 < n) : |bobStrength k n / 3| ≤ 1 / n := by
  rw [bobStrength, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) (by norm_num)).trans <|
    one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (Nat.one_le_cast.2 pos) (by omega))

/-- The signals are coupled, and then the conversations at the nodes are compared one by one. -/
theorem Stable.close_exchange (stable : Stable n (turnCount k) Λ δ) (ample : Ample Λ (lostPlaces k n)) (hk : 1 ≤ k)
    (H : Network k) (hr : |r| ≤ 1) (a b : Fin k → Bool) :
    Close (k * (5 * turnCount k + 17) * δ) (idealExchange H n r a b) (Rounded.exchange H n r a b) := by
  have nonneg := stable.nonneg ample
  have edges := stable.coupled_edgeVectors ample.large hk H (places k n)
  simp (disch := fun_prop) only [idealExchange, exchange, signal, Random.map_bind]
  simp (disch := fun_prop) only [Random.bind_mixture, Random.pi_mixture]
  refine (edges.close (by positivity) fun x x' alice => edges.close (by positivity) fun y y' bob =>
    Close.pi (e := fun _ : Fin k => (5 * turnCount k + 11) * δ) fun u => ?_).mono ?_
  · obtain ⟨unit_φ, near_φ⟩ := alice u
    obtain ⟨unit_ψ, near_ψ⟩ := bob u
    have strength : |r * sgn (a u)| ≤ 1 := by simpa [abs_mul] using hr
    exact stable.close_conversation ample le_rfl (abs_bobStrength_le hk stable.pos)
      (by rwa [l2Norm_real_smul, unit_φ, mul_one]) (by rw [l2Norm_real_smul, unit_ψ, mul_one, abs_sgn])
      (near_φ.smul (.of_abs_le_one strength)) (near_ψ.smul (.of_abs_le_one (abs_sgn _).le))
  · rw [sum_const, card_fin, nsmul_eq_mul]
    linarith

/-- For a fixed number of nodes, the statistical distance is negligible. -/
theorem eventually_close_exchange (hk : 1 ≤ k) (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (H : Network k) r a b, |r| ≤ 1 →
    Close (1 / (n : ℝ) ^ C) (idealExchange H n r a b) (Rounded.exchange H n r a b) := by
  have small : ∀ᶠ n : ℕ in atTop, k * (5 * turnCount k + 17) * (2 / (n : ℝ) ^ (C + 1)) ≤ 1 / (n : ℝ) ^ C := by growth
  filter_upwards [eventually_stable (turnCount k) (C + 1), small] with n ⟨Λ, ample, stable⟩ small H r a b hr
  exact (stable.close_exchange ample hk H hr a b).mono small

/-- This covers every strength that Alice's filter can give. -/
theorem abs_aliceStrength_le (pos : 0 < n) {τ : Bool} (drawn : (r, τ) ∈ (aliceFilter k n).support) : |r| ≤ 1 := by
  obtain ⟨low, high⟩ := filter_strength (by positivity) drawn
  rw [abs_of_nonneg low]
  exact high.trans (div_le_one_of_le₀ (one_le_pow₀ (Nat.one_le_cast.2 pos)) (by positivity))

end PlantedClique.Pca
