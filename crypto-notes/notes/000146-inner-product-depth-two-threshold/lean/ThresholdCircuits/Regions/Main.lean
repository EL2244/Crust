import ThresholdCircuits.Regions.Clusters
import ThresholdCircuits.Regions.Routers
import ThresholdCircuits.Regions.Division

/-!
# If loads can be rerouted, then tilings can be divided into regions

This folder is the paper's section "Regions", with the outcomes and gadgets of the section before it. It has two halves,
which meet in the notion of a router (`Router.lean`).

* **Routers exist.** Finitely many loads are enough (`Loads`), their schemes reroute any multiple of them (`Rerouting`,
  `Clusters`), and the terms of all these reroutings are the outcomes of one router (`Outcomes`, `Routers`).
* **Routers make regions.** A stage keeps one colour, merges the clusters of the others, and reconnects the kept edges
  by routers (`Merge`, `Refine`, `Entry`, `Stage`). If the colour is the least used one, then the traffic shrinks
  (`Potential`). We do this `J` times (`Start`, `Next`, `Progress`, `Division`).
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared

namespace Tower

variable {𝒯 : Tower} {C₀ : ℕ} {code : ∀ N, Code (Bits N)} {size size' degree degree' count : ℕ → ℕ}

/-- Reroutings make routers, at a constant factor in cost. -/
theorem Reroutings.hasRouters (𝓡 : 𝒯.Reroutings C₀ code size degree count)
    (fits : ∀ c, ∀ᶠ N in atTop, c * (N ^ c * count N) + 1 ≤ 2 ^ N) :
    ∃ c, 𝒯.HasRouters (4 * C₀ + 9) code (c * size ·) (c * degree ·) fun N => c * (N ^ c * count N) + 1 := by
  obtain ⟨c, routers, hc⟩ := ((eventually_all.2 fun i =>
    exists_router (𝒯.poincare_clusterStep i) (fun _ => 𝒯.step_step i _) (𝓡.covers i).choose_spec 𝓡.M).and
      (eventually_gt_atTop (𝓡.height + 𝓡.rounds.count))).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (fits c)
  obtain ⟨w, hw, mono, width_le⟩ := 𝓡.width_le.exists_monotone
  have few_le := 𝓡.few_le
  have times (x : ℕ) : x ≤ c * x := Nat.le_mul_of_pos_left x (by omega)
  refine ⟨c, fun N => (𝓡.letter N).mono (times _) (times _), fun _ => Nat.succ_pos _, fits c,
    c, fun N => 𝓡.few N + 2 * N * (c * N), fun K => w (c * K * K) + (K + N₀), by fun_prop,
    (hw.comp (by fun_prop)).add (by fun_prop), fun K B hB N (hN : w (c * K * K) + (K + N₀) ≤ N) => ?_⟩
  have K0 : 0 < K := by omega
  have N0 : 0 < N := by omega
  have wide {t} (ht : t ≤ c * (B + 1)) : 𝓡.width (t * K) ≤ N :=
    (width_le _).trans ((mono (Nat.mul_le_mul_right K (ht.trans (Nat.mul_le_mul_left c hB)))).trans (by omega))
  have height (t : ℕ) : 𝓡.height * K * N * t ^ 2 ≤ c * K * N * t ^ 2 := by gcongr; omega
  choose router works costs using fun i => routers i (B := B) (H := c * K * N)
    (fun a t pos ht => (𝓡.reroute i a t pos K K0 N (wide ht)).mono ⟨height t, le_rfl, le_rfl⟩ le_rfl le_rfl)
    (𝓡.total_le.trans (by norm_num)) (𝓡.letter N) K0 (by omega) ((times _).trans (Nat.le_of_succ_le (hN₀ N (by omega))))
  refine ⟨_, router, ?_, ?_, works, fun i => (costs i).mono le_rfl le_rfl le_rfl (Nat.le_succ _)⟩
  · exact le_add_self.trans hc.le
  · rw [Rounds.scale_total, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
    linarith only [𝓡.total_le]

theorem HasRegions.mono (h : 𝒯.HasRegions code size degree) (hs : ∀ᶠ N in atTop, size N ≤ size' N)
    (hm : ∀ N, degree N ≤ degree' N) : 𝒯.HasRegions code size' degree' := by
  obtain ⟨C, few, hfew, h⟩ := h
  obtain ⟨N₀, hs⟩ := eventually_atTop.1 hs
  refine ⟨C + N₀, few, hfew, fun J N hN => ?_⟩
  have linear (x : ℕ) : C * x ≤ (C + N₀) * x := Nat.mul_le_mul_right _ le_self_add
  have more := Nat.pow_le_pow_right two_pos (linear (J + 1))
  have large : N₀ ≤ N :=
    ((le_add_self.trans (Nat.le_mul_of_pos_right _ J.succ_pos)).trans Nat.lt_two_pow_self.le).trans hN
  obtain ⟨R, rounds, price, h⟩ := h J N (more.trans hN)
  refine ⟨R, rounds.trans (linear J), price, fun n s m Ω I cells T template => ?_⟩
  obtain ⟨𝓡, cost, h⟩ := h n s m Ω I cells T template
  exact ⟨𝓡, cost, { h with
    cheap b d := (h.cheap b d).mono (Nat.mul_le_mul_left s (hs N large)) (by have := hm N; gcongr)
    total b d valid := (h.total b d valid).trans (by gcongr; exact le_self_add)
    cards x hx := (h.cards x hx).trans more
    checks := h.checks.trans (linear _)
    bounds d := ⟨(h.bounds d).1.trans more, (h.bounds d).2⟩ }⟩

/-- `2 ^ (√N polylog N)` is eventually at most `2 ^ N`. -/
theorem eventually_mul_two_pow_le {e q : ℕ → ℕ} (he : PolylogBounded e) (hq : QuasiPolyBounded q) :
    ∀ᶠ N in atTop, q N * 2 ^ (e N * N.sqrt) ≤ 2 ^ N := by
  obtain ⟨e', he', le⟩ := quasiPolyBounded_iff.1 hq
  obtain ⟨f, hf, ef⟩ : ∃ f, PolylogBounded f ∧ ∀ N, (e' N + e N) * (e' N + e N) = f N := ⟨_, by fun_prop, fun _ => rfl⟩
  filter_upwards [show ∀ᶠ N in atTop, f N ≤ N by clear * - hf; growth, eventually_gt_atTop 0] with N hN pos
  have root : e' N + e N ≤ N.sqrt := Nat.le_sqrt.2 ((ef N).trans_le hN)
  refine (Nat.mul_le_mul_right _ (le N)).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos ?_))
  linarith only [Nat.mul_le_mul_right N.sqrt root, N.sqrt_le, Nat.le_mul_of_pos_right (e' N) (Nat.sqrt_pos.2 pos)]

/-- With whole tokens in the cells, a token can still name an outcome. -/
theorem eventually_outcomes_le {e : ℕ → ℕ} (he : PolylogBounded e) (c : ℕ) :
    ∀ᶠ N in atTop, c * (N ^ c * 2 ^ (e N * N.sqrt)) + 1 ≤ 2 ^ N := by
  filter_upwards [eventually_mul_two_pow_le he (q := fun N => c * N ^ c + 1) (by fun_prop)] with N hN
  linarith only [hN, (e N * N.sqrt).two_pow_pos]

/-- Indeed, all the outcomes of `log N` stages are fewer than the values of one token. -/
theorem eventually_words_le {e q : ℕ → ℕ} (he : PolylogBounded e) (hq : QuasiPolyBounded q) (c D : ℕ) :
    ∀ᶠ N in atTop, c * 2 ^ (D * (N + 1)) * ((c * (N ^ c * 2 ^ (e N * N.sqrt)) + 1) ^ Nat.log 2 N * q N) ≤
      2 ^ ((c * D + (D + 1)) * N) := by
  filter_upwards [eventually_mul_two_pow_le (e := fun N => e N * Nat.log 2 N) (by fun_prop)
    (q := fun N => c * 2 ^ D * (c * N ^ c + 1) ^ Nat.log 2 N * q N) (by fun_prop)] with N hN
  calc _ ≤ c * 2 ^ (D * (N + 1)) * (((c * N ^ c + 1) * 2 ^ (e N * N.sqrt)) ^ Nat.log 2 N * q N) := by
        gcongr _ * (?_ ^ _ * _)
        linarith only [(e N * N.sqrt).two_pow_pos]
    _ = c * 2 ^ D * (c * N ^ c + 1) ^ Nat.log 2 N * q N * 2 ^ (e N * Nat.log 2 N * N.sqrt) * 2 ^ (D * N) := by
        rw [mul_pow]; ring
    _ ≤ 2 ^ (N + D * N) := (Nat.mul_le_mul_right _ hN).trans (pow_add ..).ge
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by linarith only [Nat.zero_le (c * D * N)])

end Tower

/-- **Regions.** If loads can be rerouted, then every tower with enough colours divides into regions. -/
theorem System.Reroutes.dividesIntoRegions {identity : CrossingIdentity} (h : (explicit identity).Reroutes) :
    ∃ colours, ∀ 𝒯 : Tower, colours ≤ Fintype.card 𝒯.Colour → 𝒯.DividesIntoRegions := by
  obtain ⟨C₀, schemes⟩ := h.exists_schemes
  refine ⟨2 ^ 18 * (4 * C₀ + 9) + 1, fun 𝒯 colours => ?_⟩
  obtain ⟨s, m, hs, hm, ⟨bits⟩⟩ := (schemes 𝒯).some.bits
  constructor
  · obtain ⟨c, routers⟩ := bits.hasRouters fun c => Tower.eventually_le_two_pow_self (by fun_prop)
    obtain ⟨q, hq, regions⟩ := routers.hasRegions colours
    exact ⟨_, _, by fun_prop, by fun_prop, regions⟩
  · obtain ⟨D, e, he, ⟨words⟩⟩ := bits.words hs
    obtain ⟨c, routers⟩ := words.hasRouters (Tower.eventually_outcomes_le he)
    obtain ⟨q, hq, regions⟩ := routers.hasRegions colours
    exact ⟨_, regions.mono (Tower.eventually_words_le he hq c D) fun _ => le_self_add⟩

end ThresholdCircuits
