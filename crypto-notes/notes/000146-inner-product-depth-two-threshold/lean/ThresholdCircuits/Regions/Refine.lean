import ThresholdCircuits.Regions.Merge

/-!
# A stage is an expansion

We expand the wires between hosts and ports, in all clusters at once, and so the old network expands into the new one
(`Covering.refines`). The old entries magnify the mass of this expansion, and we pay for that by lowering the weights.
Moreover, the routers only ever handle strings of the kept colour, so the new traffic is bounded in terms of the old
traffic of that colour (`Covering.tame`).
-/

noncomputable section

-- The types of terms are long products of function types.
set_option synthInstance.maxSize 1024

namespace ThresholdCircuits.Stage

open Finset Counters

variable {Gen Γ X O V F Label : Type} {keep : Gen → Prop} {R : Rounds} {C₀ C N B B₁ B' : ℕ}

/-- The counters of a new vertex. After the `n` rounds of its old vertices come those of the router, whose weights are
lowered by the heights of the old entries. -/
def counters [Fintype F] (n : ℕ) (old : F → Counters) (height : F → ℕ) (new : Counters) : Counters :=
  append n (∑ c, old c) (new + only .weight (-(∑ c, height c : ℕ)))

theorem sum_counters [Fintype V] [Fintype F] (n : ℕ) (old : V → F → Counters) (height : V → F → ℕ)
    (new : V → Counters) :
    ∑ v, counters n (old v) (height v) (new v) =
      counters n (fun p : V × F => old p.1 p.2) (fun p => height p.1 p.2) (∑ v, new v) := by
  simp only [counters, sum_append, Fintype.sum_prod_type, sum_add_distrib]
  congr 2
  funext r k
  simp only [Finset.sum_apply, only]
  split_ifs <;> simp

variable [Fintype Gen] [Fintype Γ] [Fintype X] [DecidablePred keep]

omit [Fintype Γ] in
theorem bundles_inj (hB : B < N) {s u : Old Γ O X → Kept keep → Str (Bits N) B} :
    (∀ o, bundles s o = bundles u o) ↔ s = u := by
  refine ⟨fun h => funext fun w => funext fun k => ?_, fun h _ => h ▸ rfl⟩
  exact (pack_inj hB).1 (congrFun (congrFun (h w.1.2) w.2.1) w.1.1) (w.2.2, k)

variable [Fintype O] [DecidableEq Gen] [DecidableEq Γ] [DecidableEq X] {step : Gen → Γ → Γ}
  {𝓡 : Router Γ (Rest keep) N}

/-- Kraft's inequality for all the strings at the ports together. -/
theorem kraft_bundles [DecidableEq O] (hN : 0 < N) :
    ∑ u : Old Γ O X → Kept keep → Str (Bits N) B,
      ∏ o, ((2 : ℝ) ^ (2 * N * ∑ p, ∑ a, (bundles u o p a).length))⁻¹ ≤ 1 := by
  let weight (l : Str (Bits N) B) : ℝ := (2 ^ (2 * N * (l.1.length + 1)))⁻¹
  calc _ = ∑ u : Old Γ O X → Kept keep → Str (Bits N) B, ∏ w, ∏ k, weight (u w k) := sum_congr rfl fun u _ => ?_
    _ = ∏ _w : Old Γ O X, ∏ _k : Kept keep, ∑ l, weight l := by simp only [Fintype.prod_sum]
    _ ≤ 1 :=
      prod_le_one₀ (fun _ _ => by positivity) fun _ _ => prod_le_one₀ (fun _ _ => by positivity) fun _ _ => kraft hN
  simp only [weight, prod_inv_distrib, prod_pow_eq_pow_sum, ← mul_sum, bundles, length_pack]
  rw [← Equiv.sum_comp hosted, sum_comm]
  simp only [Fintype.sum_prod_type, hosted, Equiv.coe_fn_mk]

/-- **The wires expand,** inside any bounded function `F` of the strings `s` that they carry. -/
theorem expands_wires [DecidableEq O] (works : 𝓡.Works (step ·) R C₀ C B₁) (room : Room Γ X keep C N B B₁ B') {μ : ℝ}
    (F : (Old Γ O X → Kept keep → Str (Bits N) B) → ℤ) (hF : ∀ u, |(F u : ℝ)| ≤ μ) (s) :
    Expands R.count (F s) (fun m : Rerouted 𝓡 O X B B' => ∑ o, ∑ p, 𝓡.counters (m.2 o p).1)
      (fun m => F m.1 * ∏ o, 𝓡.value (step ·) (bundles s o) (bundles m.1 o) (m.2 o)) μ := by
  -- Write `F s` as the sum over `u` of `F u` times the test that `u = s`, and expand the test in each cluster.
  have each (u : Old Γ O X → Kept keep → Str (Bits N) B) := (Expands.prod fun o =>
    works.expands B' room.routed (bundles s o) (bundles u o) fun _ _ => (length_pack_le _).trans room.bundle).const_mul
      (F u)
  simp only [Fintype.prod_boole, bundles_inj room.header] at each
  have all := Expands.sigma each
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at all
  refine all.mono ((sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hF u) (by positivity)).trans ?_)
  rw [← mul_sum]
  exact mul_le_of_le_one_right ((abs_nonneg _).trans (hF s)) (kraft_bundles (Nat.zero_lt_of_lt room.header))

namespace Covering

variable (𝒞 : Covering keep step O X) {T : Old Γ O X → Label → (Gen × Bool → List (Bits N)) → ℤ}

/-- **The new network refines the old one.** The terms may carry a factor `ok` that depends on the old labels. -/
theorem refines [DecidableEq O] [Fintype Label] (works : 𝓡.Works (step ·) R C₀ C B₁)
    (room : Room Γ X keep C N B B₁ B') (n : ℕ) (ok : (Old Γ O X → Label) → ℤ) (hok : ∀ d, |ok d| ≤ 1)
    (old : Label → Counters) (height : Label → ℕ) {ε : ℝ}
    (mass : ∀ w, ∑ t : Tile Label Gen (Bits N) B, |(T w t.1 (fun k => (t.2 k).1) : ℝ)| * (2 ^ height t.1)⁻¹ ≤ ε) :
    Refines n R.count (fun x : Old Γ O X → Tile Label Gen (Bits N) B => ∑ w, old (x w).1)
      (fun x => ok (fun w => (x w).1) * tileValue 𝒞.above T x)
      (fun x : Γ × O → Tile ((Γ × X → Label) × 𝓡.Outcome) Gen (Bits N) B' =>
        ∑ v, counters n (fun c => old ((x v).1.1 c)) (fun c => height ((x v).1.1 c)) (𝓡.counters (x v).1.2))
      (fun x => ok (fun w => (x (hosted w).1).1.1 (hosted w).2) * tileValue 𝒞.act (𝒞.entry B 𝓡 T) x)
      (ε ^ Fintype.card (Old Γ O X)) := by
  let discounted (w) (t : Tile Label Gen (Bits N) B) : ℝ := |(T w t.1 (fun k => (t.2 k).1) : ℝ)| * (2 ^ height t.1)⁻¹
  have bounded (x : Old Γ O X → Tile Label Gen (Bits N) B) (u) :
      |((ok (fun w => (x w).1) * 𝒞.cutOpen T x u : ℤ) : ℝ)| ≤ 2 ^ (∑ w, height (x w).1) * ∏ w, discounted w (x w) := by
    rw [prod_mul_distrib, prod_inv_distrib, prod_pow_eq_pow_sum, mul_comm (2 ^ _),
      inv_mul_cancel_right₀ (by positivity), ← abs_prod]
    norm_cast
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hok _)).trans ?_
    unfold cutOpen
    split_ifs <;> simp
  have each (x : Old Γ O X → Tile Label Gen (Bits N) B) :=
    (expands_wires works room _ (bounded x) (keptStrings keep x)).shift _
  simp only [cutOpen_self] at each
  refine ⟨_, _, _, _, _, each, ?_, fun φ _ => ?_⟩
  · rw [← Fintype.prod_sum discounted]
    exact (prod_le_prod₀ (fun _ _ => by positivity) fun w _ => mass w).trans (prod_const _).le
  have terms := 𝒞.sum_terms (𝓡 := 𝓡) T room.kept room.header fun d o =>
    φ (counters n (fun w => old (d w)) (fun w => height (d w)) (∑ v, 𝓡.counters (o v))) * ok d
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (terms.trans (sum_congr rfl fun x _ => sum_congr rfl fun m _ => ?_))
  · dsimp only
    rw [sum_counters, Int.cast_mul, mul_assoc, counters, ← Equiv.sum_comp hosted fun p => old _,
      ← Equiv.sum_comp hosted fun p => height _]
    rfl
  · rw [Fintype.sum_prod_type_right (α₂ := O)]
    simp only [counters, oldValue, Int.cast_mul, mul_assoc]

/-- **Only the kept colour causes traffic.** In a term that is not zero, the demand on the routers is bounded by the
squared lengths of the kept strings. -/
theorem tame (works : 𝓡.Works (step ·) R C₀ C B₁) {length : Label → Gen × Bool → ℕ}
    (short : ∀ w d s, T w d s ≠ 0 → ∀ k, (s k).length ≤ length d k)
    {x : Γ × O → Tile ((Γ × X → Label) × 𝓡.Outcome) Gen (Bits N) B'} (h : tileValue 𝒞.act (𝒞.entry B 𝓡 T) x ≠ 0) :
    𝓡.Tame R C₀ C (Fintype.card Γ * Fintype.card (X × Kept keep) *
      ∑ v, ∑ c, ∑ k : Kept keep, (length ((x v).1.1 c) (k.1, k.2) + 1) ^ 2) fun v => (x v).1.2 := by
  classical
  choose z _ hz using fun v => exists_ne_zero_of_sum_ne_zero (entry_ne_zero h v)
  let sent (o : O) (p : Γ) := bundle fun c (k : Kept keep) => (z (p, o) (.inl (c, k.1, k.2))).1
  have value (o : O) : 𝓡.value (step ·) (sent o) (fun p a => bundle (fun f k => (z (a, o) (.inr (f, k))).1) p)
      (fun p => ((x (p, o)).1.2, fun k => (x (p, o)).2 (k.1, k.2))) ≠ 0 :=
    ite_ne_right_iff.2 ⟨fun p g => by simpa only [𝒞.act_rest] using matched_of_tileValue h (p, o) g,
      prod_ne_zero_iff.2 fun p _ => (merge_ne_zero (hz (p, o))).2.2⟩
  have each (o : O) (p a : Γ) : (sent o p a).length ^ 2 ≤
      Fintype.card (X × Kept keep) * ∑ c, ∑ k : Kept keep, (length ((x (p, o)).1.1 (a, c)) (k.1, k.2) + 1) ^ 2 := by
    simp only [sent, bundle, length_pack]
    refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
    rw [Fintype.sum_prod_type]
    gcongr with c _ k _
    exact short _ _ _ ((merge_ne_zero (hz (p, o))).2.1 (a, c)) (k.1, k.2)
  refine (Router.Tame.sum fun o => works.tame (value o)).mono ?_
  rw [← mul_sum, mul_assoc, Fintype.sum_prod_type_right (α₂ := O)]
  refine Nat.mul_le_mul_left _ ((sum_le_sum fun o _ => sum_le_sum fun p _ => sum_le_sum fun a _ => each o p a).trans ?_)
  simp only [← mul_sum, Fintype.sum_prod_type (α₁ := Γ), le_refl]

end Covering

end ThresholdCircuits.Stage
