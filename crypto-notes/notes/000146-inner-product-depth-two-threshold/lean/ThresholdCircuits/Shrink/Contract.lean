import ThresholdCircuits.Shrink.Path
import ThresholdCircuits.Shrink.Magnitudes
import ThresholdCircuits.Formulas.Totals
import ThresholdCircuits.Networks.Wires
import ThresholdCircuits.Geometry.Statements

/-!
# From a network of constant size to formulas

A thin network gives formulas whose degree is proportional to the number of inputs. We also need something to fall back
on when an uncrossing has failed: any network whose nodes have few wires gives formulas whose degree is quadratic in the
number of nodes.
-/

namespace ThresholdCircuits.Shrink

open Finset Filter Shared Magnitude

variable {V W Ω ι : Type} {N L h : ℕ} {y : Load V} {cells : Ω → ι → ℕ}

theorem countP_loadOf [Fintype W] (ends : W → V × V) (p : V × V → Prop) [DecidablePred p] :
    (loadOf ends).countP p = #{w | p (ends w)} := by
  rw [loadOf_eq_map, Multiset.countP_map]; rfl

variable [Fintype V]

/-- The nodes of a network whose legs at each point hold one number. -/
theorem exists_nodes [Fintype W] [DecidableEq W] {c : Cost} {G : (V × Fin N → Bool) → ℤ} (net : Net univ Prod.fst y c G)
    {ends : W → V × V} (le : y ≤ loadOf ends) (number : ℕ → Bits N) (input : V → Option ι) :
    ∃ φ : Nodes ends c.height, ∀ x, (G fun p => number ((input p.1).elim 0 x) p.2) = φ.value input x := by
  obtain ⟨F, ⟨f, cheap, reads, eF⟩, e⟩ := net.on_wires le (by simp [Within])
  refine ⟨⟨fun v a u => f v (Sum.elim (fun p => number a p.2) u), fun v a u u' h => reads v ?_,
    fun v _ _ => (cheap v).1 _⟩, fun x => (e _).trans (sum_congr rfl fun u _ => ?_)⟩
  · rintro (_ | w) sees
    exacts [rfl, h w sees]
  · refine (eF _).trans (prod_congr rfl fun v _ => reads v ?_)
    rintro (p | _) sees
    exacts [congrArg (fun v => number ((input v).elim 0 x) p.2) sees, rfl]

variable [DecidableEq V]

theorem countP_eq_sum (p : V × V → Prop) [DecidablePred p] (y : Load V) :
    y.countP p = ∑ e, if p e then y.count e else 0 := by
  simp only [Multiset.countP_eq_card_filter, ← Multiset.sum_count_eq_card fun e _ => mem_univ e, Multiset.count_filter]

theorem card_le_of_degree {Δ : ℕ} (h : ∀ v, degree y v ≤ Δ) : y.card ≤ Fintype.card V * Δ := by
  have starts : y.card = ∑ v, y.countP (·.1 = v) := by
    clear h
    induction y using Multiset.induction_on <;> simp [Multiset.countP_cons, sum_add_distrib, *]
  exact starts.trans_le ((sum_le_sum fun v _ => le_self_add.trans (h v)).trans (sum_const _).le)

/-- The wires can be grouped into bundles of `T`, with few bundles at each point. -/
theorem exists_bundles {T : ℕ} (T0 : 0 < T) (h : ∀ v, degree y v ≤ T * Fintype.card V) :
    ∃ (W : Type) (_ : Fintype W) (ends : W → V × V),
      y ≤ T • loadOf ends ∧ ∀ v, degree (loadOf ends) v ≤ 3 * Fintype.card V := by
  obtain ⟨W, _, ends, e⟩ := exists_loadOf (∑ e, (y.count e / T + 1) • ({e} : Load V))
  have count (a : V × V) : (loadOf ends).count a = y.count a / T + 1 := by
    simp [e, Multiset.count_sum', Multiset.count_singleton]
  refine ⟨W, inferInstance, ends, Multiset.le_iff_count.2 fun a => ?_, fun v => Nat.le_of_mul_le_mul_left ?_ T0⟩
  · simpa [count] using (Nat.lt_mul_div_succ _ T0).le
  have side (p : V × V → Prop) [DecidablePred p] :
      T * (loadOf ends).countP p ≤ y.countP p + T * ∑ e, if p e then 1 else 0 := by
    simp only [countP_eq_sum, count, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun a _ => by split_ifs <;> simp [mul_add, Nat.mul_div_le]
  have starts := side (·.1 = v)
  have stops := side (·.2 = v)
  have low := h v
  rw [Fintype.sum_prod_type_right] at starts
  rw [Fintype.sum_prod_type] at stops
  simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, smul_eq_mul, degree] at starts stops low ⊢
  linarith only [starts, stops, low]

/-- If each node has `d` bundles of wires, which fit into one cell together, then each node is a table, and a formula
can sum over one cell for each bundle. -/
theorem Nodes.digits_of_bundles [Fintype W] [DecidableEq W] {ends : W → V × V} {T d : ℕ}
    (φ : Nodes (fun w : W × Fin T => ends w.1) h) (input : V → Option ι) (small : ∀ ω i, cells ω i < 2 ^ L)
    (few : ∀ v, degree (loadOf ends) v ≤ d) (fits : T * d ≤ L) :
    Digits cells (Fintype.card V * (2 ^ L * (2 ^ L + 1 + (2 ^ L * (d * 2 ^ T + 1 + 2) + 1)) + 1) + 1 +
      Fintype.card W * 2 ^ T) (Fintype.card V * (d + 4) + 1 + Fintype.card W) ((h + 1) ^ Fintype.card V)
      fun ω => φ.value input (cells ω) := by
  have word : Bits T ≃ Fin (2 ^ T) := Fintype.equivOfCardEq (by simp)
  let words : (W × Fin T → Bool) ≃ (W → Fin (2 ^ T)) := (Equiv.curry ..).trans ((Equiv.refl W).arrowCongr word)
  let both (p : Ω × (W × Fin T → Bool)) := Sum.elim (cells p.1) fun w => (words p.2 w : ℕ)
  refine .sum_cells words (.prod univ fun v => .of_tables (fun _ => φ.abs_le ..) fun δ sign => ?_)
  have card : Fintype.card {w // (ends w).1 = v ∨ (ends w).2 = v} ≤ d := by
    rw [Fintype.card_subtype, filter_or]
    exact (card_union_le ..).trans (by simpa only [degree, countP_loadOf] using few v)
  have table (a : ℕ) : Cheap both (2 ^ L * (d * 2 ^ T + 1 + 2) + 1) (d + 2) fun p => δ (φ.entry v a p.2) := by
    refine (Cheap.table (cells := both) (n := 2 ^ T) (c := 1) (κ := {w // (ends w).1 = v ∨ (ends w).2 = v}) (.inr ·.1)
      (fun _ _ => Fin.isLt _) (fun _ => sign _) fun p p' e => ?_).mono ?_ (by omega)
    · exact congrArg δ (φ.reads v a fun w hw => congrFun (word.injective (Fin.ext (e ⟨w.1, hw⟩))) w.2)
    · gcongr ?_ * (?_ * _ + 1 + 2) + 1
      exact (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left T card).trans fits))
  obtain _ | i := input v
  · exact (table 0).mono (le_add_right (le_add_self.trans (Nat.le_mul_of_pos_left _ L.two_pow_pos))) (by omega)
  · exact (Cheap.branch (cells := both) (fun _ : Unit => .inl i) (fun p _ => small p.1 i)
      (f := fun a p => δ (φ.entry v (a ()) p.2)) fun a => table _).mono (by simp) (by simp; omega)

/-- **A network whose nodes have few wires gives formulas.** Their degree is at most quadratic in the number `k` of
nodes, and it is linear in the number of inputs if the network is thin. -/
theorem eventually_digits : ∀ᶠ c in atTop,
    ∀ {V Ω ι : Type} [Fintype V] [DecidableEq V] [Nonempty V] {N Δ σ k H : ℕ} {y : Load V} {cost G}
      {cells : Ω → ι → ℕ} (input : V → Option ι) (number : ℕ → Bits N) (_net : Net univ Prod.fst y cost G)
      (_nodes : Fintype.card V = k) (_low : ∀ v, degree y v ≤ Δ) (_height : cost.height ≤ H)
      (_small : ∀ ω i, cells ω i < mag σ) (_room : 3 * (Δ + k) ≤ 2 ^ σ),
      ∃ e ≤ k * (k * Δ), ∃ m ≤ 12 * k ^ 2, (IsThin (2 ^ σ) y → m ≤ 6 * (#{v | (input v).isSome} + 1)) ∧
        Digits cells (mag (σ + c)) m ((k * Δ + H * k + 1) ^ (k + 1))
          fun ω => 2 ^ e * G fun p : V × Fin N => number ((input p.1).elim 0 (cells ω)) p.2 := by
  filter_upwards [eventually_le_mag_add (P := fun Y => Y * (tripleSize Y + Y)) (by unfold tripleSize; fun_prop),
    eventually_le_mag_add (P := fun Y => Y * (Y * (Y + 1 + (Y * (Y * Y + 1 + 2) + 1)) + 1) + 1 + Y * Y * Y)
      (by fun_prop)] with c thinSize thickSize
  intro V Ω ι _ _ _ N Δ σ k H y cost G cells input number net nodes low height small room
  have k0 : 0 < k := nodes ▸ Fintype.card_pos
  have square := Nat.le_self_pow two_ne_zero k
  have : 2 ^ σ < mag σ := Nat.lt_two_pow_self
  by_cases thin : IsThin (2 ^ σ) y
  · obtain ⟨W, _, ends, rfl⟩ := exists_loadOf y
    have := Classical.decEq W
    obtain ⟨order, inj, cuts⟩ := thin
    obtain ⟨φ, value⟩ := exists_nodes net le_rfl number input
    obtain ⟨e, he, digits⟩ := φ.digits_of_thin (input := input) inj small (by simpa only [countP_loadOf] using cuts) rfl
    have wires := (card_loadOf ends).ge.trans (card_le_of_degree low)
    have inputs := card_le_univ {v | (input v).isSome}
    rw [nodes] at he digits wires inputs
    refine ⟨e, he.trans (by gcongr), _, by omega, fun _ => le_rfl,
      (digits.mono ?_ le_rfl (by gcongr; omega)).congr fun ω => by rw [value]⟩
    exact (Nat.mul_le_mul_right _ (by omega)).trans (thinSize σ)
  obtain ⟨T, T0, wide, narrow⟩ : ∃ T, 0 < T ∧ Δ ≤ T * k ∧ T * (3 * k) ≤ 2 ^ σ :=
    ⟨Δ / k + 1, Nat.succ_pos _, by linarith only [Nat.lt_mul_div_succ Δ k0],
      by linarith only [Nat.mul_div_le Δ k, room]⟩
  obtain ⟨W, _, ends, fits, few⟩ := exists_bundles T0 fun v => (low v).trans (nodes ▸ wide)
  have := Classical.decEq W
  obtain ⟨φ, value⟩ :=
    exists_nodes net (ends := fun w : W × Fin T => ends w.1) (by simpa [loadOf_fst] using fits) number input
  rw [nodes] at few
  have digits := φ.digits_of_bundles input small few narrow
  have wires := (card_loadOf ends).ge.trans (card_le_of_degree few)
  have bundle : 2 ^ T ≤ mag σ := two_pow_le_mag ((Nat.le_mul_of_pos_right T (by omega)).trans narrow)
  rw [nodes] at digits wires
  refine ⟨0, by simp, 12 * k ^ 2, le_rfl, fun h => absurd h thin, (digits.mono (le_trans ?_ (thickSize σ))
    (by linarith only [wires, square, k0]) ?_).congr fun ω => by rw [value, pow_zero, one_mul]⟩
  · have : Fintype.card W ≤ mag σ * mag σ := wires.trans (Nat.mul_le_mul (by omega) (by omega))
    rw [← mag]
    gcongr ?_ * (_ * (_ + (_ * (?_ * ?_ + 1 + 2) + 1)) + 1) + 1 + ?_ * ?_ <;> omega
  · have := Nat.le_mul_of_pos_right H k0
    gcongr ?_ ^ ?_ <;> omega

end ThresholdCircuits.Shrink
