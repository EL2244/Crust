import ThresholdCircuits.Regions.Outcomes
import ThresholdCircuits.Regions.Rerouting

/-!
# Routers exist

An outcome consists of the lengths of the strings, and of a term of a rerouting that has room for these lengths. We
lower its weights by `2 N` for each token, so that the mass can be summed over all strings. The reroutings are so
precise that this adds little to the traffic that we allow.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Counters

variable {Γ G O α : Type} [Fintype Γ] {step : G → Γ → Γ} {B C₀ C c N : ℕ} {R : Rounds}

/-- Two families of strings are equal if they have the same lengths, and wires that have room for them agree. -/
theorem lengths_mul_tokenWires {y x : Γ × Γ → ℕ} {b b' : Γ → Γ → List (Bits N)} (room : ∀ e, y e ≤ x e)
    (sent : ∀ p a, (b p a).length = y (p, a)) :
    (if HaveLengths y b b' then 1 else 0) * tokenWires x (legTokens b b') = if b = b' then 1 else 0 := by
  rw [tokenWires, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h, same⟩ => funext₂ fun p a => ?_, ?_⟩ rfl rfl
  · refine List.ext_getElem ((h p a).1.trans (h p a).2.symm) fun i hi hi' => ?_
    simpa [legTokens, hi, hi'] using same ⟨(p, a), i, (hi.trans_eq (sent p a)).trans_le (room _)⟩
  · rintro rfl
    exact ⟨fun p a => ⟨sent p a, sent p a⟩, fun _ => rfl⟩

/-- **Guess the lengths, and then expand the wires** that have room for them. -/
theorem expands_lengths [DecidableEq Γ] {O : (Γ × Γ → Fin (B + 1)) → Type} [∀ y, Fintype (O y)] {r : ℕ}
    {x : (Γ × Γ → Fin (B + 1)) → Γ × Γ → ℕ} {κ : ∀ y, O y → Counters}
    {T : ∀ y, O y → (Wires (x y) ⊕ Wires (x y) → Bits N) → ℤ} (room : ∀ y e, (y e).1 ≤ x y e)
    (expands : ∀ y z, Expands r (tokenWires (x y) z) (κ y) (T y · z) 1) {b b' : Γ → Γ → List (Bits N)}
    (short : ∀ p a, (b p a).length ≤ B) :
    Expands r (if b = b' then 1 else 0) (fun o : Σ y, O y => κ o.1 o.2 + only .weight (-(2 * N * ∑ e, (o.1 e).1 : ℕ)))
      (fun o => (if HaveLengths (o.1 ·) b b' then 1 else 0) * T o.1 o.2 (legTokens b b'))
      (2 ^ (2 * N * ∑ p, ∑ a, (b' p a).length))⁻¹ := by
  let y₀ (e : Γ × Γ) : Fin (B + 1) := ⟨_, Nat.lt_succ_of_le (short e.1 e.2)⟩
  have unique {y : Γ × Γ → Fin (B + 1)} (h : HaveLengths (y ·) b b') : y = y₀ :=
    funext fun e => Fin.ext (h e.1 e.2).1.symm
  have mass (y : Γ × Γ → Fin (B + 1)) : |((if HaveLengths (y ·) b b' then 1 else 0 : ℤ) : ℝ)| * 1 ≤
      2 ^ (2 * N * ∑ e, (y e).1) * if y = y₀ then (2 ^ (2 * N * ∑ p, ∑ a, (b' p a).length))⁻¹ else 0 := by
    by_cases h : HaveLengths (y ·) b b'
    · rw [ite_eq_left h, ite_eq_left (unique h), Fintype.sum_prod_type (α₁ := Γ)]
      simp [(h _ _).2]
    · rw [ite_eq_right h, Int.cast_zero, abs_zero, zero_mul]
      split_ifs <;> positivity
  have all := Expands.sigma fun y => (((expands y (legTokens b b')).const_mul _).mono (mass y)).shift _
  rwa [Fintype.sum_ite_eq', Fintype.sum_eq_single y₀ fun y ne => by rw [ite_eq_right (mt unique ne), zero_mul],
    lengths_mul_tokenWires (room y₀) fun _ _ => rfl] at all

/-- The traffic `E` of a term is paid for by its excess, even after the weights have been lowered for `L` tokens. -/
theorem traffic_le_excess {E X L K : ℕ} {κ : Counters} (h : (E - X : ℝ) * (K * N : ℕ) ≤ R.excess κ)
    (total : R.total ≤ 1) (hK : 0 < K) (hN : 0 < N) :
    ((4 * E : ℕ) : ℝ) ≤ (4 * X + 8 * L : ℕ) +
      (R.scale (4 / (K * N : ℕ)) (by positivity)).excess (κ + only .weight (-(2 * N * L : ℕ))) := by
  rw [← sub_le_iff_le_add', Rounds.scale_excess, Rounds.excess_add, Rounds.excess_only_weight, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have lowered := mul_le_mul_of_nonneg_right (total.trans (Nat.one_le_cast.2 hK)) (2 * N * L).cast_nonneg
  push_cast at h lowered ⊢
  linarith only [h, lowered]

variable [Fintype G]

/-- Each edge has two ends. -/
theorem sum_edgeAt (invol : ∀ g a, step g (step g a) = a) (f : G × Γ → ℕ) :
    ∑ p, ∑ k, f (edgeAt step p k) = 2 * ∑ e, f e := by
  rw [sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_bool, two_mul]
  exact congrArg _ ((Function.Involutive.bijective (invol g)).sum_comp fun p => f (g, p))

variable [DecidableEq Γ]

namespace Outcomes

variable [Fintype O] {𝒪 : Outcomes step N O} {p₀ : Γ}

/-- An outcome is tame if its volume is linear in its load, and the traffic on its edges is paid for. -/
theorem tame {o : O} {c₁ : ℕ} (invol : ∀ g a, step g (step g a) = a) (volume : 𝒪.volume o ≤ c₁ * (∑ e, 𝒪.load o e + 1))
    (traffic : ((4 * ∑ e, 𝒪.edges o e ^ 2 : ℕ) : ℝ) ≤
      (4 * (C₀ * Fintype.card Γ * ∑ e, 𝒪.load o e ^ 2 + C) + 8 * ∑ e, 𝒪.load o e : ℕ) + R.excess (𝒪.counters o))
    (hc : 4 * Fintype.card (G × Γ) + 4 * C + c₁ ^ 2 * (2 * (Fintype.card (Γ × Γ) + 1)) ≤ c) :
    (𝒪.router p₀).Tame R (4 * C₀ + 9) c (Fintype.card Γ * ∑ e, 𝒪.load o e ^ 2) fun p : Γ => (p, o) := by
  have pos : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨p₀⟩
  constructor
  · have counters : ∑ p, (𝒪.router p₀).counters (p, o) = 𝒪.counters o := Fintype.sum_ite_eq' p₀ _
    have count : ∑ p, (𝒪.router p₀).traffic (p, o) + (4 * C + 8 * ∑ e, 𝒪.load o e) ≤
        4 * ∑ e, 𝒪.edges o e ^ 2 + 9 * (Fintype.card Γ * ∑ e, 𝒪.load o e ^ 2) + Fintype.card Γ * c := by
      have edges := sum_le_sum (s := univ) fun e _ => show (𝒪.edges o e + 1) ^ 2 ≤ 2 * 𝒪.edges o e ^ 2 + 2 by
        linarith only [two_mul_le_add_sq (𝒪.edges o e) 1]
      have received := sum_le_sum (s := univ) fun p _ =>
        sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => 𝒪.load o (a, p))
      have linear := (sum_le_sum (s := univ) fun e _ => Nat.le_self_pow two_ne_zero (𝒪.load o e)).trans
        (Nat.le_mul_of_pos_left _ pos)
      rw [sum_add_distrib (g := fun _ => 2), ← mul_sum, sum_const, card_univ, smul_eq_mul] at edges
      rw [← mul_sum, ← Fintype.sum_prod_type_right fun e => 𝒪.load o e ^ 2, card_univ] at received
      change ∑ p, (∑ k, (𝒪.edges o (edgeAt step p k) + 1) ^ 2 + (∑ a, 𝒪.load o (a, p)) ^ 2) + _ ≤ _
      rw [sum_add_distrib, sum_edgeAt invol fun e => (𝒪.edges o e + 1) ^ 2]
      linarith only [edges, received, linear, le_self_add.trans hc, Nat.le_mul_of_pos_left c pos]
    rw [← Nat.cast_le (α := ℝ)] at count
    rw [counters]
    push_cast at count traffic ⊢
    linarith only [count, traffic]
  · have square : (∑ e, 𝒪.load o e + 1) ^ 2 ≤ 2 * (Fintype.card (Γ × Γ) + 1) * (∑ e, 𝒪.load o e ^ 2 + 1) := by
      have cauchy := sq_sum_le_card_mul_sum_sq (s := univ) (f := 𝒪.load o)
      rw [card_univ] at cauchy
      linarith only [cauchy, two_mul_le_add_sq (∑ e, 𝒪.load o e) 1,
        Nat.zero_le (Fintype.card (Γ × Γ) + ∑ e, 𝒪.load o e ^ 2)]
    have each : 𝒪.volume o ^ 2 ≤ c * (∑ e, 𝒪.load o e ^ 2 + 1) :=
      calc _ ≤ c₁ ^ 2 * (∑ e, 𝒪.load o e + 1) ^ 2 := (Nat.pow_le_pow_left volume 2).trans_eq (mul_pow ..)
        _ ≤ _ := (Nat.mul_le_mul_left _ square).trans
          ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (le_add_self.trans hc)))
    refine (sum_le_sum fun _ _ => each).trans_eq ?_
    rw [sum_const, card_univ, smul_eq_mul]
    ring

/-- The router works if the networks expand the wires, and each outcome is tame. -/
theorem works [DecidableEq G] (poincare : Poincare step 1) (invol : ∀ g a, step g (step g a) = a)
    (volume : ∀ o, 𝒪.volume o ≤ C * (B + 1))
    (expands : ∀ b b' : Γ → Γ → List (Bits N), (∀ p a, (b p a).length ≤ B) →
      Expands R.count (if b = b' then 1 else 0) 𝒪.counters
        (fun o => (if HaveLengths (𝒪.load o) b b' then 1 else 0) * 𝒪.value o (legTokens b b'))
        (2 ^ (2 * N * ∑ p, ∑ a, (b' p a).length))⁻¹)
    (tame : ∀ o, (𝒪.router p₀).Tame R C₀ C (Fintype.card Γ * ∑ e, 𝒪.load o e ^ 2) fun p : Γ => (p, o)) :
    (𝒪.router p₀).Works step R C₀ C B where
  volume_le o := volume o.2
  expands _ hB' b b' short :=
    have room (o e) := ((𝒪.router p₀).edge_le (Prod.snd e, o) (e.1, true)).trans ((volume o).trans hB')
    (expands b b' short).regroup fun φ _ => sum_value poincare.connected room invol φ
  tame {_ b _ _} nonzero := by
    obtain ⟨o, lengths, same⟩ := agree poincare.connected nonzero
    have squares : ∑ p, ∑ a, (b p a).length ^ 2 = ∑ e, 𝒪.load o e ^ 2 := by
      simp only [Fintype.sum_prod_type, (lengths _ _).1]
    rw [squares]
    exact (funext fun p => (same p).1.symm) ▸ tame o

end Outcomes

/-- **Reroutings of all multiples of the rerouting loads make a router** for strings of `B` tokens, provided that one
token can name an outcome. The constant `c` depends only on the cluster and its rerouting loads. -/
theorem exists_router [Nonempty Γ] [DecidableEq G] (poincare : Poincare step 1) (invol : ∀ g a, step g (step g a) = a)
    {x : α → Γ × Γ → ℕ} {traffic : α → ℕ} (covers : Covers x traffic C₀ C) (M : ℕ) :
    ∀ᶠ c in Filter.atTop, ∀ {K N B H s m count few : ℕ} {code : Code (Bits N)} {R : Rounds},
      (∀ a t, 1 ≤ t → t ≤ c * (B + 1) →
        IsRerouting code step R (x a) (traffic a) M t (K * N) ⟨H * t ^ 2, s, m * t⟩ count few) →
      R.total ≤ 1 → code.CostsAtMost s m → 0 < K → B < N → N ^ c * count ≤ 2 ^ N →
      ∃ 𝓡 : Router Γ G N, 𝓡.Works step (R.scale (4 / (K * N : ℕ)) (by positivity)) (4 * C₀ + 9) c B ∧
        𝓡.Costs code H (c * s) (c * m) (c * (N ^ c * count)) (few + 2 * N * (c * N)) := by
  obtain ⟨p₀⟩ := ‹Nonempty Γ›
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = (C + 1) * (M + 1) + 1 := ⟨_, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop (Fintype.card Γ + Fintype.card (Γ × Γ) + Fintype.card (G × Bool) + 2 +
    c₁ * (Fintype.card (Γ × Γ) + 1) + (4 * Fintype.card (G × Γ) + 4 * C + c₁ ^ 2 * (2 * (Fintype.card (Γ × Γ) + 1))))]
    with c hc K N B H s m count few code R reroute total letter hK hB fits
  -- For each list `y` of lengths, take `t y` times the load `a y`, and its rerouting.
  choose a t t_pos t_le room covered using fun y : Γ × Γ → Fin (B + 1) => covers (y ·)
  have load_le (y : Γ × Γ → Fin (B + 1)) : ∑ e, (y e).1 ≤ Fintype.card (Γ × Γ) * B :=
    (sum_le_sum fun e _ => (y e).is_le).trans (sum_const _).le
  have copies (y) : t y ≤ c * B + c :=
    (t_le y).trans (add_le_add ((load_le y).trans (Nat.mul_le_mul_right B (by omega))) (by omega))
  choose O _ κ T card expands terms using fun y => reroute (a y) (t y) (t_pos y) (copies y)
  choose bounded n n_le net excess using terms
  choose node cost reads value using net
  have outcomes : Fintype.card (Σ y, O y) ≤ N ^ c * count := by
    refine Fintype.card_sigma.trans_le ((sum_le_sum fun y _ => card y).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  let 𝒪 : Outcomes step N (Σ y, O y) :=
    { name := (Function.Embedding.nonempty_of_card_le ((outcomes.trans fits).trans (by simp))).some
      counters o := κ o.1 o.2 + only .weight (-(2 * N * ∑ e, (o.1 e).1 : ℕ))
      load o e := o.1 e
      room o e := t o.1 * x (a o.1) e
      edges o := n o.1 o.2
      units o := t o.1
      node o := node o.1 o.2
      reads o := reads o.1 o.2 }
  have volume (o) : 𝒪.volume o ≤ c₁ * (∑ e, (o.1 e).1 + 1) := by
    show ∑ e, n o.1 o.2 e + 1 + ∑ e, (o.1 e).1 + t o.1 ≤ _
    rw [hc₁]
    linarith only [n_le o.1 o.2, Nat.mul_le_mul_right (M + 1) (t_le o.1), Nat.zero_le (C * (M + 1) * ∑ e, (o.1 e).1),
      Nat.zero_le M]
  refine ⟨𝒪.router p₀, 𝒪.works poincare invol (fun o => (volume o).trans ?_) (fun b b' short => ?_) fun o => ?_,
    (𝒪.costs (c := c) (fun o => cost o.1 o.2) (fun o => (bounded _ _).add (bounded_only ?_)) letter (by omega)).mono
      le_rfl le_rfl le_rfl (Nat.mul_le_mul (by omega) outcomes)⟩
  · linarith only [Nat.mul_le_mul_left c₁ (load_le o.1), Nat.zero_le (c₁ * (B + Fintype.card (Γ × Γ))),
      Nat.mul_le_mul_right (B + 1) (show c₁ * (Fintype.card (Γ × Γ) + 1) ≤ c by omega)]
  · exact (expands_lengths room expands short).equiv (.refl _) (fun _ => rfl) fun o => congrArg _ (value o.1 o.2 _).symm
  · refine 𝒪.tame (C := C) invol (volume o) (traffic_le_excess (le_trans ?_ (excess o.1 o.2)) total hK (by omega))
      (le_add_self.trans hc)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (mod_cast covered o.1) _) (Nat.cast_nonneg _)
  · rw [abs_neg, Nat.abs_cast, Nat.cast_le]
    exact Nat.mul_le_mul_left _ ((load_le _).trans (Nat.mul_le_mul (by omega) hB.le))

end ThresholdCircuits
