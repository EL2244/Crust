import ThresholdCircuits.Regions.Loads
import ThresholdCircuits.Regions.Router

/-!
# Rerouting a multiple of a load

There are two ways to reroute `t` times a rerouting load. One scheme of `t` times the width suits formulas that read
bits (`of_scheme`). For formulas that read whole tokens, we split the entries of a single scheme into digits, so that
its nodes are tables (`digits`), and put `t` such schemes side by side (`parallel`).
-/

noncomputable section

namespace ThresholdCircuits

open Finset Counters

variable {Γ G : Type} [Fintype Γ] {N : ℕ}

/-- `x e` wires of tokens between the two vertices `e`. -/
def tokenWires (x : Γ × Γ → ℕ) (z : Wires x ⊕ Wires x → Bits N) : ℤ := if ∀ w, z (.inl w) = z (.inr w) then 1 else 0

variable [DecidableEq Γ] [Fintype G] [DecidableEq G]

/-- `t` times the load `x` expands into `count` networks on the edges, with at most `t M` tokens each. Their traffic
exceeds `t ^ 2 * traffic` by at most their excess, counted in multiples of `unit`. -/
def IsRerouting (code : Code (Bits N)) (step : G → Γ → Γ) (R : Rounds) (x : Γ × Γ → ℕ) (traffic M t unit : ℕ) (c : Cost)
    (count few : ℕ) : Prop :=
  ExpandsInto R.count (tokenWires (t * x ·)) 1 count fun κ T => κ.Bounded few ∧ ∃ n, ∑ e, n e ≤ t * M ∧
    TokenNet code step (endLoc Sigma.fst) n c T ∧ ((∑ e, n e ^ 2 : ℕ) - t ^ 2 * traffic) * unit ≤ R.excess κ

namespace IsRerouting

variable {code : Code (Bits N)} {step : G → Γ → Γ} {R : Rounds} {x : Γ × Γ → ℕ}
  {traffic M t unit count count' few few' K : ℕ} {c c' : Cost}

theorem mono (h : IsRerouting code step R x traffic M t unit c count few) (hc : c ≤ c') (hcount : count ≤ count')
    (hfew : few ≤ few') : IsRerouting code step R x traffic M t unit c' count' few' :=
  ExpandsInto.mono h le_rfl hcount fun _ _ ⟨hκ, n, le, net, ex⟩ => ⟨hκ.mono hfew, n, le, net.mono hc, ex⟩

/-- A scheme of width `t N` is a rerouting, if each failure raises the traffic by at most `M`. -/
theorem of_scheme {B γ b} (h : IsScheme univ (loadOn id x) B γ R b (t * K) (t * N))
    (hB : ∀ o ∈ B, ∃ n, o.1 = loadOn (edgeEnds step) n ∧ ∑ e, n e ≤ M ∧ (∑ e, n e ^ 2 : ℕ) - traffic ≤ M * (o.2 - γ)) :
    IsRerouting (bitCode N) step (R.scale M M.cast_nonneg) x traffic M t (K * N)
      (b.cost (t * K) (t * N) + .times (t * M * N) ⟨0, 1, 1⟩) (b.size (t * N)) (b.size (t * N)) := by
  let W := Wires (t * x ·)
  let bits (z : W ⊕ W → Bits N) : W × Fin N ⊕ W × Fin N → Bool :=
    Sum.elim (fun w => z (.inl w.1) w.2) fun w => z (.inr w.1) w.2
  have wires : tokenWires (t * x ·) = fun z => wireTensor (W × Fin N) (bits z) :=
    funext fun z => if_congr ⟨fun h w => congrFun (h w.1) w.2, fun h w => funext fun j => h (w, j)⟩ rfl rfl
  rw [IsRerouting, wires]
  refine (h _ _ (loadOf_wires id x t N)).comp bits fun κ T ⟨hκ, o, ho, net, ex⟩ => ?_
  obtain ⟨n, e, le, failures⟩ := hB o ho
  rw [e] at net
  have tokens := TokenNet.of_net (N := N) (loc := endLoc (W := W) Sigma.fst)
    (net.rename (Sum.elim (Prod.map Sum.inl id) (Prod.map Sum.inr id)) (by rintro (_ | _) <;> rfl))
  refine ⟨hκ, _, (mul_sum ..).ge.trans (Nat.mul_le_mul_left t le),
    (tokens.mono ?_).congr fun z => congrArg T (funext (by rintro (_ | _) <;> rfl)), ?_⟩
  · have : t * (∑ e, n e) * N ≤ t * M * N := by gcongr
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times]
    omega
  · simp only [mul_pow, ← mul_sum, Rounds.scale_excess]
    replace ex := mul_le_mul_of_nonneg_left ex M.cast_nonneg
    replace failures := mul_le_mul_of_nonneg_right failures (by positivity : (0 : ℝ) ≤ t * K * (t * N))
    push_cast at ex failures ⊢
    linarith only [ex, failures]

/-- One more round, which is exact and free, splits the entries into binary digits. -/
theorem digits {D : ℕ} (h : IsRerouting code step R x traffic M 1 unit c count few) (hD : 2 * ∑ e, x e + M ≤ D) :
    IsRerouting (wordCode N) step (R.append (.free 1)) x traffic M 1 unit ⟨0, 2 ^ ((D + 2) * (N + 1)), D + 2⟩
      (count * (c.height + 1) ^ Fintype.card Γ)
      (few + (Fintype.card Γ * c.height + (N * M + c.height * Fintype.card Γ) + count)) := by
  refine ExpandsInto.bind (n' := 1) h count.lt_two_pow_self.le fun κ T ⟨hκ, n, le, net, ex⟩ =>
    .shift (N * M + c.height * Fintype.card Γ) ?_
  obtain ⟨part, sum, nets⟩ := net.digits (D := D) (by simp; omega)
  let place (e : Γ → Fin (c.height + 1)) : ℕ := ∑ p, (e p).1
  have expands (z) : Expands 1 (T z) (fun e => only .exponent (place e)) (part · z) |(T z : ℝ)| :=
    .of_eq _ (by simp only [zpow_natCast]; exact_mod_cast sum z)
  have natural (k) (a : ℕ) : (only k (-a)).Bounded a := bounded_only (by rw [abs_neg, Nat.abs_cast])
  refine ⟨_, inferInstance, _, part, by simp, fun z => (expands z).mono ?_, fun e => ⟨?_, n, le, nets e, ?_⟩⟩
  · have tokens : ∑ e, n e ≤ M := by omega
    have bound : |T z| ≤ 2 ^ (N * M + c.height * Fintype.card Γ) :=
      (net.abs_le z).trans (pow_le_pow_right₀ one_le_two (by gcongr))
    rw [mul_one]
    exact_mod_cast bound
  · refine (hκ.mono le_self_add).append ((((bounded_only ?_).add (natural _ _)).add (natural _ _)).mono le_add_self)
    rw [Nat.abs_cast, Nat.cast_le]
    exact (sum_le_sum fun p _ => (e p).is_le).trans (sum_const _).le
  · rwa [Rounds.append_excess, Rounds.free_excess, add_zero]

/-- `t` reroutings side by side. Each must be `t` times as precise, since the traffic is a sum of squares. -/
theorem parallel (h : IsRerouting code step R x traffic M 1 (t * unit) c count few) :
    IsRerouting code step R x traffic M t unit (c.times t) (count ^ t) (t * few) := by
  obtain ⟨O, _, κ, T, card, expands, terms⟩ := h
  choose hκ n le net ex using terms
  have j (e) : Fin t × Fin (1 * x e) ≃ Fin (t * x e) := Fintype.equivOfCardEq (by simp)
  let wire (a : Fin t) (w : Wires (1 * x ·)) : Wires (t * x ·) := ⟨w.1, j w.1 (a, w.2)⟩
  have onto (w : Wires (t * x ·)) : ∃ a w', wire a w' = w :=
    ⟨((j w.1).symm w.2).1, ⟨w.1, ((j w.1).symm w.2).2⟩, congrArg (Sigma.mk w.1) ((j w.1).apply_symm_apply w.2)⟩
  have split (z : Wires (t * x ·) ⊕ Wires (t * x ·) → Bits N) :
      tokenWires (t * x ·) z = ∏ a, tokenWires (1 * x ·) fun i => z (i.map (wire a) (wire a)) := by
    simp only [tokenWires, Fintype.prod_boole]
    have same : (∀ w, z (.inl w) = z (.inr w)) ↔ ∀ a w, z (.inl (wire a w)) = z (.inr (wire a w)) :=
      ⟨fun h a w => h _, fun h w => let ⟨a, w', e⟩ := onto w; e ▸ h a w'⟩
    split_ifs with all each each
    exacts [rfl, absurd (same.1 all) each, absurd (same.2 each) all, rfl]
  refine ⟨Fin t → O, inferInstance, fun o => ∑ a, κ (o a), fun o z => ∏ a, T (o a) fun i => z (i.map (wire a) (wire a)),
    by simpa using Nat.pow_le_pow_left card t, fun z => ?_, fun o => ⟨?_, (∑ a, n (o a) ·), ?_, ?_, ?_⟩⟩
  · rw [split]
    exact (Expands.prod fun a => expands fun i => z (i.map (wire a) (wire a))).mono prod_const_one.le
  · simpa using Bounded.sum univ fun a => hκ (o a)
  · exact sum_comm.trans_le ((sum_le_sum fun a _ => le (o a)).trans (by simp))
  · exact (TokenNet.prod (fun a => net (o a)) _ (by rintro a (_ | _) <;> rfl)).mono (by rw [Fintype.card_fin])
  · have cauchy := sum_le_sum (s := univ) fun e _ => sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => n (o a) e)
    rw [← mul_sum, sum_comm (f := fun e a => n (o a) e ^ 2), card_fin] at cauchy
    replace cauchy := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 cauchy) unit.cast_nonneg
    have total := sum_le_sum (s := univ) fun a _ => ex (o a)
    rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Rounds.excess_sum] at total
    push_cast at cauchy total ⊢
    linarith only [cauchy, total]

end IsRerouting

end ThresholdCircuits
