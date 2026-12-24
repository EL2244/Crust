import CircuitBounds.Lifting.Forcing
import CircuitBounds.Lifting.LookupTable
import CircuitBounds.Masking
/-!
# From resolution width to bounded-depth Frege size (Section 10)

Wrap a circuit `U` in `2d - 1` layers of masking. Fixing their keys from the outside in removes the layers from the circuit
and the levels from a short refutation. What is left is a refutation for `U` in which a few questions settle each line, and
that is impossible if `U` can bluff.
-/
namespace CircuitBounds
open ProofSystems Frege
variable {n h : ℕ}

theorem SeededCircuit.tau_width (U : SeededCircuit n) (f : Input n → Bool) : (U.tau f).WidthAtMost 3 := by
  rintro _ ⟨α, g, rfl⟩
  choose atom value using U.nodeValue_isAtomic f α
  refine ⟨[atom (.gate g), atom (U.circuit.arg g 0), atom (U.circuit.arg g 1)], le_rfl, fun y y' same => ?_⟩
  simp only [List.forall_mem_cons, value, Node.value.eq_3] at same
  simp only [constraint, Circuit.CorrectAt, same.1, same.2.1, same.2.2.1]
  exact id

theorem Switches.reducesTo {V V' : Type} {μ : Law (Projection V' V)} {Ψ' : Constraints V'} {Ψ : Constraints V} {k : ℕ}
    (switches : Switches μ Ψ' Ψ k h) : Ψ'.ReducesTo Ψ :=
  let ⟨ρ, mem⟩ := Finset.nonempty_of_sum_ne_zero (μ.sum_support_mass.trans_ne one_ne_zero)
  ⟨ρ, switches.reduces ρ mem⟩

theorem Constraints.ReducesTo.trans {V V' V'' : Type} {Ψ'' : Constraints V''} {Ψ' : Constraints V'} {Ψ : Constraints V} :
    Ψ''.ReducesTo Ψ' → Ψ'.ReducesTo Ψ → Ψ''.ReducesTo Ψ :=
  fun ⟨_, first⟩ ⟨_, second⟩ => ⟨_, first.trans second⟩

/-- A layer against the width `k = O(hᵉ)` multiplies the size by `B ^ (5 (e + 1))`, where `B = O(h)`. -/
theorem one_layer : ∃ C : ℕ, ∀ {n h B : ℕ}, 0 < h → n ≤ h → C * h < B → ∀ (k e : ℕ) (U : SeededCircuit n),
    h ≤ k → k ≤ 21 * h ^ e → e ≤ 2 → B ^ (5 * (e + 1)) * U.size ≤ 2 ^ h →
    ∃ U' : SeededCircuit n, U'.size ≤ B ^ (5 * (e + 1)) * U.size ∧ ∀ f, ∃ μ, Switches μ (U'.tau f) (U.tau f) k h := by
  obtain ⟨C₀, switching⟩ := switching_lemma
  refine ⟨C₀ * 21 ^ 5, fun {n h B} pos hn large k e U lower upper two fits => ?_⟩
  have growth : C₀ * (h * k) ^ 5 * U.size ≤ B ^ (5 * (e + 1)) * U.size := Nat.mul_le_mul_right _ <| calc
    C₀ * (h * k) ^ 5 ≤ C₀ * (h * (21 * h ^ e)) ^ 5 := by gcongr
    _ = C₀ * 21 ^ 5 * h ^ (5 * (e + 1)) := by ring
    _ ≤ (C₀ * 21 ^ 5) ^ (5 * (e + 1)) * h ^ (5 * (e + 1)) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ ≤ B ^ (5 * (e + 1)) := by rw [← mul_pow]; exact Nat.pow_le_pow_left large.le _
  obtain ⟨U', size, switches⟩ := switching U pos hn lower
    (upper.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos two))) (growth.trans fits)
  exact ⟨U', size.trans growth, switches⟩

/-- Let a CNF reduce to τ_f(U'), and take fewer than `2ʰ / 43h²` formulas in its variables. Then those of depth at most `d` get
trees of height `21h²` in the variables of τ_f(U). -/
def SeededCircuit.Flattens (U' U : SeededCircuit n) (h d : ℕ) : Prop :=
  ∀ (f : Input n → Bool) {W : Type} (Φ : CNF W) (subs : Finset (Formula W)), (Constraints.ofCNF Φ).ReducesTo (U'.tau f) →
    subs.card * (43 * h ^ 2) < 2 ^ h → Nonempty (Evaluation Φ subs (U.tau f) (3 * h) (21 * h ^ 2) d)

/-- **Stacking the layers.** The first level of depth costs a factor `B ^ 10`, and each further level `B ^ 15 * B ^ 10`. -/
theorem stack_layers : ∃ C : ℕ, ∀ {n h B : ℕ}, 0 < h → n ≤ h → C * h < B → ∀ (d : ℕ) (U : SeededCircuit n),
    B ^ (25 * d + 10) * U.size ≤ 2 ^ h →
    ∃ U' : SeededCircuit n, U'.size ≤ B ^ (25 * d + 10) * U.size ∧ (∀ f, (U'.tau f).ReducesTo (U.tau f)) ∧
      U'.Flattens U h (d + 1) := by
  refine one_layer.imp fun C layer n h B pos hn large d => ?_
  have layer := layer pos hn large
  induction d with
  | zero =>
    intro U fits
    obtain ⟨U', size, switches⟩ := layer (3 * h) 1 U (by omega) (by linarith) (by omega) fits
    refine ⟨U', size, fun f => (switches f).elim fun _ => Switches.reducesTo, fun f _ Φ subs ⟨ρ, reduces⟩ few => ?_⟩
    obtain ⟨_, switches⟩ := switches f
    exact (Evaluation.start reduces).deepen (simplifies_of_one_layer switches pos) pos (by nlinarith) few
  | succ d ih =>
    intro U fits
    have within (e) (le : e ≤ 25) : B ^ e * U.size ≤ 2 ^ h :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans fits
    -- The two innermost layers serve the last level.
    obtain ⟨U₁, size₁, inner⟩ := layer (3 * h) 1 U (by omega) (by linarith) (by omega) (within _ (by omega))
    have bound₂ : B ^ 15 * U₁.size ≤ B ^ 25 * U.size := (Nat.mul_le_mul_left _ size₁).trans_eq (by ring)
    obtain ⟨U₂, size₂, outer⟩ := layer (21 * h ^ 2) 2 U₁ (by nlinarith) le_rfl le_rfl (bound₂.trans (within _ le_rfl))
    have bound : B ^ (25 * d + 10) * U₂.size ≤ B ^ (25 * (d + 1) + 10) * U.size :=
      (Nat.mul_le_mul_left _ (size₂.trans bound₂)).trans_eq (by ring)
    obtain ⟨U', size, unmask, flattens⟩ := ih U₂ (bound.trans fits)
    refine ⟨U', size.trans bound, fun f => (unmask f).trans (((outer f).elim fun _ => Switches.reducesTo).trans
      ((inner f).elim fun _ => Switches.reducesTo)), fun f _ Φ subs reduces few => ?_⟩
    obtain ⟨⟨_, inner⟩, ⟨_, outer⟩, ⟨E⟩⟩ := And.intro (inner f) (And.intro (outer f) (flattens f Φ subs reduces few))
    exact E.deepen (simplifies_of_two_layers outer inner pos) pos le_rfl few

/-- **Theorem 10.3, the lifting theorem.** Masking turns a circuit that can bluff against `O(h²)` answers into one that is
hard for depth-`d` Frege. Fixing the keys gives back τ_f(U), so the new circuit computes all that `U` does. -/
theorem lifting (F : System) : ∃ C₁ : ℕ, ∀ {n d h : ℕ} (U : SeededCircuit n), 0 < d → 0 < h → n ≤ h →
    (C₁ * h) ^ (25 * d - 15) * U.size ≤ 2 ^ h →
    ∃ U' : SeededCircuit n, U'.size ≤ (C₁ * h) ^ (25 * d - 15) * U.size ∧ (∀ f, (U'.tau f).ReducesTo (U.tau f)) ∧
      ∀ f, (U.tau f).Consistent (C₁ * h ^ 2) → ∀ {W : Type} [DecidableEq W] {Φ : CNF W},
        (Constraints.ofCNF Φ).ReducesTo (U'.tau f) → NeedsFregeSize F d Φ (2 ^ h / (43 * h ^ 2)) := by
  obtain ⟨C, stack⟩ := stack_layers
  obtain ⟨C₁, large, room⟩ : ∃ C₁, C < C₁ ∧ 21 * (ruleSubformulas F).length + 28 ≤ C₁ :=
    ⟨C + (21 * (ruleSubformulas F).length + 28), by omega, by omega⟩
  refine ⟨C₁, fun {n d h} U hd pos hn fits => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.2 hd
  rw [show 25 * (d + 1) - 15 = 25 * d + 10 by omega] at fits ⊢
  obtain ⟨U', size, unmask, flattens⟩ := stack pos hn (Nat.mul_lt_mul_of_pos_right large pos) d U fits
  refine ⟨U', size, unmask, fun f ⟨H, strategy⟩ W _ Φ reduces lines refutation depth => ?_⟩
  -- If the refutation is short, all its subformulas get trees,
  by_contra! short
  let subs := (lines.flatMap Formula.subformulas).eraseDups.toFinset
  have few : subs.card * (43 * h ^ 2) < 2 ^ h := (Nat.mul_le_mul_right _ (List.toFinset_card_le _)).trans_lt <| by
    rw [lt_div_iff₀ (by positivity)] at short
    exact_mod_cast short
  obtain ⟨E⟩ := flattens f Φ subs reduces few
  -- and then the bluff works.
  refine E.not_refutation strategy (U.tau_width f) ?_ (fun A line B sub => ⟨?_, ?_⟩) refutation
  · nlinarith [Nat.mul_le_mul_right (h ^ 2) room]
  · simpa [subs] using ⟨A, line, sub⟩
  · exact (Formula.depth_le_of_mem_subformulas sub).trans (depth A line)

/-- **A proof complexity generator for bounded-depth Frege** (Section 6). The masked lookup table has size `(Ch)^(25d)`, and
for no function `f` can a proof of depth `d` and size less than `2ʰ` show that it fails to compute `f`. -/
theorem hard_circuit_for_frege (F : System) : ∃ C : ℕ, 0 < C ∧ ∀ {n d h : ℕ}, 0 < d → 0 < h → n ≤ h →
    (C * h) ^ (25 * d) ≤ 2 ^ h → ∃ U : SeededCircuit n, U.size ≤ (C * h) ^ (25 * d) ∧
      ∀ (f : Input n → Bool) {W : Type} [DecidableEq W] {Φ : CNF W},
        (Constraints.ofCNF Φ).ReducesTo (U.tau f) → NeedsFregeSize F d Φ (2 ^ h) := by
  obtain ⟨C₁, lift⟩ := lifting F
  obtain ⟨C, hC⟩ : ∃ C, C = 672 * (C₁ + 1) := ⟨_, rfl⟩
  refine ⟨C, by omega, fun {n d h} hd pos hn fits => ?_⟩
  -- Lift the lookup table, with 2h in the place of h.
  obtain ⟨U, size, consistent⟩ := lookup_table n (C₁ * (2 * h) ^ 2)
  have cubic (e) (le : 3 ≤ e) : C * h ^ 3 ≤ (C * h) ^ e := calc
    C * h ^ 3 ≤ C ^ e * h ^ e := Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right pos le)
    _ = _ := (mul_pow ..).symm
  have small : U.size ≤ C * h ^ 3 := calc
    U.size ≤ 84 * (C₁ * (2 * h) ^ 2 + (2 * h) ^ 2) * (h + h) := size.trans (by gcongr <;> nlinarith)
    _ = C * h ^ 3 := by rw [hC]; ring
  have total : (C₁ * (2 * h)) ^ (25 * d - 15) * U.size ≤ (C * h) ^ (25 * d) := calc
    _ ≤ (C * h) ^ (25 * d - 15) * (C * h) ^ 15 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by nlinarith) _) (small.trans (cubic 15 (by omega)))
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨U', size', -, hard⟩ := lift (h := 2 * h) U hd (by omega) (by omega)
    (total.trans (fits.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  refine ⟨U', size'.trans total, fun f _ _ _ reduces lines refutation depth =>
    le_trans ?_ (hard f (consistent f) reduces lines refutation depth)⟩
  have loss : 43 * (2 * h) ^ 2 ≤ 2 ^ h := calc
    43 * (2 * h) ^ 2 = 172 * h ^ 2 := by ring
    _ ≤ C * h ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right pos (by omega))
    _ ≤ 2 ^ h := (cubic _ (by omega)).trans fits
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_left (2 ^ h) loss).trans_eq (by ring : 2 ^ h * 2 ^ h = 2 ^ (2 * h))

end CircuitBounds
