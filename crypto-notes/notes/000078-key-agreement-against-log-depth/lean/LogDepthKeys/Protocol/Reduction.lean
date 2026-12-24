import LogDepthKeys.Statements
import LogDepthKeys.Protocol.Stages
import LogDepthKeys.Circuits.Joint
import Shared.LinearAlgebra.GrowthTactic

/-!
# The reduction from the worst case to the average case (Theorem 6.1)

In the last position Alice knows one bit, the key. Bob evaluates his formula for it, which is the only majority that
either party ever computes. The three invariants of a position are then the three parts of the theorem
(`exists_protocol_of_chain`). It remains to choose the number of votes and the length of the chain.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Finset Matrix

variable {Z T : Type} [Fintype Z] {f : (Z → F2) → F2} {D m size depth : ℕ} {ε : ℝ}

/-- The three parts of Theorem 6.1, for a protocol of depth `D` with `M` messages and the error `ε`. -/
structure Protocol.Embeds (Q : Protocol) (f : (Z → F2) → F2) (D M : ℕ) (ε : ℝ) : Prop where
  size : Q.size ≤ 2 ^ D
  depth : Q.DepthAtMost D
  messages : Q.messages = M
  error : Q.error ≤ ε
  disguises : Disguises Q.session f ε
  attack : ∃ E, HasCircuit E (2 ^ D) (M * D : ℕ) ∧ 1 / 2 - ε ≤ advantage Q.session E

/-! ## From the last position to a protocol -/

namespace Position

variable {P : Position Unit}

/-- The transcript, with its bits renamed, and the key. -/
def session (P : Position Unit) (bit : T ≃ P.Bit) : Law ((T → F2) × F2) :=
  law fun r => (fun i => P.transcript r (bit i), P.secret r ())

/-- **(a) The whole execution has depth `O(D)`.** The parties prepare in parallel. Then an encoded message takes depth
2, and only the last three messages and Bob's output take depth `D`. -/
theorem Invariant.exists_circuit (h : P.Invariant (fun _ => f) D m ε) (alice : P.knower = .alice)
    (three : P.messages = m + 3) (few : P.messages ≤ D) (formula : HasDepth (P.available D) D (P.copy · ())) :
    ∃ (Q : Protocol) (bit : Fin Q.length ≃ P.Bit), Q.size ≤ 2 ^ (25 * D) ∧ Q.DepthAtMost (25 * D : ℕ) ∧
      Q.messages = P.messages ∧ Q.session = P.session bit ∧
      Q.error = (unif (P.Coin → F2)).pr fun r => P.secret r () ≠ P.copy r () := by
  let output : Party → (P.Coin → F2) → F2
    | .alice => (P.secret · ())
    | .bob => (P.copy · ())
  have outputs : ∀ p, HasDepth (P.prepared p (6 * D) ∪ P.heard P.messages) (6 * D) (output p) := by
    have known := h.known ()
    replace formula := (formula.of_subset (available_mono (e := 6 * D) (by omega))).mono (e := 6 * D) (by omega)
    rw [available] at formula
    rw [alice] at known formula
    rintro (_ | _)
    exacts [.input (.inl (.input known)), formula]
  have time : ∑ j ∈ range P.messages, ((if j < m then 0 else D) + 2 + 1) ≤ 6 * D := by
    rw [three, sum_range_add, sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.1 hj)]]
    simp only [Nat.not_lt.2 (Nat.le_add_right m _), ite_false, sum_const, card_range, smul_eq_mul]
    omega
  have small : Fintype.card P.Coin + Fintype.card P.Bit ≤ 2 ^ (6 * D) :=
    h.small.trans (Size.mul (Size.of_le few) le_rfl (by omega))
  obtain ⟨Q, coin, bit, size, depth, held, same⟩ := P.toConversation.exists_protocol (D := 6 * D) output
    (fun j => (if j < m then 0 else D) + 2) (by omega) (by omega)
    (fun i => ((h.affine i).mono (by omega) le_rfl).hasDepth) time outputs
  have coins : (law fun (r : Str Q.coins) c => r (coin c)) = unif (P.Coin → F2) := law_restrict coin.injective
  refine ⟨Q, bit, Size.mono size (by omega), depth.mono (Nat.cast_le.2 (by omega)), held.messages, ?_, ?_⟩
  · exact (law_congr fun r => Prod.ext (funext (held.transcript r)) (same r .alice)).trans (law_comp coins _)
  · simp only [Protocol.error, same, ← pr_unif_comp coins, output]

/-- **(a) The parties agree.** -/
theorem SamplesBackwards.agree (h : P.SamplesBackwards (fun _ => f) m ε) :
    ((unif (P.Coin → F2)).pr fun r => P.secret r () ≠ P.copy r ()) ≤ ε := by
  obtain ⟨_, close, -⟩ := h
  simpa [outcome, ideal] using close.pr_le fun s => s.2.1 () ≠ s.2.2 ()

/-- **(b) The reduction** begins by tossing a coin `γ` and declaring the key to be the label `f z + γ`. -/
theorem SamplesBackwards.disguises (h : P.SamplesBackwards (fun _ => f) m ε) (bit : T ≃ P.Bit) :
    Disguises (P.session bit) f ε := by
  obtain ⟨history, close, affine⟩ := h
  choose ν hν using fun γ => affine fun _ => (1, γ)
  let reduction := (unif F2).bind fun γ => (ν γ).map fun t => (of (t.row ∘ bit), t.constant ∘ bit, γ)
  refine ⟨reduction, fun z => ?_⟩
  have uniform : (law fun γ => labels (fun _ : Unit => f) (fun _ => (1, γ)) z) = unif (Unit → F2) :=
    law_bijective ((Equiv.funUnique Unit F2).symm.bijective.comp (Equiv.addLeft (1 * f z)).bijective)
  -- For every `z`, this samples the ideal outcome exactly.
  have samples : (reduction.map fun s => (s.1 *ᵥ z + s.2.1, f z + s.2.2)) =
      (ideal history).map fun s => (fun i => s.1 (bit i), s.2.1 ()) := by
    simp only [ideal, ← uniform, law_bind, ← hν, reduction, Law.bind_map, Law.map_map]
    simp only [labels, one_mul]
    rfl
  exact samples ▸ (close.map fun s => (fun i => s.1 (bit i), s.2.1 ())).symm

/-- **(c) The attack.** -/
theorem Breakable.exists_eavesdropper [Fintype T] (h : P.Breakable size depth ε) (bit : T ≃ P.Bit) :
    ∃ E, HasCircuit E (Fintype.card P.Bit + size) depth ∧ 1 / 2 - ε ≤ advantage (P.session bit) E := by
  obtain ⟨guess, circuit, right⟩ := h
  obtain ⟨E, hE, same⟩ := circuit.exists_hasCircuit (mem_bitsOf guess ())
  refine ⟨_, hE.rename bit.symm, ?_⟩
  have := (unif (P.Coin → F2)).pr_mono (E := fun r => guess r = P.secret r) fun _ h => congrFun h ()
  rw [Law.pr_not] at right
  simp only [advantage, session, pr_law, Equiv.apply_symm_apply, same]
  linarith

theorem Invariant.exists_protocol (h : P.Invariant (fun _ => f) D m ε) (alice : P.knower = .alice)
    (three : P.messages = m + 3) (few : P.messages ≤ D) (formula : HasDepth (P.available D) D (P.copy · ())) :
    ∃ Q : Protocol, Q.Embeds f (25 * D) P.messages ε := by
  obtain ⟨Q, bit, size, depth, messages, session, error⟩ := h.exists_circuit alice three few formula
  obtain ⟨E, circuit, wins⟩ := h.attack.exists_eavesdropper bit
  have small : P.messages * 2 ^ D ≤ 2 ^ (D + D) := Size.mul (Size.of_le few) le_rfl le_rfl
  have bits : Fintype.card P.Bit ≤ 2 ^ (D + D) := (Nat.le_add_left _ _).trans (h.small.trans small)
  exact ⟨Q, {
    size, depth, messages
    error := error ▸ h.backwards.agree
    disguises := session ▸ h.backwards.disguises bit
    attack := ⟨E, circuit.mono (Size.add bits small (by omega)) (Nat.cast_le.2 (Nat.mul_le_mul_left _ (by omega))),
      session ▸ wins⟩ }⟩

end Position

/-- **Every short chain gives a protocol.** Let a chain of `r` decoders of depth `k` lead to `f`. The parties need depth
`O(k)`, whatever `r` is, and the attack has depth `O(r k)`. -/
theorem exists_protocol_of_chain : ∃ C ≥ 1, ∀ {Z : Type} [Fintype Z] {f : (Z → F2) → F2} {τ r k : ℕ} {ε : ℝ},
    (HasChain τ k k r fun _ : Unit × Fin τ => f) → τ ≤ 2 ^ k → (3 * r + 4) ^ C ≤ k →
    (r + 1) * (2 ^ k * Votes.failure τ) ≤ ε → ∃ Q : Protocol, Q.Embeds f (C * k) (3 * r + 4) ε := by
  obtain ⟨C, hC, final⟩ := Position.exists_final
  refine ⟨25 * C, by omega, @fun Z _ f τ r k ε chain hτ few error => ?_⟩
  obtain ⟨P, alice, messages, invariant, formula⟩ := final chain hτ
    (((Nat.pow_le_pow_left (by omega) C).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans few)
  have short : 3 * r + 4 ≤ C * k := ((Nat.le_self_pow (by omega) _).trans few).trans (Nat.le_mul_of_pos_left k hC)
  rw [mul_assoc, ← messages]
  exact (invariant.mono le_rfl error).exists_protocol alice messages (messages ▸ short) formula

/-! ## The parameters -/

/-- With `τ = u³` votes for each bit, all errors together are below `2 ^ (-u²)`. -/
theorem eventually_error_le (C : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ r < u, ((r : ℕ) + 1 : ℝ) * (2 ^ (C * u) * Votes.failure (u ^ 3)) ≤ 1 / 2 ^ (u ^ 2) := by
  have moves : ∀ᶠ u : ℕ in atTop, (2 * 2 ^ (u ^ 2) * u * 2 ^ (C * u) * u ^ 3 : ℝ) ≤ 2 ^ (u ^ 3) := by growth
  have majorities : ∀ᶠ u : ℕ in atTop, 2 * 2 ^ (u ^ 2) * u * 2 ^ (C * u) ≤ Real.exp (u ^ 3 / 18) := by growth
  filter_upwards [moves, majorities] with u moves majorities r hr
  rw [← div_le_one (by positivity)] at moves majorities
  have := Votes.failure_nonneg (u ^ 3)
  refine (mul_le_mul_of_nonneg_right (mod_cast hr : (r + 1 : ℝ) ≤ u) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity), Votes.failure, Nat.cast_pow, Real.exp_neg]
  rw [div_eq_mul_inv] at moves majorities ⊢
  linarith

/-- Few enough links give few enough messages to be encoded. -/
theorem eventually_messages_pow_le {C : ℕ} (hC : 1 ≤ C) :
    ∀ᶠ u : ℕ in atTop, ∀ r : ℕ, r ≤ (u : ℝ) ^ (0.01 / C : ℝ) → (3 * r + 4) ^ C ≤ u := by
  have large : ∀ᶠ u : ℕ in atTop, (7 : ℝ) ^ C * (u : ℝ) ^ (0.01 : ℝ) ≤ u := by growth
  filter_upwards [large, eventually_ge_atTop 1] with u large hu r hr
  have one : 1 ≤ (u : ℝ) ^ (0.01 / C : ℝ) := Real.one_le_rpow (mod_cast hu) (by positivity)
  have : (3 * r + 4 : ℝ) ^ C ≤ u :=
    calc _ ≤ (7 * (u : ℝ) ^ (0.01 / C : ℝ)) ^ C := pow_le_pow_left₀ (by positivity) (by linarith) C
      _ ≤ u := by rwa [mul_pow, ← Real.rpow_mul_natCast u.cast_nonneg, div_mul_cancel₀ _ (by positivity)]
  exact mod_cast this

/-- The bounds, as Theorem 6.1 prints them. -/
theorem Protocol.Embeds.bounds {Q : Protocol} {C u r : ℕ} (h : Q.Embeds f (C * u) (3 * r + 4) ε) (hu : 1 ≤ u)
    (links : r ≤ (u : ℝ) ^ (0.01 : ℝ)) :
    (Q.size ≤ 2 ^ (7 * C * u) ∧ Q.DepthAtMost ((7 * C : ℕ) * u) ∧ Q.messages ≤ 3 * (u : ℝ) ^ (0.01 : ℝ) + 4 ∧
      Q.error ≤ ε) ∧ Disguises Q.session f ε ∧
    ∃ E, HasCircuit E (2 ^ (7 * C * u)) ((7 * C : ℕ) * (u : ℝ) ^ (1.01 : ℝ)) ∧ 1 / 2 - ε ≤ advantage Q.session E := by
  have more : C * u ≤ 7 * C * u := Nat.mul_le_mul_right u (by omega)
  have one : 1 ≤ (u : ℝ) ^ (0.01 : ℝ) := Real.one_le_rpow (mod_cast hu) (by norm_num)
  obtain ⟨E, circuit, wins⟩ := h.attack
  refine ⟨⟨Size.mono h.size more, h.depth.mono (mod_cast more), ?_, h.error⟩, h.disguises,
    E, circuit.mono (Size.mono le_rfl more) ?_, wins⟩
  · rw [h.messages]
    push_cast
    linarith
  · rw [show (1.01 : ℝ) = 0.01 + 1 by norm_num, Real.rpow_add_one (by positivity)]
    push_cast
    calc (3 * r + 4 : ℝ) * (C * u)
      _ ≤ 7 * (u : ℝ) ^ (0.01 : ℝ) * (C * u) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

/-- **Theorem 6.1**, from the chains of the companion note 000121. -/
theorem reduction_of_chains (chains : ShortChains) : Reduction := by
  obtain ⟨C, hC, protocol⟩ := exists_protocol_of_chain
  obtain ⟨c, hc, B, chains⟩ := chains (0.01 / C) (by positivity)
  have votes : ∀ᶠ u : ℕ in atTop, u ^ 3 ≤ 2 ^ u := by growth
  refine ⟨c, hc, 7 * (C * (B + 1)), ?_⟩
  filter_upwards [chains, votes, eventually_error_le (B + 1), eventually_messages_pow_le hC, eventually_ge_atTop 1]
    with u chains votes error few hu ℓ f hf
  -- The chain for `f`, with `u³` votes for each bit.
  obtain ⟨r, links, chain⟩ := chains ℓ f hf (u ^ 3) le_rfl (Unit × Fin (u ^ 3)) (by simpa using votes)
  have short : 3 * r + 4 ≤ u := (Nat.le_self_pow (by omega) _).trans (few r links)
  -- Its protocol.
  have hk : u ≤ (B + 1) * u := Nat.le_mul_of_pos_left u B.succ_pos
  obtain ⟨Q, embeds⟩ := protocol (chain.mono hk (Nat.mul_le_mul_right u B.le_succ)) (Size.mono votes hk)
    ((few r links).trans hk) (error r (by omega))
  rw [← mul_assoc] at embeds
  exact ⟨Q, embeds.bounds hu
    (links.trans (Real.rpow_le_rpow_of_exponent_le (mod_cast hu) (div_le_self (by norm_num) (mod_cast hC))))⟩

end LogDepthKeys
