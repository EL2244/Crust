import ThreeXors.IndependentFactors.QuadraticGenerator.ChoiceOfWindows
import ThreeXors.IndependentFactors.RunningTime.SpacesOfPublicSeed
import ThreeXors.IndependentFactors.RunningTime.TemplateOfGenerator
import ThreeXors.IndependentFactors.Shifts.Hybrids.MasksUnderUnselectedLabels
import ThreeXors.IndependentFactors.Shifts.Reduction.DistributionOfOutput
import ThreeXors.IndependentFactors.Shifts.Reduction.NumericalConditions
import ThreeXors.PublicKeys.PathHiding.AssemblingComponents
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! # Invariance under shifts (Theorem 26.51, proved in Section 27.4)

The reduction turns an instance of the hint problem and a bit β into a view. Three steps lead from its output to the
noise vector plus (β + τ) times a uniform shift, where τ is the hidden bit (`indist_shiftReduction`):

1. The weak pseudorandom function lets us replace the one-time pads under unselected labels by dummy pads.
2. By the identity, the output is then distributed as the view of the revealed tables.
3. By the hybrids, the revealed tables look independent and uniform.

So a distinguisher that notices the shift would predict τ. The theorem is `whole_shifts`, and
`exists_computable_aggregate_spaces` adds that the spaces of the aggregates can be computed in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Shift

open Pke.Keys

/-- From distinguishing to predicting. Suppose that small circuits `O β` turn every instance of a hard hint problem into
something indistinguishable from `D (β + c v₀)`. Then `D 0` and `D 1` are indistinguishable. -/
theorem indist_of_not_solved {R I P Ω α : Type} [Bits R] [Finite I] [Bits P] [Finite P] [Nonempty P] [Finite Ω]
    [Nonempty Ω] [Bits α] {φ : R × (I → F2) → I → P} {v₀ : I} {Z s t : ℕ} {η δ : ℝ} (hard : ¬Solved φ v₀ Z η)
    (O : F2 → Ω → R × (I → F2 → P) → α) (circ : ∀ β ω, HasCirc (O β ω) t) (D : F2 → Law α)
    (near : ∀ β ρ c, (law fun p : Ω × (I → F2 → P) => O β p.1 (ρ, plant₂ (φ (ρ, c)) c p.2)) ≈[s, δ] D (β + c v₀))
    (size : s + t + 1 ≤ Z) :
    D 0 ≈[s, 2 * (δ + η)] D 1 := fun A hA => by
  -- If A had a larger advantage, draw a bit β and guess A (O β) + β + σ, for a suitable fixed bit σ.
  obtain ⟨σ, predict⟩ := exists_predict (Ω := Ω × (I → F2 → P)) fun β => (D β).map A
  refine le_of_not_gt fun far => hard ⟨F2 × Ω, inferInstance, inferInstance,
    fun b y => A (O b.1 b.2 y) + (b.1 + σ), fun b => ?_, fun ρ c => ?_⟩
  -- The guess is computed by a small circuit.
  · exact ((hA.comp (circ b.1 b.2)).op (· + ·) ((IsProj.const _).hasCirc (s := 0))).mono size
  -- It is right with probability at least 1/2 + η, whatever ρ and c are.
  · rw [← law_bijective (Equiv.prodAssoc ..).symm.bijective, pr_law]
    refine le_trans ?_ (predict (c v₀) (fun β p => A (O β p.1 (ρ, plant₂ (φ (ρ, c)) c p.2))) δ fun β =>
      add_comm β (c v₀) ▸ (near β ρ c).map hA s.zero_add.le)
    rw [abs_sub_comm] at far
    simp only [Law.pr_map]
    linarith

end Pke.BiasedNoise.Shift

set_option synthInstance.maxSize 1024

namespace Pke.WeakPrfs

open Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Shift Noise Finset Classical

variable {S : Whole} {s s' : ℕ} {ε : ℝ}

/-- Indistinguishability survives a small circuit that is chosen by independent coins. -/
theorem indist_map_with_coins {R A A' B C α β : Type} [Finite R] [Nonempty R] [Finite A] [Nonempty A] [Finite A']
    [Nonempty A'] [Finite B] [Nonempty B] [Finite C] [Nonempty C] [Bits α] [Bits β] {Φ : R → α → β} {t : ℕ}
    (hΦ : ∀ r, HasCirc (Φ r) t) {X : A × B → α} {Y : A' × C → α} (h : law X ≈[s + t, ε] law Y) :
    (law fun p : (R × A) × B => Φ p.1.1 (X (p.1.2, p.2))) ≈[s, ε]
      law fun p : A' × R × C => Φ p.2.1 (Y (p.1, p.2.2)) := by
  rw [← law_equiv (Equiv.prodAssoc ..).symm, law_left_comm (Ω := A')]
  refine Indist.law_prod fun r => ?_
  have := h.map (hΦ r) le_rfl
  rw [law_map, law_map] at this
  exact this

attribute [local irreducible] Pke.law Maps.outputAt viewOf opened' Whole.idle

/-- The bounds, in terms of Z = 2^n, from which the circuit size of the reduction is computed. -/
structure CircuitSizeBounds (S : Whole) : Prop where
  eight : 8 ≤ 2 ^ S.n
  bits : Fintype.card S.Pb + 3 ≤ 2 ^ S.n
  secret : Fintype.card S.V ≤ 2 ^ S.n
  keys : Fintype.card S.KeyIx ≤ (2 ^ S.n) ^ 2
  pairs : Fintype.card S.Tri ≤ 2 ^ S.n
  pad : S.Γ.d * BiasedNoise.Layered.levelSize S.W₁ ≤ (2 ^ S.n) ^ 5

theorem circuitSizeBounds_of_le (few : S.Few (2 ^ S.n))
    (h : Fintype.card S.V + Fintype.card S.Pb + Fintype.card S.DecWire + S.E + S.R + 8 ≤ 2 ^ S.n) :
    CircuitSizeBounds S := by
  have wires : Fintype.card S.W₁ + 1 ≤ 2 ^ S.n := by
    have := Nat.le_mul_of_pos_left (Fintype.card S.W₁) (show 0 < S.t from Nat.two_pow_pos _)
    rw [SlotW.card] at h
    omega
  have depth := S.depth_le.1
  refine ⟨by omega, by omega, by omega, ?_, (Nat.le_mul_of_pos_right _ (by omega)).trans few.tri, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, sq]
    gcongr <;> omega
  · calc _ ≤ 2 ^ S.n * (2 ^ S.n * (2 ^ S.n) ^ 3) := by unfold BiasedNoise.Layered.levelSize; gcongr <;> omega
      _ = _ := by ring

/-- Z^11 gates pay for the step to dummy pads, and also for the view and the hybrids. -/
theorem CircuitSizeBounds.sizes (h : CircuitSizeBounds S) (size : s' + (2 ^ S.n) ^ 11 ≤ s) :
    s' + (2 ^ S.n) ^ 6 + Fintype.card S.Tri * (2 ^ S.n * Fintype.card S.V) ≤ s ∧
      s' + 34 * (2 ^ S.n) ^ 3 + 2 ^ (8 * S.n) ≤ s := by
  obtain ⟨eight, -, secret, -, pairs, -⟩ := h
  rw [pow_mul']
  generalize 2 ^ S.n = Z at *
  have pow {a b : ℕ} (h : a ≤ b) : Z ^ a ≤ Z ^ b := Nat.pow_le_pow_right (by omega) h
  have : Fintype.card S.Tri * (Z * Fintype.card S.V) ≤ Z ^ 3 :=
    le_trans (b := Z * (Z * Z)) (by gcongr) (le_of_eq (by ring))
  have : 64 * Z ^ 9 ≤ Z ^ 11 := le_trans (b := Z * Z * Z ^ 9) (by gcongr; nlinarith) (le_of_eq (by ring))
  have := pow (show 3 ≤ 9 by omega)
  have := pow (show 6 ≤ 9 by omega)
  have := pow (show 8 ≤ 9 by omega)
  omega

section
variable (μ : Maps S s ε) (m₀ : S.Tb) {Ω : Type} (P : Ω → Pke.V S.κ → Addr S → Pke.V S.π)

/-- The reduction: it computes open data from an instance `y` of the hint problem, and from them its output. `r` holds
its coins, the free part and the coins for the evaluation points. -/
def shiftReduction (β : F2) (r : (μ.Coins × Free S.A.chart S.B.chart) × (S.KeyIx → F2 → Ω))
    (y : (S.Pb → F2) × S.Lab) : View S.Seed S.A.chart S.B.chart :=
  μ.outputAt r.1.1 m₀ β r.1.2 (opened' P r.2 y)

variable (hε : 0 ≤ ε) (few : S.Few (2 ^ S.n))
include hε few

/-- Steps 2 and 3. With dummy pads, the output is distributed as a small function of the revealed tables, and these look
uniform. -/
theorem indist_of_dummy_pads (four : 4 ≤ 2 ^ S.n) (size : s' + 34 * (2 ^ S.n) ^ 3 + 2 ^ (8 * S.n) ≤ s) (β : F2) {c y}
    (h : S.Active c y) :
    (law fun p : (μ.Coins × Free S.A.chart S.B.chart) × ∀ q : S.Tri, Bl (S.leafWin q.1.1) =>
      μ.outputAt p.1.1 m₀ β p.1.2 (y.1, y.2.1, S.idle c y.2.2 p.2)) ≈[s', 2 ^ (3 * S.n) * ε]
      law fun p : (∀ i, S.space i) × Free S.A.chart S.B.chart => viewOf none m₀ (β + c S.v₀) p.2 fun i => p.1 i := by
  -- Step 2: fix everything but the free part, and use the identity.
  rw [law_right_comm, law_prod_congr (Y := fun p => viewOf none m₀ (β + c S.v₀) p.2
    (μ.shown p.1.1 (y.1, y.2.1, S.idle c y.2.2 p.1.2) c)) fun p => μ.law_outputAt p.1 m₀ β (h.idle p.2)]
  -- Step 3: fix the free part, and use the hybrids (Theorem 27.8).
  refine Indist.law_prod' fun f => ?_
  have := (μ.hides hε few four h size).map (hasCirc_viewOf le_rfl few.shown none m₀ (β + c S.v₀) f) le_rfl
  rw [law_map, law_map] at this
  exact this

/-- For any parameter and hidden bits, the output of the reduction is indistinguishable from the ideal view for the bit
`β` plus the hidden bit. -/
theorem indist_shiftReduction [Finite Ω] [Nonempty Ω] (small : CircuitSizeBounds S)
    (pads : (law (datum P)) ≈[s, ε] law fun p : (Ω × Pke.V S.κ) × (Addr S → F2) => (P p.1.1 p.1.2, p.2))
    (size : s' + (2 ^ S.n) ^ 11 ≤ s) (β ρ c) :
    (law fun p : _ × S.Lab => shiftReduction μ m₀ P β p.1 (ρ, plant₂ (S.labels (ρ, c)) c p.2))
      ≈[s', Fintype.card S.KeyIx * ε + 2 ^ (3 * S.n) * ε]
      law fun p : (∀ i, S.space i) × Free S.A.chart S.B.chart => viewOf none m₀ (β + c S.v₀) p.2 fun i => p.1 i := by
  obtain ⟨size₁, size₂⟩ := small.sizes size
  -- Step 1: the open data look like active open data with dummy pads, and the output is a small function of them.
  obtain ⟨Ξ, _, _, y, active, idle⟩ := indist_dummy_pads pads size₁ ρ c
  have first := indist_map_with_coins (fun r : μ.Coins × Free S.A.chart S.B.chart =>
    μ.hasCirc_outputAt r.1 m₀ β few small.bits r.2) idle
  refine Indist.trans (ν := law fun p : Ξ × (μ.Coins × Free S.A.chart S.B.chart) × S.Idle =>
    μ.outputAt p.2.1.1 m₀ β p.2.1.2 ((y p.1).1, (y p.1).2.1, S.idle c (y p.1).2.2 p.2.2))
    (by unfold shiftReduction; exact first) ?_
  -- Fix these active open data, and take the other two steps.
  rw [← law_snd (Ξ := Ξ)
    fun p : (∀ i, S.space i) × Free S.A.chart S.B.chart => viewOf none m₀ (β + c S.v₀) p.2 fun i => p.1 i]
  refine Indist.law_prod fun a => ?_
  have last := indist_of_dummy_pads μ m₀ hε few (le_trans (by omega) small.eight) size₂ β (active a)
  dsimp only
  exact last

end

/-- Invariance under shifts, from realized gadgets, a weak pseudorandom function and a hard hint problem. -/
theorem shifts_of_realized_gadgets (μ : Maps S s ε) (hε : 0 ≤ ε) (few : S.Few (2 ^ S.n))
    (small : Fintype.card S.V + Fintype.card S.Pb + Fintype.card S.DecWire + S.E + S.R + 8 ≤ 2 ^ S.n)
    (hπ : S.π ≤ 2 ^ S.n) (pads : Helped (Fin (2 ^ (2 * S.n))) S.prf s ε) (hints : ¬Solved S.labels S.v₀ s ε)
    (size : (s' + 1) * 2 ^ (40 * S.n) ≤ s) :
    BiasedNoise.Chart.Shifts S.seedSpace S.A.chart S.B.chart none s' (2 ^ (40 * S.n) * ε) := by
  replace small := circuitSizeBounds_of_le few small
  have eight := small.eight
  -- The weak pseudorandom function has an evaluation point for each entry of each ciphertext.
  obtain ⟨Ω, _, _, P, shift, pads⟩ := pads.of_card_le (A' := Addr S) (by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ small.pairs).trans_eq (by rw [two_mul, pow_add]))
  -- For fixed coins the reduction has at most Z^11 gates, which the size s allows for.
  have size' : s' + (2 ^ S.n) ^ 11 + 1 ≤ s := by
    have := Nat.two_pow_pos S.n
    refine le_trans ?_ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_right S.n (show 12 ≤ 40 by omega)))).trans size)
    rw [pow_mul', pow_succ _ 11]
    nlinarith [Nat.one_le_pow 11 _ this, Nat.mul_le_mul_left ((2 ^ S.n) ^ 11) eight]
  have circ (m₀ β r) : HasCirc (shiftReduction μ m₀ P β r) ((2 ^ S.n) ^ 11) := by
    refine ((μ.hasCirc_outputAt r.1.1 m₀ β few small.bits r.1.2).comp (hasCirc_opened' shift small.pad r.2)).mono ?_
    obtain ⟨-, -, secret, keys, pairs, -⟩ := small
    generalize 2 ^ S.n = Z at *
    have pow {a b : ℕ} (h : a ≤ b) : Z ^ a ≤ Z ^ b := Nat.pow_le_pow_right (by omega) h
    have : Z ≤ Z ^ 5 := Nat.le_self_pow (by omega) Z
    have sums : Fintype.card S.Tri * (Z * Fintype.card S.V) ≤ Z ^ 3 :=
      le_trans (b := Z * (Z * Z)) (by gcongr) (le_of_eq (by ring))
    have evaluations : Fintype.card S.KeyIx * (2 * (Fintype.card S.Tri * Z * (2 * S.π + Z ^ 5))) ≤ 6 * Z ^ 9 :=
      le_trans (b := Z ^ 2 * (2 * (Z * Z * (3 * Z ^ 5)))) (by gcongr; omega) (le_of_eq (by ring))
    have : 64 * Z ^ 9 ≤ Z ^ 11 := le_trans (b := Z * Z * Z ^ 9) (by gcongr; nlinarith) (le_of_eq (by ring))
    have := pow (show 3 ≤ 9 by omega)
    have := pow (show 6 ≤ 9 by omega)
    omega
  -- So a distinguisher for the two views would predict the hidden bit.
  refine shifts_of_viewOf fun m₀ => ?_
  rw [← S.space_eq_listed]
  refine (BiasedNoise.Shift.indist_of_not_solved hints (shiftReduction μ m₀ P) (circ m₀)
    (fun β => law fun p : (∀ i, S.space i) × Free S.A.chart S.B.chart => viewOf none m₀ β p.2 fun i => p.1 i)
    (indist_shiftReduction μ m₀ P hε few small pads (Nat.le_of_succ_le size')) size').mono le_rfl ?_
  -- The advantages add up to at most Z^4 ε.
  have keys : (Fintype.card S.KeyIx : ℝ) ≤ (2 ^ S.n) ^ 2 := by exact_mod_cast small.keys
  replace eight : (8 : ℝ) ≤ 2 ^ S.n := by exact_mod_cast eight
  rw [pow_mul', pow_mul', ← add_mul, ← add_one_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hε
  generalize (2 ^ S.n : ℝ) = Z at *
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (show 4 ≤ 40 by omega))
  have sq := mul_le_mul_of_nonneg_right eight (sq_nonneg Z)
  nlinarith [mul_le_mul_of_nonneg_right eight (show 0 ≤ Z ^ 3 by positivity)]

section
open Setting Whole
variable {k u a b c e m : ℕ} (h : S.Small k u a b c) (room : S.Room S.τ u a b c e m) (short : S.ν.Short e)
include h room

omit h in
/-- A power of 2^u that `Setting.Room` allows for is at most the length of a table. -/
theorem le_table_length {x i : ℕ} (hx : x ≤ (2 ^ u) ^ i) (hi : i ≤ expAll c a b S.R + 5 * Lane.areas e S.τ.b m) :
    x ≤ 2 ^ S.n :=
  hx.trans ((pow_mul' ..).ge.trans (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right u hi).trans room.coords)))

omit room in
/-- The common exponent covers the constants and the bins. -/
theorem le_expAll : 100 * c ≤ expAll c a b S.R ∧ 7 * unit c ≤ expAll c a b S.R := by
  have := h.le
  have := h.le_unit
  have : 10 * unit c + a + b ≤ expRoot c a b (S.R + 1) := expRoot_mono (by omega) a b (Nat.zero_le _)
  unfold expAll
  omega

include short

/-- **Invariance under shifts**, a form of Theorem 26.51. Under the size bounds, secure generators, a weak pseudorandom
function and a hard hint problem make the noise invariant under shifts on the spaces of the aggregates. The loss is a
power of Z = 2^n. -/
theorem whole_shifts {idx s s' : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (laws : S.toSetting.Laws S.τ idx s ε)
    (pads : Helped (Fin (2 ^ (2 * S.n))) S.prf s ε) (hints : ¬Solved S.labels S.v₀ s ε)
    (size : (s' + 1) * 2 ^ (40 * S.n) ≤ s) :
    BiasedNoise.Chart.Shifts S.seedSpace S.A.chart S.B.chart none s' (2 ^ ((S.depth + S.ht + 52) * S.n) * ε) := by
  have := h.le
  obtain ⟨_, -⟩ := le_expAll h
  -- Realize the gadgets. This multiplies the advantage by a power of Z.
  obtain ⟨μ⟩ := S.exists_maps hε laws (lossBounds_two_pow h room short)
  have more : ε ≤ ((2 ^ S.n : ℕ) : ℝ) ^ (S.depth + S.ht + 12) * ε :=
    le_mul_of_one_le_left hε (one_le_pow₀ (Nat.one_le_cast.2 Nat.one_le_two_pow))
  -- The circuits are small compared with the length of a table.
  have small : Fintype.card S.V + Fintype.card S.Pb + Fintype.card S.DecWire + S.E + S.R + 8 ≤
      (2 ^ u) ^ (5 + 3) := by
    have := h.slotWires.card_le
    have : 2 ^ u ≤ (2 ^ u) ^ 5 := Nat.le_self_pow (by omega) _
    have := h.V
    have := h.Pb
    have := h.level
    have := h.le_pow
    have := h.depth_lt
    refine le_pow_add 3 h.two_le ?_
    simp only [Setting.L₀, Setting.depth] at *
    omega
  -- Run the reduction at this larger advantage.
  have main := shifts_of_realized_gadgets μ (hε.trans more) (few_two_pow h room short)
    (le_table_length room small (by omega)) (le_table_length room (i := 1) (h.π.trans (pow_one _).ge) (by omega))
    (pads.mono le_rfl more) (fun e => hints (e.mono le_rfl more)) size
  refine fun m₀ => (main m₀).mono le_rfl (le_of_eq ?_)
  push_cast
  ring

end

section
open Pke.IndependentFactors.Time Unif

/-- For a family of settings computable in polynomial time, the names for the noise factors can be chosen so that the
spaces of the aggregates are computable in polynomial time too. They are few, and `whole_shifts` holds for them. -/
theorem exists_computable_aggregate_spaces {α : Type} {e : α → Unif.Tree} {T : α → Engine}
    [∀ a, (T a).toSetting.IsCoded] {Γ : ∀ a, (T a).Circ} {τ : ∀ a, Lane.Tools (T a).σ} [∀ a s, ((τ a).fall s).IsCoded]
    {k u i j x m : α → ℕ} {c : ℕ} (ledger : ULedger e fun a => (T a).toLedger) (hΓ : UCirc e Γ) (hτ : UTools e τ)
    (hx : PTime e x) (points : PBound e fun a => 2 ^ (T a).n) (small : ∀ a, (T a).Small (k a) (u a) (i a) (j a) c)
    (room : ∀ a, (T a).Room (τ a) (u a) (i a) (j a) c (x a) (m a))
    (depth : ∀ a, (Γ a).e₀ + (Γ a).d + 1 ≤ (T a).E ∧ (T a).t + 1 ≤ (T a).E) (inp : ∀ a, (T a).Inp)
    (good : ∀ a, (τ a).Good (T a).B.me)
    (edges : ∀ a, Fintype.card (T a).C.Chunk ^ (8 * x a) ≤ (T a).B.nH true)
    (areas : ∀ a, Lane.areas (x a) (τ a).b (m a) ≤ Fintype.card (T a).C.Area) :
    ∃ (ι : α → Type) (_ : ∀ a, Fintype (ι a)) (_ : ∀ a, Coded (ι a)) (V : ∀ a, ι a → Keys.Sub (T a).X),
      Unif.Listed e ι ∧ USpan (ext e ι) (fun q => V q.1 q.2) ∧
      ∀ a, Fintype.card (ι a) ≤ seedBound c (τ a).b (T a).L₀ (T a).L.nI ∧
        ∀ idx s s' ε, 0 ≤ ε →
          (T a).toSetting.Laws (τ a) idx s ε →
          Helped (Fin (2 ^ (2 * (T a).n))) (fun k r => (Γ a).pad.val r k (Γ a).d (Γ a).top) s ε →
          ¬Solved (fun (p : ((T a).Pb → F2) × (T a).Vec) v o => (Γ a).dc.val p.1 p.2 (Γ a).e₀ ((Γ a).out v o))
            (T a).v₀ s ε →
          (s' + 1) * 2 ^ (40 * (T a).n) ≤ s →
          BiasedNoise.Chart.Shifts (V a) (T a).A.chart (T a).B.chart none s'
            (2 ^ (((T a).depth + (T a).ht + 52) * (T a).n) * ε) := by
  -- The index sets of the factor data have polynomial size.
  have few (a pa) : ((T a).laneData (Γ a) (inp a) pa).Few (x a) :=
    Engine.few_laneData (S := T a) (small a) _ _ pa (room a).base (room a).le (room a).depth
  have words := ledger.setting.chunks
  have chunks : PBound e fun a => Fintype.card (T a).C.Chunk ^ x a := words.pbound_card.of_le fun a => by
    have := (Lane.le_areas ..).trans (areas a)
    simpa [Nat.card_fun] using Nat.pow_le_pow_right (two_pos.trans_le (few a 0).two_le)
      (show x a ≤ Fintype.card (T a).C.Area by omega)
  -- So an edge numbering, and then a factor naming, can be computed in polynomial time.
  obtain ⟨pa, data, numbered⟩ := (ULedger.programs (S := T) ledger hΓ (chunks.of_le fun a => (room a).depth)
    (ok := inp) (pa := fun _ => 0)).exists_numbered (fun a => few a 0) edges
  replace data : UData e fun a => (T a).laneData (Γ a) (inp a) (pa a) := data
  obtain ⟨ν, names, hν⟩ := data.exists_names (fun a => Lane.Data.outputs (T a).B) hx words (fun a => few a _)
    (fun a => (room a).words) areas
  -- This completes the data of the reduction. Take the spaces of its aggregates.
  let S (a) : Whole := ⟨T a, Γ a, depth a, inp a, pa a, τ a, ν a, numbered a, good a, (hν a).1⟩
  obtain ⟨_, listed, span⟩ := uSpaces_seedSpace (S := S) ledger data hτ names points
  exact ⟨_, _, _, _, listed, span, fun a => ⟨Whole.card_seed_le (S := S a) (small a).toBounded,
    fun _ _ _ _ => whole_shifts (S := S a) (small a) (room a) (hν a).2⟩⟩

end

end Pke.WeakPrfs
