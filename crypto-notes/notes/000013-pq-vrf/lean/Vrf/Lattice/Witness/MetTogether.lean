import Vrf.Lattice.Witness.Met
import Vrf.Lattice.Witness.AnyKey
/-! # Joint instances at the four sets: keys, the layers of a move, the pinned ratio in degree 256, attackers, step 6 and draws -/
noncomputable section
namespace Vrf.Lattice.Witness.Together
open Classical Common Quantum Vrf.Core

/-- A key with s_0 of the right weight and the element 1 in all other places. -/
def thinKey (P : Params) : Secrets P := ⟨(levelKey P 0).s0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
/-- The premises on the rule and the key in Lemmas 5 and 6 and Theorem 3, for one rule and one key. -/
def KeyAt (P : Params) : Prop := let S := thinKey P
  P.Sized ∧ Precise P (exactRule P) ∧ S.Small ∧ S.Short P.a ∧ S.s0.inner S.s0 = P.weight ∧ ¬ Math.Negacyclic.Deep P.m S.k
/-- The premises of `FanMoves`. -/
def LayerAt (q Δ p τ r : ℕ) {n n' : ℕ} (A : Mat r n n') (e : Blocks r n) (s : Vec n) (s' : Vec n') (c γ : R) (z z' : ℕ → Vec n') : Prop :=
  q = p * Δ + 1 ∧ r * τ ∣ 256 ∧ Ternary s ∧ (∀ a, Ternary (e a)) ∧ (∀ k, |γ k| ≤ 1 ∧ (γ k ≠ 0 ↔ (c + γ) k % 2 = 1)) ∧
  (∀ j < τ, z' j = z j + fun i => strided τ j γ * s' i) ∧ FanGuard q Δ p τ (.make q A (fanMessage Δ τ r s) e s') (c + γ) z'
/-- A nonzero move meets the premises of `FanMoves` at layers 3 to 6, with the modulus, strides and ranks of the set, under `unitKey`. -/
def LayersAt (P : Params) : Prop := ∃ (A : Shared P) (c γ : R) (z₂ z₂' z₃ z₃' z₄ z₄' z₅ z₅' : ℕ → Vec P.n2), let S := unitKey P
  γ ≠ 0 ∧ LayerAt P.q P.Δ P.p 1 4 A.A3 S.e3 S.s3 S.s2 c γ z₂ z₂' ∧ LayerAt P.q P.Δ P.p 4 4 A.A4 S.e4 S.s4 S.s3 c γ z₃ z₃' ∧
  LayerAt P.q P.Δ P.p 16 4 A.A5 S.e5 S.s5 S.s4 c γ z₄ z₄' ∧ LayerAt P.q P.Δ P.p 64 P.r6 A.A6 S.e6 S.k S.s5 c γ z₅ z₅'
/-- The premises of `DigitsMove` for a gain η = 1. -/
def DigitsAt (M : Masked) (n : ℕ) : Prop := ∃ (φ φ' : Blocks M.ℓ n) (m m' : Blocks (M.ℓ + 1) n), M.logB * M.ℓ ≤ M.logq ∧
  (∀ d i k, φ' d i k - m' d.castSucc i k ≡ φ d i k - m d.castSucc i k + M.message 1 d i k [ZMOD M.q]) ∧ m' (Fin.last _) = m (Fin.last _) + 1
def MoveTogether : Prop := Sets fun P => KeyAt P ∧ LayersAt P ∧ DigitsAt P.L1 P.n1 ∧ DigitsAt P.L2 P.n2
/-- All premises of `Pinned` in degree 256, for the verifier's decoder under some first six layers, with z̄ ≠ 0.
The proof takes A_6 = 0 and a t that is chosen to fit. -/
def PinnedAt (P : Params) : Prop := ∃ (K : Head P) (t : Fin P.bind → R) (A7 : Fin P.bind → Vec P.n6) (x : ℤ × Vec P.n6),
  let D := decoder P K
  x.2 ≠ 0 ∧ (∀ y j, |(D y j).1| ≤ (8 : ℕ)) ∧ (∀ c : ℤ, Odd c → |c| < 2 * (8 : ℕ) → c ∣ J) ∧ ¬ Binding.Loose D P.q P.Δ A7 ∧
  Binding.Difference D x ∧ Binding.Fits P.q P.Δ t A7 x
/-- An attacker with no honest party that uses 2^40 quantum queries in 2^20 rounds and 2^40 classical ones, and hands in `a`. -/
def Hands (P : Params) {α : Type} (a : α) : Prop := ∃ A : Attacker Unit Bytes (fun _ => P.Stream) α,
  A.Caps (fun _ => true) 1 (2 ^ 40) (2 ^ 20) (2 ^ 40) ∧ Uses A (fun _ => true) (2 ^ 40) (2 ^ 20) (2 ^ 40) 0 ∧ Leaves (· = a) (A.shadow ())
/-- The premises of Theorem 1 for two blank proofs, and those of `NoGaps` after 2^20 requests, with bounds of at most 2^-60. -/
def AttackAt (P : Params) : Prop := let S := scheme P (exactRule P)
  (∀ x, (∃ A : Attacker Unit Bytes (fun _ => P.Stream) (List S.Claim), A.Caps (fun _ => true) 1 (2 ^ 40) (2 ^ 20) (2 ^ 40) ∧
      Short 2 A.shadow ∧ Uses A (fun _ => true) (2 ^ 40) (2 ^ 20) (2 ^ 40) 0 ∧
      Leaves (· = [(zeroKey P, x, blank P 1), (zeroKey P, x, blank P 2)]) (A.shadow ())) ∧
    Hands P (((zeroKey P, x, blank P 1), blank P 2) : S.Claim × Bytes)) ∧
  (work (2 ^ 40) (2 ^ 20) (2 ^ 40 + 4) / 2 ^ P.T ≤ 1 / 2 ^ 60 ∧ work (2 ^ 40) (2 ^ 20) (2 ^ 40 + 2 ^ 20 + 1) / 2 ^ 128 ≤ 1 / 2 ^ 60) ∧
  ∃ A : Attacker (Fin 1 → Bytes) _ (Two (fun _ : Bytes => P.Stream) (S.system (S.lasting 1 true)).Reply) (Fin 1 × Input × Seed),
    Precise P (exactRule P) ∧ A.Caps Sum.isLeft 1 (2 ^ 40) (2 ^ 20) (2 ^ 40) ∧ Sends Sum.isLeft A.shadow (2 ^ 20) ∧
    Uses A Sum.isLeft (2 ^ 40) (2 ^ 20) (2 ^ 40) (2 ^ 20)
open Claims in
/-- The premises of `Meets`. -/
def MeetsAt (S : Step6) [NeZero S.P.q] (lucky twice : ℕ) : Prop :=
  ∃ (χ : PMF (Vec S.P.n6 × Unit × (Fin S.M → S.Low))) (dot : _ → S.Wide →+ S.Low), S.Holds lucky twice ∧
    χ.map (fun s => (s.1, s.2.2)) = S.secret ∧ ∀ s ∈ χ.support, ∀ b, dot s.1 b = Leftover.scalars (Step6.pos S.P) s.1 b
def MeetsTogether : Prop := Sets Claims.Fits ∧ MeetsAt ⟨cat1, 144, 11180⟩ 149 204 ∧ MeetsAt ⟨cat1, 132, 10830⟩ 149 180 ∧
  MeetsAt ⟨cat3, 140, 15390⟩ 212 212 ∧ MeetsAt ⟨cat3, 128, 14900⟩ 212 188 ∧ MeetsAt ⟨cat5, 148, 20480⟩ 276 210 ∧
  MeetsAt ⟨cat5, 136, 19860⟩ 276 186 ∧ MeetsAt ⟨tight, 172, 13220⟩ 149 259 ∧ MeetsAt ⟨tight, 160, 12860⟩ 149 235
/-- An attacker beside honest parties, with 2^40 quantum queries in 2^20 rounds, 2^40 classical ones and 2^20 requests. -/
def Asking (I : Type) {M : Type} (R : Bytes ⊕ M → Type) (α : Type) : Prop := ∃ A : Attacker I _ R α,
  A.Caps Sum.isLeft 1 (2 ^ 40) (2 ^ 20) (2 ^ 40) ∧ Sends Sum.isLeft A.shadow (2 ^ 20) ∧ 2 ^ 20 ≤ 2 ^ 64 ∧
  Uses A Sum.isLeft (2 ^ 40) (2 ^ 20) (2 ^ 40) (2 ^ 20)
/-- The premises of Theorem 2: two pairs under one key, sets of one output, and inputs of mass at most 2^-256 after two keys. -/
def UnbiasedAt (P : Params) : Prop := let S := scheme P (exactRule P)
  (∃ y : Fin 2 → Bytes × Input, Function.Injective y ∧ ∀ i, (y i).1.length = P.offset 7) ∧
  (∀ x, Hands P ((zeroKey P, x, blank P 1) : S.Claim) ∧ ∀ (_ : Bytes) (_ : Input), mass (unif Output) {0} ≤ 1 / 2 ^ 256) ∧
  ∃ χ : PMF (Fin 2 → Input), (∀ x, mass χ {y | ∃ i, y i = x} ≤ 1 / 2 ^ 256) ∧ Asking Unit (S.Fixes 2 Unit) (Fin 2 → Option Bytes)
/-- The premises on attackers for honest keys, Theorems 4 and 5 and two keys, under a precise rule. -/
def HonestAt (P : Params) : Prop := let S := scheme P (exactRule P); let H := fun _ : Bytes => P.Stream
  let all := S.system (Claims.Step6.crowd P (exactRule P) 2)
  Precise P (exactRule P) ∧ (∀ x, Hands P ((0, x, blank P 1) : Seed × Input × Bytes)) ∧
  Asking (Fin 1 → Bytes) (Two H (S.system (S.lasting 1 true)).Reply) (Fin 1 × Input × Bytes) ∧
  Asking (Fin 1 → Bytes) (Reply P) Prop ∧ Asking (Fin 1 → Bytes) (Reply P) (Fin 1 × Input × Bytes) ∧
  Asking (Fin 1 → Bytes) (user P (exactRule P)).Tests Prop ∧
  Asking (Fin 2 → Bytes) all.Tests Prop ∧ Asking (Fin 2 → Bytes) (Two H all.Reply) (Fin 2 × Input × Bytes)
/-- The premises on draws: positive variances, two places in layers 1 and 2, and at each use a stream that does not run out. -/
def DrawsAt (P : Params) : Prop := (0 < P.var ∧ 0 < P.κ) ∧ (∃ π : Fin 2 → Fin P.n1 × Fin 256, π.Injective) ∧
  (∃ π : Fin 2 → Fin P.n2 × Fin 256, π.Injective) ∧ Streams.Long P ∧
  ∀ u ∈ Streams.uses P, ∃ s : P.Stream, ¬ Streams.RunsOut s u.1 u.2.1 u.2.2
/-- At these counts, with up to 2^40 honest calls added, the bounds are small at every set and modulus. -/
def SmallTerms : Prop := ∀ h : ℕ, h ≤ 2 ^ 41 → (∀ e, 128 ≤ e → work (2 ^ 40) (2 ^ 20) h / 2 ^ e ≤ 1 / 2 ^ 60) ∧
  ∀ root last, 135 ≤ root → 88 ≤ last → Claims.Step6.rest root last (2 ^ 40) (2 ^ 20) h (2 ^ 20) ≤ 1 / 2 ^ 35
def OthersTogether : Prop := (Sets fun P => UnbiasedAt P ∧ HonestAt P ∧ DrawsAt P) ∧ SmallTerms

variable {P : Params}
theorem ternary_one {n : ℕ} : Ternary (1 : Vec n) := fun i u => by
  show |(1 : R) u| ≤ 1; rw [Digest.Poly.one_apply]; split <;> decide
theorem inner_one (n : ℕ) : (1 : Vec n).inner 1 = n := by simp [Vec.inner, Digest.Poly.one_apply]
theorem keyAt (z : P.Sized) (k : (levelKey P 0).Small ∧ (levelKey P 0).s0.inner (levelKey P 0).s0 = P.weight) (hm : P.m ≤ 256)
    (hn : 0 < P.n6) (s : P.a * (P.κ * P.L1.Λ * P.L2.Λ + P.L1.Λ * P.L2.Λ * P.weight + P.L2.Λ * ((P.L1.ℓ + 1) * P.n1) +
      P.L1.Λ * ((P.L2.ℓ + 1) * P.n2)) ≤ P.S) : KeyAt P := by
  refine ⟨z, rules.1 P, ⟨k.1.1, ternary_one, ternary_one, ternary_one, ternary_one, ternary_one, ternary_one, fun _ => ternary_one,
    fun _ => ternary_one, fun _ => ternary_one, fun _ => ternary_one, fun _ => ternary_one, fun _ => ternary_one,
    fun _ => ternary_one⟩, le_of_eq_of_le ?_ s, k.2, one_shallow hm hn⟩
  rw [Secrets.norm, show (thinKey P).s0 = (levelKey P 0).s0 from rfl, k.2]
  simp only [thinKey, Pi.one_apply, inner_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring
theorem keysAt : Sets KeyAt := by
  obtain ⟨z₁, z₃, z₅, z₉⟩ := theorem3.1.1
  obtain ⟨k₁, k₃, k₅, k₉⟩ := keys
  refine ⟨keyAt z₁ ⟨(k₁ 0 (by simp)).1, (k₁ 0 (by simp)).2.1⟩ (by decide) (by decide) ?_,
    keyAt z₃ ⟨(k₃ 0 (by simp)).1, (k₃ 0 (by simp)).2.1⟩ (by decide) (by decide) ?_,
    keyAt z₅ ⟨(k₅ 0 (by simp)).1, (k₅ 0 (by simp)).2.1⟩ (by decide) (by decide) ?_,
    keyAt z₉ ⟨(k₉ 0 (by simp)).1, (k₉ 0 (by simp)).2.1⟩ (by decide) (by decide) ?_⟩ <;>
    simp only [Params.a, Params.S, Masked.Λ, tight, cat1, cat3, cat5] <;> norm_num
theorem layersAt (h : MovesAt P) : LayersAt P := by
  obtain ⟨A, A7, γ, y, b, n, body, ne, hP, ⟨-, -, -, t3, t4, t5, t6, -, -, e3, e4, e5, e6, -⟩, hγ, -, -, -, ⟨g3, g4, g5, g6, -⟩, -⟩ := h
  have hc (k) : |low γ k| ≤ 1 ∧ (low γ k ≠ 0 ↔ (low y.1 + low γ) k % 2 = 1) := by
    rw [Digest.Poly.add_apply, low_apply, low_apply]; split_ifs with h
    · have := hγ ⟨k, h⟩; rw [Int.even_iff, abs_le] at this; rw [abs_le]; omega
    · simp
  rw [Moves.moved_c, low_add] at g3 g4 g5 g6
  have f {τ r n n' A e s s' z z'} (d : r * τ ∣ 256) (t e' a g) :
      LayerAt (n := n) (n' := n') P.q P.Δ P.p τ r A e s s' (low y.1) (low γ) z z' := ⟨hP.prime.1, d, t, e', hc, a, g⟩
  have o {τ r n n' A e s s' z z'} (a : LayerAt (n := n) (n' := n') P.q P.Δ P.p τ r A e s s' (low y.1) (low γ) z z') :=
    lemma4.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2
  have h3 := f (z := fun _ => y.stretch (.make A (unitKey P))) (by decide : 4 * 1 ∣ 256) t3 e3
    (fun j hj => by rw [Nat.lt_one_iff.1 hj, strided_one]; exact lemma3.2 P A (unitKey P) γ y hP) g3
  have h4 := f (by decide : 4 * 4 ∣ 256) t4 e4 (o h3) g4
  have h5 := f (by decide : 4 * 16 ∣ 256) t5 e5 (o h4) g5
  refine ⟨A, _, _, _, _, _, _, _, _, _, _, fun e => ne (funext fun j => ?_), h3, h4, h5, f hP.r6_dvd t6 e6 (o h5) g6⟩
  simpa [low_apply] using congrArg (· ⟨j, j.2.trans_le hP.T_le⟩) e
theorem digitsAt {M : Masked} (n : ℕ) (h : M.logB * M.ℓ ≤ M.logq) : DigitsAt M n :=
  let ⟨φ', m', _, a, b⟩ := digitsMet M n 1 1 1 1; ⟨1, φ', 1, m', h, b, a⟩
theorem moveTogether : MoveTogether :=
  have one {P} (k : KeyAt P) (m : MovesAt P) : KeyAt P ∧ LayersAt P ∧ DigitsAt P.L1 P.n1 ∧ DigitsAt P.L2 P.n2 :=
    ⟨k, layersAt m, digitsAt _ k.1.digits.1, digitsAt _ k.1.digits.2.1⟩
  ⟨one keysAt.1 movesMet.1.1, one keysAt.2.1 movesMet.1.2.1, one keysAt.2.2.1 movesMet.1.2.2.1,
    one keysAt.2.2.2 movesMet.1.2.2.2⟩

theorem cell_of {q Δ p a : ℤ} (hq : q = p * Δ + 1) (hΔ : 1 < Δ) (hp : 16 < p) (ha : |a| ≤ 8) :
    Δ * a % q / Δ = if 0 ≤ a then a else a + p := by
  obtain ⟨l, u⟩ := abs_le.1 ha
  split_ifs with h
  · rw [Int.emod_eq_of_lt (by positivity) (by nlinarith), Int.mul_ediv_cancel_left _ (by omega)]
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by nlinarith) (by nlinarith), show Δ * a + q = 1 + Δ * (a + p) by rw [hq]; ring,
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hΔ, zero_add]
/-- With A_6 = 0 and t_6 = Δ, the first coefficient of z_j reads c[j]. -/
theorem reads (hP : P.Sized) (K : Head P) (c : Fin P.T → ℤ) (v) (j : Fin P.T) (i) :
    fan { K with K6 := ⟨fun _ _ => (P.Δ : ℤ), 0⟩ } (low c) v j i 0 = P.Δ * c j % P.q / P.Δ := by
  rw [fan, fanLayer_apply _ _ _ hP.r6_dvd j i 0 ⟨0, by have := hP.tests.2.2; omega⟩ (by simp), fanPhase,
    at'_coef (f := (· % (P.q : ℤ))) (Int.zero_emod _)]
  simp only [Layer.phase, Mat.app, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [mul_comm, at'_intCast_mul, at'_strided, if_pos (by simp), show j % 64 + _ = j.val by simp; omega, at'_low_val hP.T_le]
theorem pinnedAt (hP : P.Sized) (d : DecoderAt P) (hΔ : 1 < P.Δ) (hp : 16 < P.p) (hn : 0 < P.n6) : PinnedAt P := by
  let K : Head P := { Head.make (.draw P 0) (thinKey P) with K6 := ⟨fun _ _ => (P.Δ : ℤ), 0⟩ }
  obtain ⟨-, r, dv, A7, t, x, tight, ⟨o, u, u', j, rfl⟩, fits, one⟩ := d K
  refine ⟨K, t, A7, _, fun e => ?_, fun y j => (r y j).1, dv, tight, ⟨o, u, u', j, rfl⟩, fits⟩
  let D := decoder P K
  have v (w) : (D w j).2 ⟨0, hn⟩ 0 = if 0 ≤ (D w j).1 then (D w j).1 else (D w j).1 + P.p :=
    (reads hP _ _ _ j _).trans (cell_of (by exact_mod_cast hP.prime.1) (by exact_mod_cast hΔ) (by exact_mod_cast hp) (r w j).1)
  have s : (D u j).2 ⟨0, hn⟩ 0 - (D u' j).2 ⟨0, hn⟩ 0 = 0 := congrArg (· ⟨0, hn⟩ 0) e
  replace one : (D u j).1 - (D u' j).1 = 1 := one
  rw [v, v] at s
  split_ifs at s <;> omega
theorem pinnedTogether : Sets PinnedAt :=
  let ⟨z₁, z₃, z₅, z₉⟩ := theorem3.1.1; let ⟨d₁, d₃, d₅, d₉⟩ := bindingMet.1
  ⟨pinnedAt z₁ d₁ (by decide) (by decide +kernel) (by decide), pinnedAt z₃ d₃ (by decide) (by decide +kernel) (by decide),
    pinnedAt z₅ d₅ (by decide) (by decide +kernel) (by decide), pinnedAt z₉ d₉ (by decide) (by decide +kernel) (by decide)⟩

theorem leaves_any {Q α β : Type} {R : Q → Type} {G : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves G (f a)) :
    Leaves G (p.bind f) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_moves {Q α : Type} {R : Q → Type} (w pt bit) (a : α) (l : List (Option Q)) (ψ) :
    Leaves (· = a) ((moves (R := R) w pt bit a l).shadow ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons x l ih => cases x with
    | none => exact leaves_any _ fun _ => ih _
    | some x => exact fun _ => ih _
theorem hands {α : Type} (a : α) : Hands P a := by
  have (w d h : ℕ) : ∃ A : Attacker Unit Bytes (fun _ => P.Stream) α,
      Uses A (fun _ => true) (w * d) d h 0 ∧ Leaves (· = a) (A.shadow ()) :=
    ⟨busy w (fun x => List.replicate x 0) (fun _ s => word s 0 1) a [] d h 0,
      busy_uses (fun _ => rfl) (fun _ => ⟨0⟩) _ _ _ _ (.inl rfl), leaves_moves ..⟩
  obtain ⟨A, u, l⟩ := this (2 ^ 20) (2 ^ 20) (2 ^ 40)
  rw [← pow_add] at u
  exact ⟨A, u.caps, u, l⟩
theorem leaves_imp {Q α : Type} {R : Q → Type} {G H : α → Prop} {p : Prog Q R α} (h : Leaves G p) (i : ∀ a, G a → H a) : Leaves H p := by
  induction p with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem work_le {h : ℝ} (c : h ≤ 2 ^ 41) : work (2 ^ 40) (2 ^ 20) h ≤ 2 ^ 63 := by
  have a : √h ≤ 2 ^ 21 := Real.sqrt_le_iff.2 ⟨by norm_num, c.trans (by norm_num)⟩
  have b : √(2 ^ 40 * 2 ^ 20 : ℝ) ≤ 2 ^ 30 := Real.sqrt_le_iff.2 (by norm_num)
  calc _ ≤ (2 ^ 21 + 2 * 2 ^ 30 : ℝ) ^ 2 := by unfold work; gcongr
    _ ≤ _ := by norm_num
theorem work_div {h : ℝ} (c : h ≤ 2 ^ 41) {e t : ℕ} (he : 63 + t ≤ e) : work (2 ^ 40) (2 ^ 20) h / 2 ^ e ≤ 1 / 2 ^ t :=
  calc _ ≤ (2 : ℝ) ^ 63 / 2 ^ (63 + t) := div_le_div₀ (by positivity) (work_le c) (by positivity) (pow_le_pow_right₀ one_le_two he)
    _ = _ := by rw [pow_add]; field_simp
theorem attackAt (hT : 128 ≤ P.T) : AttackAt P := by
  refine ⟨fun x => ⟨let ⟨A, c, u, l⟩ := hands _; ⟨A, c, leaves_imp l fun _ e => by rw [e]; rfl, u, l⟩, hands _⟩,
    ⟨work_div (by norm_num) (by omega), work_div (by norm_num) (by norm_num)⟩, ?_⟩
  · obtain ⟨A, u⟩ := ((attackers P (exactRule P)).1 (Fin 1 × Input × Seed) ⟨0, ⟨[], by simp⟩, 0⟩).2.2 (2 ^ 20) (2 ^ 20) (2 ^ 40) (2 ^ 20) trivial
    rw [← pow_add] at u
    exact ⟨A, rules.1 P, u.caps, (u.2 _).2 le_rfl, u⟩
theorem attackTogether : Sets AttackAt := ⟨attackAt (by decide), attackAt (by decide), attackAt (by decide), attackAt (by decide)⟩

theorem meetsAt {S : Claims.Step6} [NeZero S.P.q] {l t : ℕ} (h : S.Holds l t) : MeetsAt S l t :=
  let ⟨χ, dot, a, b⟩ := (Claims.witness S).1; ⟨χ, dot, h, a, b⟩
theorem meetsTogether : MeetsTogether :=
  let ⟨a, b, c, d, e, f, g, h, _⟩ := rescaling.2.2.2.2.1
  ⟨⟨a.1, c.1, e.1, g.1⟩, meetsAt a, meetsAt b, meetsAt c, meetsAt d, meetsAt e, meetsAt f, meetsAt g, meetsAt h⟩

theorem asking {I M α : Type} {R : Bytes ⊕ M → Type} (h : Busy I _ R α Sum.isLeft .univ) : Asking I R α := by
  obtain ⟨A, u⟩ := h (2 ^ 20) (2 ^ 20) (2 ^ 40) (2 ^ 20) trivial
  rw [← pow_add] at u
  exact ⟨A, u.caps, u.sends, by norm_num, u⟩
theorem unbiasedAt (P : Params) : UnbiasedAt P :=
  ⟨⟨fun i => (zeroKey P, ⟨List.replicate i 0, by have := i.2; simp; omega⟩),
      fun i j e => Fin.ext (by simpa using congrArg (·.2.1.length) e), fun _ => List.length_replicate⟩,
    fun _ => ⟨hands _, fun _ _ => (densities.1 0).le⟩, _, densities.2 2, asking ((attackers P _).2.2 2 Unit ⟨()⟩)⟩
theorem honestAt (P : Params) : HonestAt P :=
  let ⟨a, t, _⟩ := attackers P (exactRule P); let x : Fin 1 × Input × Bytes := (0, ⟨[], by simp⟩, [])
  let ⟨c, d⟩ := crowdPins.1.2 P (exactRule P) 1
  ⟨rules.1 P, fun _ => hands _, asking (a _ ⟨x⟩).2.2, asking (a _ ⟨True⟩).2.1, asking (a _ ⟨x⟩).2.1, asking t, asking c, asking d⟩
theorem drawsAt (z : P.Sized) (l : Streams.Long P) (h₁ : 0 < P.n1) (h₂ : 0 < P.n2) : DrawsAt P := by
  have two {n : ℕ} (h : 0 < n) : ∃ π : Fin 2 → Fin n × Fin 256, π.Injective :=
    ⟨fun i => (⟨0, h⟩, i.castLE (by norm_num)), fun i j e => Fin.castLE_injective (by norm_num) (congrArg Prod.snd e)⟩
  refine ⟨⟨z.table.1, z.table.2.1⟩, two h₁, two h₂, l, fun u m => by_contra fun n => ?_⟩
  have := draws.1.2 P l u m
  rw [Streams.runOut, Set.eq_univ_of_forall (s := {s | Streams.RunsOut s u.1 u.2.1 u.2.2}) fun s => not_not.1 fun c => n ⟨s, c⟩,
    (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)] at this
  exact absurd this (not_le.2 (pow_lt_one₀ (by simp) (by simp) (by decide)))
theorem smallTerms : SmallTerms := fun h c => by
  have c : (h : ℝ) ≤ 2 ^ 41 := by exact_mod_cast c
  refine ⟨fun e he => work_div c (by omega), fun root last hr hl => ?_⟩
  have a : √(work (2 ^ 40) (2 ^ 20) h / 2 ^ root) ≤ 1 / 2 ^ 36 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, (work_div (t := 72) c (by omega)).trans (by norm_num)⟩
  have b : (2 ^ 20 + 1 : ℝ) / 2 ^ last ≤ 1 / 2 ^ 36 :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two hl)).trans (by norm_num)
  rw [Claims.Step6.rest, if_neg (by norm_num), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (add_le_add a b).trans (by norm_num)
theorem othersTogether : OthersTogether :=
  let ⟨z₁, z₃, z₅, z₉⟩ := theorem3.1.1; let l := draws.1.1
  ⟨⟨⟨unbiasedAt _, honestAt _, drawsAt z₁ (l _ (by simp)) (by decide) (by decide)⟩,
    ⟨unbiasedAt _, honestAt _, drawsAt z₃ (l _ (by simp)) (by decide) (by decide)⟩,
    ⟨unbiasedAt _, honestAt _, drawsAt z₅ (l _ (by simp)) (by decide) (by decide)⟩,
    unbiasedAt _, honestAt _, drawsAt z₉ (l _ (by simp)) (by decide) (by decide)⟩, smallTerms⟩
end Vrf.Lattice.Witness.Together
