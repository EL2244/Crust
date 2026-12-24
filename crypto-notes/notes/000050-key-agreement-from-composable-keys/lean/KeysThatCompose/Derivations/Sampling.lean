import KeysThatCompose.Derivations.Efficient
import KeysThatCompose.Derivations.Rails
import KeysThatCompose.Derivations.RandomSpan

/-! # The parties can play a round in polynomial time -/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity Cryptography Matrix

/-! ## Two ways to draw a sharing -/

/-- If the scheme is given by equations, Gaussian elimination finds one sharing and a projection onto the sharings of
0. -/
theorem share_eq_of_equations {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Coded V] [Coded E]
    {A : Scheme V} (M : Matrix E V F2) (b : E → F2) (iff : ∀ s c, (s, c) ∈ A ↔ M *ᵥ c = s • b) (s : F2) :
    share A s = if M *ᵥ (genInverse M *ᵥ (s • b)) = s • b
      then law fun r : V → F2 => genInverse M *ᵥ (s • b) + kernelProjection M *ᵥ r else unif (V → F2) := by
  split_ifs with solved
  · refine (eq_share (fun c hc => ?_) fun z hz => ?_).symm
    · obtain ⟨r, rfl⟩ := mem_support_law.1 hc
      rw [iff, mulVec_add, solved, mulVec_mulVec, mul_kernelProjection, zero_mulVec, add_zero]
    · rw [iff, zero_smul] at hz
      conv_rhs => rw [← law_comp (law_add_right z)]
      simp only [law_map, mulVec_add, kernelProjection_mulVec M hz, add_assoc]
  · exact Law.cond_of_pr_eq_zero (Law.pr_eq_zero _ fun c hc => solved (mulVec_genInverse M ⟨c, (iff s c).1 hc⟩))

/-- Each entry of a profile depends only on one control and one summary, so profiles are spread. -/
theorem Round.spread_profile {V W M G X Slot : Type} [Fintype V] [Fintype M] [AddCommGroup M] [Module F2 M]
    (ρ : Round V W M G X Slot) (A : Scheme V) :
    Spread (share A 0) (fun z => ((1 : F2), ρ.profile z)) (1 / (2 * Fintype.card (F2 × M) : ℕ)) := by
  have small := Nat.lt_pow_succ_log_self one_lt_two (Fintype.card (F2 × M))
  have large : 2 ^ (Nat.log 2 (Fintype.card (F2 × M))).succ ≤ 2 * Fintype.card (F2 × M) :=
    (pow_succ' ..).trans_le (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 Fintype.card_ne_zero))
  refine fun U outside => le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large))
    (spread_of_sum_cube A (k := (Nat.log 2 (Fintype.card (F2 × M))).succ) (fun base edge => ?_) U outside)
  refine Prod.ext (Prod.fst_sum.trans (sum_cube_eq_zero small (fun _ => 1) 0 0)) (funext fun r => ?_)
  let look : (V → F2) →ₗ[F2] F2 × M := F2.linearMap <| .mk' (fun z => (ρ.control r.1 z, ρ.summary r.1 z)) fun _ _ =>
    Prod.ext (ρ.control_add ..) (ρ.summary_add ..)
  have cube := sum_cube_eq_zero small (fun p => (r.2.1 + p.1) * ρ.test r.1 (r.2.2 + p.2)) (look base) (look ∘ edge)
  simp only [Function.comp_apply, ← map_smul, ← map_sum, ← map_add] at cube
  rw [Prod.snd_sum, Finset.sum_apply]
  exact cube

variable {α : Type} {e : α → Tree} {V W M G X Slot : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (W a)] [∀ a, Coded (M a)]
  [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Coded (Slot a)] [∀ a, Fintype (V a)] {A : ∀ a, Scheme (V a)} {s : α → F2}
  {B : ∀ a, Line (V a) (G a)} {ρ : ∀ a, Round (V a) (W a) (M a) (G a) (X a) (Slot a)}

@[ptime] theorem papprox_share (hV : Listed e V) (hA : PScheme e A) (hs : PTime e s) :
    PApprox e fun a => share (A a) (s a) := by
  classical
  obtain ⟨equations, listed, iff⟩ := hA
  have rows : Listed e fun a => {q // q ∈ (equations a).toFinset} := .coeFinset (by ptime)
  obtain ⟨M, b, hM, hb, iff⟩ : ∃ (M : ∀ a, Matrix {q // q ∈ (equations a).toFinset} (V a) F2)
      (b : ∀ a, {q // q ∈ (equations a).toFinset} → F2), PTime e M ∧ PTime e b ∧
        ∀ a s c, (s, c) ∈ A a ↔ M a *ᵥ c = s • b a := by
    refine ⟨fun _ => .of fun q v => q.1.2 v, fun _ q => q.1.1, by ptime, by ptime, fun a s c => ?_⟩
    rw [iff, funext_iff, Subtype.forall]
    exact forall_congr' fun q => by simp [mulVec, mul_comm]
  exact PApprox.congr (by ptime) fun a => share_eq_of_equations (M a) (b a) (iff a) (s a)

@[ptime] theorem pscheme_anyOf {T : ∀ a, Finset (V a)} (hV : Listed e V) (hT : PTime e T) :
    PScheme e fun a => anyOf (T a) := by
  classical
  exact ⟨fun a => [(1, fun i => if i ∈ T a then 1 else 0)], by ptime, fun _ _ _ => by simp [mem_anyOf, dotProduct]⟩

@[ptime] theorem papprox_shuffles {mask : ∀ a, V a → Law (G a)} (hV : Listed e V) (hA : PScheme e A)
    (hmask : PApprox (ext e V) fun p => mask p.1 p.2) (hs : PTime e s) :
    PApprox e fun a => shuffles (A a) (mask a) (s a) := by
  unfold shuffles
  ptime

theorem PLine.papprox_shuffles (h : PLine e B) (hV : Listed e V) (hs : PTime e s) :
    PApprox e fun a => shuffles (B a).scheme (B a).masks (s a) :=
  Derivations.papprox_shuffles hV h.scheme h.label.mask hs

/-- If the scheme is spanned by random generators that are spread, a random combination of them will do. -/
theorem papprox_share_span {μ : ∀ a, Law (W a)} {Φ : ∀ a, W a → V a → F2} {q : α → ℕ} (hV : Listed e V)
    (hμ : PApprox e μ) (hΦ : PTime (ext e fun a => W a × V a) fun p => Φ p.1 p.2.1 p.2.2) (hq : PTime e q)
    (pos : ∀ a, 0 < q a) (spread : ∀ a, Spread (μ a) (fun z => ((1 : F2), Φ a z)) (1 / q a)) (hs : PTime e s) :
    PApprox e fun a => share (.span F2 ((fun z => (1, Φ a z)) '' (μ a).support)) (s a) := by
  have combination {K : (Σ _ : α, ℕ) → ℕ} (hK : PTime (ext e fun _ => ℕ) K) :
      PApprox (ext e fun _ => ℕ) fun p => randomCombination (μ p.1) (Φ p.1) (K p) (s p.1) := by
    simp only [randomCombination, Finset.sum_fn, Pi.smul_apply, smul_eq_mul]
    ptime
  obtain ⟨ν, hν, close⟩ := (combination (K := fun p => 2 * q p.1 * (1 + Fintype.card (V p.1) + (p.2 + 1)))
    (by ptime)).exists_sample (k := fun p => p.2 + 1) (by ptime)
  exact ⟨ν, hν, fun p =>
    ((close p).trans (close_randomCombination (pos p.1) (spread p.1) (p.2 + 1) (s p.1))).mono (le_of_eq (by ring))⟩

/-! ## Alice's coins -/

section
variable [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)] {w : ∀ a, W a} {c : ∀ a, V a → F2}

@[ptime] theorem PRound.ptime_control (h : PRound e ρ) (hw : PTime e w) (hc : PTime e c) :
    PTime e fun a => (ρ a).control (w a) (c a) := by
  obtain ⟨inference, left, right, -, -, -⟩ := h
  unfold Round.control
  ptime

@[ptime] theorem PRound.ptime_summary (h : PRound e ρ) (add : PAdd e M) (hw : PTime e w) (hc : PTime e c) :
    PTime e fun a => (ρ a).summary (w a) (c a) := by
  have := h.weight
  have := hc.listed
  unfold Round.summary
  ptime

theorem PRound.ptime_profile (h : PRound e ρ) (add : PAdd e M) :
    PTime (ext e fun a => (V a → F2) × Rail (W a) (M a)) fun p => (ρ p.1).profile p.2.1 p.2.2 := by
  have := h.test
  unfold Round.profile
  ptime

end

variable [∀ a, Fintype (W a)] [∀ a, Fintype (M a)] [∀ a, Fintype (Slot a)]

theorem PRound.papprox_choices [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)] (h : PRound e ρ) (hV : Listed e V)
    (hW : Listed e W) (hM : Listed e M) (add : PAdd e M) (hSlot : Listed e Slot) (hA : PScheme e A) (hs : PTime e s) :
    PApprox e fun a => (ρ a).choices (A a) (s a) := by
  have secrets : PApprox e fun a => share ((ρ a).railScheme (A a)) (s a) :=
    (papprox_share_span (Φ := fun a => (ρ a).profile) (q := fun a => 2 * Fintype.card (F2 × M a)) (by ptime)
      (papprox_share hV hA (.const 0)) (h.ptime_profile add) (by ptime) (fun _ => Nat.mul_pos two_pos Fintype.card_pos)
      (fun a => (ρ a).spread_profile (A a)) hs).congr fun a => by
        rw [show ((share (A a) 0).support : Set _) = {z | (0, z) ∈ A a} by ext; simp, Round.railScheme]
  have := h.inference
  unfold Round.choices
  ptime

/-! ## The messages -/

variable [∀ a, Group (G a)] [∀ a, MulAction (G a) (X a)] {x : ∀ a, X a} {k : ∀ a, Shuffle (V a) (G a)}
  {held : ∀ a, Holding (V a) (X a)}

@[ptime] theorem ptime_shuffle (hX : PAction e G X) (hk : PTime e k) (hheld : PTime e held) :
    PTime e fun a => shuffle (k a) (held a) := by
  have := hheld.listed
  unfold shuffle
  ptime

@[ptime] theorem PLine.ptime_sides (h : PLine e B) (hV : Listed e V) (hX : PAction e G X) (hx : PTime e x) :
    PTime e fun a => (B a).sides (x a) := by
  unfold Line.sides
  ptime

theorem PRound.ptime_reply {coins : ∀ a, Rail (W a) (M a) → Shuffle (Slot a) (G a)} (h : PRound e ρ)
    (hSlot : Listed e Slot) (hX : PAction e G X) (hcoins : PTime e coins) (hheld : PTime e held) :
    PTime e fun a => (ρ a).reply (coins a) (held a) := by
  obtain ⟨inference, left, right, -, -, -⟩ := h
  have pairs : PTime (ext e fun a => Rail (W a) (M a)) fun p => (ρ p.1).pairs (held p.1) p.2 :=
    .lam (by ptime) (.lam (.const F2) (by unfold Round.pairs; ptime))
  exact .lam hcoins.listed (ptime_shuffle (by ptime) hcoins.unlam pairs)

theorem PRound.ptime_receive [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)]
    {reply : ∀ a, Rail (W a) (M a) → Holding (Slot a) (X a)} (h : PRound e ρ) (hV : Listed e V) (add : PAdd e M)
    (hX : PAction e G X) (hx : PTime e x) (hB : PLine e B) (hk : PTime e k) (hreply : PTime e reply) :
    PTime e fun a => (ρ a).receive (x a) (B a) (k a) (reply a) := by
  obtain ⟨inference, left, right, -, -, source⟩ := id h
  unfold Round.receive Round.conclusion Round.ownMask Round.rightRail Line.sides
  ptime

end KeysThatCompose.Derivations
