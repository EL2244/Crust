import Shared.Cryptography.Spaces
import TensorIsomorphism.Walk.Theorem

/-!
# A distinguisher gives an eavesdropper (Proposition 9.1, for any ladder)

The identity behind the security proof is applied to a function of one round. The relays then contribute nothing, and
the stop at the top contributes the advantage of the distinguisher.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Function

/-- Security bounds the probability that Eve guesses the key, which is how the paper measures her advantage. -/
theorem Secure.abs_success_le {A B M : Type} [Bits M] {𝒜 : Adversaries} {P : Protocol A B M F2} {S S' : ℕ} {ε : ℝ}
    (secure : Secure 𝒜 P S' ε) {Eve : List M → Law F2}
    (small : 𝒜.Computes (fun messages : Fin P.messages → M => Eve (List.ofFn messages)) S)
    (le : S + 𝒜.cost 1 (2 * len ((Fin P.messages → M) × F2)) ≤ S') : |success P Eve - 1 / 2| ≤ ε := by
  have key : HasCirc (fun p : (Fin P.messages → M) × F2 => p.2) 0 := IsProj.id.snd.hasCirc
  have view : HasCirc (fun p : (Fin P.messages → M) × F2 => p.1) 0 := IsProj.id.fst.hasCirc
  -- The test accepts when her guess is wrong.
  have wrong (guess : Law F2) (k : F2) : (guess.pr fun g => k + g = 1) = 1 - guess.pr (· = k) :=
    (guess.pr_congr (by revert k; decide)).trans (guess.pr_not _)
  have half (guess : Law F2) : ((unif F2).ex fun k => guess.pr (· = k)) = 1 / 2 := by
    rw [ex_unif, guess.sum_pr, ZMod.card, Nat.cast_ofNat]
  have bound := Adversaries.cannotTell_iff.1 secure _ (((small.comp view).add key).mono
    (le_trans (by cases 𝒜 <;> simp only [Adversaries.cost, len_prod, len_F2] <;> omega) le))
  simp only [advantage, Law.pr_bind, Law.pr_map, wrong, Law.ex_sub, Law.ex_const, Law.ex_prod, half,
    sub_sub_sub_cancel_left] at bound
  exact (abs_sub_comm ..).trans_le bound

namespace Ladder

/-- How much more often a distinguisher accepts `(x, [x])` than two independent samples at level `j`. -/
def gap (𝓛 : Ladder) (j : ℕ) (distinguisher : 𝓛.X j × 𝓛.X j → Law F2) : ℝ :=
  ((maskedPair (𝓛.μ j) (𝓛.mask j)).bind distinguisher).pr (· = 1) -
    (((𝓛.μ j).prod (𝓛.μ j)).bind distinguisher).pr (· = 1)

variable {𝓛 : Ladder} {𝒜 : Adversaries} {ζ δ ε η : ℝ} {sampler lam S t : ℕ} (i : 𝓛.Round) (u : 𝓛.Child i)

/-! ## The terms of the identity -/

/-- The pair that Eve examines: a child of the request, and the answer for it. -/
def examined (round : 𝓛.X i × 𝓛.Reply i) : 𝓛.X (i + 1) × 𝓛.X (i + 1) :=
  ((𝓛.move i).child u round.1 round.2.1, round.2.2 u)

/-- Under `Stop_0` that pair is close to `(x, [x])` if `a = 1`, and to two independent samples if `a = 0`. -/
theorem Valid.examined_top (valid : 𝓛.Valid ζ δ sampler) :
    Close ζ (maskedPair (𝓛.μ (i + 1)) (𝓛.mask (i + 1))) ((𝓛.run.stop 1 0).map fun τ => examined i u (τ i)) ∧
    Close ζ ((𝓛.μ (i + 1)).prod (𝓛.μ (i + 1))) ((𝓛.run.stop 0 0).map fun τ => examined i u (τ i)) := by
  obtain ⟨invent, -, close⟩ := valid.preimage_sampling i i.2 u
  have child : Close ζ (𝓛.μ (i + 1)) ((𝓛.parents i).map fun p => (𝓛.move i).child u p.1 p.2) := by
    simpa [parents, Law.prod] using close.map Prod.snd
  have eq (a : F2) : ((𝓛.run.stop a 0).map fun τ => examined i u (τ i)) =
      (if a = 1 then 𝓛.besideChild i u else 𝓛.besideSample i).map fun q => ((𝓛.move i).child u q.1.1 q.1.2, q.2) := by
    rw [valid.stop_top, ← Law.map_map _ (fun τ : 𝓛.Transcript => τ i), Law.pi_map_apply, mixedRound_eq _ u]
    by_cases h : a = 1 <;> simp [h, examined]
  rw [eq, eq, ite_eq_left rfl, ite_eq_right zero_ne_one]
  exact ⟨child.bind_left _, child.bind_left _⟩

/-- For `a = 0`, any one round has the same law under `Stop_j` as under `Relay_(j+1)`. -/
theorem Valid.round_stop_eq_relay (valid : 𝓛.Valid ζ δ sampler) (j : 𝓛.Round) (h : j + 1 < 𝓛.L)
    (ψ : 𝓛.X i × 𝓛.Reply i → ℝ) :
    ((𝓛.run.stop 0 j).ex fun τ => ψ (τ i)) = (𝓛.run.relay 0 (j + 1)).ex fun τ => ψ (τ i) := by
  rw [stop_zero j h, relay_zero j h]
  refine 𝓛.bob.ex_congr fun B => 𝓛.alice.ex_congr fun A => ?_
  simp only [maskedPair, Law.ex_map, Law.ex_bind, Law.ex_prod, dialogue, Alice.reply_zero, Alice.withAnswer]
  by_cases next : i = ⟨j + 1, h⟩
  · subst next
    have ne : (⟨j + 1, h⟩ : 𝓛.Round) ≠ j := Fin.ne_of_val_ne j.val.succ_ne_self
    simp only [update_self, update_of_ne ne, Law.ex_const]
    rw [Law.ex_comm]
    refine ((Law.ex_congr _ fun g => ?_).trans (Law.ex_const ..)).symm
    exact congrArg (Law.ex · fun y => ψ (y, A.ρ ⟨j + 1, h⟩, A.fresh ⟨j + 1, h⟩)) (valid.invariant (j + 1) h.le g)
  · simp only [update_of_ne next, Law.ex_const]

/-! ## Predicting Bob's guess -/

variable (distinguisher : 𝓛.X (i + 1) × 𝓛.X (i + 1) → Law F2)

/-- The probability that the distinguisher's output is Bob's guess. -/
def predicts : ℝ := 𝓛.run.outcome.ex fun o => (distinguisher (examined i u (o.2.1 i))).pr (· = o.2.2)

/-- **The distinguisher predicts Bob's guess,** with its own advantage divided by `2 Λ`. -/
theorem Valid.predicts_eq_gap (valid : 𝓛.Valid ζ δ sampler) :
    |2 * 𝓛.Λ * (predicts i u distinguisher - 1 / 2) - 𝓛.gap (i + 1) distinguisher| ≤ 2 * ζ + δ := by
  let accept (τ : 𝓛.Transcript) : ℝ := (distinguisher (examined i u (τ i))).pr (· = 1)
  let f (τ : 𝓛.Transcript) : ℝ := 2 * accept τ - 1
  have signed : 𝓛.run.Δ f = 2 * predicts i u distinguisher - 1 := by
    rw [predicts, ← Law.ex_const_mul, ← 𝓛.run.outcome.ex_const 1, ← Law.ex_sub]
    refine Law.ex_congr _ fun ⟨_, τ, s⟩ => ?_
    rcases F2.eq_zero_or_one s with rfl | rfl
    · have : (distinguisher (examined i u (τ i))).pr (· = 0) = 1 - accept τ :=
        (Law.pr_congr _ (by decide)).trans (Law.pr_not ..)
      simp only [this, f, sign_zero]
      ring
    · simp only [f, accept, sign_one, one_mul]
  have relays : ∑ j ∈ Finset.range (𝓛.run.L - 1), ((𝓛.run.stop 0 j).ex f - (𝓛.run.relay 0 (j + 1)).ex f) = 0 := by
    refine Finset.sum_eq_zero fun j mem => sub_eq_zero.2 ?_
    have lt : j + 1 < 𝓛.L := Nat.add_lt_of_lt_sub (Finset.mem_range.1 mem)
    exact valid.round_stop_eq_relay i ⟨j, by omega⟩ lt fun r => 2 * (distinguisher (examined i u r)).pr (· = 1) - 1
  have top (a : F2) : (𝓛.run.stop a 0).ex f = 2 * (𝓛.run.stop a 0).ex accept - 1 := by
    rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  have one : |_ - (𝓛.run.stop 1 0).ex accept| ≤ ζ := (valid.examined_top i u).1.bind_left distinguisher (· = 1)
  have zero : |_ - (𝓛.run.stop 0 0).ex accept| ≤ ζ := (valid.examined_top i u).2.bind_left distinguisher (· = 1)
  have read : |𝓛.run.err f| ≤ δ := valid.balanced.abs_err_le fun τ => abs_le.2
    ⟨by linarith [show 0 ≤ accept τ from Law.pr_nonneg .., show f τ = 2 * accept τ - 1 from rfl],
      by linarith [show accept τ ≤ 1 from Law.pr_le_one .., show f τ = 2 * accept τ - 1 from rfl]⟩
  have identity : 2 * 𝓛.Λ * 𝓛.run.Δ f = _ := valid.balanced.cancellation f
  rw [signed, relays, top, top] at identity
  rw [abs_le] at one zero read ⊢
  unfold gap
  constructor <;> linarith [one.1, one.2, zero.1, zero.2, read.1, read.2]

/-! ## Finding the key -/

/-- Eve's guess at the key from one run, if the key is `κ`. -/
def vote (κ : F2) : Law F2 := (𝓛.run.seen κ).bind fun v => (distinguisher (examined i u (v.1 i))).map (v.2 + ·)

theorem pr_vote (κ : F2) : (vote i u distinguisher κ).pr (· = κ) = predicts i u distinguisher :=
  have right : ∀ κ s s' : F2, κ + s + s' = κ ↔ s' = s := by decide
  𝓛.run.outcome.ex_congr fun o => (distinguisher _).pr_congr (right κ o.2.2)

theorem oneCall_layout {N : ℕ} (r : Fin N) (v : Fin N → 𝓛.Transcript × F2) :
    oneCall i u distinguisher r (List.ofFn (layout v)) =
      (distinguisher (examined i u ((v r).1 i))).map ((v r).2 + ·) := by
  rw [oneCall, ofRun_layout, requestIn_upTo (by omega), replyIn_upTo (by omega), lastIn_upTo]
  rfl

theorem success_eq (Eve : List (Fin (𝓛.N lam) → 𝓛.Message) → Law F2) : success (𝓛.walk lam) Eve =
    (unif F2).ex fun κ => ((𝓛.run.seen κ).iid _).ex fun v => (Eve (List.ofFn (layout v))).pr (· = κ) := by
  rw [success, session_eq]
  rfl

theorem success_oneCall (r : Fin (𝓛.N lam)) :
    success (𝓛.walk lam) (oneCall i u distinguisher r) = predicts i u distinguisher := by
  simp only [success_eq, oneCall_layout]
  exact (Law.ex_congr _ fun κ => (Law.ex_pi_apply (fun _ => 𝓛.run.seen κ) r
    fun v => ((distinguisher (examined i u (v.1 i))).map (v.2 + ·)).pr (· = κ)).trans (pr_vote ..)).trans
      (Law.ex_const ..)

variable {distinguisher}

theorem Valid.le_predicts (valid : 𝓛.Valid ζ δ sampler) (tells : η + 2 * ζ + δ ≤ 𝓛.gap (i + 1) distinguisher) :
    1 / 2 + η / (2 * 𝓛.Λ) ≤ predicts i u distinguisher := by
  rw [← le_sub_iff_add_le', div_le_iff₀' (show (0 : ℝ) < 2 * 𝓛.Λ from mul_pos two_pos valid.balanced.Λ_pos)]
  linarith [(abs_le.1 (valid.predicts_eq_gap i u distinguisher)).1]

theorem Valid.oneCall_succeeds (valid : 𝓛.Valid ζ δ sampler) (tells : η + 2 * ζ + δ ≤ 𝓛.gap (i + 1) distinguisher)
    (r : Fin (𝓛.N lam)) : 1 / 2 + η / (2 * 𝓛.Λ) ≤ success (𝓛.walk lam) (oneCall i u distinguisher r) :=
  (valid.le_predicts i u tells).trans (success_oneCall ..).ge

theorem Valid.manyCalls_succeeds (valid : 𝓛.Valid ζ δ sampler) (nonneg : 0 ≤ η)
    (tells : η + 2 * ζ + δ ≤ 𝓛.gap (i + 1) distinguisher) (lam : ℕ) :
    1 - Real.exp (-(4 * lam * η ^ 2)) ≤ success (𝓛.walk lam) (manyCalls i u distinguisher) := by
  have pos : (0 : ℝ) < 𝓛.Λ := valid.balanced.Λ_pos
  simp only [success_eq, manyCalls, oneCall_layout]
  refine Law.const_le_ex _ fun κ => ?_
  have wrong := pr_majority_ne_le (by positivity) ((valid.le_predicts i u tells).trans (pr_vote i u _ κ).ge) (𝓛.N lam)
  have exponent : 2 * 𝓛.N lam * (η / (2 * 𝓛.Λ)) ^ 2 = 4 * lam * η ^ 2 := by rw [N]; push_cast; field_simp; ring
  rw [Law.pr_not, exponent, vote, Law.iid, Law.pi_bind] at wrong
  exact sub_le_comm.1 wrong

/-! ## The size of the eavesdropper -/

/-- Opening a box takes a gate for each bit. -/
theorem hasCirc_getD {X : Type} [Bits X] (blank : X) : HasCirc (fun o : Option X => o.getD blank) (len X) := by
  have wire (j : Idx (Option X)) : HasCirc (bit j) 0 := (IsProj.id.bit j).hasCirc
  have each (j : Idx X) : HasCirc (fun o : Option X => bit j (o.getD blank)) 1 :=
    (HasCirc.op (fun filled b => if filled = 1 then b else bit j blank) (wire (Sum.inl ())) (wire (Sum.inr j))).congr
      (by rintro (_ | _) <;> rfl)
  obtain ⟨s, le, wires, gates, outputs⟩ := HasCirc.pi_const (f := fun (o : Option X) j => bit j (o.getD blank)) each
  exact ⟨s, by simpa [card_idx] using le, wires, gates, fun j => outputs ⟨j, ()⟩⟩

theorem len_round_le (pos : 1 ≤ 𝓛.N lam) : len (𝓛.X i) + len (𝓛.Reply i) < 𝓛.sessionBits lam := by
  have boxes : len 𝓛.Message = ∑ j : 𝓛.Round, (1 + len (𝓛.X j)) + (∑ j : 𝓛.Round, (1 + len (𝓛.Reply j)) + (1 + 1)) := by
    show len ((∀ j : 𝓛.Round, Option (𝓛.X j)) × (∀ j : 𝓛.Round, Option (𝓛.Reply j)) × Option F2) = _
    rw [len_prod, len_prod, len_pi, len_pi]
    simp only [len_option, len_F2]
  have request := Finset.single_le_sum (f := fun j : 𝓛.Round => 1 + len (𝓛.X j)) (by simp) (Finset.mem_univ i)
  have reply := Finset.single_le_sum (f := fun j : 𝓛.Round => 1 + len (𝓛.Reply j)) (by simp) (Finset.mem_univ i)
  have all := (Nat.le_mul_of_pos_left (len 𝓛.Message) pos).trans (Nat.le_mul_of_pos_left _ (2 * 𝓛.L).add_one_pos)
  rw [sessionBits, len_prod (β := F2), len_fun (ι := Fin _), len_fun (ι := Fin _), Fintype.card_fin,
    Fintype.card_fin, len_F2]
  omega

theorem computes_oneCall (small : 𝒜.Computes distinguisher S)
    (child : HasCirc (fun p : 𝓛.X i × 𝓛.Coins i => (𝓛.move i).child u p.1 p.2) t) (r : Fin (𝓛.N lam)) :
    𝒜.Computes (fun view : Fin (2 * 𝓛.L + 1) → _ => oneCall i u distinguisher r (List.ofFn view))
      (S + 9 * t + 22 * 𝓛.sessionBits lam + 4) := by
  have boxes (m : Fin (2 * 𝓛.L + 1)) : IsProj fun view : Fin (2 * 𝓛.L + 1) → Fin (𝓛.N lam) → 𝓛.Message =>
      ((view m r).request, (view m r).reply, (view m r).last) :=
    IsProj.comp (g := fun runs : Fin (𝓛.N lam) → 𝓛.Message => runs r) (.apply r) (.apply m)
  have round := ((hasCirc_getD default).comp_proj ((IsProj.apply i).comp (boxes ⟨2 * i, by omega⟩).fst)).prodMk
    ((hasCirc_getD default).comp_proj ((IsProj.apply i).comp (boxes ⟨2 * i + 1, by omega⟩).snd.fst))
  have last := (hasCirc_getD 0).comp_proj (boxes ⟨2 * 𝓛.L, by omega⟩).snd.snd
  have examine : HasCirc (examined i u) (t + 0) :=
    (child.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.fst)).prodMk ((IsProj.apply u).comp IsProj.id.snd.snd).hasCirc
  have answer : len (𝓛.X (i + 1)) ≤ len (𝓛.Reply i) := by
    rw [len_prod, len_fun]
    exact le_add_left (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨u⟩))
  have nth (view : Fin (2 * 𝓛.L + 1) → Fin (𝓛.N lam) → 𝓛.Message) (m : ℕ) (lt : m < 2 * 𝓛.L + 1) :
      (ofRun r (List.ofFn view))[m]? = some (view ⟨m, lt⟩ r) := by
    simp only [ofRun, List.getElem?_map, List.getElem?_ofFn, dite_eq_left lt, Option.map_some]
  simp only [oneCall, requestIn, replyIn, lastIn, nth _ (2 * i) (by omega), nth _ (2 * i + 1) (by omega),
    nth _ (2 * 𝓛.L) (by omega)]
  refine ((small.comp (examine.comp round)).add last).mono ?_
  have := 𝒜.cost_le (t + 0 + (len (𝓛.X i) + len (𝓛.Reply i))) (len (𝓛.X (i + 1) × 𝓛.X (i + 1)))
  have := 𝒜.cost_le (len F2 + 1) (len (Fin (2 * 𝓛.L + 1) → Fin (𝓛.N lam) → 𝓛.Message) + 1)
  have := len_round_le (lam := lam) i r.pos
  simp only [sessionBits, len_prod, len_F2] at *
  omega

/-- If the walk is secure, then masks hide at every level `i + 1`. The eavesdropper has to compute one child. -/
theorem Valid.masksHide_of_secure (valid : 𝓛.Valid ζ δ sampler) (pos : 1 ≤ lam)
    (child : HasCirc (fun p : 𝓛.X i × 𝓛.Coins i => (𝓛.move i).child u p.1 p.2) t)
    (secure : Secure 𝒜 (𝓛.walk lam) (S + (9 * t + 30 * 𝓛.sessionBits lam + 17)) ε) :
    MasksHide 𝒜 (𝓛.μ (i + 1)) (𝓛.mask (i + 1)) S (2 * 𝓛.Λ * ε + (2 * ζ + δ)) := by
  refine Adversaries.cannotTell_iff.2 fun distinguisher small => ?_
  have weight : (0 : ℝ) < 𝓛.Λ := valid.balanced.Λ_pos
  let r : Fin (𝓛.N lam) := ⟨0, Nat.mul_pos (by omega) (Nat.pow_pos (Nat.cast_pos.1 weight))⟩
  have guess := secure.abs_success_le (Eve := oneCall i u distinguisher r) (computes_oneCall i u small child r)
    (show _ + 𝒜.cost 1 (2 * 𝓛.sessionBits lam) ≤ _ by have := 𝒜.cost_le 1 (2 * 𝓛.sessionBits lam); omega)
  rw [success_oneCall, abs_le] at guess
  have gap := abs_le.1 (valid.predicts_eq_gap i u distinguisher)
  refine (abs_le (a := 𝓛.gap (i + 1) distinguisher)).2 ⟨?_, ?_⟩
  · linarith [gap.2, mul_le_mul_of_nonneg_left guess.1 weight.le]
  · linarith [gap.1, mul_le_mul_of_nonneg_left guess.2 weight.le]

end Ladder
end TensorIsomorphism
