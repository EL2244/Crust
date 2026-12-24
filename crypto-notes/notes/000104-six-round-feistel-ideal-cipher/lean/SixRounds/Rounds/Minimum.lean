import SixRounds.Rounds.Adding
import SixRounds.Rounds.ExtendedProgram
import SixRounds.Rounds.Five
import Shared.Cryptography.EfficientIndependence
import Shared.Cryptography.Asymptotics
import Shared.Cryptography.Ideal.Distinguishing

/-!
# From six rounds to every larger number, and the minimum

This is Corollary 9.4. The paper's simulator samples the further round functions lazily. Here it takes them from a family
with limited independence instead, which needs no state. That is enough, because the ideal world is analysed for fixed
further rounds, and in the real world the distinguisher causes only `q (r + 1)` evaluations.
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

section
variable {K W : Type} [AddGroup W] {r r' : ℕ}

theorem hasQueries_foldl {Q R β : Type} {g : (Q → R) → β → Fin r → β} (h : ∀ b i, HasQueries (g · b i) 1) (b : β) :
    HasQueries (fun O => Fin.foldl r (g O) b) r := by
  induction r with
  | zero => simpa using .const b
  | succ r ih =>
    simpa only [Fin.foldl_succ_last] using (ih fun b i => h b i.castSucc).bind fun b => h b (Fin.last r)

theorem hasQueries_foldr {Q R β : Type} {g : (Q → R) → Fin r → β → β} (h : ∀ i b, HasQueries (g · i b) 1) (b : β) :
    HasQueries (fun O => Fin.foldr r (g O) b) r := by
  induction r with
  | zero => simpa using .const b
  | succ r ih => simpa only [Fin.foldr_succ] using (ih fun i => h i.succ).bind (h 0)

/-- A query in the real world evaluates few round functions. -/
theorem hasQueries_realWorld (z : K × Bool × (W × W) ⊕ Fin r × K × W) :
    HasQueries (fun F : Fin r × K × W → W => Sum.map (feistel F) F z) (r + 1) := by
  obtain ⟨k, _ | _, block⟩ | z := z
  · exact ((hasQueries_foldr (fun i (y : W × W) => (HasQueries.query (i, k, y.1)).map fun w => (y.2 - w, y.1)) block).map
      Sum.inl).mono r.le_succ
  · exact ((hasQueries_foldl (fun (x : W × W) i => (HasQueries.query (i, k, x.2)).map fun w => (x.2, x.1 + w)) block).map
      Sum.inl).mono r.le_succ
  · exact ((HasQueries.query z).map Sum.inr).mono (by omega)

theorem laterRounds_apply (F : Fin r' × K × W → W) (k : K) (x : W × W) :
    laterRounds r F k x = (List.finRange r').foldl (fun x i => if i.val < r then x else (x.2, x.1 + F (i, k, x.2))) x := by
  rw [laterRounds, inTurnFrom, inTurn_apply, Fin.foldl_eq_finRange_foldl]
  congr
  funext x i
  split <;> rfl

theorem laterRounds_symm_apply (F : Fin r' × K × W → W) (k : K) (y : W × W) : (laterRounds r F k).symm y =
    (List.finRange r').reverse.foldl (fun y i => if i.val < r then y else (y.2 - F (i, k, y.1), y.1)) y := by
  rw [laterRounds, inTurnFrom, inTurn_symm_apply, Fin.foldr_eq_finRange_foldr, List.foldl_reverse]
  congr
  funext i x
  split <;> rfl

/-- A program for `r` rounds gives one for `r'` rounds. -/
theorem Simulates.extend [Finite K] [Finite W] {σ : Program (Fin r × K × W) W (K × Bool × (W × W)) (W × W)} {q qS m : ℕ}
    {ε : ℝ} (h : Simulates σ.simulator feistel (randomOracle _ _) q qS ε) (le : r ≤ r') {new : Str m → Fin r' × K × W → W}
    (independent : (law new).KWiseUniform (q * (r' + 1))) :
    Simulates (σ.extend (firstRounds r) new fun ω => laterRounds r (new ω)).simulator feistel (randomOracle _ _) q qS ε := by
  refine fun D hD => ⟨fun f hf s hs => ?_, ?_⟩
  · obtain ⟨ρ, rfl⟩ := mem_support_law.1 hs
    refine (σ.extend_queries _ _ _ f ρ [] [] D).trans_le
      ((h _ (shorten_atMost _ _ _ hD)).1 _ ?_ _ (mem_support_law.2 ⟨_, rfl⟩))
    rw [← idealCipher_followedBy (laterRounds r (new (Program.seed ρ)))⁻¹]
    exact Law.mem_support_map.2 ⟨f, hf, rfl⟩
  refine advantage_extension (unif (Str m)) (firstRounds r) new (fun ω => laterRounds r (new ω))
    (fun ω F _ => feistel_together le _ F) ?_ (fun f => σ.extend_ideal _ _ _ f D) fun ω => (h _ (shorten_atMost _ _ _ hD)).2
  -- In the real world, limited independence is as good as full independence.
  have few (F : Fin r × K × W → W) : HasQueries (fun G : Fin r' × K × W → W =>
      D.run (Sum.map (feistel (together (firstRounds r) G F)) (together (firstRounds r) G F))) (q * (r' + 1) * 1) :=
    (hD.hasQueries.comp (C := fun F => Sum.map (feistel F) F) hasQueries_realWorld).comp
      (C := fun G => together (firstRounds r) G F) fun z => by
        unfold together
        cases firstRounds r z
        exacts [.query z, .const _]
  rw [randomOracle, ← unif_firstRounds le]
  refine (Law.ex_comm _ _ _).trans (Eq.trans (Law.ex_congr _ fun F => ?_) (Law.ex_comm _ _ _))
  exact (sub_eq_zero.1 (abs_nonpos_iff.1
    ((queryIndist_of_kWiseUniform independent).close ((few F).mono (mul_one _).le) (· = true)))).symm

end

/-- **The theorem for six rounds extends to every larger number.** -/
theorem SixRoundsSuffice.moreRounds : SixRoundsSuffice → MoreRoundsSuffice := by
  rintro ⟨σ, efficient, simulates⟩
  obtain ⟨m, new, hm, hnew, independent⟩ := exists_ptime_kWiseUniform (e := enc)
    (Q := fun p : Params => Fin p.r × Str p.κ × Str p.n) (k := fun p => p.q * (p.r + 1)) (n := fun p => p.n)
    (by ptime) (by ptime) (by ptime)
  refine ⟨fun p => (σ p).extend (firstRounds 6) (new p) fun ω => laterRounds 6 (new p ω),
    efficient.extend hm (by unfold firstRounds; ptime) hnew ?_ ?_, fun p le => (simulates p).extend le (independent p)⟩
  · simp only [laterRounds_apply]
    ptime
  · simp only [laterRounds_symm_apply, ZModModule.sub_eq_add]
    ptime

/-! ## The minimum -/

theorem negligible_div_two_pow {f : ℕ → ℕ} (h : PTime enc f) : Negligible fun n => f n / 2 ^ n := by
  simpa only [mul_one_div] using Negligible.inv_two_pow.poly_mul (polyBounded_of_pbound h.pbound)

/-- A polynomial can be written out in polynomial time, so it is allowed as the key length in `SixIsTheMinimum`. -/
theorem polynomial_polyTime (p : Polynomial ℕ) : PolyTime fun n : ℕ => p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp := hp.ptime
    have hq := hq.ptime
    simp only [Polynomial.eval_add]
    exact PTime.polyTime (by ptime)
  | monomial d a =>
    simp only [Polynomial.eval_monomial]
    exact PTime.polyTime (by ptime)

/-- From six rounds on, the advantage for polynomially many queries is negligible. -/
theorem MoreRoundsSuffice.makesIdealCipher (h : MoreRoundsSuffice) {κ : ℕ → ℕ} (hκ : PolyTime κ) {r : ℕ} (le : 6 ≤ r) :
    MakesIdealCipher r κ := by
  obtain ⟨σ, efficient, simulates⟩ := h
  have hκ := hκ.ptime
  intro q
  have hq := (polynomial_polyTime q).ptime
  refine ⟨fun n => σ ⟨n, κ n, q.eval n, r, 0⟩, _, efficient.comp (φ := fun n => ⟨n, κ n, q.eval n, r, 0⟩) (by ptime),
    negligible_div_two_pow (f := fun n => 2 ^ 39 * q.eval n ^ 8) (by ptime), fun n => Program.simulates fun D hD => ?_⟩
  exact (simulates ⟨n, κ n, q.eval n, r, 0⟩ le D hD).2.trans_eq (by push_cast; ring)

/-- With fewer rounds the attack wins, since an efficient simulator makes polynomially many queries. -/
theorem not_makesIdealCipher {r : ℕ} (few : r ≤ 5) (κ : ℕ → ℕ) : ¬MakesIdealCipher r κ := by
  intro h
  obtain ⟨σ, ε, efficient, negligible, simulates⟩ := h (.C 12)
  have budget := efficient.budget.ptime
  have vanishes := negligible.add (negligible_div_two_pow (f := fun n => 3 * ((σ n).budget + 4) ^ 4) (by ptime)) 0
  obtain ⟨n, small⟩ := (vanishes.eventually_lt_const one_pos).exists
  obtain ⟨twelve, wins⟩ := five_rounds_fail r few (κ n) n
  obtain ⟨queries, advantage⟩ := simulates n _ (twelve.mono (by simp))
  push_cast [pow_zero, one_mul] at small
  linarith [wins _ _ queries]

/-- **The minimum is six.** -/
theorem MoreRoundsSuffice.minimum (h : MoreRoundsSuffice) : SixIsTheMinimum := fun κ hκ _ =>
  ⟨fun makes => not_lt.1 fun few => not_makesIdealCipher (Nat.le_of_lt_succ few) κ makes, h.makesIdealCipher hκ⟩

end SixRounds
