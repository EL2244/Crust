import AnyHardCode.Advice.Descent.Wiring
import AnyHardCode.Definitions.Advice
import AnyHardCode.Protocol.Sessions
import Shared.Cryptography.OneWay.Losses
import Shared.Probability.Concentration.Hoeffding

/-! # Estimating Eve's success without coins

A trial simulates a session and sees whether Eve guesses its bit. By Hoeffding's inequality, one fixed sample of coins gives
accurate estimates for all inputs at once. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Finset Shared

/-- The eavesdropper that an oracle stands for. -/
abbrev Oracle.eve (E : Oracle) : Eve := .ofFun E.guess

/-- The number of trials for inputs of `n` bits and the accuracy `1 / n`. -/
abbrev trials (n : ℕ) : ℕ := (n + 1) * n ^ 2

theorem exists_sample {Ω : Type} {w n : ℕ} (μ : Law Ω) (wins : Ω → Str w → Prop) [∀ ω x, Decidable (wins ω x)] (pos : 0 < n)
    (short : w ≤ n) : ∃ sample : Fin (trials n) → Ω, (∀ i, sample i ∈ μ.support) ∧
      ∀ x, |(#{i | wins (sample i) x} : ℝ) / trials n - μ.pr (wins · x)| ≤ 1 / n := by
  obtain ⟨sample, mem, close⟩ := μ.exists_sample_forall_abs_lt (ι := Fin (trials n)) (ε := 1 / n) (l := 0) (u := 1) univ
    (fun x ω => if wins ω x then 1 else 0) (fun _ _ _ => by split_ifs <;> norm_num) (by positivity) <| calc
      _ ≤ (2 : ℝ) ^ n * (2 * (1 / 2 ^ (n + 2))) := by
        gcongr
        · simpa using pow_le_pow_right₀ one_le_two short
        · exact exp_neg_le_one_div_two_pow (by simp only [Fintype.card_fin]; push_cast; field_simp; linarith)
      _ < 1 := by field_simp; norm_num [pow_add]
  refine ⟨sample, mem, fun x => le_of_eq_of_le ?_ (close x (mem_univ x)).le⟩
  rw [sum_boole, Fintype.card_fin, Law.pr]
  congr!

variable {α : Type} {e : α → Tree}

/-- One trial is a random circuit, into which a small number `i` can be wired. -/
theorem exists_trial {i : α → ℕ} {μ : α → Law (List Word × F2)} (hμ : PSample (fun a => .node (enc (i a)) (e a)) μ) :
    ∃ s, PolyBounded s ∧ ∀ (E : Oracle) (n : ℕ), ∀ w ≤ n, ∀ j ≤ n, ∃ trial : Law (_ → Str w → F2),
      (∀ A ∈ trial.support, HasOracleCirc A (s n)) ∧
      ∀ a, i a = j → codeLength (e a) ≤ w → (trial.pr fun A => A E.guess (codeBits w (e a)) = 0) = E.eve.success (μ a) := by
  obtain ⟨r, draw, hr, hdraw, draws⟩ := hμ
  obtain ⟨R, hR, few⟩ := hr.pbound.exists_le_of_codeLength
  have := polyBounded_of_pbound hR.pbound
  -- The coins are wired in as well. One circuit writes the transcript, and another the bit.
  let Wired := α × Oracle × Σ R, Str R
  let session (p : Wired) := draw p.1 (resize _ _ p.2.2.2)
  have input := PTree.self (e := fun p : Wired => .node (enc (i p.1, p.2.2)) (e p.1))
  have situation : PTree _ fun p : Wired => .node (enc (i p.1)) (e p.1) := input.fst.fst.node input.snd
  have time : PTime (fun p => .node (enc (i p.1, p.2.2)) (e p.1)) session := by
    have := hr.pull Prod.fst situation
    have : PTime _ fun p : Wired => p.2.2.1 := input.fst.snd.fst
    have : PTime _ fun p : Wired => p.2.2.2 := input.fst.snd.snd
    refine hdraw.pull (fun p : Wired => ⟨p.1, resize _ _ p.2.2.2⟩) (situation.node ?_)
    show PTime _ fun (p : Wired) (k : Fin (r p.1)) => if h : k.1 < p.2.2.1 then p.2.2.2 ⟨k, h⟩ else 0
    polytime
  obtain ⟨s, _, transcript⟩ := (time.fst.finds (O := (·.2.1)) (good := fun p y => (session p).1 = y) fun _ => rfl).exists_circuit
  obtain ⟨t, _, key⟩ := (time.snd.finds (O := (·.2.1)) (good := fun p y => (session p).2 = y) fun _ => rfl).exists_circuit
  let R' (n : ℕ) := R (3 * n + 2)
  have : PTime enc fun n => R (3 * n + 2) := hR.pull _ (show PTime enc fun n => 3 * n + 2 by polytime)
  obtain ⟨b, hb, short⟩ : Bounded enc fun n => Fin (n + 1) × Str (R' n) := by polytime
  have := polyBounded_of_pbound hb
  let W (n : ℕ) := b n + 2 * R' n + n + 3
  refine ⟨fun n => 1 + (1 + (s (W n) + 0) + t (W n)), by fun_prop, fun E n w le j small => ?_⟩
  have room (coins : Str (R' n)) : (enc (j, (⟨_, coins⟩ : Σ R, Str R))).size + w < W n := by
    have : (enc j).size + (enc coins).size + 1 ≤ b n := short n (⟨j, by omega⟩, coins)
    show (enc j).size + ((enc (R' n)).size + (enc coins).size + 1) + 1 + w < b n + 2 * R' n + n + 3
    linarith [size_enc_nat (R' n)]
  choose T sizeT transcript using fun coins => transcript E _ w _ E.m (room coins)
  choose K sizeK key using fun coins => key E _ w _ 1 (room coins)
  refine ⟨(unif _).bind fun coins => law fun (hers : Str E.r) D x => D (T coins D x, hers) - K coins D x 0, ?_, ?_⟩
  · simp only [Law.mem_support_bind, mem_support_law]
    rintro _ ⟨coins, -, hers, rfl⟩
    exact (IsProj.op (· - ·) IsProj.id.fst IsProj.id.snd).hasOracleCirc.comp <|
      ((HasOracleCirc.queryBit (R := F2) ()).comp ((sizeT coins).prodMk (IsProj.const hers).hasCirc.hasOracleCirc)).prodMk
        ((sizeK coins).proj (.apply 0))
  · rintro a rfl fits
    have enough : r a ≤ R' n := few a _ <| by
      rw [codeLength_eq] at fits ⊢
      show (enc (i a)).size + (enc (e a)).size + 1 ≤ _
      linarith [size_enc_nat (i a)]
    have bit : ∀ b : F2, codeBits 1 b 0 = b := by decide
    replace transcript coins := exists_eq_left'.1 (transcript coins (a, E, ⟨_, coins⟩) rfl rfl fits)
    replace key coins := exists_eq_left'.1 (key coins (a, E, ⟨_, coins⟩) rfl rfl fits)
    rw [draws, law, ← law_of_surjective (resize _ _).toAddMonoidHom fun coins => ⟨_, resize_resize enough coins⟩]
    refine Law.ex_congr (unif _) fun coins => Law.pr_congr (unif _) fun hers => ?_
    simp only [transcript, key, bit, sub_eq_zero]
    rfl

/-- Eve's success in polynomially many experiments can be estimated to within `3 / n`. -/
theorem finds_estimates {J : α → Type} [∀ a, Fintype (J a)] [∀ a, Coded (J a)] {μ : ∀ a, J a → Law (List Word × F2)} {n : α → ℕ}
    (O : α → Oracle) (hJ : Listed e J) (hμ : PApprox (ext e J) fun p => μ p.1 p.2) (hn : PTime e n) :
    Finds e O fun a (estimate : J a → ℕ) => ∀ j, |estimate j - n a * (O a).eve.success (μ a j)| ≤ 3 := by
  classical
  obtain ⟨ρ, hρ, close⟩ := hμ.exists_sample (k := (n ·.1)) hn.weaken
  let index (p : Σ a, J a) := (allOf (J p.1)).idxOf p.2
  have input := PTree.self (e := fun p : Σ a, J a => .node (enc (index p)) (e p.1))
  have experiment : PTime (fun p : Σ a, J a => .node (enc (index p)) (e p.1)) (·.2) :=
    have := hJ.pull (fun p : Σ a, J a => p.1) input.snd
    have : PTime _ index := input.fst
    PTime.congr (f := fun p => (allOf (J p.1))[index p]'(List.idxOf_lt_length_of_mem (mem_allOf p.2))) (by polytime)
      fun _ => (List.getElem_idxOf _).symm
  obtain ⟨s, _, trial⟩ := exists_trial (hρ.pull id (input.snd.node experiment))
  obtain ⟨B, hB, above, large⟩ : ∃ B : ℕ → ℕ, PTime enc B ∧ (∀ w, w < B w) ∧
      ∀ a w, codeLength (e a) ≤ w → n a + (allOf (J a)).length ≤ B w :=
    let ⟨N, _, large⟩ := (hn.pbound.add hJ.length.pbound).exists_le_of_codeLength
    ⟨fun w => N w + (w + 1), by polytime, by grind, by grind⟩
  have := polyBounded_of_pbound hB.pbound
  -- The circuit makes the trials, and the machine counts the successes.
  refine finds_of_circuit (W := fun w => Fin (B w) → Fin (trials (B w)) → F2) (s := fun w => B w * (trials (B w) * s (B w)))
    (fun a w out => ∀ j, ∃ lt : index ⟨a, j⟩ < B w,
      n a * |(#{i | out ⟨_, lt⟩ i = 0} : ℝ) / trials (B w) - (O a).eve.success (ρ ⟨a, j⟩)| ≤ 1)
    (by polytime) (by fun_prop) (fun E w => ?_) fun e' a w out raw ha hw hout => ?_
  · choose trial size succeeds using fun j : Fin (B w) => trial E (B w) w (above w).le j j.2.le
    choose A mem accurate using fun j => exists_sample (trial j) (fun A x => A E.guess x = 0) (above w).pos (above w).le
    refine ⟨fun D x j i => A j i D x, by simpa using HasOracleCirc.pi fun j => .pi fun i => size j _ (mem j i), ?_⟩
    rintro a rfl fits j
    have := large a w fits
    have lt : index ⟨a, j⟩ < B w := (List.idxOf_lt_length_of_mem (mem_allOf j)).trans_le (by omega)
    use lt
    grw [← show _ = (O a).eve.success (ρ ⟨a, j⟩) from succeeds ⟨_, lt⟩ ⟨a, j⟩ rfl fits, accurate, mul_one_div]
    exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
  · choose lt accurate using raw
    have := hJ.pull a ha
    have := hn.pull a ha
    have := hB.pull w hw
    refine ⟨fun b j => n (a b) * #{i | out b ⟨_, lt b j⟩ i = 0} / trials (B (w b)), by polytime, fun b j => ?_⟩
    -- Rounding, sampling and the simulation each err by at most `1 / n`.
    have rounding (k m : ℕ) : |((k / m : ℕ) : ℝ) - k / m| ≤ 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact Nat.abs_floor_sub_le (by positivity)
    have simulation : n (a b) * |(O (a b)).eve.success (ρ ⟨a b, j⟩) - (O (a b)).eve.success (μ (a b) j)| ≤ 1 := by
      grw [Eve.success, Eve.success, (close ⟨a b, j⟩).abs_ex_sub_le (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..,
        mul_one_div]
      exact div_le_one_of_le₀ (mod_cast Nat.lt_two_pow_self.le) (by positivity)
    have sampling := accurate b j
    have := rounding (n (a b) * #{i | out b ⟨_, lt b j⟩ i = 0}) (trials (B (w b)))
    rw [← Nat.abs_cast (n (a b)), ← abs_mul] at sampling simulation
    rw [Nat.cast_mul (n _), mul_div_assoc] at this
    rw [abs_le] at *
    constructor <;> linarith

end AnyHardCode.Advice
