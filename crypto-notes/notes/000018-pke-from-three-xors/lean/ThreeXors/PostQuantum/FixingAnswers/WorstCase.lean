import ThreeXors.PostQuantum.FixingAnswers.LazySampling
import Shared.Probability.Duality.Weights

/-! # A problem that is hard in the worst case is a hard game

A solver for the hint problem has to beat a coin in every case. Suppose that no quantum circuit does. By the minimax
theorem there is then one distribution of cases on which every smaller quantum circuit fails. Otherwise a short list of
circuits would win on average in every case, and one circuit could run a random member of the list. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography Shared.Quantum
variable {Q : Set QGate} {advice : Advice} {X I : Type} [Bits X]

/-- A quantum circuit can run a random one of 2^r circuits. It runs them all, and keeps the answer that its coins
select. -/
theorem hasQCirc_mixture (hQ : toffoliHadamard ⊆ Q) {r B : ℕ} {A : Str r → X → Law F2}
    (each : ∀ c, HasQCirc Q advice (A c) B) (room : len X + 2 * r + 3 ≤ B) :
    HasQCirc Q advice (fun x => (unif (Str r)).bind (A · x)) ((2 ^ r + 2) * (33 * B)) := by
  have coins : len (Str r) = r := by simp
  have state : len ((X × Str r) × F2) = len X + r + 1 := by simp
  -- Run the circuits in T one after another. The one that the coins name overwrites the result.
  have select (T : Finset (Str r)) : HasQCirc Q advice
      (fun z : (X × Str r) × F2 => if z.1.2 ∈ T then A z.1.2 z.1.1 else .pure z.2) ((T.card + 1) * (33 * B)) := by
    induction T using Finset.induction_on with
    | empty =>
      have keep : HasCirc (fun z : (X × Str r) × F2 => z.2) 0 := IsProj.id.snd.hasCirc
      exact ((keep.hasQCirc hQ).congr fun z => ite_eq_right (by simp)).mono (by rw [len_F2, Finset.card_empty]; omega)
    | insert c T new ih =>
      have test := (hasCirc_eq_const c).comp_proj (f := fun w : ((X × Str r) × F2) × F2 => w.1.1.2)
        IsProj.id.fst.fst.snd
      have process := (IsProj.id.fst.fst.hasCirc (s := 0)).prodMk
        (test.ite (IsProj.id.snd.hasCirc (s := 0)) (IsProj.id.fst.snd.hasCirc (s := 0)))
      rw [Finset.card_insert_of_notMem new, Nat.succ_mul]
      refine (hasQCirc_call hQ (ask := fun z : (X × Str r) × F2 => z.1.1) IsProj.id.fst.fst.hasCirc (each c)
        (process.mono (by rw [len_F2]; omega)) ih (by rw [len_F2]; omega)).congr fun z => ?_
      by_cases same : z.1.2 = c
      · simp [same, new]
      · simp [same]
  -- Draw the coins, and do so for all circuits.
  have start : IsProj fun w : X × Str r => (w, (0 : F2)) := by fun_prop
  have count : (Finset.univ : Finset (Str r)).card = 2 ^ r := by simp
  have whole := hasQCirc_call hQ (ask := fun x : X => x) IsProj.id.hasCirc
    ((hasQCirc_coins hQ r).mono (t := B) (by omega)) start.hasCirc (select Finset.univ) (by omega)
  exact (whole.congr fun x => by simp).mono (by rw [count, Nat.succ_mul (2 ^ r + 1)])

variable (sample : I → Law X) (answer : I → F2)

/-- The game of finding `answer i` from a sample of `sample i`, for a case i that is drawn from π. -/
def averageCase (π : Law I) : Law (X × Set F2) := π.bind fun i => (sample i).map fun x => (x, {b | b = answer i})

/-- For every quantum circuit of size S, there is a case in which its advantage is below ε. -/
def HardInWorstCase (Q : Set QGate) (advice : Advice) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : X → Law F2, HasQCirc Q advice A S → ∃ i, ((sample i).bind A).pr (· = answer i) < 1 / 2 + ε

variable {sample answer} [Nonempty I] {s : ℕ}

/-- A form of Lemma 30.11: a problem with at most 2^s cases that is hard in the worst case is hard on some distribution
of cases, for somewhat smaller circuits. -/
theorem exists_hard_average (hQ : toffoliHadamard ⊆ Q) (pos : 0 < s) (cases : Few I s) (hX : len X ≤ s)
    (hard : HardInWorstCase sample answer Q advice ((s + 1) ^ 37) (1 / s)) :
    ∃ π, QHard Q advice (averageCase sample answer π) ((s + 1) ^ 26) (1 / 2 + 2 * (1 / s)) := by
  have := cases.finite
  have := Fintype.ofFinite I
  have spos : (0 : ℝ) < s := Nat.cast_pos.2 pos
  by_contra easy
  simp only [QHard, not_exists, not_forall, not_le] at easy
  -- The list has about s³ members.
  obtain ⟨r, enough, few⟩ : ∃ r, s ^ 3 ≤ 2 ^ r ∧ 2 ^ r ≤ 2 * s ^ 3 :=
    ⟨(s ^ 3).log2 + 1, Nat.lt_log2_self.le, by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.pow_pos pos).ne')⟩
  have long : ((1 : ℝ) - 0) ^ 2 * Real.log (Fintype.card I) ≤ 2 * (2 ^ r : ℕ) * (1 / s) ^ 2 := by
    have card : (Fintype.card I : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.card_eq_fintype_card.ge.trans cases.card_le
    have log : Real.log (Fintype.card I) ≤ s * Real.log 2 :=
      (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) card).trans_eq (Real.log_pow 2 s)
    have cube : (s : ℝ) ≤ (2 ^ r : ℕ) * (1 / s) ^ 2 :=
      calc (s : ℝ) = (s ^ 3 : ℕ) * (1 / s) ^ 2 := by push_cast; field_simp
        _ ≤ (2 ^ r : ℕ) * (1 / s) ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 enough) (sq_nonneg _)
    nlinarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  -- If no distribution is hard, then by the minimax theorem such a list has advantage 1/s in every case.
  obtain ⟨A, small, wins⟩ := minimax_sparse (v := 1 / 2 + 2 * (1 / s))
    (fun A : X → Law F2 => HasQCirc Q advice A ((s + 1) ^ 26))
    (fun i A => ((sample i).bind A).pr (· = answer i)) zero_lt_one (fun _ _ _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩)
    (fun π => let ⟨A, small, wins⟩ := easy π; ⟨A, small, wins.le⟩) (one_div_pos.2 spos) long
  have count : Fintype.card (Str r) = 2 ^ r := by simp
  let number := Fintype.equivFinOfCardEq count
  have dominate {a : ℕ} (k : ℕ) (le : a ≤ 2 ^ k * s ^ 3) : a ≤ (s + 1) ^ (k + 3) :=
    le.trans (pow_add (s + 1) k 3 ▸ Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_left s.le_succ 3))
  have linear := Nat.le_self_pow three_ne_zero s
  have short : r < 2 ^ r := Nat.lt_two_pow_self
  -- A circuit that runs a random member of the list is small enough to contradict hardness in the worst case.
  have mixture := hasQCirc_mixture hQ (fun c => small (number c)) (dominate 23 (by omega))
  obtain ⟨i, fails⟩ := hard _ (mixture.mono (by
    rw [← Nat.mul_assoc, pow_add (s + 1) 11 26]
    exact Nat.mul_le_mul_right _ (dominate 8 (by omega))))
  refine fails.not_ge
    (le_trans ?_ (Law.ex_comm (unif (Str r)) (sample i) fun c x => (A (number c) x).pr (· = answer i)).le)
  rw [ex_unif, count, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring))
    ((wins i).trans (number.sum_comp fun t => ((sample i).bind (A t)).pr (· = answer i)).ge)

/-- If the gates G keep that game hard, then the problem stays hard in the worst case, even for a random circuit. -/
theorem exists_hard_case {G : GateSet} {π : Law I} {β : ℝ} (hard : HardWith G (averageCase sample answer π) s β)
    {Ω : Type} (coins : Law Ω) {A : Ω → X → F2} (small : ∀ ω, HasCircWith G (A ω) s) :
    ∃ i, (coins.ex fun ω => (sample i).pr fun x => A ω x = answer i) ≤ β := by
  obtain ⟨i, below⟩ := π.exists_le_ex fun i => coins.ex fun ω => (sample i).pr fun x => A ω x = answer i
  exact ⟨i, below.trans ((Law.ex_comm ..).trans_le (coins.ex_le_const fun ω => hard (A ω) (small ω)))⟩

end ThreeXors.PostQuantum.FixingAnswers
