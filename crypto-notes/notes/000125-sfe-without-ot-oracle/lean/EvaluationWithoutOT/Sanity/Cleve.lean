import EvaluationWithoutOT.Sanity.Cheaters

/-!
# Cleve's bound

Relative to every oracle, every coin toss with `R` rounds has a cheater who achieves a bias of order `1 / R`. The first
two backup bits are independent and the last two agree, so at some message their correlation jumps by about `1 / R`.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Filter Shared

namespace Protocol
variable (P : Protocol Bool)

/-- Cleve's cheater in the place of `q`. It quits before message `k + 1` if its next backup bit is 0, or if it is
`blind`, and otherwise at its next turn. -/
def cleve (q : Party) (k : ℕ) (blind : Bool) (v : View) : Bool :=
  if v.messages.length = k then blind || !P.output q ⟨v.input, v.tape, v.messages ++ [P.next q v]⟩
  else decide (v.messages.length = k + 2)

variable {P}

/-- The other party then outputs one of two backup bits. -/
theorem bias_cleve (k : ℕ) (blind : Bool) :
    P.bias (!speaker k) (P.failStop (!!speaker k) (P.cleve (!!speaker k) k blind)) =
      |((twoTapes P.length).ex fun r => (P.backup r
        (if blind || !P.output (speaker k) (P.view r (speaker k) (k + 1)) then k else k + 2)).toNat) - 1 / 2| := by
  have transcript (r : Secret × Secret) {A B : Strategy}
      (honest : side (A, B) (!speaker k) = P.honest (!speaker k) (side r (!speaker k)).1 (side r (!speaker k)).2)
      (cheater : side (A, B) (speaker k) = fun l =>
        if P.cleve (speaker k) k blind ⟨(side r (speaker k)).1, (side r (speaker k)).2, l⟩ then none
        else P.honest (speaker k) (side r (speaker k)).1 (side r (speaker k)).2 l) :
      P.transcript A B = P.history r
        (min (if blind || !P.output (speaker k) (P.view r (speaker k) (k + 1)) then k else k + 2) P.rounds) := by
    have quits (i : ℕ) : P.cleve (speaker k) k blind (P.view r (speaker k) i) =
        if i = k then blind || !P.output (speaker k) (P.view r (speaker k) (k + 1)) else decide (i = k + 2) := by
      simp only [cleve, view, length_history]
      split_ifs with e
      · subst e; rfl
      · rfl
    generalize (blind || !P.output (speaker k) (P.view r (speaker k) (k + 1))) = now at quits
    refine P.transcript_eq_history r (min_le_right ..) (fun i lt => ?_) fun lt => ?_
    · by_cases turn : speaker i = speaker k
      · have goesOn : ¬P.cleve (speaker k) k blind (P.view r (speaker k) i) := by
          cases now <;> simp [quits] at lt ⊢ <;> omega
        rw [turn]
        exact (congrFun cheater _).trans (ite_eq_right goesOn)
      · rw [Bool.eq_not_iff.2 turn]
        exact congrFun honest _
    · rw [Nat.min_eq_left ((min_lt_iff.1 lt).resolve_right (lt_irrefl _)).le]
      cases now
      · rw [ite_eq_right (by simp), speaker_succ, speaker_succ, Bool.not_not]
        exact (congrFun cheater _).trans (ite_eq_left ((quits _).trans (by simp)))
      · exact (congrFun cheater _).trans (ite_eq_left ((quits _).trans (by simp)))
  have owner (now : Bool) : speaker (if now then k else k + 2) = speaker k := by
    cases now <;> simp [speaker_succ]
  simp only [Protocol.bias, failStop, twoTapes, secret, Law.ex_prod, Law.ex_map, pr_bit_true, backup, owner,
    Bool.not_not]
  refine congrArg (fun x : ℝ => |x - 1 / 2|) ?_
  revert transcript
  cases speaker k <;> intro transcript
  · exact Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
      congrArg (fun l => ((P.output true ⟨[], b, l⟩).toNat : ℝ)) (transcript (([], a), ([], b)) rfl rfl)
  · rw [Law.ex_comm]
    exact Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
      congrArg (fun l => ((P.output false ⟨[], a, l⟩).toNat : ℝ)) (transcript (([], a), ([], b)) rfl rfl)

/-- If none of these cheaters achieves a bias above `β`, then `β` is of order `1 / rounds`. -/
theorem le_bias_of_cleve {β : ℝ} (close : Close (1 / 20) (P.outputs [] []) (law fun b : Bool => (b, b)))
    (fair : ∀ p blind, ∀ k ≤ P.rounds, P.bias p (P.failStop (!p) (P.cleve (!p) k blind)) ≤ β) :
    1 / 5 ≤ 2 * P.rounds * β + β + β ^ 2 := by
  have pos := rounds_pos (close.mono (by norm_num))
  let one (k : ℕ) : ℝ := (twoTapes P.length).ex fun r => (P.backup r k).toNat
  let both (k : ℕ) : ℝ := (twoTapes P.length).ex fun r => (P.backup r k).toNat * (P.backup r (k + 1)).toNat
  have uniform (k : ℕ) (le : k ≤ P.rounds) : |one k - 1 / 2| ≤ β := by
    simpa only [bias_cleve, Bool.true_or, ite_true] using fair (!speaker k) true k le
  have step (k : ℕ) (lt : k < P.rounds) : both (k + 1) - both k ≤ 2 * β := by
    have biased := fair (!speaker k) false k lt.le
    have ahead (r) : P.output (speaker k) (P.view r (speaker k) (k + 1)) = P.backup r (k + 1) := by
      rw [backup, speaker_succ, Bool.not_not, Nat.min_eq_left lt]
    have split (r) : ((P.backup r (if false || !P.backup r (k + 1) then k else k + 2)).toNat : ℝ) =
        (P.backup r k).toNat + ((P.backup r (k + 1)).toNat * (P.backup r (k + 1 + 1)).toNat -
          (P.backup r k).toNat * (P.backup r (k + 1)).toNat) := by
      cases P.backup r (k + 1) <;> simp
    simp only [bias_cleve, ahead, split, Law.ex_add, Law.ex_sub] at biased
    linarith [(abs_le.1 biased).2, (abs_le.1 (uniform k lt.le)).1]
  have total (k : ℕ) (le : k ≤ P.rounds) : both k - both 0 ≤ 2 * k * β := by
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [ih (by omega), step k le]
  have first : both 0 = one 0 * one 1 := by
    simp only [both, one, backup, Nat.zero_min, Nat.zero_add, Nat.min_eq_left pos, twoTapes, Law.ex_prod]
    let ofBob (b : Secret) : ℝ := (P.output bob ⟨b.1, b.2, []⟩).toNat
    let ofAlice (a : Secret) : ℝ := (P.output alice ⟨a.1, a.2, [P.next alice ⟨a.1, a.2, []⟩]⟩).toNat
    change (Law.ex _ fun a => Law.ex _ fun b => ofBob b * ofAlice a) =
      (Law.ex _ fun _ => Law.ex _ ofBob) * Law.ex _ fun a => Law.ex _ fun _ => ofAlice a
    simp only [Law.ex_mul_const, Law.ex_const_mul, Law.ex_const]
  have last : 1 / 2 - 1 / 20 ≤ both P.rounds := by
    have := (abs_le.1 ((close_backup close).abs_ex_sub_le (φ := fun k => k.1.toNat * k.2.toNat)
      (fun _ => by positivity) fun k => by rcases k with ⟨_ | _, _ | _⟩ <;> simp)).1
    rw [Law.ex_map, ex_law, ex_unif_bool] at this
    norm_num at this ⊢
    linarith
  have nonneg (k : ℕ) : 0 ≤ one k := Law.ex_nonneg _ _ fun _ => by positivity
  have : one 0 * one 1 ≤ (1 / 2 + β) * (1 / 2 + β) :=
    have zero := (abs_le.1 (uniform 0 pos.le)).2
    mul_le_mul (by linarith) (by linarith [(abs_le.1 (uniform 1 pos)).2]) (nonneg 1) (by linarith [nonneg 0])
  linarith [total _ le_rfl]

/-- These cheaters are efficient, with the moment `k` wired in. -/
theorem IsEfficient.cleve {O : Oracle} {P : ℕ → Protocol Bool} (hP : IsEfficient .nonuniform O P) (q : Party)
    {k : ℕ → ℕ} (le : ∀ κ, k κ ≤ (P κ).rounds) (blind : Bool) :
    Efficient .nonuniform O fun κ => (P κ).cleve q (k κ) blind := by
  have rounds := Efficient.polyBounded hP.rounds
  have moment : Efficient .nonuniform O fun κ (_ : View) => List.replicate (k κ) ([] : BitString) :=
    .wired (s := fun κ => (P κ).rounds * (4 * (P κ).rounds + 2) + 1) (by fun_prop) fun κ =>
      codeLength_messages (by simpa using le κ) (by simp +contextual)
  have length := hP.length.comp (φ := fun _ : View => ()) (by polytime)
  have say := hP.say.comp (φ := fun x : View × ℕ => (q, x.1)) (by polytime)
  have next : Efficient .nonuniform O fun κ v => (P κ).next q v :=
    length.andThen (say.andThen (.of_polyTime (f := fun x : (View × ℕ) × BitString => x.2.take x.1.2) (by polytime)))
  have ahead := next.andThen (hP.output.comp
    (φ := fun x : View × BitString => (q, ⟨x.1.input, x.1.tape, x.1.messages ++ [x.2]⟩)) (by polytime))
  have := moment.andThen ((ahead.comp (φ := fun x : View × List BitString => x.1) (by polytime)).andThen
    (.of_polyTime (f := fun x : (View × List BitString) × Bool =>
      if x.1.1.messages.length = x.1.2.length then blind || !x.2
      else decide (x.1.1.messages.length = x.1.2.length + 2)) (by polytime)))
  simp only [List.length_replicate] at this
  exact this

end Protocol

theorem cleve_bound : CleveBound := by
  intro O R P coin fair
  have efficient := coin.efficient.of_uniform .nonuniform
  have all (p blind : Bool) : ∀ᶠ κ in atTop, ∀ k ≤ (P κ).rounds,
      (P κ).bias p ((P κ).failStop (!p) ((P κ).cleve (!p) k blind)) ≤ 1 / (16 * R κ) := by
    choose k le best using fun κ => (Finset.Iic (P κ).rounds).exists_max_image
      (fun k => (P κ).bias p ((P κ).failStop (!p) ((P κ).cleve (!p) k blind))) Finset.nonempty_Iic
    filter_upwards [fair p _ (efficient.failStop (efficient.cleve (!p) (fun κ => Finset.mem_Iic.1 (le κ)) blind))]
      with κ small j hj
    exact (best κ j (Finset.mem_Iic.2 hj)).trans small
  obtain ⟨κ, small, close, pos⟩ := ((eventually_all.2 fun p => eventually_all.2 (all p)).and
    (((coin.tosses 0).eventually_le_const (u := 1 / 20) (by norm_num)).and coin.tosses.rounds_pos)).exists
  have bound := Protocol.le_bias_of_cleve (statDist_le_iff.1 (by simpa using close)) small
  have le : ((P κ).rounds : ℝ) ≤ R κ := mod_cast coin.rounds κ
  have one : (1 : ℝ) ≤ (P κ).rounds := mod_cast pos
  have nonneg : (0 : ℝ) ≤ 1 / (16 * R κ) := by positivity
  have product : (P κ).rounds * (1 / (16 * R κ) : ℝ) ≤ 1 / 16 := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  generalize (1 / (16 * R κ) : ℝ) = β at *
  nlinarith

end EvaluationWithoutOT
