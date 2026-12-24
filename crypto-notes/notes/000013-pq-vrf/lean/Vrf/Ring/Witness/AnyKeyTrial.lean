import Vrf.Ring.Proof.TrialHits
import Vrf.Ring.Proof.TrialSteers
/-! # Pins for the trial game: one input, keys, names and values are bits, and the target is `true` -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function
open scoped ENNReal

theorem mean_bit (g : Bool → ℝ≥0∞) : mean (unif Bool) g = (g true + g false) / 2 := by simp [mean_unif]
section
variable {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (φ : α × σ → ℝ≥0∞)
theorem mean_ret (a : α) (s : σ) : mean (lawWith h (.ret a) s) φ = φ (a, s) := mean_pure ..
theorem mean_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    mean (lawWith h (.ask x k) s) φ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) φ := mean_bind ..
end

abbrev Bits' := Player Bool Unit Bool Bool Unit (List (Output Unit Bool Bool))
abbrev hit : Goal Unit Bool Bool Unit := hitsAll (j := 1) (fun _ => ()) fun _ => {true}
abbrev steer (c : ℕ) : Goal Unit Bool Bool Unit := steers 0 c (fun _ => ()) fun _ _ => {true}
/-- One try, and the key is shown. -/
def once : Bits' := .ask (.try true ()) fun y => .ask (.show true true) fun _ => .ret [⟨[true], (), y⟩]
/-- Two tries, and the better key is shown. -/
def twice : Bits' := .ask (.try true ()) fun y => .ask (.try false ()) fun y' =>
  .ask (.show y true) fun _ => .ret [⟨[true], (), y || y'⟩]
/-- An output that is not the function's value. -/
def made : Bits' := .ask (.show true true) fun _ => .ret [⟨[true], (), true⟩]
/-- Two keys under one name. -/
def doubled : Bits' := .ask (.try true ()) fun y => .ask (.try false ()) fun y' => .ask (.show true true) fun _ =>
  .ask (.show false true) fun _ => .ret [⟨[true], (), y || y'⟩]
/-- The key is shown, the coin names the input, and the key is tried. -/
def inOrder : Bits' := .ask (.show true true) fun _ => .ask .coin fun _ => .ask (.try true ()) fun y => .ret [⟨[true], (), y⟩]
/-- Two keys are shown before the coin. -/
def twoKeys : Bits' := .ask (.show true true) fun _ => .ask (.show false false) fun _ => .ask .coin fun _ =>
  .ask (.try true ()) fun y => .ask (.try false ()) fun y' => .ret [⟨[true, false], (), y || y'⟩]
/-- The input is tried before the coin. -/
def early : Bits' := .ask (.show true true) fun _ => .ask (.try true ()) fun y => .ask .coin fun _ => .ret [⟨[true], (), y⟩]
/-- The key is shown after the coin. -/
def late : Bits' := .ask .coin fun _ => .ask (.try true ()) fun y => .ask (.show true true) fun _ => .ret [⟨[true], (), y⟩]

/-- With one coin among the events, the goal reads the events before and after it. -/
theorem steers_at {X V Y B : Type} {c : ℕ} {input : B → X} {A} (late early : List (Event X V Y B)) (b : B) (l) {m : ℕ}
    (h : coins early = m) : steers m c input A (late ++ .coin b :: early) l ↔ (∀ y, .tried (input b) y ∉ early) ∧
      (∀ pk, .shown pk ∈ late → .shown pk ∈ early) ∧ {pk | .shown pk ∈ early}.ncard ≤ c ∧
      ∃ o ∈ l, o.x = input b ∧ o.y ∈ A early b := by
  refine ⟨fun ⟨late', b', early', e, h', w⟩ => ?_, fun w => ⟨late, b, early, rfl, h, w⟩⟩
  obtain ⟨rfl, rfl⟩ := split_coin e (h.trans h'.symm)
  cases List.append_cancel_right e
  exact w

theorem steer_at (c : ℕ) (late early : List (Event Unit Bool Bool Unit)) (l) (h : coins early = 0) :
    steer c (late ++ .coin () :: early) l ↔ (∀ y, .tried () y ∉ early) ∧ (∀ pk, .shown pk ∈ late → .shown pk ∈ early) ∧
      {pk | .shown pk ∈ early}.ncard ≤ c ∧ ∃ o ∈ l, o.y = true := by simp [steers_at late early () l h]
theorem half_more : (((1 : ℝ≥0∞) + 1) / 2 + 2⁻¹).toReal / 2 = 3 / 4 := by
  rw [one_add_one_eq_two, ENNReal.div_self (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]; norm_num

/-- One try meets the bound q·p^j, two tries beat the bound for one, and unfair outputs and names count for nothing. -/
theorem hits_pins : trial (.pure ()) hit once = 1 / 2 ∧ trial (.pure ()) hit twice = 3 / 4 ∧ trial (.pure ()) hit made = 0 ∧
    trial (.pure ()) hit doubled = 0 ∧ once.Calls (· matches .try ..) 1 ∧ ¬ twice.Calls (· matches .try ..) 1 := by
  refine ⟨?_, ?_, ?_, ?_, by simp [once, Prog.Calls], by simp [twice, Prog.Calls]⟩
  · unfold once; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]
  · unfold twice; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]; exact half_more
  · unfold made; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]
  · unfold doubled; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]
/-- One key before the coin meets the bound c·p. Two keys reach 3/4, and count only if two are allowed. A try before the
coin and a key after it count for nothing. -/
theorem steers_pins : trial (.pure ()) (steer 1) inOrder = 1 / 2 ∧ trial (.pure ()) (steer 2) twoKeys = 3 / 4 ∧
    trial (.pure ()) (steer 1) twoKeys = 0 ∧ trial (.pure ()) (steer 1) early = 0 ∧ trial (.pure ()) (steer 1) late = 0 := by
  have two : {pk : Bool | pk = false ∨ pk = true}.ncard = 2 := Set.ncard_pair (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := fun y l => steer_at 1 [.tried () y] [.shown true] l rfl
    unfold inOrder; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]; simp_all
  · have := fun y y' l => steer_at 2 [.tried () y, .tried () y']
      [.shown false, .shown true] l rfl
    unfold twoKeys; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]; simp_all; exact half_more
  · have := fun y y' l => steer_at 1 [.tried () y, .tried () y']
      [.shown false, .shown true] l rfl
    unfold twoKeys; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]; simp_all
  · have := fun y l => steer_at 1 [] [.tried () y, .shown true] l rfl
    unfold early; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]; simp_all
  · have := fun y l => steer_at 1 [.shown true, .tried () y] [] l rfl
    unfold late; simp [trial_eq, mean_ask, mean_ret, board, look, mean_bit, Board.Fair, hitsAll, ind]; simp_all

end Vrf.Ring.Witness
