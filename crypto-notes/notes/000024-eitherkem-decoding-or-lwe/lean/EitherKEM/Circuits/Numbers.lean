import EitherKEM.Circuits.HashCircuits
import Shared.Complexity.Circuit.Numbers
/-!
# Circuits for tests and for natural numbers

The schoolbook circuits, in a form that follows the shape of a formula.
-/
noncomputable section
namespace EitherKEM.Circuits
open Complexity
variable {α β γ ι : Type} [Wired α] [Wired β] [Wired γ] {a b c s t u : ℕ} {p q : α → Prop} {f g : α → ℕ}

/-! ## Tests -/

/-- A circuit of `s` gates decides whether `p` holds. -/
def Decides (p : α → Prop) (s : ℕ) : Prop := ∃ test : α → Bool, HasCirc test s ∧ ∀ x, test x = true ↔ p x

namespace Decides

theorem of_decide [DecidablePred p] (h : HasCirc (fun x => decide (p x)) s) : Decides p s := ⟨_, h, by simp⟩

theorem circuit [DecidablePred p] (h : Decides p s) : HasCirc (fun x => decide (p x)) s := by
  obtain ⟨test, circuit, same⟩ := h
  exact circuit.congr fun x => by simp [← same]

theorem weaken (h : Decides p s) (more : s ≤ t) (same : ∀ x, p x ↔ q x) : Decides q t :=
  h.imp fun _ h => ⟨h.1.mono more, fun x => (h.2 x).trans (same x)⟩

theorem mono (h : Decides p s) (more : s ≤ t) : Decides p t := h.weaken more fun _ => .rfl

theorem comp_proj (h : Decides p s) {w : β → α} (hw : IsProj w) : Decides (fun x => p (w x)) s := by
  obtain ⟨test, circuit, same⟩ := h
  exact ⟨_, circuit.comp_proj hw, fun _ => same _⟩

theorem const (r : Prop) : Decides (fun _ : α => r) s := by
  classical
  exact of_decide (IsProj.const _).hasCirc

protected theorem and (hp : Decides p s) (hq : Decides q t) : Decides (fun x => p x ∧ q x) (s + t + 1) := by
  classical
  exact ⟨_, hp.circuit.boolOp (· && ·) hq.circuit, by simp⟩

theorem all [Fintype ι] {p : ι → α → Prop} (h : ∀ i, Decides (p i) s) :
    Decides (fun x => ∀ i, p i x) (Fintype.card ι * (s + 1)) := by
  classical
  exact ⟨_, HasCirc.decideForall fun i => (h i).circuit, by simp⟩

/-- A test under a condition that does not depend on the input. -/
theorem given (h : Decides p s) (r : Prop) : Decides (fun x => r → p x) s := by
  by_cases holds : r
  exacts [h.weaken le_rfl (by simp [holds]), (const True).weaken le_rfl (by simp [holds])]

theorem eq [Faithful β] {v w : α → β} (hv : IsProj v) (hw : IsProj w) : Decides (fun x => v x = w x) (2 * len β) := by
  classical
  exact (of_decide ((hv.hasCirc (s := 0)).decideEq (hw.hasCirc (s := 0)))).mono (by omega)

theorem eq_const [Faithful β] {v : α → β} (h : HasCirc v s) (y : β) : Decides (fun x => v x = y) (len β + s) := by
  classical
  exact of_decide (hasCirc_decide.2 ((hasCirc_eq_const y).comp h))

protected theorem ite [DecidablePred p] (h : Decides p u) {v w : α → β} (hv : HasCirc v s) (hw : HasCirc w t) :
    HasCirc (fun x => if p x then v x else w x) (u + s + t + 3 * len β) := h.circuit.ifThenElse hv hw

end Decides

/-! ## Numbers -/

/-- The number `f` has `b` binary digits, and a circuit of `s` gates computes them. -/
structure HasNumber (b : ℕ) (f : α → ℕ) (s : ℕ) : Prop where
  lt : ∀ x, f x < 2 ^ b
  circuit : HasCirc (fun x => bin b (f x)) s

namespace HasNumber

theorem num_bin (h : HasNumber b f s) (x : α) : num (bin b (f x)) = f x := Complexity.num_bin (h.lt x)

theorem of_digits {v : α → Fin b → F2} (h : HasCirc v s) : HasNumber b (fun x => num (v x)) s :=
  ⟨fun _ => num_lt _, h.congr fun _ => bin_num _⟩

theorem wires {v : α → Fin b → F2} (h : IsProj v) : HasNumber b (fun x => num (v x)) 0 := of_digits h.hasCirc

theorem const (small : c < 2 ^ b) : HasNumber b (fun _ : α => c) 0 := ⟨fun _ => small, (IsProj.const _).hasCirc⟩

theorem comp_proj (h : HasNumber b f s) {w : β → α} (hw : IsProj w) : HasNumber b (fun x => f (w x)) s :=
  ⟨fun _ => h.lt _, h.circuit.comp_proj hw⟩

/-- Compute `v` once, and go on with the input and the result. -/
theorem share {v : α → β} (hv : HasCirc v s) {g : α × β → ℕ} (hg : HasNumber b g t) :
    HasNumber b (fun x => g (x, v x)) (s + t) := ⟨fun _ => hg.lt _, hv.share hg.circuit⟩

/-- Each digit of `g` is zero or a digit of `f`. -/
theorem rewire (h : HasNumber a f s) (small : ∀ x, g x < 2 ^ b) (keep : ℕ → Bool) (source : ℕ → ℕ)
    (digits : ∀ x i, (g x).testBit i = (keep i && (f x).testBit (source i))) : HasNumber b g s := by
  have wire (i : Fin b) : ∃ w : (Fin a → F2) → F2, IsProj w ∧ ∀ x, bin b (g x) i = w (bin a (f x)) := by
    by_cases used : keep i = true ∧ source i < a
    · exact ⟨fun v => v ⟨source i, used.2⟩, isProj_at IsProj.id _, fun x => by simp [bin, binDigit, digits, used.1]⟩
    refine ⟨fun _ => 0, IsProj.const _, fun x => ite_eq_right fun one => used ?_⟩
    rw [digits, Bool.and_eq_true] at one
    exact ⟨one.1, (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit one.2).trans_lt (h.lt x))⟩
  choose w wired same using wire
  exact ⟨small, ((IsProj.pi (f := fun v i => w i v) wired).comp_circ h.circuit).congr fun x => funext (same · x)⟩

theorem resize (h : HasNumber a f s) (small : ∀ x, f x < 2 ^ b) : HasNumber b f s :=
  h.rewire small (fun _ => true) id fun _ _ => rfl

theorem weaken (h : HasNumber a f s) (wider : a ≤ b) (more : s ≤ t) (same : ∀ x, g x = f x) : HasNumber b g t := by
  have h := h.resize fun x => (h.lt x).trans_le (Nat.pow_le_pow_right (by decide) wider)
  rw [funext same]
  exact ⟨h.lt, h.circuit.mono more⟩

theorem widen (h : HasNumber a f s) (b : ℕ) (wider : a ≤ b := by omega) : HasNumber b f s :=
  h.weaken wider le_rfl fun _ => rfl

theorem mod_pow (h : HasNumber a f s) (b : ℕ) : HasNumber b (fun x => f x % 2 ^ b) s :=
  h.rewire (fun _ => Nat.mod_lt _ (Nat.two_pow_pos b)) (fun i => decide (i < b)) id
    fun _ _ => Nat.testBit_mod_two_pow ..

theorem div_pow (h : HasNumber c f s) (a b : ℕ) (room : c ≤ a + b := by omega) :
    HasNumber b (fun x => f x / 2 ^ a) s :=
  h.rewire (fun x => Nat.div_lt_of_lt_mul (Nat.pow_add 2 a b ▸ (h.widen _ room).lt x)) (fun _ => true) (· + a)
    fun _ _ => Nat.testBit_div_two_pow ..

/-- The digits of `f`, followed by those of `g`. -/
theorem concat (hf : HasNumber a f s) (hg : HasNumber b g t) :
    HasNumber (a + b) (fun x => f x + 2 ^ a * g x) (s + t) := by
  have append (v : Fin a → F2) (w : Fin b → F2) : num (Fin.append v w) = num v + 2 ^ a * num w := by
    simp only [num, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [show (Fin.natAdd a i : ℕ) = a + i from rfl]; ring)
  exact (of_digits ((IsProj.id.fst.append IsProj.id.snd).comp_circ (hf.circuit.prodMk hg.circuit))).weaken
    le_rfl le_rfl fun x => by simp only [append, hf.num_bin, hg.num_bin]

theorem add (hf : HasNumber b f s) (hg : HasNumber b g t) :
    HasNumber (b + 1) (fun x => f x + g x) (s + t + 5 * b) where
  lt x := by have := hf.lt x; have := hg.lt x; omega
  circuit := (((hasCirc_num_add b).comp (hf.circuit.prodMk hg.circuit)).mono (by omega)).congr fun x => by
    simp only [hf.num_bin, hg.num_bin]

theorem eq_const (h : HasNumber b f s) (c : ℕ) : Decides (fun x => f x = c) (s + b) := by
  by_cases small : c < 2 ^ b
  · exact (Decides.eq_const h.circuit (bin b c)).weaken (by simp [add_comm]) fun x =>
      ⟨bin_injOn (h.lt x) small, congrArg _⟩
  · exact (Decides.const False).weaken le_rfl fun x => ⟨False.elim, fun same => small (same ▸ h.lt x)⟩

theorem le_const (h : HasNumber b f s) (c : ℕ) : Decides (fun x => f x ≤ c) (s + 4 * b) := by
  by_cases small : c + 1 < 2 ^ b
  · exact ⟨_, ((hasCirc_num_lt b).comp (h.circuit.prodMk (const small).circuit)).mono (by omega), fun x => by
      simp only [h.num_bin, Complexity.num_bin small, decide_eq_true_eq, Nat.lt_succ_iff]⟩
  · exact (Decides.const True).weaken le_rfl fun x => iff_of_true trivial (by have := h.lt x; omega)

/-- A number that is kept only if a test succeeds. -/
theorem masked [DecidablePred p] (h : HasNumber b f s) (test : Decides p t) :
    HasNumber b (fun x => if p x then f x else 0) (s + t + b) :=
  (of_digits ((hasCirc_decide.1 test.circuit).smul h.circuit)).weaken le_rfl (by simp [add_comm]) fun x => by
    by_cases holds : p x
    · simp only [ite_eq_left holds, one_smul, h.num_bin]
    · simp [holds, num]

/-- A product is added to a total one digit of `g` at a time. After each addition the lowest digit is final. -/
private theorem mul_add (b : ℕ) : ∀ {α : Type} [Wired α] {f g total : α → ℕ},
    HasNumber a f 0 → HasNumber b g 0 → HasNumber a total 0 →
    HasNumber (a + b) (fun x => f x * g x + total x) (b * (6 * a + 1)) := by
  induction b with
  | zero =>
    intro α _ f g total _ hg h
    exact h.weaken le_rfl (Nat.zero_le _) fun x => by simp [Nat.lt_one_iff.1 (hg.lt x)]
  | succ b ih =>
    intro α _ f g total hf hg h
    have first := (hf.masked ((hg.mod_pow 1).eq_const 1)).add h
    have stored : HasNumber (a + 1) (fun y : α × (Fin (a + 1) → F2) => num y.2) 0 := wires IsProj.id.snd
    have rest := ih (hf.comp_proj IsProj.id.fst) ((hg.div_pow 1 b).comp_proj IsProj.id.fst) (stored.div_pow 1 a)
    refine (share first.circuit ((stored.mod_pow 1).concat rest)).weaken (by omega)
      (by rw [Nat.succ_mul b]; omega) fun x => ?_
    have split : f x * g x = 2 * (f x * (g x / 2)) + f x * (g x % 2) := by
      rw [Nat.mul_left_comm, ← Nat.mul_add, Nat.div_add_mod]
    simp only [first.num_bin]
    rcases Nat.mod_two_eq_zero_or_one (g x) with low | low <;>
      simp only [split, Nat.pow_one, low, Nat.zero_ne_one, ite_true, ite_false] <;> omega

theorem mul (hf : HasNumber a f s) (hg : HasNumber b g t) :
    HasNumber (a + b) (fun x => f x * g x) (s + t + b * (6 * a + 1)) :=
  (share (hf.circuit.prodMk hg.circuit)
    (mul_add b (wires IsProj.id.snd.fst) (wires IsProj.id.snd.snd) (const (Nat.two_pow_pos a)))).weaken
    le_rfl le_rfl fun x => by simp only [hf.num_bin, hg.num_bin, Nat.add_zero]

theorem sum [Fintype ι] {f : ι → α → ℕ} (h : ∀ i, HasNumber b (f i) s) (c : ℕ) (few : Fintype.card ι ≤ 2 ^ c) :
    HasNumber (b + c) (fun x => ∑ i, f i x) (Fintype.card ι * (s + 5 * (b + c))) := by
  suffices ∀ T : Finset ι, HasNumber (b + c) (fun x => ∑ i ∈ T, f i x) (T.card * (s + 5 * (b + c))) from this _
  intro T
  induction T using Finset.cons_induction with
  | empty => exact (const (Nat.two_pow_pos _)).weaken le_rfl (Nat.zero_le _) fun _ => Finset.sum_empty
  | cons i T new ih =>
    have few : T.card + 1 ≤ 2 ^ c := Finset.card_cons new ▸ (Finset.card_le_univ _).trans few
    refine ((((h i).widen (b + c)).add ih).resize (b := b + c) fun x => ?_).weaken le_rfl
      (by rw [Finset.card_cons, Nat.succ_mul T.card]; omega) fun _ => Finset.sum_cons new
    calc f i x + ∑ j ∈ T, f j x < 2 ^ b + T.card * 2 ^ b :=
          Nat.add_lt_add_of_lt_of_le ((h i).lt x) (Finset.sum_le_card_nsmul T _ _ fun j _ => ((h j).lt x).le)
      _ = 2 ^ b * (T.card + 1) := by ring
      _ ≤ 2 ^ (b + c) := Nat.pow_add 2 b c ▸ Nat.mul_le_mul_left _ few

open Finset in
/-- The number of tests that succeed. -/
theorem count [Fintype ι] {p : ι → α → Prop} [∀ i x, Decidable (p i x)] (h : ∀ i, Decides (p i) s) (c : ℕ)
    (few : Fintype.card ι ≤ 2 ^ c) : HasNumber (1 + c) (fun x => #{i | p i x}) (Fintype.card ι * (s + 5 * c + 6)) :=
  (sum (fun i => (const (b := 1) (c := 1) (by decide)).masked (h i)) c few).weaken le_rfl
    (Nat.mul_le_mul_left _ (by omega)) fun _ => card_filter ..

/-- A function of a number, by a circuit on its digits. -/
theorem apply (h : HasNumber b f s) (F : ℕ → β) (circuit : HasCirc (fun v : Fin b → F2 => F (num v)) t) :
    HasCirc (fun x => F (f x)) (t + s) := (circuit.comp h.circuit).congr fun x => by rw [h.num_bin]

/-- One circuit for each value of a small number. -/
theorem cases (h : HasNumber b f t) {F : ℕ → α → β} (each : ∀ v, HasCirc (F v) s) :
    HasCirc (fun x => F (f x) x) (t + 2 ^ b * (s + b + 2 * len β)) :=
  ((h.circuit.cases (f := fun v => F (num v)) fun _ => each _).mono (by simp)).congr fun x => by
    simp only [h.num_bin]

/-- Any function of a small number. -/
theorem table (h : HasNumber b f t) (F : ℕ → β) : HasCirc (fun x => F (f x)) (t + 2 ^ b * (b + 2 * len β)) :=
  (h.cases (F := fun v _ => F v) fun v => (IsProj.const (F v)).hasCirc (s := 0)).mono (by simp)

theorem map (h : HasNumber a f t) (F : ℕ → ℕ) (small : ∀ x, F (f x) < 2 ^ b) :
    HasNumber b (fun x => F (f x)) (t + 2 ^ a * (a + 2 * b)) :=
  ⟨small, (h.table fun v => bin b (F v)).mono (by simp)⟩

end HasNumber

/-- All the states of a loop. -/
theorem hasCirc_scan {state : ℕ → α → β} {step : ℕ → α × β → β} (first : HasCirc (state 0) t)
    (h : ∀ i, HasCirc (step i) s) (next : ∀ i x, state (i + 1) x = step i (x, state i x)) (n : ℕ) :
    HasCirc (fun x (i : Fin (n + 1)) => state i x) (t + n * s) := by
  induction n with
  | zero =>
    exact (((IsProj.pi (f := fun (y : β) (_ : Fin 1) => y) fun _ => IsProj.id).comp_circ first).mono
      (by omega)).congr fun x => funext fun i => by rw [show i.val = 0 by omega]
  | succ n ih =>
    have last := (h n).comp_proj (f := fun y : α × (Fin (n + 1) → β) => (y.1, y.2 (.last n))) (by fun_prop)
    have join : IsProj fun y : (α × (Fin (n + 1) → β)) × β => (Fin.snoc y.1.2 y.2 : Fin (n + 1 + 1) → β) :=
      IsProj.id.fst.snd.snoc IsProj.id.snd
    refine ((ih.share (last.share (join.hasCirc (s := 0)))).mono (by rw [Nat.succ_mul]; omega)).congr
      fun x => funext fun i => ?_
    induction i using Fin.lastCases <;> simp [next]

end EitherKEM.Circuits
