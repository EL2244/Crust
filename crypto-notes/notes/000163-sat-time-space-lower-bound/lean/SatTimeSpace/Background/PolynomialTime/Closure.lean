import SatTimeSpace.Background.Bounds
import SatTimeSpace.Background.PolynomialTime.Tactic
/-!
# Polynomial time is closed under composition, pairs and cases

Each instruction gives one rule, which is stated on codes. The operations on pairs, truth values,
lists and trees are instances of these rules.
-/
namespace SatTimeSpace
open scoped BinaryTree

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

namespace PolyTime

theorem of_program {f : α → β} (e : Code) {T : α → ℕ} (det : e.Det) (hT : Poly T)
    (short : Poly fun x => sz (f x)) (runs : ∀ x, ∃ t ≤ T x, Eval e (enc x) (enc (f x)) t) :
    PolyTime f :=
  ⟨e, fun x => (runs x).choose, det, hT.of_le fun x => (runs x).choose_spec.1, short,
    fun x => (runs x).choose_spec.2⟩

protected theorem congr {f g : α → β} (hf : PolyTime f) (same : ∀ x, g x = f x) : PolyTime g :=
  (funext same : g = f) ▸ hf

/-- A change of type that keeps the code. -/
theorem of_enc {f : α → β} {g : α → γ} (hf : PolyTime f) (code : ∀ x, enc (g x) = enc (f x))
    (short : Poly fun x => sz (g x)) : PolyTime g :=
  let ⟨e, t, det, time, _, runs⟩ := hf
  ⟨e, t, det, time, short, fun x => code x ▸ runs x⟩

/-! ## The instructions -/

protected theorem id : PolyTime fun x : α => x :=
  ⟨.id, fun _ => 1, trivial, Poly.const, Poly.sz, fun _ => .id _⟩

theorem const {c : β} : PolyTime fun _ : α => c := by
  obtain ⟨e, t, det, runs⟩ : ∃ (e : Code) (t : ℕ), e.Det ∧ ∀ x, Eval e x (enc c) t := by
    induction enc c with
    | nil => exact ⟨.nil, 1, trivial, .nil⟩
    | node _ a b left right =>
      obtain ⟨e, s, det, runs⟩ := left
      obtain ⟨e', t, det', runs'⟩ := right
      exact ⟨.cons e e', s + t + 1, ⟨det, det'⟩, fun x => .cons (runs x) (runs' x)⟩
  exact ⟨e, fun _ => t, det, Poly.const, Poly.const, fun _ => runs _⟩

theorem comp {f : β → γ} (hf : PolyTime f) {α : Type} [Enc α] {g : α → β} (hg : PolyTime g) :
    PolyTime fun x => f (g x) := by
  obtain ⟨e, t, det, time, short, runs⟩ := hf
  obtain ⟨e', t', det', time', -, runs'⟩ := id hg
  exact ⟨.comp e e', fun x => t' x + t (g x) + 1, ⟨det, det'⟩,
    (time'.add (time.comp hg)).add Poly.const, short.comp hg, fun x => .comp (runs' x) (runs _)⟩

theorem of_hd {f : α → β} {g : α → γ} (hf : PolyTime f) (code : ∀ x, enc (g x) = (enc (f x)).left)
    (short : Poly fun x => sz (g x)) : PolyTime g :=
  let ⟨e, t, det, time, _, runs⟩ := hf
  ⟨.comp .hd e, fun x => t x + 2, ⟨trivial, det⟩, time.add Poly.const, short,
    fun x => by rw [code]; exact .comp (runs x) (.hd _)⟩

theorem of_tl {f : α → β} {g : α → γ} (hf : PolyTime f) (code : ∀ x, enc (g x) = (enc (f x)).right)
    (short : Poly fun x => sz (g x)) : PolyTime g :=
  let ⟨e, t, det, time, _, runs⟩ := hf
  ⟨.comp .tl e, fun x => t x + 2, ⟨trivial, det⟩, time.add Poly.const, short,
    fun x => by rw [code]; exact .comp (runs x) (.tl _)⟩

theorem of_cons {f : α → β} {f' : α → γ} {g : α → δ} (hf : PolyTime f) (hf' : PolyTime f')
    (code : ∀ x, enc (g x) = enc (f x) △ enc (f' x)) (short : Poly fun x => sz (g x)) :
    PolyTime g :=
  let ⟨e, t, det, time, _, runs⟩ := hf
  let ⟨e', t', det', time', _, runs'⟩ := hf'
  ⟨.cons e e', fun x => t x + t' x + 1, ⟨det, det'⟩, (time.add time').add Poly.const, short,
    fun x => by rw [code]; exact .cons (runs x) (runs' x)⟩

theorem of_case {c : α → β} {f : α → γ} {f' : α → δ} {g : α → ε} (hc : PolyTime c)
    (hf : PolyTime f) (hf' : PolyTime f')
    (code : ∀ x, enc (g x) = if enc (c x) = .nil then enc (f x) else enc (f' x))
    (short : Poly fun x => sz (g x)) : PolyTime g := by
  obtain ⟨test, s, detTest, timeTest, -, tests⟩ := hc
  obtain ⟨e, t, det, time, -, runs⟩ := hf
  obtain ⟨e', t', det', time', -, runs'⟩ := hf'
  refine of_program (.comp (.case (.comp e .tl) (.comp e' .tl)) (.cons test .id))
    (T := fun x => s x + t x + t' x + 6) ⟨⟨⟨det, trivial⟩, det', trivial⟩, detTest, trivial⟩
    (((timeTest.add time).add time').add Poly.const) short fun x => ?_
  rw [code]
  split
  next nil =>
    exact ⟨_, by omega, .comp (.cons (tests x) (.id _)) (.case0 nil (.comp (.tl _) (runs x)))⟩
  next pair =>
    exact ⟨_, by omega, .comp (.cons (tests x) (.id _)) (.case1 pair (.comp (.tl _) (runs' x)))⟩

/-! ## Pairs -/

@[pt] theorem pair {a : α → β} {b : α → γ} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => (a x, b x) :=
  of_cons ha hb (fun _ => rfl) ((ha.poly.add hb.poly).add (Poly.const (c := 1)))

@[pt] theorem fst {a : α → β × γ} (ha : PolyTime a) : PolyTime fun x => (a x).1 :=
  of_hd ha (fun _ => rfl) (ha.poly.of_le fun _ => Nat.le_succ_of_le (Nat.le_add_right _ _))

@[pt] theorem snd {a : α → β × γ} (ha : PolyTime a) : PolyTime fun x => (a x).2 :=
  of_tl ha (fun _ => rfl) (ha.poly.of_le fun _ => Nat.le_succ_of_le (Nat.le_add_left _ _))

theorem comp2 {f : β → γ → δ} (hf : PolyTime2 f) {α : Type} [Enc α] {a : α → β} {b : α → γ}
    (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => f (a x) (b x) :=
  comp hf (ha.pair hb)

theorem comp3 {f : β → γ → δ → ε} (hf : PolyTime3 f) {α : Type} [Enc α] {a : α → β} {b : α → γ}
    {c : α → δ} (ha : PolyTime a) (hb : PolyTime b) (hc : PolyTime c) :
    PolyTime fun x => f (a x) (b x) (c x) :=
  comp hf (ha.pair (hb.pair hc))

/-! ## Truth values -/

@[pt] protected theorem cond {c : α → Bool} {a b : α → β} (hc : PolyTime c) (ha : PolyTime a)
    (hb : PolyTime b) : PolyTime fun x => cond (c x) (a x) (b x) :=
  of_case hc hb ha (fun x => by cases c x <;> rfl)
    ((ha.poly.add hb.poly).of_le fun x => by cases c x <;> simp)

@[pt] protected theorem not {a : α → Bool} (ha : PolyTime a) : PolyTime fun x => !a x :=
  PolyTime.congr (f := fun x => cond (a x) false true) (by pt) fun x => by cases a x <;> rfl

@[pt] protected theorem and {a b : α → Bool} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => a x && b x :=
  PolyTime.congr (f := fun x => cond (a x) (b x) false) (by pt) fun x => by cases a x <;> rfl

@[pt] protected theorem or {a b : α → Bool} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => a x || b x :=
  PolyTime.congr (f := fun x => cond (a x) true (b x)) (by pt) fun x => by cases a x <;> rfl

@[pt] protected theorem decide {p : α → Prop} {i : ∀ x, Decidable (p x)} (hp : PolyPred p) :
    PolyTime fun x => @decide (p x) (i x) :=
  PolyTime.congr hp fun _ => decide_eq_decide.2 Iff.rfl

@[pt] protected theorem ite {p : α → Prop} {i : ∀ x, Decidable (p x)} {a b : α → β} (hp : PolyPred p)
    (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => @ite _ (p x) (i x) (a x) (b x) :=
  (PolyTime.cond hp ha hb).congr fun x => by by_cases holds : p x <;> simp [holds]

end PolyTime

/-! ## Properties -/

namespace PolyPred
variable {p q : α → Prop}

theorem const {c : Prop} : PolyPred fun _ : α => c := PolyTime.const

theorem comp {p : β → Prop} (hp : PolyPred p) {α : Type} [Enc α] {g : α → β} (hg : PolyTime g) :
    PolyPred fun x => p (g x) :=
  PolyTime.comp hp hg

protected theorem congr (hp : PolyPred p) (same : ∀ x, q x ↔ p x) : PolyPred q :=
  (funext fun x => propext (same x) : q = p) ▸ hp

theorem of_bool {b : α → Bool} (hb : PolyTime b) (same : ∀ x, p x ↔ b x = true) : PolyPred p :=
  hb.congr fun x => by simp [same]

/-- The test that the instruction `case` makes. -/
theorem enc_eq_nil {a : α → β} (ha : PolyTime a) : PolyPred fun x => enc (a x) = .nil :=
  PolyTime.of_case ha (PolyTime.const (c := true)) (PolyTime.const (c := false))
    (fun x => by split <;> simp [*]) ((Poly.const (c := 1)).of_le fun _ => sz_bool _)

@[pt] protected theorem not (hp : PolyPred p) : PolyPred fun x => ¬ p x :=
  of_bool (PolyTime.not hp) fun x => by simp

@[pt] protected theorem and (hp : PolyPred p) (hq : PolyPred q) : PolyPred fun x => p x ∧ q x :=
  of_bool (PolyTime.and hp hq) fun x => by simp

@[pt] protected theorem or (hp : PolyPred p) (hq : PolyPred q) : PolyPred fun x => p x ∨ q x :=
  of_bool (PolyTime.or hp hq) fun x => by simp

@[pt] theorem iff (hp : PolyPred p) (hq : PolyPred q) : PolyPred fun x => p x ↔ q x :=
  ((hp.and hq).or (hp.not.and hq.not)).congr fun x => by by_cases holds : p x <;> simp [holds]

@[pt] theorem eq_nil {a : α → Tree} (ha : PolyTime a) : PolyPred fun x => a x = .nil := enc_eq_nil ha

end PolyPred

/-! ## Lists and trees -/

namespace PolyTime
variable {a : α → β} {l : α → List β} {s t : α → Tree}

@[pt] theorem cons (ha : PolyTime a) (hl : PolyTime l) : PolyTime fun x => a x :: l x :=
  of_cons ha hl (fun _ => rfl) ((ha.poly.add hl.poly).add (Poly.const (c := 1)))

@[pt] theorem tail (hl : PolyTime l) : PolyTime fun x => (l x).tail :=
  of_tl hl (fun x => by cases l x <;> rfl) (hl.poly.of_le fun x => by simpa using sz_drop (l x) 1)

@[pt] theorem isEmpty (hl : PolyTime l) : PolyTime fun x => (l x).isEmpty :=
  of_case hl (const (c := true)) (const (c := false)) (fun x => by cases l x <;> rfl)
    ((Poly.const (c := 1)).of_le fun _ => sz_bool _)

@[pt] theorem headD (hl : PolyTime l) (ha : PolyTime a) : PolyTime fun x => (l x).headD (a x) := by
  have nonempty : PolyTime fun x => cond (l x).isEmpty [a x] (l x) := by pt
  exact of_hd nonempty (fun x => by cases l x <;> rfl) <| nonempty.poly.of_le fun x => by
    cases l x <;> exact Nat.le_succ_of_le (Nat.le_add_right _ _)

@[pt] theorem node (hs : PolyTime s) (ht : PolyTime t) : PolyTime fun x => s x △ t x :=
  of_cons hs ht (fun _ => rfl) ((hs.poly.add ht.poly).add (Poly.const (c := 1)))

@[pt] protected theorem left (ht : PolyTime t) : PolyTime fun x => (t x).left :=
  of_hd ht (fun _ => rfl) <| ht.poly.of_le fun x => by cases t x <;> simp +arith [sz]

@[pt] protected theorem right (ht : PolyTime t) : PolyTime fun x => (t x).right :=
  of_tl ht (fun _ => rfl) <| ht.poly.of_le fun x => by cases t x <;> simp +arith [sz]

end PolyTime

/-! ## Small numbers -/

namespace Small
variable {m n : α → ℕ}

theorem pt (hn : Small n) : PolyTime n := hn.1

theorem poly (hn : Small n) : Poly n := hn.2

theorem const {c : ℕ} : Small fun _ : α => c := ⟨PolyTime.const, Poly.const⟩

theorem comp {n : β → ℕ} (hn : Small n) {α : Type} [Enc α] {g : α → β} (hg : PolyTime g) :
    Small fun x => n (g x) :=
  ⟨hn.1.comp hg, hn.poly.comp hg⟩

theorem of_le (hm : PolyTime m) (hn : Small n) (le : ∀ x, m x ≤ n x) : Small m :=
  ⟨hm, hn.poly.of_le le⟩

protected theorem congr (hn : Small n) (same : ∀ x, m x = n x) : Small m :=
  (funext same : m = n) ▸ hn

end Small
end SatTimeSpace
