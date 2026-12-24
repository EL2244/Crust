import Vrf.Qrom.Proof.Played.Reprogram
import Quantum.Textbook.Proof.Reprogram
import Common.Hops.Proof.BoxFill
/-! # Adaptive reprogramming for counted players, with the linear bound when no query is quantum -/
noncomputable section
namespace Vrf.Aborts
open Classical Common Quantum Qrom Matrix
open Quantum.Reset (isAsk)
open scoped ENNReal
variable {Q X D Y α β : Type} {R : Q → Type} {S : Regs}

/-- The shadow without its layers. -/
def strip : Tree S Q R α → (S.Basis → ℂ) → Prog Q R α
  | .ret a, _ => .ret a
  | .draw p k, ψ => .draw p fun b => strip (k b) ψ
  | .ask x k, ψ => .ask x fun r => strip (k r) ψ
  | .act _ op k, ψ => .draw (born op ψ) fun o => strip (k o) (op o *ᵥ ψ)
  | .layer _ _ k, ψ => strip k ψ
theorem strip_calls {t : Tree S Q R α} {o ok q d n} (c : t.Caps o ok q d n) (ψ) : Law.Calls o (strip t ψ) n := by
  induction t generalizing q d n ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) ψ
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r) ψ⟩
  | act m op k ih => exact fun i _ => ih i (c.2 i) _
  | layer l f k ih => exact ih c.2.2.2 ψ
/-- With no layer, no slot is called. -/
theorem caps_flat {t : Tree S Q R α} {o ok q n} (c : t.Caps o ok q 0 n) : t.Caps o ok 0 0 n := by
  induction t generalizing q n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r)⟩
  | act m op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih => exact absurd c.2.2.1 (by omega)
theorem counted_flat {p : Prog Q R α} {a o j q h} (c : Counted a o j q 0 h p) : Counted a o j 0 0 h p :=
  let ⟨B, m, e⟩ := c; ⟨B, ⟨m.1, fun i => caps_flat (m.2 i)⟩, e⟩

variable [Fintype Y] [Nonempty Y]
open ReprogramMany
/-- Answers that are not read may be left unasked. -/
theorem unread {f : Player X D Y β} (u : Live.Marked isAsk f) (P : Player X D Y α) :
    (∀ b T, law b (f.bind fun _ => P) T = law b P T) ∧ ∀ ε m, Sets ε (f.bind fun _ => P) m → Sets ε P m := by
  induction f with
  | ret a => exact ⟨fun _ _ => rfl, fun _ _ v => v⟩
  | draw p k ih => exact u.elim
  | ask x k ih =>
    rcases x with x | p
    · refine ⟨fun b T => ?_, fun ε m v => (ih _ (u.2 _)).2 ε m (v (Classical.arbitrary Y))⟩
      cases e : T x with
      | some y => exact (Hop.Rule.law_some b _ e).trans ((ih y (u.2 y)).1 b T)
      | none =>
        exact (Hop.Rule.law_none b _ e).trans
          ((congrArg _ (funext fun y => (ih y (u.2 y)).1 b _)).trans (Hop.Rule.law_fill b P e))
    · exact absurd u.1 (by simp [isAsk])
theorem stripped {t : Reset.Tr S X D Y α} {j d n} (c : t.Caps isAsk (Law.Plain isAsk · j) 0 d n) (ψ) :
    (∀ b T, law b (t.shadow ψ) T = law b (strip t ψ) T) ∧ ∀ ε m, Sets ε (t.shadow ψ) m → Sets ε (strip t ψ) m := by
  induction t generalizing d n ψ with
  | ret a => exact ⟨fun _ _ => rfl, fun _ _ v => v⟩
  | draw p k ih =>
    exact ⟨fun b T => bind_congr_support p fun y hy => (ih y (c y hy) ψ).1 b T, fun ε m v y hy => (ih y (c y hy) ψ).2 ε m (v y hy)⟩
  | ask x k ih =>
    rcases x with x | p
    · refine ⟨fun b T => ?_, fun ε m v y => (ih y (c.2 y) ψ).2 ε m (v y)⟩
      simp only [Tree.shadow, strip, ReprogramMany.law, fun y => (ih y (c.2 y) ψ).1]
    · refine ⟨fun b T => ?_, fun ε m v => ⟨v.1, v.2.1, fun z hz => (ih z (c.2 z) ψ).2 ε _ (v.2.2 z hz)⟩⟩
      simp only [Tree.shadow, strip, ReprogramMany.law, fun y => (ih y (c.2 y) ψ).1]
  | act m op k ih =>
    exact ⟨fun b T => congrArg _ (funext fun y => (ih y (c.2 y) _).1 b T), fun ε m v y hy => (ih y (c.2 y) _).2 ε m (v y hy)⟩
  | layer l f k ih =>
    obtain rfl : l = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 c.2.1)
    have same (v) : shift ∅ v ψ = ψ := funext fun z => by simp [shift]
    have u := unread (Live.marked_every fun x => Live.of_plain (c.1 x)) (k.shadow ψ)
    have i := ih c.2.2.2 ψ
    simp only [shadow_layer, same, strip]
    exact ⟨fun b T => (u.1 b T).trans (i.1 b T), fun ε m v => i.2 ε m (u.2 ε m v)⟩

theorem reset {P : Player X D Y Bool} {q d h m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (c : Counted isAsk isAsk 1 q d h P)
    (u : Sets (.ofReal ε) P m) : let gap := |chance false P - chance true P|
    gap ≤ √(m * (q + h) * ε) + m * (q + h) * ε / 2 ∧ (q = 0 → gap ≤ m * h * ε) := by
  obtain ⟨B, c, e⟩ := c.caps
  have same (b) : chance b P = chance b (B.shadow ()) := by simp only [chance, law_many, e _]
  have rule := Textbook.reprogrammingLists X D Y m ε hε
  simp only [same]
  refine ⟨(rule.1 B q d h c (sets_same e u)).1, ?_⟩
  rintro rfl
  have s := stripped (c.2 ()) B.start
  have := rule.2 _ h (strip_calls (c.2 ()) B.start) (s.2 _ _ (sets_same e u))
  simpa only [chance, Attacker.shadow, s.1] using this
end Vrf.Aborts
