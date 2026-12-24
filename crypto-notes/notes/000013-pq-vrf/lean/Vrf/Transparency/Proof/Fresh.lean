import Vrf.Transparency.Statement.Rotatable
import Vrf.Math.Early
/-! # One generation: the two hosts by name -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early
open scoped ENNReal
variable {G X U Y Key Pub Z α : Type} {R : G → Type} {V : Z → Type}

namespace Labelling
variable (L : Labelling R U Y Key Pub) (j : ℕ)
def realHost : (c : Tell ((G ⊕ X) ⊕ Z) X) → Option (Key × Pub) →
    Prog ((G ⊕ X) ⊕ Z) (Hashes R X U V) (c.Reply (Hashes R X U V) Y Pub × Option (Key × Pub))
  | .pass c, s => (·, s) <$> call c
  | .pub, s => (fun k => (k.2, some k)) <$> left (left (L.key j s))
  | .label x, s => do
    let k ← left (left (L.key j s)); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, some k)
def idealHost : (c : Tell ((G ⊕ X) ⊕ Z) X) → Option Pub × List (X × Y) →
    Prog ((G ⊕ X) ⊕ Z) (Hashes R X U V) (c.Reply (Hashes R X U V) Y Pub × Option Pub × List (X × Y))
  | .pass c, s => (·, s) <$> call c
  | .pub, s => (fun p => (p, some p, s.2)) <$> left (left (L.keyless j s.1))
  | .label x, s => do
    let p ← left (left (L.keyless j s.1)); (fun r => (r.1, some p, r.2)) <$> L.draw p x s.2
theorem fresh_hosts (E : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V)) (D : Teller R X U Y Pub V Prop) :
    L.fresh E j D = E.Pr (Prod.fst <$> D.serve (L.realHost j) none) -
      E.Pr (Prod.fst <$> D.serve (L.idealHost j) (none, [])) := by
  unfold fresh
  congr 4
  all_goals funext c s; cases c <;> rfl
end Labelling

section
variable {Q Q' β : Type} {A : Q → Type} {A' : Q' → Type}
@[simp] theorem left_pure' (a : α) : left (R := A) (R' := A') (pure a) = pure a := rfl
@[simp] theorem left_bind' (p : Prog Q A β) (f : β → Prog Q A α) :
    left (R' := A') (p >>= f) = left p >>= fun b => left (f b) := via_bind ..
@[simp] theorem left_map' (f : β → α) (p : Prog Q A β) : left (R' := A') (f <$> p) = f <$> left p := via_map ..
@[simp] theorem left_sample (l : PMF α) : left (R := A) (R' := A') (sample l) = sample l := rfl
@[simp] theorem left_call' (x : Q) : left (R := A) (R' := A') (call x) = call (R := Two A A') (.inl x) := via_call ..
theorem calls_mono {o : Q → Bool} {p : Prog Q A α} : ∀ {m n}, Law.Calls o p m → m ≤ n → Law.Calls o p n := by
  induction p with
  | ret a => intros; trivial
  | draw l k ih => exact fun h e b hb => ih b (h b hb) e
  | ask x k ih => exact fun h e => ⟨h.1.trans e, fun r => ih r (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem calls_of_spends {o : Q → Bool} {p : Prog Q A β} {P : β → ℕ → Prop} {f : β → Prog Q A α}
    (hf : ∀ b m, P b m → Law.Calls o (f b) m) : ∀ {n}, Law.Spends o p n P → Law.Calls o (p.bind f) n := by
  induction p with
  | ret a => exact fun h => hf _ _ h
  | draw l k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_bind {o : Q → Bool} {p : Prog Q A β} {f : β → Prog Q A α} {n : ℕ} :
    ∀ {m}, Law.Calls o p m → (∀ b, Law.Calls o (f b) n) → Law.Calls o (p.bind f) (m + n) := by
  induction p with
  | ret a => exact fun _ h => calls_mono (h a) (Nat.le_add_left ..)
  | draw l k ih => exact fun c h b hb => ih b (c b hb) h
  | ask x k ih => exact fun c h => ⟨c.1.trans (Nat.le_add_right ..), fun r => calls_mono (ih r (c.2 r) h) (by have := c.1; omega)⟩
theorem calls_map {o : Q → Bool} {p : Prog Q A β} (f : β → α) : ∀ {n}, Law.Calls o p n → Law.Calls o (f <$> p) n := by
  induction p with
  | ret a => intros; trivial
  | draw l k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A host that spends one call for each marked call, and besides what its state has saved up. -/
theorem calls_serve {σ : Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' A' (A x × σ)} (w : σ → ℕ)
    (hh : ∀ x s n, Law.Spends o' (h x s) (n + (o x).toNat + w s) fun r m => n + w r.2 ≤ m) {p : Prog Q A α} :
    ∀ {m} s, Law.Calls o p m → Law.Calls o' (p.serve h s) (m + w s) := by
  induction p with
  | ret a => intros; trivial
  | draw l k ih => exact fun s c b hb => ih b s (c b hb)
  | ask x k ih =>
    intro m s c
    have := hh x s (m - (o x).toNat)
    rw [Nat.sub_add_cancel c.1] at this
    exact calls_of_spends (fun r n e => calls_mono (ih r.1 r.2 (c.2 r.1)) e) this
end
/-- A bound on a mass, from a bound on the mean of its indicator. -/
theorem mass_le {p : PMF α} {T : α → Prop} {ε : ℝ≥0∞} (hε : ε ≠ ⊤) (h : mean p (fun a => ind (T a)) ≤ ε) :
    mass p {a | T a} ≤ ε.toReal := by
  rw [mass, ← mean_ind]; exact ENNReal.toReal_mono hε h
end Vrf.Transparency
