import Mathlib
/-! Shared definitions: oracle proofs as verifier trees, round-by-round safety, oracle programs. -/
open Finset Classical
namespace TowerProofs

/-- A committed table. An absent position makes the verifier reject. -/
abbrev Tab (S : Type) := ℕ → Option S

/-- A public-coin oracle verifier. Msg = clear prover messages, Cell = one whole answer of the coin source,
S = symbols of committed tables. The numbers are format labels (lengths); no theorem reads them.
Tables are numbered in the order of their commits. -/
inductive IOP (Msg Cell S α : Type) : Type
  | ret (a : α)
  | rej
  | send (len : ℕ) (k : Msg → IOP Msg Cell S α)
  | commit (lab : ℕ) (k : IOP Msg Cell S α)
  | coin (len : ℕ) (k : Cell → IOP Msg Cell S α)
  | read (l i : ℕ) (k : S → IOP Msg Cell S α)

namespace IOP
variable {Msg Cell S α β : Type}
def bind : IOP Msg Cell S α → (α → IOP Msg Cell S β) → IOP Msg Cell S β
  | ret a, f => f a
  | rej, _ => rej
  | send n k, f => send n fun m => (k m).bind f
  | commit n k, f => commit n (k.bind f)
  | coin n k, f => coin n fun c => (k c).bind f
  | read l i k, f => read l i fun s => (k s).bind f
instance : Monad (IOP Msg Cell S) where
  pure := ret
  bind := bind
def guard (b : Bool) : IOP Msg Cell S Unit := if b then ret () else rej

variable [Fintype Cell]
/-- Round-by-round safety. Whatever the prover sends, each coin leaves the safe set for at most an ε fraction of
cells; on a safe accepting leaf with output a and tables T, Φ T a holds. Knowledge soundness with extractor E
is Φ T a := Valid (E T a). -/
def Safe (ε : ℝ) (Φ : List (Tab S) → α → Prop) : IOP Msg Cell S α → List (Tab S) → Prop
  | ret a, T => Φ T a
  | rej, _ => True
  | send _ k, T => ∀ m, Safe ε Φ (k m) T
  | commit _ k, T => ∀ u, Safe ε Φ k (T ++ [u])
  | coin _ k, T => (#{c | ¬ Safe ε Φ (k c) T} : ℝ) ≤ ε * Fintype.card Cell
  | read l i k, T => ∀ s, (T[l]?.bind fun u => u i) = some s → Safe ε Φ (k s) T

theorem safe_bind {ε Φ} (p : IOP Msg Cell S α) (f : α → IOP Msg Cell S β) (T) :
    Safe ε Φ (p.bind f) T ↔ Safe ε (fun T a => Safe ε Φ (f a) T) p T := by
  induction p generalizing T <;> simp only [bind, Safe, *]

theorem Safe.mono {ε ε'} {Φ Ψ : List (Tab S) → α → Prop} (he : ε ≤ ε') {p : IOP Msg Cell S α} {T}
    (h : ∀ T' a, T <+: T' → Φ T' a → Ψ T' a) : Safe ε Φ p T → Safe ε' Ψ p T := by
  induction p generalizing T with
  | ret a => exact h _ _ List.prefix_rfl
  | rej => exact id
  | send _ k ih => exact fun s m => ih m h (s m)
  | commit _ k ih => exact fun s u => ih (fun T' a p => h T' a ((List.prefix_append _ _).trans p)) (s u)
  | coin _ k ih =>
    refine fun s => le_trans (Nat.cast_le.mpr (card_le_card fun c hc => ?_)) (le_trans s (by gcongr))
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact fun x => hc (ih c h x)
  | read l i k ih => exact fun s x e => ih x h (s x e)

/-- a true conclusion stays true -/
theorem safe_of_true {ε} (he : 0 ≤ ε) {Φ : List (Tab S) → α → Prop} (p : IOP Msg Cell S α) {T}
    (h : ∀ T' a, T <+: T' → Φ T' a) : Safe ε Φ p T := by
  induction p generalizing T with
  | ret a => exact h _ _ List.prefix_rfl
  | rej => trivial
  | send _ k ih => exact fun m => ih m h
  | commit _ k ih => exact fun u => ih fun T' a p => h T' a ((List.prefix_append _ _).trans p)
  | coin _ k ih =>
    show (_ : ℝ) ≤ _
    rw [filter_false_of_mem fun c _ => not_not.mpr (ih c h), card_empty, Nat.cast_zero]; positivity
  | read l i k ih => exact fun x _ => ih x h

/-- π reads a challenge off a cell and makes no set more likely than ρ times its density (ρ = 1: uniform). -/
def Bal {C : Type} [Fintype C] (ρ : ℝ) (π : Cell → C) : Prop :=
  ∀ B : Finset C, (#{y | π y ∈ B} : ℝ) * Fintype.card C ≤ ρ * #B * Fintype.card Cell

theorem safe_coin {C : Type} [Fintype C] [Nonempty C] {ρ ε Φ n} {π : Cell → C} (hπ : Bal ρ π) {k : Cell → IOP Msg Cell S α} {T}
    (B : Finset C) (hB : ρ * #B ≤ ε * Fintype.card C) (h : ∀ y, π y ∉ B → Safe ε Φ (k y) T) : Safe ε Φ (coin n k) T := by
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h1 : (#{c | ¬ Safe ε Φ (k c) T} : ℝ) ≤ #{y | π y ∈ B} := Nat.cast_le.mpr (card_le_card fun c hc => by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢; by_contra n; exact hc (h c n))
  refine le_trans h1 (le_of_mul_le_mul_right ((hπ B).trans ?_) hC)
  have : (0 : ℝ) ≤ Fintype.card Cell := by positivity
  nlinarith
end IOP

/-- An oracle program. -/
inductive OP (In Out α : Type) : Type
  | ret (a : α)
  | ask (x : In) (k : Out → OP In Out α)
namespace OP
variable {In Out α β : Type}
def bind : OP In Out α → (α → OP In Out β) → OP In Out β
  | ret a, f => f a
  | ask x k, f => ask x fun y => (k y).bind f
instance : Monad (OP In Out) where
  pure := ret
  bind := bind
def run (h : In → Out) : OP In Out α → α
  | ret a => a
  | ask x k => (k (h x)).run h
def calls (h : In → Out) : OP In Out α → List (In × Out)
  | ret _ => []
  | ask x k => (x, h x) :: (k (h x)).calls h
/-- the program returns a when every call is answered by a pair of the log B -/
inductive Runs (B : In × Out → Prop) : OP In Out α → α → Prop
  | ret {a} : Runs B (ret a) a
  | ask {x y k a} : B (x, y) → Runs B (k y) a → Runs B (ask x k) a
theorem runs_of_calls {B : In × Out → Prop} (h) (p : OP In Out α) (c : ∀ e ∈ p.calls h, B e) : Runs B p (p.run h) := by
  induction p with
  | ret a => exact .ret
  | ask x k ih => exact .ask (c _ List.mem_cons_self) (ih _ fun e m => c e (List.mem_cons_of_mem _ m))
theorem Runs.mono {B B' : In × Out → Prop} (s : ∀ e, B e → B' e) {p : OP In Out α} {a} (r : Runs B p a) : Runs B' p a := by
  induction r with
  | ret => exact .ret
  | ask m _ ih => exact .ask (s _ m) ih
theorem runs_bind {B : In × Out → Prop} {p : OP In Out α} {f : α → OP In Out β} {b} :
    Runs B (p.bind f) b ↔ ∃ a, Runs B p a ∧ Runs B (f a) b := by
  induction p with
  | ret a => exact ⟨fun r => ⟨a, .ret, r⟩, fun ⟨_, r, s⟩ => by cases r; exact s⟩
  | ask x k ih =>
    constructor
    · intro r; cases r with | ask m r => obtain ⟨a, u, v⟩ := (ih _).mp r; exact ⟨a, .ask m u, v⟩
    · rintro ⟨a, r, s⟩; cases r with | ask m r => exact .ask m ((ih _).mpr ⟨a, r, s⟩)
end OP
end TowerProofs
