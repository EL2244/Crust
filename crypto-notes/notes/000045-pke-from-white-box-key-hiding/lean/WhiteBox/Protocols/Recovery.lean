import Shared.Probability.Basic
import WhiteBox.Protocols.Basic

/-!
# Some table must be hard (Lemma 5.4)

With the leakage one can fake a conversation for any address in the last table. So an eavesdropper who always finds the
withheld bit gives away that whole table. After that one can fake the conversations for the table before it, and so on to
the first.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Finset

/-- The positions of the bits of a key. -/
abbrev Position (p : Params) : Type := Fin p.L × Fin p.b × Str p.a ⊕ Fin p.n'

variable {p : Params}

theorem card_position : Fintype.card (Position p) = p.keyLength := by simp [Params.keyLength]; ring

/-- A position without its address is a target. -/
def Position.target (x : Position p) : Target p := x.elim (fun x => .inl (x.1, x.2.1)) fun j => .inr j

/-- The addresses `c`, with that of the position put in its table. -/
def Position.aim (x : Position p) (c : Addresses p) : Addresses p := x.elim (fun x => Function.update c x.1 x.2.2) fun _ => c

def keyBit (k : Key p) (x : Position p) : F2 := x.elim (fun x => k.1 x.1 x.2.2 x.2.1) k.2

/-- Find the key from back to front, by asking for each bit in the light of the later tables. Each pass gets one more table
right, starting with the whitening key. -/
def peel (ask : Position p → Key p → F2) : Key p :=
  (fun k : Key p => (fun ℓ c j => ask (.inl (ℓ, j, c)) (keyAfter ℓ k), fun j => ask (.inr j) (keyAfter p.L k)))^[p.L + 1] 0

theorem peel_eq {ask : Position p → Key p → F2} {k : Key p} (right : ∀ x, ask x (keyAfter x.target.table k) = keyBit k x) :
    peel ask = k := by
  let pass (k : Key p) : Key p := (fun ℓ c j => ask (.inl (ℓ, j, c)) (keyAfter ℓ k), fun j => ask (.inr j) (keyAfter p.L k))
  have progress (n : ℕ) : ∀ x : Position p, p.L < x.target.table + n → keyBit (pass^[n] 0) x = keyBit k x := by
    induction n with
    | zero => exact fun x late => absurd x.target.table_le (not_le.2 late)
    | succ n ih =>
      intro x late
      have known : keyAfter x.target.table (pass^[n] 0) = keyAfter x.target.table k :=
        Prod.ext (funext₃ fun ℓ c j => ite_congr rfl (fun h => ih (.inl (ℓ, j, c)) (show p.L < ℓ + n by omega)) fun _ => rfl)
          (funext fun j => ite_congr rfl (fun h => ih (.inr j) (show p.L < p.L + n by omega)) fun _ => rfl)
      rw [Function.iterate_succ_apply', ← right, ← known]
      cases x <;> rfl
  exact Prod.ext (funext₃ fun ℓ c j => progress _ (.inl (ℓ, j, c)) (by omega))
    (funext fun j => progress _ (.inr j) (by omega))

/-- The algorithm `Rec`, on the leakage `(c, s)`. Besides the target and the conversation, the eavesdropper is shown the
addresses that Alice did not get to send. -/
def recover (eve : Target p → Addresses p → Conversation p → F2) (c : Addresses p) (s : Entries p) : Key p :=
  peel fun x later => eve x.target (x.aim c) (first (x.target.table + 1) (x.aim c), first x.target.table s, later)

variable (eve : Target p → Addresses p → Conversation p → F2) (k : Key p)

/-- The eavesdropper gets Bob's bit wrong. -/
def Errs (i : Target p) (c : Addresses p) : Prop := eve i c (conversation k i c) ≠ bobBit k i c

/-- The leaked entries are the right ones for a conversation that is aimed at any position. -/
theorem Position.first_entries_aim (x : Position p) (T : Tables p) (c : Addresses p) :
    first x.target.table (entries T (x.aim c)) = first x.target.table (entries T c) := by
  rcases x with ⟨ℓ, _, _⟩ | _
  exacts [first_eq_iff.2 fun i before => congrArg (T i) (Function.update_of_ne (Fin.ne_of_lt before) ..), rfl]

theorem Position.bobBit_aim (x : Position p) (c : Addresses p) : bobBit k x.target (x.aim c) = keyBit k x := by
  cases x <;> simp [bobBit, keyBit, target, aim]

/-- Aiming uniform addresses at a uniform address leaves them uniform. -/
theorem Position.sum_ex_aim (φ : Target p → Addresses p → ℝ) :
    (∑ x : Position p, (unif (Addresses p)).ex fun c => φ x.target (x.aim c)) =
      ∑ x : Position p, (unif _).ex (φ x.target) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, target, aim, Sum.elim_inl, Sum.elim_inr]
  refine congrArg (· + _) (sum_congr rfl fun ℓ _ => sum_congr rfl fun j _ => ?_)
  rw [sum_eq_card_mul_ex_unif, sum_eq_card_mul_ex_unif (Ω := Str p.a), Law.ex_const, Law.ex_comm, unif_fun (Fin p.L),
    ← Law.ex_pi_update (fun _ => unif (Str p.a)) ℓ]

/-- **Lemma 5.4.** `Rec` fails with probability at most `λ ε`, where `ε` is the eavesdropper's error in a simulated
execution whose target comes from a uniform position. -/
theorem recover_fails : ((unif (Addresses p)).pr fun c => recover eve c (entries k.1 c) ≠ k) ≤
    ∑ x : Position p, (unif (Addresses p)).pr (Errs eve k x.target) := by
  refine le_trans (Law.pr_mono _ fun c wrong => ?_)
    ((Law.pr_exists_le _ fun (x : Position p) c => Errs eve k x.target (x.aim c)).trans_eq
      (Position.sum_ex_aim fun i c => (Law.pure c).pr (Errs eve k i)))
  contrapose! wrong
  refine peel_eq fun x => ?_
  rw [← x.bobBit_aim k c, ← x.first_entries_aim]
  exact not_not.1 (wrong x)

end WhiteBox
