import PrunedLedger.BaseDesign
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
/-! A forgery has probability at most U(ε1 + ε2), by explicit reductions. H is fixed.
The adversary is deterministic (fix its coins); seeds are uniform below n (2^256 in the scheme). -/
namespace PrunedLedger.Forge
open Finset BigOperators
set_option synthInstance.maxSize 4000
variable (P : Params) (H : Hash Nat) (S : Scheme Nat) {U n : Nat}
/-- the adversary of the forgery game; at the end it names the account, message and signature of a witness -/
inductive Adv (U : Nat) | out (a : Fin U) (m sig : Nat)
  | ask (a : Fin U) (R : Run Nat) (k : Option Nat → Adv U) | corrupt (a : Fin U) (k : Nat → Adv U)
/-- the message that the device of avk signs, if it accepts -/
def toSign (avk : Nat) (R : Run Nat) : Option Nat := if R.avk = avk ∧ R.Ok P H then some (R.msg H) else none
def forges (sk : Fin U → Fin n) : Adv U → List (Fin U × Nat) → List (Fin U) → Bool
  | .out a m s, log, cor => a ∉ cor && (a, m) ∉ log && S.ver (S.pub (sigKey H (sk a))) m s
  | .ask a R k, log, cor => match toSign P H (S.pub (sigKey H (sk a))) R with
    | some m => forges sk (k (some (S.sign (sigKey H (sk a)) m))) ((a, m) :: log) cor
    | none => forges sk (k none) log cor
  | .corrupt a k, log, cor => forges sk (k (sk a)) log (a :: cor)
def hostKeys (sk : Nat) : Nat × Nat := (S.pub (sigKey H sk), H .key [sk, 4])
def pr {α} [Fintype α] (e : α → Bool) : ℚ := 𝔼 x, if e x then 1 else 0
/-- forgers against one key, with a signing oracle -/
inductive Euf | stop | out (m sig : Nat) | sign (m : Nat) (k : Nat → Euf)
def euf (r : Nat) : Euf → List Nat → Bool
  | .stop, _ => false
  | .out m s, log => m ∉ log && S.ver (S.pub r) m s
  | .sign m k, log => euf r (k (S.sign r m)) (m :: log)
/-- run the adversary with the oracle for account i and own seeds o for the others -/
def embed (i : Fin U) (o : Fin U → Fin n) (avk : Nat) : Adv U → Euf
  | .out a m s => if a = i then .out m s else .stop
  | .ask a R k => if a = i then match toSign P H avk R with
      | some m => .sign m fun s => embed i o avk (k (some s))
      | none => embed i o avk (k none)
    else embed i o avk (k ((toSign P H (S.pub (sigKey H (o a))) R).map (S.sign (sigKey H (o a)))))
  | .corrupt a k => if a = i then .stop else embed i o avk (k (o a))
variable (A : (Fin U → Nat × Nat) → Adv U)
/-- the forger for account i: coins o and vr, input avk -/
def forger (i : Fin U) (o : Fin U → Fin n) (vr avk : Nat) : Euf :=
  embed P H S i o avk (A fun a => if a = i then (avk, vr) else hostKeys H S (o a))
/-- the distinguisher for account i: coins o; it asks its oracle at 4 and 5 -/
def dist (i : Fin U) (o : Fin U → Fin n) (f : Nat → Nat) : Bool :=
  euf S (f 5) (forger P H S A i o (f 4) (S.pub (f 5))) []
def advEuf (n : Nat) (i : Fin U) : ℚ := pr fun x : (Fin U → Fin n) × Fin n × Fin n =>
  euf S x.2.1 (forger P H S A i x.1 x.2.2 (S.pub x.2.1)) []
/-- H_key(sk, ·) against a random function (uniform at the two points asked) -/
def advPrf (n : Nat) (i : Fin U) : ℚ :=
  (pr fun x : (Fin U → Fin n) × Fin n => dist P H S A i x.1 fun j => H .key [x.2, j]) -
  pr fun x : (Fin U → Fin n) × Fin n × Fin n => dist P H S A i x.1 fun j => if j = 5 then x.2.1 else x.2.2

theorem embed_update (i : Fin U) (o : Fin U → Fin n) (x avk) (B : Adv U) :
    embed P H S i (Function.update o i x) avk B = embed P H S i o avk B := by
  induction B with
  | out => rfl
  | ask a R k ih => by_cases h : a = i <;> simp only [embed, h, if_true, if_false, ih, Function.update_of_ne, ne_eq, not_false_eq_true]
  | corrupt a k ih => by_cases h : a = i <;> simp only [embed, h, if_true, if_false, ih, Function.update_of_ne, ne_eq, not_false_eq_true]
theorem win_embed (sk : Fin U → Fin n) (B : Adv U) : ∀ log cor, forges P H S sk B log cor → ∃ i ∉ cor, ∀ l : List Nat,
    (∀ m ∈ l, (i, m) ∈ log) → euf S (sigKey H (sk i)) (embed P H S i sk (S.pub (sigKey H (sk i))) B) l := by
  induction B with
  | out a m s =>
    intro log cor h; simp only [forges, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a, h.1.1, fun l hl => by simp [embed, euf, h.2]; exact fun k => h.1.2 (hl m k)⟩
  | ask a R k ih =>
    intro log cor h; unfold forges at h
    cases e : toSign P H (S.pub (sigKey H (sk a))) R with
    | none =>
      rw [e] at h; obtain ⟨i, c, w⟩ := ih _ _ _ h
      refine ⟨i, c, fun l hl => ?_⟩
      by_cases q : a = i
      · subst q; simp only [embed, if_true, e]; exact w l hl
      · simp only [embed, q, if_false, e]; exact w l hl
    | some m =>
      rw [e] at h; obtain ⟨i, c, w⟩ := ih _ _ _ h
      refine ⟨i, c, fun l hl => ?_⟩
      by_cases q : a = i
      · subst q; simp only [embed, if_true, e, euf]
        exact w _ fun x hx => by rcases List.mem_cons.1 hx with rfl | hx <;> simp [*]
      · simp only [embed, q, if_false, e]; exact w l fun x hx => by simp [hl x hx]
  | corrupt a k ih =>
    intro log cor h
    obtain ⟨i, c, w⟩ := ih _ _ _ h
    simp only [List.mem_cons, not_or] at c
    exact ⟨i, c.2, fun l hl => by simp only [embed, if_neg (Ne.symm c.1)]; exact w l hl⟩
theorem resample [NeZero n] (i : Fin U) (g : (Fin U → Fin n) → Fin n → Bool) (hg : ∀ o x, g (Function.update o i x) = g o) :
    (pr fun o => g o (o i)) = pr fun x : (Fin U → Fin n) × Fin n => g x.1 x.2 := by
  let e : (Fin U → Fin n) × Fin n → (Fin U → Fin n) × Fin n := fun x => (Function.update x.1 i x.2, x.1 i)
  have inv : Function.Involutive e := fun x => by simp [e]
  unfold pr
  rw [← Fintype.expect_equiv inv.toPerm (fun x => if g x.1 (x.1 i) then (1 : ℚ) else 0) _ fun x => by simp [e, hg],
    ← univ_product_univ, expect_product]
  exact expect_congr rfl fun _ _ => (expect_const ⟨0, mem_univ _⟩ _).symm
theorem forgery_bound [NeZero n] {ε1 ε2 : ℚ} (h1 : ∀ i, advEuf P H S A n i ≤ ε1) (h2 : ∀ i, advPrf P H S A n i ≤ ε2) :
    (pr fun sk : Fin U → Fin n => forges P H S sk (A fun a => hostKeys H S (sk a)) [] []) ≤ U * (ε1 + ε2) := by
  have step : ∀ i, (pr fun o : Fin U → Fin n => dist P H S A i o fun j => H .key [o i, j]) ≤ ε1 + ε2 := fun i => by
    rw [resample i (fun o x => dist P H S A i o fun j => H .key [x, j]) fun o x => funext fun y => by
      simp only [dist, forger, embed_update]; congr 3; funext a; split
      · rfl
      · rw [Function.update_of_ne ‹_›]]
    have a := h1 i; have b := h2 i
    have : advPrf P H S A n i = _ - advEuf P H S A n i := rfl
    linarith
  calc _ ≤ ∑ i, pr fun o : Fin U → Fin n => dist P H S A i o fun j => H .key [o i, j] := by
        unfold pr; rw [← expect_sum_comm]
        refine expect_le_expect fun sk _ => ?_
        have nn : ∀ i ∈ univ, (0 : ℚ) ≤ if dist P H S A i sk fun j => H .key [sk i, j] then 1 else 0 :=
          fun i _ => by split <;> simp
        split
        · obtain ⟨i, -, w⟩ := win_embed P H S sk _ _ _ ‹_›
          refine le_trans ?_ (single_le_sum nn (mem_univ i))
          rw [if_pos]
          have : (fun a => if a = i then (S.pub (H .key [sk i, 5]), H .key [sk i, 4]) else hostKeys H S (sk a)) =
              fun a => hostKeys H S (sk a) := funext fun a => by split <;> [(subst a; rfl); rfl]
          simp only [dist, forger, this]; exact w [] (by simp)
        · exact sum_nonneg nn
    _ ≤ ∑ _i : Fin U, (ε1 + ε2) := sum_le_sum fun i _ => step i
    _ = _ := by simp [mul_add]
end PrunedLedger.Forge
