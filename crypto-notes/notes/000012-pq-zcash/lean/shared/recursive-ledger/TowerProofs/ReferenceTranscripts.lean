import TowerProofs.ReferenceInstructions
import TowerProofs.ProgramOracleProof
/-! Transcripts of a reference verifier, and what it means that a tree accepts one. -/
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier
open TowerProofs.SlotProgramsModel TowerProofs.BlakeCipher
inductive Ev | w (q : Q) | skip (n : Nat) | com | coin (G : Nat) (cs : List Q) | read (l i : Nat) (ws : List Q)
def vals (ρ : Nat → Q) (v n : Nat) : List Q := (List.range' v n).map ρ
def tr1 (tv : Nat → List (List Q) → Q) (ρ : Nat → Q) : Ins → List Ev
  | .snd v n => (vals ρ v n).map .w
  | .coin G v n => [.coin G (vals ρ v n)]
  | .com => [.com]
  | .stm nr v n => [.com, .read nr 0 (vals ρ v n)]
  | .lag n => [.skip n]
  | .opn l nw qs v => qs.zipIdx.map fun q => .read l (pos q.1.1 (q.1.2.map (den tv ρ))) (vals ρ (v + nw * q.2) nw)
  | _ => []
def tr (tv : Nat → List (List Q) → Q) (ρ : Nat → Q) (l : List Ins) : List Ev := l.flatMap (tr1 tv ρ)
variable {n0 : Nat} {α : Type}
/-- coin i of a cell, as raw(G, n) reads it -/
def cw (G : Nat) (c : NF.Cell0 n0) (i : Nat) : Q := let j := if G = 0 ∨ i = 0 then i else i + 1
  if j < 2 then (toQ c.1.hi.l).getD j 0 else (sqz c.2 ((j - 2) / 4)).getD ((j - 2) % 4) 0
def Dec (G : Nat) (cs : List Q) (c : NF.Cell0 n0) : Prop := (∀ i < G, (cw 0 c 1).bit i = false) ∧ cs = (List.range cs.length).map (cw G c)
inductive Run : IOP (List TowerField.K) (NF.Cell0 n0) (List TowerField.K) α → List Ev → α → Prop
  | ret {a} : Run (.ret a) [] a
  | send {k t a} (ws : List Q) : Run (k (fl ws)) t a → Run (.send (2 * ws.length) k) (ws.map .w ++ t) a
  | skip {n k t a} : (∀ m, Run (k m) t a) → Run (.send (2 * n) k) (.skip n :: t) a
  | com {n k t a} : Run k t a → Run (.commit n k) (.com :: t) a
  | coin {n k G cs t a} : (∀ c, Dec G cs c → Run (k c) t a) → Run (.coin n k) (.coin G cs :: t) a
  | read {l i k ws t a} : (∀ u, (toQ u).take ws.length = ws → Run (k u) t a) → Run (.read l i k) (.read l i ws :: t) a
variable {tv ρ}
theorem sq_eq : ∀ j (x : Q), sq j x = x ^ 2 ^ j
  | 0, x => (pow_one x).symm
  | j + 1, x => by rw [sq, sq_eq j, ← pow_two, ← pow_mul, ← pow_succ']
@[simp] theorem den_var (n) : den tv ρ (.var n) = ρ n := rfl
@[simp] theorem den_con (c) : den tv ρ (.con c) = c := rfl
@[simp] theorem den_0 : den tv ρ 0 = 0 := rfl
@[simp] theorem den_1 : den tv ρ 1 = 1 := rfl
@[simp] theorem den_add (a b) : den tv ρ (a + b) = den tv ρ a + den tv ρ b := rfl
@[simp] theorem den_sc (c a) : den tv ρ (.sc c a) = c * den tv ρ a := rfl
@[simp] theorem den_div (a b) : den tv ρ (.div a b) = den tv ρ a * (den tv ρ b)⁻¹ := rfl
@[simp] theorem den_view (m a) : den tv ρ (.view m a) = Q.apl (m.getD · 0) (den tv ρ a) 128 := rfl
@[simp] theorem den_fr (a j) : den tv ρ (fr a j) = den tv ρ a ^ 2 ^ j := by
  unfold fr; split
  · next h => rw [h]; exact (pow_one _).symm
  · exact sq_eq j (den tv ρ a)
@[simp] theorem den_prs (c) : ∀ p, den tv ρ (prs p c) = (p.map fun x => den tv ρ x.1 * den tv ρ x.2).sum + den tv ρ c
  | [] => (zero_add _).symm
  | x :: p => by rw [List.map_cons, List.sum_cons, add_assoc, ← den_prs c p]; rfl
@[simp] theorem den_dot (p c) : den tv ρ (dot p c) = (p.map fun x => den tv ρ x.1 * den tv ρ x.2).sum + den tv ρ c := den_prs c p
@[simp] theorem den_mul (a b) : den tv ρ (a * b) = den tv ρ a * den tv ρ b := add_zero _
@[simp] theorem den_sum : ∀ l, den tv ρ (sum l) = (l.map (den tv ρ)).sum
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.sum_cons, ← den_sum l]; rfl
@[simp] theorem den_prod : ∀ l x, den tv ρ (prod x l) = den tv ρ x * (l.map (den tv ρ)).prod
  | [], _ => (mul_one _).symm
  | y :: l, x => by rw [List.map_cons, List.prod_cons, ← mul_assoc, ← den_mul, ← den_prod l]; rfl
@[simp] theorem den_tab (t f) : den tv ρ (tabT t f) = tv t (f.map (List.map (den tv ρ))) := by
  show tv t (ev2 tv ρ _).2 = _; congr 1
  induction f with
  | nil => rfl
  | cons l f ih => rw [List.map_cons, ← ih, List.foldr_cons]; induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, ev2, ih]; rfl
end TowerProofs.ReferenceVerifier
