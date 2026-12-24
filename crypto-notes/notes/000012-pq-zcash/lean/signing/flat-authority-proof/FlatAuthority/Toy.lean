import FlatAuthority.Ledger
import FlatAuthority.TwoProofs
import SealedCellSteps.ToyExample
/-! Witnesses on the toy hash of the base design, where a 2-of-2 account funds cell 0 and a single account cell 1. -/
set_option maxRecDepth 100000
namespace SealedCell.Flat.Toy
open TowerField Leaf SealedToy

instance (E : Env) [∀ a b c, Decidable (E.Vf a b c)] (r w) : ∀ k, Decidable (Holds E r w k) := fun k => by
  cases k <;> unfold Holds <;> infer_instance
def clauses : List Clause := [.sig, .first, .newPolicy, .disjoint, .sameMask, .restart, .samePolicy, .rise, .step, .cover, .opens, .count, .inMask, .high]
theorem all_clauses {p : Clause → Prop} (h : ∀ k ∈ clauses, p k) : ∀ k, p k := fun k => h k (by cases k <;> decide)

/-- seat i of account a, signing this mask in class k -/
def seat (a : Acct) (i : Nat) (mask : K) (k : Fin 3) (nw nm : Bool) : Check :=
  ⟨mask, k == 1, k == 2, nw, nm, a.t, a.kd i, a.uw i, fun l => (i.testBit l, ktree E (fun i => ev E (a.leaf i)) l (((i >>> l) ^^^ 1) <<< l)), fun _ => 0, a.s⟩
def wit (m : Fin 3 → Dg) (rk : Nat → Dg) (c : List (Check × K)) (cells : List (Fin 16 × Mask)) : Wit :=
  ⟨m, rk, fun j => (c.getD j (c.getLastD (seat aB 0 0 0 true true, 0))).1, fun j => (c.getD j (c.getLastD (seat aB 0 0 0 true true, 0))).2,
   (· < cells.length), fun i _ => (cells.getD i (0, mk 0)).1, fun i => (cells.getD i (0, mk 0)).2⟩

/-! The option a = 2 on the same two cells, split as {0} and {1}. -/
def half (s : Bool) : Wit2 := ⟨if s then { wit (tx.m P x) tx.rks [(seat aB 0 2 0 true true, 1), (seat aB 0 2 0 true false, 1)] [(0, mk 0), (0, mk 9)] with beta := (· == 1) }
  else wit (tx.m P x) tx.rks [(seat aA 0 1 1 true true, 1), (seat aA 1 1 1 false false, 2), (seat aA 1 1 1 true false, 1)] [(1, mk 8)], s, true, 3, 1, mk 40⟩
def L2 : List Qy := (half false).Q E 16 ++ (half true).Q E 16
def noClash (L : List Qy) : Bool := L.all fun p => L.all fun q => (ev E p).a != (ev E q).a || p.2 == q.2
theorem nz (q) : ev E q ≠ Z := fun e => absurd (congrArg D.d e) (by show ¬ (1 : K) = 0; decide)
theorem inj_of {L : List Qy} (h : noClash L.eraseDups = true) (V) : Inj { E with Vf := V } (· ∈ L) := ⟨fun {p q} a b _ e => by
  have := List.all_eq_true.1 (List.all_eq_true.1 h p (List.mem_eraseDups.2 a)) q (List.mem_eraseDups.2 b)
  simpa [show ev E p = ev E q from e] using this, fun _ _ => nz _⟩
/-- The hypotheses of two_proofs hold together. -/
theorem ex_two : let Q := (· ∈ L2); let m := tx.m P x; let rk := (half false).rk E
    Inj E Q ∧ (∀ y, Q ("rk", y) → ev E ("rk", y) ≠ Z) ∧ (∀ i, 2 ≤ i → rk i = Z) ∧
    All Q (wantQ E false true (2 ^ 2 - 1) m rk) ∧ All Q (wantQ E true true (2 ^ 2 - 1) m rk) ∧
    Obj2 E Q 16 (ev E (want E false true (2 ^ 2 - 1) m rk)) ∧ Obj2 E Q 16 (ev E (want E true true (2 ^ 2 - 1) m rk)) :=
  ⟨inj_of (by decide +kernel) E.Vf, fun _ _ => nz _, fun i l => by rcases i with _ | _ | i; omega; omega; rfl,
    by decide +kernel, by decide +kernel,
    .inl ⟨half false, ⟨all_clauses (by decide +kernel), by decide, by decide +kernel⟩, fun _ => List.mem_append_left _, by decide +kernel⟩,
    .inl ⟨half true, ⟨all_clauses (by decide +kernel), by decide, by decide +kernel⟩, fun _ => List.mem_append_right _, by decide +kernel⟩⟩
end SealedCell.Flat.Toy
