import Shared.Complexity.Computability.WhilePrograms
import Shared.Complexity.PolyTime.Calculus.Term

/-! # Every term of the calculus is run by a while program on the numbers of the trees -/

namespace Complexity

/-- The number of a tree. -/
def Tree.toNat : Tree → ℕ
  | .nil => 0
  | .node l r => 2 ^ l.toNat * (2 * r.toNat + 1)

@[simp] theorem Tree.toNat_eq_zero {x : Tree} : x.toNat = 0 ↔ x = .nil := by cases x <;> simp [toNat]

namespace WhileProgram

/-- From `x` in the counter 0 and zeros elsewhere, the program ends with `y` in the counter 0 and zeros elsewhere. -/
def Maps (p : WhileProgram) (x y : ℕ) : Prop := p.Runs (regs [x]) (regs [y])

/-- From the numbers of the right and left subtrees to the number of the tree. -/
def pack : WhileProgram :=
  (block [.drain 0 [2, 2], .drain 2 [0], .inc 0]).seq (.loop 1 (block [.dec 1, .drain 0 [2, 2], .drain 2 [0]]))

theorem runs_pack (l r : ℕ) : pack.Runs (regs [r, l]) (regs [2 ^ l * (2 * r + 1)]) := by
  refine .seq (u := regs [2 * r + 1, l]) (by run_block) (.along (fun k => regs [2 ^ k * (2 * r + 1), l - k]) l (by simp)
    (funext fun i => by rcases i with _ | _ | i <;> simp) (by simp) fun k hk => ⟨by simp; omega, ?_⟩)
  rw [show 2 ^ (k + 1) * (2 * r + 1) = 2 * (2 ^ k * (2 * r + 1)) by ring]
  run_block

/-- Halves the counter 0, and sets the counter 2 if it was even. -/
def split : WhileProgram :=
  block [.drain 0 [3, 4], .dec 3, .halve 3 0, .drain 0 [2, 2, 3], .drain 3 [0], .inc 2, .subtract 4 2]

theorem runs_split (x y : ℕ) : split.Runs (regs [x, y]) (regs [x / 2, y, 1 - x % 2]) := by unfold split; run_block

/-- From the number of a tree to the numbers of its right and left subtrees. -/
def unpack : WhileProgram := (block [.dec 0, .inc 0]).seq (split.seq (.loop 2 ((block [.dec 2, .inc 1]).seq split)))

theorem runs_unpack (x : Tree) : unpack.Runs (regs [x.toNat]) (regs [x.snd.toNat, x.fst.toNat]) := by
  have rest (l r : ℕ) : ∀ y, (split.seq (.loop 2 ((block [.dec 2, .inc 1]).seq split))).Runs
      (regs [2 ^ l * (2 * r + 1), y]) (regs [r, y + l]) := by
    induction l with
    | zero =>
      refine fun y => (runs_split ..).seq ((Runs.done (by simp)).congr (funext fun i => ?_))
      rcases i with _ | _ | _ | i <;> simp; omega
    | succ l ih =>
      intro y
      rw [show 2 ^ (l + 1) * (2 * r + 1) = 2 * (2 ^ l * (2 * r + 1)) by ring, show y + (l + 1) = y + 1 + l by omega]
      cases ih (y + 1) with | seq first more =>
      exact (runs_split ..).seq (.again (by simp) (.seq (by run_block) first) more)
  refine .seq ?_ ((rest x.fst.toNat x.snd.toNat 0).congr (by rw [Nat.zero_add]))
  have eq : 2 ^ x.fst.toNat * (2 * x.snd.toNat + 1) = x.toNat - 1 + 1 := by
    cases x with
    | nil => rfl
    | node l r => exact (Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _))).symm
  rw [eq]
  run_block

/-- Runs `p` on a copy of the counter 0, which it keeps. -/
def beside (p : WhileProgram) : WhileProgram := (block [.drain 0 [1, 2], .drain 2 [0]]).seq p.shift

variable {p c f g : WhileProgram} {x y z b : ℕ}

theorem Maps.beside (h : p.Maps x y) : p.beside.Runs (regs [x]) (regs [x, y]) := .seq (by run_block) (Runs.shift h x)

/-- The body of the loop "while `c` do `f`", which keeps the result of the test in the counter 1. -/
def loopBody (c f : WhileProgram) : WhileProgram := (block [.drain 1 []]).seq (f.seq c.beside)

theorem runs_loopBody (hf : f.Maps x y) (hc : c.Maps y z) : (loopBody c f).Runs (regs [x, b]) (regs [y, z]) :=
  .seq (by run_block) (.seq hf hc.beside)

/-- The program of a term. -/
def ofTerm : Term → WhileProgram
  | .id => block []
  | .nil => block [.drain 0 []]
  | .fst => unpack.seq (block [.drain 0 [], .drain 1 [0]])
  | .snd => unpack.seq (block [.drain 1 []])
  | .pair f g => (ofTerm g).beside.seq <| (block [.drain 0 [2], .drain 1 [0], .drain 2 [1]]).seq <|
      (ofTerm f).shift.seq pack
  | .comp f g => (ofTerm g).seq (ofTerm f)
  | .ite c f g => (ofTerm c).beside.seq <| (block [.drain 0 [2], .inc 0]).seq <|
      (loop 1 ((block [.drain 0 [], .drain 1 []]).seq (ofTerm f).shift.shift)).seq <|
      (loop 0 ((block [.drain 0 []]).seq (ofTerm g).shift.shift)).seq (block [.drain 2 [0]])
  | .loop c f => (ofTerm c).beside.seq (loop 1 (loopBody (ofTerm c) (ofTerm f)))

theorem regs_pair_zero (x : ℕ) : regs [x, 0] = regs [x] := funext fun i => by rcases i with _ | _ | i <;> simp

theorem maps_ofTerm {t : Term} {x y : Tree} {m : ℕ} (h : Eval t x y m) : (ofTerm t).Maps x.toNat y.toNat := by
  induction h with
  | id => exact runs_block rfl rfl
  | nil => show Runs (block _) _ (regs [0]); run_block
  | fst => exact (runs_unpack _).seq (by run_block)
  | snd => exact (runs_unpack _).seq (by run_block)
  | @pair f g x y z _ _ _ _ hf hg =>
    exact hg.beside.seq (.seq (by run_block) ((Runs.shift hf z.toNat).seq (runs_pack ..)))
  | comp _ _ hg hf => exact .seq hg hf
  | @yes c f g x b z _ _ _ ne _ hc hf =>
    exact hc.beside.seq (.seq (u := regs [1, b.toNat, x.toNat]) (by run_block)
      (.seq (.again (mt Tree.toNat_eq_zero.1 ne) (.seq (by run_block) ((Runs.shift hf 0).shift 0)) (.done rfl))
        (.seq (.done rfl) (by run_block))))
  | @no c f g x z _ _ _ _ hc hg =>
    exact (show Runs _ _ (regs [x.toNat, 0]) from hc.beside).seq (.seq (u := regs [1, 0, x.toNat]) (by run_block)
      (.seq (.done rfl) (.seq (.again one_ne_zero (.seq (by run_block) ((Runs.shift hg 0).shift 0)) (.done rfl))
        (by run_block))))
  | done _ hc => exact (hc.beside.seq (.done rfl)).congr (regs_pair_zero _)
  | again _ ne _ _ hc hf ih =>
    cases ih with | seq test more =>
    exact hc.beside.seq (.again (mt Tree.toNat_eq_zero.1 ne) (.seq (by run_block) (.seq hf test)) more)

end WhileProgram

end Complexity
