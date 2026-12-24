import Isa.Sym.Exec
/-!
# Calls of segments, in a form in which the kernel does once what depends on the contract alone

The registers that a contract sets are a table that is laid over the registers; the cells that it writes and the return
addresses among them are lists taken out once.  The functions are proved equal to those of `Sym/Exec`.
-/
namespace Isa.Sym
open Core X86

namespace Trie
variable {α β : Type}

def val : Trie α → Option α
  | nil => none
  | node v _ _ => v

def left : Trie α → Trie α
  | nil => nil
  | node _ l _ => l

def right : Trie α → Trie α
  | nil => nil
  | node _ _ r => r

/-- The entries of `s`, through `f`, in the place of those of `t`. -/
def over (f : β → α) : Trie β → Trie α → Trie α
  | nil, t => t
  | node none l r, t => node t.val (over f l t.left) (over f r t.right)
  | node (some x) l r, t => node (some (f x)) (over f l t.left) (over f r t.right)

theorem half {k : Nat} (h : Nat.beq k 1 = false) (hk : 0 < k) {n} (hn : k ≤ n + 1) : 0 < Nat.shiftRight k 1 ∧ Nat.shiftRight k 1 ≤ n := by
  have : k ≠ 1 := Nat.ne_of_beq_eq_false h
  show 0 < k / 2 ∧ k / 2 ≤ n
  omega

theorem path_fuel (x : Option α) : ∀ n m k, 0 < k → k ≤ n → k ≤ m → pathC x n k = pathC x m k
  | 0, _, _, _, _, _ => by omega
  | _, 0, _, _, _, _ => by omega
  | n + 1, m + 1, k, hk, hn, hm => by
    simp only [pathC]
    cases e : Nat.beq k 1
    · rw [path_fuel x n m _ (half e hk hn).1 (half e hk hn).2 (half e hk hm).2]
    · rfl

theorem over_path (f : β → α) (x : β) : ∀ n k (t : Trie α), 0 < k → k ≤ n → over f (pathC (some x) n k) t = setC (some (f x)) t k
  | 0, _, _, _, _ => by omega
  | n + 1, 0, _, _, _ => by omega
  | n + 1, k + 1, t, hk, hn => by
    cases e : Nat.beq (k + 1) 1
    · have h := half e hk hn
      have h' := half e hk (Nat.le_refl _)
      have ih := fun t => over_path f x n _ t h.1 h.2
      have p := path_fuel (some (f x)) _ k _ h.1 (Nat.le_refl _) h'.2
      cases t <;> cases e' : Nat.beq (Nat.land (k + 1) 1) 0 <;>
        simp only [pathC, setC, e, e', cond_true, cond_false, over, ih, val, left, right, p]
    · cases t <;> simp only [pathC, setC, e, cond_true, over, left, right]

theorem over_setC (f : β → α) (x : β) : ∀ (s : Trie β) k (t : Trie α), 0 < k →
    over f (setC (some x) s k) t = setC (some (f x)) (over f s t) k
  | nil, k, t, hk => over_path f x k k t hk (Nat.le_refl _)
  | node v l r, k, t, hk => by
    cases e : Nat.beq k 1
    · have h := (half e hk (Nat.le_succ k)).1
      cases v <;> cases e' : Nat.beq (Nat.land k 1) 0 <;>
        simp only [setC, e, e', cond_true, cond_false, over, over_setC f x l _ _ h, over_setC f x r _ _ h]
    · cases v <;> simp only [setC, e, cond_true, over]

theorem over_set (f : β → α) (s : Trie β) (k : Nat) (x : β) (t : Trie α) : over f (s.set k x) t = (over f s t).set k (f x) := by
  simp only [set, setR_eq]; exact over_setC f x s _ t (Nat.succ_pos _)
end Trie

def regTable : List (Place × Val) → Trie Val → Trie Val
  | [], t => t
  | (.reg l, v) :: r, t => regTable r (t.set l v)
  | _ :: r, t => regTable r t

def regsOk : List (Place × Val) → Bool
  | [] => true
  | (.reg l, _) :: r => Nat.blt l Loc.count && regsOk r
  | _ :: r => regsOk r

theorem postRegs_over (f : Val → SV) : ∀ (post : List (Place × Val)) (s : Trie Val) (regs : Trie SV),
    postRegs f post (s.over f regs) = bif regsOk post then some ((regTable post s).over f regs) else none
  | [], _, _ => rfl
  | (.reg l, v) :: r, s, regs => by
    simp only [postRegs, regsOk, regTable, ← Trie.over_set, postRegs_over f r]
    by_cases h : l < Loc.count
    · simp [h, show Nat.blt l Loc.count = true from Nat.blt_eq ▸ h]
    · have : Nat.blt l Loc.count = false := by cases e : Nat.blt l Loc.count; rfl; exact absurd (Nat.blt_eq ▸ e) h
      simp [h, this]
  | (.cell _ _, _) :: r, s, regs => by simp only [postRegs, regsOk, regTable, postRegs_over f r]

def cellsOf : List (Place × Val) → List (Nat × Nat × Val)
  | [] => []
  | (.cell b k, v) :: r => (b, k, v) :: cellsOf r
  | _ :: r => cellsOf r

def putCellsF (p : Program) (rs : List Region) (c' : Contract) (μ : BaseMap) (f : Val → SV) :
    List (Nat × Nat × Val) → SMem → Bld → Option (SMem × Bld)
  | [], m, B => some (m, B)
  | (b, k, v) :: l, m, B =>
    match μ.get p.data.length b, bif Nat.blt b p.data.length then none else cellLen c'.regions b k with
    | some (b', d), some n =>
      bif accOk rs b' (d + 8 * k) n true then
        match SMem.storeWord rs m b' (d + 8 * k) n (f v) B with
        | none => none
        | some (m, B) => putCellsF p rs c' μ f l m B
      else none
    | _, _ => none

theorem putCellsF_eq {p rs c' μ f} : ∀ (post : List (Place × Val)) m B,
    putCellsF p rs c' μ f (cellsOf post) m B = putCells p rs c' μ m (postCells f post) B
  | [], _, _ => rfl
  | (.cell b k, v) :: r, m, B => by simp only [cellsOf, postCells, putCellsF, putCells, putCellsF_eq r]; rfl
  | (.reg _, _) :: r, m, B => by simp only [cellsOf, postCells, putCellsF_eq r]

def stepUseAtF (g : Cfg) (u : Use) (μ : BaseMap) (S : St) : Option St :=
    match matchPre g u.c μ S.regs S.mem u.c.pre Trie.empty S.B with
    | none => none
    | some (a, B) =>
      match argAtoms a u.nArg 0 B with
      | none => none
      | some (args, B) =>
        match addLeaks (u.c.pub.map fun i => (a.get i).getD .poison) S.leaks B with
        | none => none
        | some (lk, B) =>
          let f := postVal g.nData μ a B.next u.nOut
          bif regsOk u.c.post then
            match putCellsF g.p g.rs u.c μ f (cellsOf u.c.post) S.mem (B.push (.app u.f args u.nOut)) with
            | none => none
            | some (m, B) => some ⟨(regTable u.c.post .nil).over f S.regs, m, f u.c.exit, B, lk, S.path⟩
          else none

theorem stepUseAtF_eq : stepUseAtF = stepUseAt := by
  funext g u μ S
  have e : ∀ f, postRegs f u.c.post S.regs = _ := fun f => postRegs_over f u.c.post .nil S.regs
  simp only [stepUseAtF, stepUseAt, e, putCellsF_eq]
  cases regsOk u.c.post <;> rfl

def onCells : List (Place × Val) → List (Place × Val)
  | [] => []
  | (.cell b k, v) :: r => (.cell b k, v) :: onCells r
  | _ :: r => onCells r

def markCells (nData : Nat) (μ : BaseMap) (b : Nat) (pre : List (Place × Val)) : List (Place × Val) → Guard → Guard
  | [], G => G
  | e :: r, G =>
    match onStack nData μ b e.1 with
    | some o => markCells nData μ b pre r (if !Nat.beq ((G.stale >>> o) % 256) 0 && pre.contains e then G else G.mark o 8)
    | none => markCells nData μ b pre r G

def markPostF (nData : Nat) (μ : BaseMap) (b : Nat) (pre post : List (Place × Val)) (G : Guard) : Guard :=
  markCells nData μ b pre (onCells post) G

theorem markPostF_eq : markPostF = markPost := by
  funext nData μ b pre post
  induction post with
  | nil => rfl
  | cons e r ih =>
    funext G
    have ih : ∀ G, markCells nData μ b pre (onCells r) G = markPost nData μ b pre r G := congrFun ih
    obtain ⟨pl, v⟩ := e
    cases pl
    · simp only [markPostF, onCells, markPost, onStack, ih]
    · simp only [markPostF, onCells, markPost, markCells, ih]; rfl

def codeCells : List (Place × Val) → List (Nat × Nat × Nat)
  | [] => []
  | (.cell b k, .code j) :: r => (b, k, j) :: codeCells r
  | _ :: r => codeCells r

def openCodes (top big c d : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (b, k, j) :: r =>
    bif Nat.beq b c && Nat.ble top (big + d + 8 * k) then insertCall (big + d + 8 * k, j) (openCodes top big c d r)
    else openCodes top big c d r

def openCallsF (biased : W → Nat) (big : Nat) (c d : Nat) (sp : W) (l : List (Place × Val)) : List (Nat × Nat) :=
  openCodes (biased sp) big c d (codeCells l)

def bias : Nat := 0x10000000000

theorem openCallsF_eq : openCallsF biased bias = openCalls := by
  funext c d sp l
  unfold openCallsF
  induction l with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨pl, v⟩ := e
    cases pl <;> cases v <;> simp only [codeCells, openCalls, openCodes, ih]
    rename_i b k j
    generalize biased sp = t
    by_cases h1 : b = c <;> by_cases h2 : t ≤ 0x10000000000 + d + 8 * k <;> simp [h1, h2, bias, Nat.ble_eq]

/-- The contract with its fields in sight, so that what depends on it alone is the same term at each call. -/
def Use.open {γ : Type} (u : Use) (k : Use → γ) : γ :=
  match u with
  | ⟨f, ⟨entry, regions, aligns, pre, post, exit, pub⟩, nArg, nOut⟩ => k ⟨f, ⟨entry, regions, aligns, pre, post, exit, pub⟩, nArg, nOut⟩

theorem Use.open_eq {γ : Type} (u : Use) (k : Use → γ) : u.open k = k u := rfl

end Isa.Sym
