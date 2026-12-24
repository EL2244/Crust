import TxidTree.ProvedRecord
import TxidTree.TransactionNoteTree
/-! Openings of the trees under a member list exactly their words. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (D : List (Call W)) (f : U)
/-- a node is 0, a leaf, or opens in two; no depth is tested -/
inductive Op (t : Nat) (Lf : W → List W → Prop) : W → List W → Prop
  | zero : Op t Lf (zero o) []
  | leaf {x l} : Lf x l → Op t Lf x l
  | node {a b l r} : (t, [a, b]) ∈ D → Op t Lf a l → Op t Lf b r → Op t Lf (o.H t [a, b]) (l ++ r)
def LfP (x : W) (l : List W) : Prop := ∃ q, (DomainTagNumber.wc, q) ∈ D ∧ x = o.H DomainTagNumber.wc q ∧ l = q.filter (· ≠ zero o)
def LfW (x : W) (l : List W) : Prop := ∃ e fee chg sd m t0 t1, let i := [(val o).n2 e fee, chg, sd, m, t0, t1]
  (DomainTagNumber.wtx, i) ∈ D ∧ x = o.H DomainTagNumber.wtx i ∧ Op o D DomainTagNumber.wt (LfP o D) (if e = f then t0 else t1) l
def Body.filed (b : Body W) : List W := b.pairs.map fun g => if b.x = f then g.1 else g.2
def Mem.bodies : Mem W → List (Body W) | .stamp bs => bs | .mints _ => []
variable {o D f} {P : Par}
theorem Op.inv {t Lf x l} (h : Op o D t Lf x l) : (x = ChainCircuits.zero o ∧ l = []) ∨ Lf x l ∨ ∃ a b p q, (t, [a, b]) ∈ D ∧ Op o D t Lf a p ∧ Op o D t Lf b q ∧ x = o.H t [a, b] ∧ l = p ++ q := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | leaf a => exact .inr (.inl a)
  | node a b c => exact .inr (.inr ⟨_, _, _, _, a, b, c, rfl, rfl⟩)
theorem op_root {β t Lf} {g : β → W} {v : β → List W} (nc : NC o.H (zero o) D) (tl : ∀ x l, Lf x l → Ty o D t x) : ∀ {d} {ys : List β} {l}, ys.length ≤ 2^d →
    (rootIn o t d (ys.map g)).map (t, ·) ⊆ D → (∀ y ∈ ys, Ty o D t (g y) ∧ ∀ l, Lf (g y) l → l = v y) → Op o D t Lf (root o t d (ys.map g)) l → l = ys.flatMap v := by
  have nil : ∀ l, Op o D t Lf (zero o) l → l = [] := fun l h => by
    rcases h.inv with e | e | ⟨_, _, _, _, k, _, _, e, _⟩; exact e.2
    · obtain ⟨_, _, m, _, e⟩ := tl _ _ e; exact (nc.ne m e.symm).elim
    · exact (nc.ne k e.symm).elim
  intro d; induction d with
  | zero => intro ys l n _ ty h; match ys, n with
    | [], _ => exact nil _ h
    | [y], _ =>
      obtain ⟨⟨_, _, m, ne, e'⟩, u⟩ := ty y (by simp)
      rcases h.inv with e | e | ⟨_, _, _, _, k, _, _, e, _⟩
      · exact (nc.ne m (e'.symm.trans e.1)).elim
      · simpa using u _ e
      · exact (ne (nc.args m k (e'.symm.trans e)).1).elim
    | _ :: _ :: _, n => simp at n
  | succ d ih => intro ys l n c ty h; cases ys with
    | nil => exact nil _ h
    | cons y r =>
      simp only [rootIn, List.cons_append, List.map_cons, List.map_append, List.cons_subset, List.append_subset] at c
      rw [← List.map_cons, ← List.map_take, ← List.map_drop] at c
      have E : root o t (d+1) ((y :: r).map g) = o.H t [root o t d (((y :: r).take (2^d)).map g), root o t d (((y :: r).drop (2^d)).map g)] := by
        rw [List.map_take, List.map_drop]; rfl
      rw [E] at h
      rcases h.inv with e | e | ⟨_, _, _, _, k, p, q, e, rfl⟩
      · exact (nc.ne c.1 e.1).elim
      · obtain ⟨_, _, m, ne, e⟩ := tl _ _ e; exact (ne (nc.args c.1 m e).1.symm).elim
      · have := (nc.args c.1 k e).2; simp only [List.cons.injEq, and_true] at this
        rw [← this.1] at p; rw [← this.2] at q
        rw [ih (List.length_take_le ..) c.2.1 (fun y m => ty y (List.mem_of_mem_take m)) p,
          ih (by rw [List.length_drop, Nat.pow_succ] at *; omega) c.2.2 (fun y m => ty y (List.mem_of_mem_drop m)) q, ← List.flatMap_append, List.take_append_drop]
theorem tree_fits (n : Nat) : n ≤ 2^(2 * n - 1).log2 := by have := @Nat.lt_log2_self (2 * n - 1); rw [Nat.pow_succ] at this; omega
theorem op_tree {β t Lf} {g : β → W} {v : β → List W} (nc : NC o.H (zero o) D) (tl : ∀ x l, Lf x l → Ty o D t x) {ys : List β} {l} (c : tc o t (ys.map g) ⊆ D)
    (ty : ∀ y ∈ ys, Ty o D t (g y) ∧ ∀ l, Lf (g y) l → l = v y) (h : Op o D t Lf (tree o t (ys.map g)) l) : l = ys.flatMap v :=
  op_root nc tl (by rw [List.length_map]; exact tree_fits _) c ty h
theorem quads_all : ∀ {n} {l : List W}, l.length ≤ 4 * n → zero o ∉ l → ((chunks 4 n l).map (padSplit o)).flatMap (·.filter (· ≠ zero o)) = l
  | 0, l, n, _ => by cases l; rfl; simp at n
  | k+1, l, n, z => by
    simp only [chunks, List.map_cons, List.flatMap_cons]
    rw [quads_all (by rw [List.length_drop]; omega) fun m => z (List.mem_of_mem_drop m), padSplit, List.filter_append,
      List.filter_eq_self.2 fun x m => by simpa using fun e : x = zero o => z (e ▸ List.mem_of_mem_take m)]
    simp
theorem op_side (nc : NC o.H (zero o) D) {s l} (c : sideCalls o s ⊆ D) (z : zero o ∉ s) (h : Op o D DomainTagNumber.wt (LfP o D) (side o s) l) : l = s := by
  rw [← quads_all (n := (s.length + 3) / 4) (by omega) z]
  refine op_tree nc (fun _ _ ⟨_, m, e, _⟩ => ⟨_, _, m, by decide, e⟩) (fun x j => c (List.mem_append_right _ j)) (fun y m => ⟨side_ty c _ (List.mem_map_of_mem m), fun l ⟨q, k, e, u⟩ => ?_⟩) h
  rw [u, (nc.args (c (List.mem_append_left _ (List.mem_map_of_mem m))) k e).2]
theorem fm_congr {α β} {l : List α} {g h : α → List β} (e : ∀ x ∈ l, g x = h x) : l.flatMap g = l.flatMap h := by
  simp only [List.flatMap, List.map_congr_left e]
/-- an honest builder has the opening -/
theorem op_live {β t Lf} {g : β → W} {v : β → List W} : ∀ {d} {ys : List β}, ys.length ≤ 2^d → (rootIn o t d (ys.map g)).map (t, ·) ⊆ D → (∀ y ∈ ys, Lf (g y) (v y)) →
    Op o D t Lf (root o t d (ys.map g)) (ys.flatMap v)
  | 0, [], _, _, _ => .zero
  | 0, [y], _, _, h => by simpa [root] using Op.leaf (h y (by simp))
  | 0, _ :: _ :: _, n, _, _ => by simp at n
  | d+1, [], _, _, _ => .zero
  | d+1, y :: r, n, c, h => by
    simp only [rootIn, List.cons_append, List.map_cons, List.map_append, List.cons_subset, List.append_subset] at c
    rw [← List.map_cons, ← List.map_take, ← List.map_drop] at c
    have := Op.node c.1 (op_live (List.length_take_le ..) c.2.1 fun y m => h y (List.mem_of_mem_take m))
      (op_live (by rw [List.length_drop, Nat.pow_succ] at *; omega) c.2.2 fun y m => h y (List.mem_of_mem_drop m))
    rwa [← List.flatMap_append, List.take_append_drop, List.map_take, List.map_drop] at this
theorem side_live {s : List W} (c : sideCalls o s ⊆ D) (z : zero o ∉ s) : Op o D DomainTagNumber.wt (LfP o D) (side o s) s := by
  have := op_live (o := o) (Lf := LfP o D) (g := o.H DomainTagNumber.wc) (v := (·.filter (· ≠ zero o))) (ys := quads o s) (by rw [List.length_map]; exact tree_fits _)
    (fun x j => c (List.mem_append_right _ j)) fun y m => ⟨y, c (List.mem_append_left _ (List.mem_map_of_mem m)), rfl, rfl⟩
  rwa [quads, quads_all (by omega) z] at this
/-- the list digest that ties an opening to its reads -/
def dig (o : Ops W) (t : Nat) : List W → W | [] => zero o | g :: r => o.H t [g, dig o t r]
def digCalls (o : Ops W) (t : Nat) : List W → List (Call W) | [] => [] | g :: r => (t, [g, dig o t r]) :: digCalls o t r
end LedgerRules.ChainCircuits.TxidNoteTree
