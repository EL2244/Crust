import Proofs.ProductTest
import Proofs.RomClosure
import LedgerSpec.IdealModel
/-! Tables on which nothing bad has happened: no pair, and no product test passes on unequal lists. -/
open Classical
namespace PrimeDesign
variable {α : Type} {c : Cfg}
abbrev Tb := List (Call × W)
def Tb.ins (tb : Tb) : List W := tb.flatMap (·.1.2)
def InTb0 (tb : Tb) (e : Ev) : Prop := ∃ u w, e = .call u ∧ (u, w) ∈ tb
def InTb (tb : Tb) (e : Ev) : Prop := ∀ u, e = .call u → ∃ w, (u, w) ∈ tb
section down
variable {E E' : Env} {C C' : Ev → Prop} {S : W → Prop} (hS : ∀ t l w, Hs E C t l w → S w → Hs E' C' t l w ∧ ∀ x ∈ l, S x)
include hS
theorem down_tree {t : Tag} {leaf : List α → Pg W} {s : Nat} (hl : ∀ l n, Ok E C (leaf l) n → S n → Ok E' C' (leaf l) n) :
    ∀ d l n, Ok E C (tree t leaf s d l) n → S n → Ok E' C' (tree t leaf s d l) n
  | 0, l, n, h1, h2 => hl l n h1 h2
  | d + 1, l, n, h1, h2 => by
    simp only [tree, ok_bind, ok_h] at h1 ⊢
    obtain ⟨a, ha, b, hb, h1⟩ := h1
    obtain ⟨h3, h4⟩ := hS _ _ _ h1 h2
    exact ⟨a, down_tree hl d _ _ ha (h4 _ (by simp)), b, down_tree hl d _ _ hb (h4 _ (by simp)), h3⟩
theorem down_chunks (d l n) (h1 : Ok E C (chunks c d l) n) (h2 : S n) : Ok E' C' (chunks c d l) n := by
  simp only [chunks, ok_bind, ok_need] at h1 ⊢
  obtain ⟨u, h0, h1⟩ := h1
  exact ⟨u, h0, down_tree hS (fun l n h1 h2 => ok_h.mpr (hS _ _ _ (ok_h.mp h1) h2).1) _ _ _ h1 h2⟩
theorem down_op : ∀ (o : Op) n, Ok E C (o.name c) n → S n → Ok E' C' (o.name c) n
  | .list k l, n, h1, h2 => by
    simp only [Op.name, ok_bind, ok_need, ok_h] at h1 ⊢
    obtain ⟨u, h0, r, hr, h1⟩ := h1
    obtain ⟨h3, h4⟩ := hS _ _ _ h1 h2
    exact ⟨u, h0, r, down_chunks hS _ _ _ hr (h4 _ (by simp)), h3⟩
  | .join a b, n, h1, h2 => by
    obtain ⟨x, hx, y, hy, h1⟩ := join_open.mp h1
    obtain ⟨h3, h4⟩ := hS _ _ _ h1 h2
    exact join_open.mpr ⟨x, down_op a _ hx (h4 _ (by simp)), y, down_op b _ hy (h4 _ (by simp)), h3⟩
  | .cells l, n, h1, h2 => by
    simp only [Op.name, ok_bind, ok_need] at h1 ⊢
    obtain ⟨u, h0, h1⟩ := h1
    exact ⟨u, h0, down_tree hS (fun l n => down_chunks hS _ _ _) _ _ _ h1 h2⟩
theorem down_keys : ∀ {P : List Part} {ks : List (List W)}, All2 (fun a b => Ok E C (Part.key c a) b) P ks → (∀ x ∈ ks.flatten, S x) →
    All2 (fun a b => Ok E' C' (Part.key c a) b) P ks
  | _, _, .nil, _ => .nil
  | .word _ :: _, _, .cons h1 h2, h3 => .cons (by simpa only [Part.key, ok_pure] using h1) (down_keys h2 fun x hx => h3 x (by simp only [List.flatten_cons, List.mem_append]; exact .inr hx))
  | .set n o :: _, _, .cons h1 h2, h3 => by
    refine .cons ?_ (down_keys h2 fun x hx => h3 x (by simp only [List.flatten_cons, List.mem_append]; exact .inr hx))
    simp only [Part.key, ok_bind, ok_need, ok_pure] at h1 ⊢
    obtain ⟨m, h1, u, rfl, rfl⟩ := h1
    exact ⟨m, down_op hS _ _ h1 (h3 _ (by simp)), u, rfl, rfl⟩
end down
theorem key_cases {E : Env} {C : Ev → Prop} {p : Part} {k : List W} (h1 : Ok E C (p.key c) k) :
    (∃ w, p = .word w ∧ k = [0, w]) ∨ ∃ n o, p = .set n o ∧ k = [1, n] ∧ Ok E C (o.name c) n := by
  cases p with
  | word w => exact .inl ⟨w, rfl, (ok_pure.mp h1).symm⟩
  | set n o =>
    simp only [Part.key, ok_bind, ok_need, ok_pure] at h1
    obtain ⟨m, h1, u, rfl, rfl⟩ := h1
    exact .inr ⟨_, _, rfl, rfl, h1⟩
theorem keys_len {E : Env} {C : Ev → Prop} : ∀ {P : List Part} {ks : List (List W)}, All2 (fun a b => Ok E C (Part.key c a) b) P ks → P.length ≤ ks.flatten.length
  | _, _, .nil => Nat.le_refl _
  | _, _, .cons h1 h2 => by
    have := keys_len h2
    rcases key_cases h1 with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> simp only [List.flatten_cons, List.length_append, List.length_cons] <;> omega
theorem keys_inj {E : Env} {C : Ev → Prop} (G : Good E C) (hc : c.Ok) : ∀ {P Q : List Part} {ks js : List (List W)},
    All2 (fun a b => Ok E C (Part.key c a) b) P ks → All2 (fun a b => Ok E C (Part.key c a) b) Q js → ks.flatten = js.flatten → P.map (·.mem) = Q.map (·.mem)
  | _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, .nil, .cons h1 _, e => by rcases key_cases h1 with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> cases e
  | _, _, _, _, .cons h1 _, .nil, e => by rcases key_cases h1 with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> cases e
  | _, _, _, _, .cons h1 h2, .cons h3 h4, e => by
    rcases key_cases h1 with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl, h5⟩ <;> rcases key_cases h3 with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl, h6⟩ <;>
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at e <;> obtain ⟨e1, rfl, e3⟩ := e
    · simp only [List.map_cons, keys_inj G hc h2 h4 e3]
    · exact absurd e1 (by decide)
    · exact absurd e1 (by decide)
    · rw [List.map_cons, List.map_cons, keys_inj G hc h2 h4 e3]; exact congrArg (· :: _) (op_inj G hc h5 h6)
theorem op_nz : ∀ o : Op, 0 ∉ o.mem
  | .list _ _ => fun h => (mem_nz.mp h).2 rfl
  | .cells _ => fun h => (mem_nz.mp h).2 rfl
  | .join a b => fun h => (List.mem_append.mp h).elim (op_nz a) (op_nz b)
theorem parts_nz (L : List Part) : 0 ∉ L.flatMap (·.mem) := fun h => by
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
  cases p with
  | word w => exact (mem_nz.mp h).2 rfl
  | set n o => exact op_nz o h
set_option allowUnsafeReducibility true in
attribute [irreducible] cnt
variable (c)
/-- The key k of a product test opens, in the table, on two unequal lists. -/
def KeyOpens (tb : Tb) (k l r : List W) : Prop := ∃ ctx L R ks, k = ctx :: num L.length :: ks.flatten ∧
  All2 (fun a b => Ok (lazy tb) (InTb0 tb) (Part.key c a) b) (L ++ R) ks ∧ l = L.flatMap (·.mem) ∧ r = R.flatMap (·.mem) ∧
  ¬ l.Perm r ∧ l.length ≤ 2 * c.room ∧ r.length ≤ 2 * c.room
def DeadA (l r : List W) (a : W) : Prop := 2 * c.room * 2 ^ 64 < cnt fun b => prod a b l = prod a b r
def Lucky (tb : Tb) (u : Call) (w : W) : Prop := ∃ k l r, KeyOpens c tb k l r ∧
  ((u = (.zeta, k) ∧ DeadA c l r w) ∨ ∃ a, u = (.z2, [a]) ∧ ((.zeta, k), a) ∈ tb ∧ ¬ DeadA c l r a ∧ prod a w l = prod a w r)
def Nice : Tb → Prop
  | [] => True
  | x :: tb => Nice tb ∧ tb.lookup x.1 = none ∧ x.2 ∉ 0 :: (tb.map (·.2) ++ (x.1.2 ++ Tb.ins tb)) ∧ ¬ Lucky c tb x.1 x.2
variable {c}
theorem look_mem : ∀ {tb : Tb} {u w}, tb.lookup u = some w → (u, w) ∈ tb
  | [], _, _, h => by cases h
  | (v, x) :: tb, u, w, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (look_mem h)
theorem Nice.look : ∀ {tb : Tb} {u w}, Nice c tb → (u, w) ∈ tb → tb.lookup u = some w
  | (v, x) :: tb, u, w, N, h => by
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have := Nice.look N.1 h
      split
      · rename_i e; rw [eq_of_beq e] at this; cases this.symm.trans N.2.1
      · exact this
theorem Nice.val {tb : Tb} {u w} (N : Nice c tb) (h : (u, w) ∈ tb) : (lazy tb).H u = w := by simp [lazy, N.look h]
theorem Nice.tail : ∀ {n tb : Tb}, Nice c (n ++ tb) → Nice c tb
  | [], _, N => N
  | _ :: _, _, N => Nice.tail N.1
theorem Nice.inj {tb : Tb} {u v : Call} {w : W} (N : Nice c tb) (h1 : (u, w) ∈ tb) (h2 : (v, w) ∈ tb) : u = v ∧ w ≠ 0 := by
  induction tb with
  | nil => cases h1
  | cons x tb ih =>
    have n0 : x.2 ≠ 0 := fun e => N.2.2.1 (e ▸ List.mem_cons_self)
    have n1 : ∀ y ∈ tb, y.2 ≠ x.2 := fun y hy e => N.2.2.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, e⟩)))
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · exact ⟨congrArg (·.1) (e1.trans e2.symm), fun e => n0 (e1 ▸ e)⟩
    · exact absurd (congrArg (·.2) e1) (n1 _ h2)
    · exact absurd (congrArg (·.2) e2) (n1 _ h1)
    · exact ih N.1 h1 h2
theorem Nice.good {tb : Tb} (N : Nice c tb) : Good (lazy tb) (InTb0 tb) where
  inj := by
    rintro x y ⟨_, w, ⟨⟩, h1⟩ ⟨_, v, ⟨⟩, h2⟩ e
    rw [N.val h1, N.val h2] at e; subst e; exact (N.inj h1 h2).1
  perm := by rintro l r ⟨_, _, ⟨⟩, _⟩
  nz := by rintro x ⟨_, w, ⟨⟩, h1⟩; rw [N.val h1]; exact (N.inj h1 h1).2
/-- An answer that is an input of x, or of a call before x, was drawn before x. -/
theorem Nice.early {x : Call × W} {tb : Tb} {u w} (hw : w ∈ x.1.2 ++ Tb.ins tb) : ∀ {n : Tb}, Nice c (n ++ x :: tb) → (u, w) ∈ n ++ x :: tb → (u, w) ∈ tb
  | [], N, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact absurd (List.mem_cons_of_mem _ (List.mem_append_right _ hw)) N.2.2.1
    · exact h
  | y :: n, N, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine absurd (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ ?_))) N.2.2.1
      simp only [Tb.ins, List.append_eq, List.flatMap_append, List.flatMap_cons, List.mem_append] at hw ⊢
      exact .inr hw
    · exact Nice.early hw N.1 h
theorem Nice.hs {tb : Tb} (N : Nice c tb) {t l w} (h1 : Hs (lazy tb) (InTb tb) t l w) : ((t, l), w) ∈ tb := by
  obtain ⟨v, hv⟩ := h1.1 _ rfl
  rw [← h1.2, N.val hv]; exact hv
theorem Nice.same {tb : Tb} (N : Nice c tb) {ctx L R} (h1 : Ok (lazy tb) (InTb tb) (same c ctx L R) ()) : (L.flatMap (·.mem)).Perm (R.flatMap (·.mem)) := by
  simp only [PrimeDesign.same, ok_ite, ok_bind, ok_need, ok_h, ok_say, ok_mapM] at h1
  obtain ⟨_, _, _, h1⟩ | ⟨_, ks, hk, a, ha, b, hb, _, ⟨l1, l2, e⟩, _⟩ := h1
  · exact h1
  refine byContradiction fun np => ?_
  have op : ∀ n x t, tb = n ++ x :: t → (∀ y ∈ ks.flatten, y ∈ x.1.2 ++ Tb.ins t) →
      KeyOpens c t (ctx :: num L.length :: ks.flatten) (L.flatMap (·.mem)) (R.flatMap (·.mem)) ∧ ¬ Lucky c t x.1 x.2 := by
    rintro n x t rfl hs
    refine ⟨⟨ctx, L, R, ks, rfl, down_keys (S := (· ∈ x.1.2 ++ Tb.ins t)) (fun s l y h2 h3 => ?_) hk hs, rfl, rfl, np, l1, l2⟩, N.tail.2.2.2⟩
    have := Nice.early h3 N (N.hs h2)
    exact ⟨⟨⟨_, _, rfl, this⟩, N.tail.1.val this⟩, fun x hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, this, hx⟩)⟩
  obtain ⟨n0, t0, e0⟩ := List.append_of_mem (N.hs ha)
  obtain ⟨n1, t1, e1⟩ := List.append_of_mem (N.hs hb)
  have m := Nice.early (x := ((.z2, [a]), b)) (tb := t1) (n := n1) (List.mem_append_left _ List.mem_cons_self) (e1 ▸ N) (e1 ▸ N.hs ha)
  obtain ⟨o0, u0⟩ := op _ _ _ e0 fun y hy => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
  obtain ⟨o1, u1⟩ := op _ _ _ e1 fun y hy => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)⟩)
  exact u1 ⟨_, _, _, o1, .inr ⟨a, rfl, m, fun d => u0 ⟨_, _, _, o0, .inl ⟨rfl, d⟩⟩, e⟩⟩
theorem KeyOpens.uniq {tb : Tb} (N : Nice c tb) (hc : c.Ok) {k l r l' r'} (hk : k.length < 2 ^ 256) (h1 : KeyOpens c tb k l r) (h2 : KeyOpens c tb k l' r') :
    l = l' ∧ r = r' := by
  obtain ⟨x, L, R, ks, rfl, a1, rfl, rfl, _⟩ := h1
  obtain ⟨x', L', R', ks', e, a2, rfl, rfl, _⟩ := h2
  simp only [List.cons.injEq] at e
  have b1 := keys_len a1; have b2 := keys_len a2
  rw [← e.2.2] at b2
  simp only [List.length_append, List.length_cons] at b1 b2 hk
  have e2 := num_inj (by omega) (by omega) e.2.1
  have := keys_inj N.good hc a1 a2 e.2.2
  rw [List.map_append, List.map_append] at this
  have := List.append_inj this (by simpa using e2)
  simp only [List.flatMap, this.1, this.2, and_self]
end PrimeDesign
