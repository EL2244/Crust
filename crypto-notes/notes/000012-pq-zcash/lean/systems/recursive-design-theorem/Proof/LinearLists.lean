import Proof.RunInterface
/-! The linear lists hold the model's calls (levs_ok, ancs_ok, usedOk). -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.RecursiveRows CompiledCircuits CompiledCircuits.Cfg List
theorem pairs_take (y : W4) : ∀ (X : List W4) i, i < X.length → i / 2 < (LedgerRules.AppendTrees.pairs .z X).length ∧
    LedgerRules.AppendTrees.pairs .z (X.take i ++ [y]) = (LedgerRules.AppendTrees.pairs .z X).take (i / 2) ++ [if i % 2 = 1 then (X.getD (i - 1) .z, y) else (y, .z)]
  | [_], 0, _ | _ :: _ :: _, 0, _ | _ :: _ :: _, 1, _ => by simp [LedgerRules.AppendTrees.pairs]
  | a :: b :: r, i + 2, h => by
    have := pairs_take y r i (by simpa using h); rw [show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega]
    refine ⟨Nat.succ_lt_succ this.1, (congrArg ((a, b) :: ·) this.2).trans ?_⟩; cases i <;> rfl
def Lev.In (s : Lev) (l : List W4) : Prop := l = [] ∨ ∃ y ∈ s.2, y.2 < s.1.length ∧ l = s.1.take y.2 ++ [y.1]
theorem in0 {l X : List W4} (h : l <+: X) : Lev.In (X, X.zipIdx) l := by
  obtain ⟨t, rfl⟩ := h; obtain rfl | ⟨l, y, rfl⟩ := eq_nil_or_concat' l; exact .inl rfl
  exact .inr ⟨(y, l.length), by simp [mem_zipIdx_iff_getElem?], by simp, by simp⟩
variable {c : Cfg} {t : ℕ}
theorem zero_z : zero (opsR c) = .z := (by decide : W4.ofNat 0 = .z)
theorem levs_ok : ∀ d {s : Lev} {l}, s.In l → let y := levs c t d s; rootCalls (opsR c) t d l ⊆ y.1 ∧ LedgerRules.AppendTrees.root (LedgerRules.ChainCircuits.nd (opsR c) t) .z d l ∈ .z :: y.2.1.take 1 ++ y.2.2.map (·.1)
  | 0, ⟨X, e⟩, _, h => ⟨nil_subset _, by
    obtain rfl | ⟨⟨y, _ | i⟩, m, u, rfl⟩ := h; exact .head _; exact mem_append_right _ (mem_map_of_mem m)
    cases X; cases u; exact .tail _ (.head _)⟩
  | d + 1, s, l, h => by
    have : LedgerRules.AppendTrees.pairs .z l ⊆ s.prs ∧ (s.up c t).In (LedgerRules.AppendTrees.up (LedgerRules.ChainCircuits.nd (opsR c) t) .z l) := by
      obtain rfl | ⟨y, m, u, rfl⟩ := h; exact ⟨nil_subset _, .inl rfl⟩
      have p := pairs_take y.1 _ _ u; have q : (if y.2 % 2 = 1 then (s.1.getD (y.2 - 1) .z, y.1) else (y.1, .z), y.2 / 2) ∈ s.ends := mem_map.2 ⟨y, m, by simp⟩
      rw [up_pairs, p.2]
      exact ⟨append_subset.2 ⟨fun _ m => mem_append_left _ (mem_of_mem_take m), cons_subset.2 ⟨mem_append_right _ (mem_map_of_mem q), nil_subset _⟩⟩,
        .inr ⟨_, mem_map_of_mem q, by simpa [Lev.up, up_pairs] using p.1, by simp [Lev.up, up_pairs]⟩⟩
    have i := levs_ok d this.2; rw [LedgerRules.AppendTrees.root_up, rootCalls, zero_z] at *
    exact ⟨fun _ m => by rw [LedgerRules.AppendTrees.tcalls, LedgerRules.ChainCircuits.tag, map_append] at m; exact mem_append.2 ((mem_append.1 m).imp (map_subset _ this.1 ·) (i.1 ·)), i.2⟩
theorem edge_sub {f} {z : W4} : ∀ d l, edge f z d l ⊆ LedgerRules.AppendTrees.tcalls f z d l
  | 0, _ => nil_subset _
  | d + 1, _ => fun _ m => mem_append.2 ((mem_append.1 m).imp (mem_of_getLast? <| Option.mem_toList.1 ·) (edge_sub d _ ·))
attribute [local irreducible] levs Par.x in
theorem ancs_ok (as) : ancsC (opsR c) (dial c).P as ⊆ ancs c as := forall_mem_flatMap.2 fun a m => by
  have k := fun y (u : y ∈ as) q v => mem_append_right (as.map fun a => LedgerRules.ChainCircuits.ancC (opsR c) (.ofNat ((dial c).P.x a.n)) a.rt a.hr a.sp) (mem_flatMap.2 ⟨_, mem_eraseDups.2 (mem_map_of_mem (f := ((dial c).P.x ·.n)) u), (v : q ∈ ancX c as _)⟩)
  have p := levs_ok (c := c) (t := DomainTagNumber.sp) (c.lgE + 1) (in0 (((take_prefix a.n as).filter fun y => (dial c).P.x y.n = (dial c).P.x a.n).map (·.word (opsR c) (dial c).P)))
  refine forall_mem_cons.2 ⟨mem_append_left _ (mem_map_of_mem m), forall_mem_cons.2 ⟨k a m _ (mem_append_right _ (mem_map.2 ⟨_, p.2, by rw [root_eq _ _ _ (spOf ..), zero_z]; rfl⟩)), forall_mem_append.2 ⟨fun q v => ?_, fun q v => k a m _ (mem_append_left _ (p.1 v))⟩⟩⟩
  unfold oldOf at v; by_cases e : (as.filter fun y => (dial c).P.x y.n + 1 = (dial c).P.x a.n) = []
  · rw [e, map_nil, rootCalls, tcalls_nil] at v; cases v
  · obtain ⟨y, u⟩ := exists_mem_of_ne_nil _ e; replace u := mem_filter.1 u; rw [← of_decide_eq_true u.2] at v; simp only [Nat.add_right_cancel_iff] at v; exact k y u.1 _ (mem_append_left _ ((levs_ok _ (in0 prefix_rfl)).1 v))
attribute [local irreducible] levs ancs ancsC in
theorem usedOk : UsedOk := fun c κ h bs s _ => by
  have f : ∀ n (g : ℕ → List W4), (fun w => ((Array.range n).map g)[w]?.getD (g w)) = g := fun n g => funext fun w => by by_cases w < n <;> simp [*]
  simp only [clr, msgs, f, clear1, clear, treesC, flatMap_eq_nil_iff.2, implies_true, eraseDups_nil, append_nil, Nat.add_sub_cancel]
  have a : ∀ {a b c d : List (LedgerRules.Safe.Call W4)}, a ⊆ c → b ⊆ d → a ++ b ⊆ c ++ d := fun h k _ m => mem_append.2 ((mem_append.1 m).imp (h ·) (k ·))
  have r := @Subset.refl (LedgerRules.Safe.Call W4)
  refine a (a (a (r _) (a (a (a (ancs_ok _) (a (r _) (forall_mem_flatMap.2 fun n _ q v => (levs_ok _ (in0 (take_prefix n _))).1 ?_))) (r _)) (r _))) (r _)) (r _)
  rw [funext (root_eq _ _ _)]; exact map_subset _ (edge_sub _ _) v
end ReadStatement
