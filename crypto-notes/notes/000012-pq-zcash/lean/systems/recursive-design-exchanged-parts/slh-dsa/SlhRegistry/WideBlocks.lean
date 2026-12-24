import SlhRegistry.ClosedTest
import SlhRegistry.KeyRows
/-! THE TEST with the wide blocks: from rows under the key to Tree. -/
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open LedgerRules.ChainCircuits LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg Lg)
variable (c : CompiledCircuits.Cfg) (z : Fs) (ct : ℕ → CarryBlocks.Ct)
/-- the reading keeps the frame's port columns -/
def kept (i : ℕ) : Bool := (pc (z.d.f i)).all fun x => x % 256 ≠ 167 ∧ (x % 256 < 188 ∨ 193 ≤ x % 256) ∧ (z.d.xb i (x / 256) = true → (x % 256 < 180 ∨ 184 ≤ x % 256) ∧ x % 256 < 240)
def recWide (key : W4) : Bool := recOk c z key && (blkW z.k z.b z.d.xb ct && [16, 17, 18].all (kept z))
def rdL (l : List (ℕ × Asg)) : List (ℕ × Asg) := l.map fun x => (x.1, rdR z.d.xb ct x.1 x.2)
/-- Tree on the committed tables themselves -/
def TreeR (l : List (ℕ × Asg)) (G : Lg) (y : Dg) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Real z.k z.b x.1 x.2) ∧ (x.1 = 1 ∨ x.1 = 5 → Logs G x.2)) ∧ Links (l.map (ob c z.b z.d.f true)) ∧ ∃ w, (65, w) ∈ l ∧ y = d4 w 169
variable {c z ct}
theorem links_rd (h : [16, 17, 18].all (kept z) = true) (g : (pc (z.d.f 14)).length = 4) : ∀ {l}, Links (map (ob c z.b z.d.f true) l) → Links ((rdL z ct l).map (ob c z.b z.d.f true))
  | [], _ => trivial
  | ⟨i, w⟩ :: l, k => ⟨fun _ s m => by
    by_cases q : i = 14
    · subst q; exact nomatch (congrArg (fun u => s ∈ FrameRows.ten u) (drop_of_length_le (by rw [length_map]; exact g.le))).mp m
    have e : (pc (z.d.f i)).map (rdR z.d.xb ct i w) = (pc (z.d.f i)).map w := map_congr_left fun x u => by
      unfold rdR; rw [if_neg q]; split; swap; rfl
      next n => exact CarryBlocks.rdW_same (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 h i (by simp only [wide, decide_eq_true_eq] at n; simp only [mem_cons, not_mem_nil]; omega)) x u))
    obtain ⟨_, u, rfl⟩ := k.1 rfl s ((congrArg (fun u => s ∈ FrameRows.ten (drop 4 u)) e).mp m); obtain ⟨y, v, rfl⟩ := mem_map.1 u
    exact ⟨_, mem_map_of_mem (mem_map_of_mem v), by simp (disch := omega) only [ob, d4, rdR_pub]⟩, links_rd h g k.2⟩
attribute [local irreducible] CompiledCircuits.check shOk txOk tabL index outS SlhRows.wf in
theorem TreeR.tree {key l G y} (t : recWide c z ct key = true) (r : TreeR c z l G y) : recOk c z key = true ∧ Tree c z (rdL z ct l) G y :=
  have ⟨a, e⟩ := Bool.and_eq_true_iff.1 t; have ⟨o, e⟩ := Bool.and_eq_true_iff.1 e
  ⟨a, forall_mem_map.2 fun ⟨_, _⟩ m => have u := r.1 _ m; ⟨⟨u.1.1, u.1.2.rows (parts a).2.1 o⟩, fun q => by rcases q with rfl | rfl; exacts [u.2 (.inl rfl), u.2 (.inr rfl)]⟩, links_rd e (congrArg length (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (show slOk c z.b z.d = true from (Bool.and_eq_true_iff.1 ((parts a).2.2 14 (by decide))).2)).1).2)) r.2.1,
    r.2.2.imp fun _ u => ⟨mem_map.2 ⟨_, u.1, rfl⟩, u.2⟩⟩
#print axioms TreeR.tree
end CompiledCircuits.SlhRegistry
