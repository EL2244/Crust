import SlhRegistry.NaturalRelations
import RecursiveNode.PlainLeafRows
import RecursiveNode.PinnedKinds
import LedgerRules.NodeStampCheck
/-! The frame of the leaf sl, and the walk down a linked list in which fw, sl (ids 13, 14) carry no step. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits List
attribute [local irreducible] LedgerRules.ChainCircuits.ByteBridge.cmp realC
theorem fV_cmp (t l e k p q) (a : l + 2 ^ 32 * e < 2 ^ 64) : decW (fV realC t l e k p q) = LedgerRules.ChainCircuits.ByteBridge.cmp (.ofNat t) (LedgerRules.ChainCircuits.ByteBridge.lf l e) (decW k) (decW p) (decW q) := by
  rw [← LedgerRules.RecursiveRows.fB_eq]; rfl
open LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness
variable {Lg : Calls} (I : Inst) (P : LedgerRules.ChainCircuits.Par) (Hs : Hist) (d : Nat) {x : Ob}
abbrev nr (k : K) : Prop := k ∉ [13#64, 14#64]
abbrev tt (_ _ : W4) : Bool := true
abbrev ff (_ _ : W4) : Bool := false
section
variable (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi))
include hL
theorem pl_rows {T fd ka} (s : SatT Lg T x) (k : CompiledCircuits.check T x.1.cap (plS x.1.g.id ka) fd x.1.p x.1.L = true) :
    d4 x.2 169 = kx (fV realC) 0 10 (x.σ 0) ka ∧ x.2 173 = x.1.g.id ∧ x.1.F.map x.2 = (d4 (x.σ 0) 6).l := by
  obtain ⟨z, u, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2
  refine ⟨?_, (u 4 _ rfl).trans ((xr_v ..).1 (z _ (.head _))), q.symm⟩
  rw [show x.σ 0 = fun i => (x.1.L.env x.2 realC fun _ _ => []).v (0 + i) from rfl]
  generalize hρ : x.1.L.env x.2 realC _ = ρ at u
  rw [show realC = ρ.c by rw [← hρ]; rfl, ← kx_v]; exact D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl)
end
/-- App2, asking only for the children that carry a step -/
def AppStep (x : Ob) (r : List (StStep W4)) : Prop := ∀ us, RecursiveSoundness.valid I.o P Hs tt d 1 ff ff us → (x.1.pub → ∀ o ∈ x.1.g.ks, nr (x.σ o 0) → decW (d4 (x.σ o) 6) ∈ us.map (·.root I.o)) →
  RecursiveSoundness.valid I.o P Hs tt d 1 ff ff (r ++ us) ∧ decW (d4 (x.σ 0) 300) ∈ (r ++ us).map (·.root I.o)
def GoodLeaf (ka : Dg) (y : O2) : Prop := y.1.1.g.ka = ka ∧ (Frm y.1 y.2.1 ∧ AppStep I P Hs d y.1 y.2.2 ∨ ¬ nr (y.1.2 173) ∧ y.2.2 = [])
variable {I P Hs d} {ka : Dg}
theorem App2.toStep {r} (a : App2 I P Hs tt ff ff d 1 x r) (n : x.1.pub → ∀ o ∈ x.1.g.ks, nr (x.σ o 0)) : AppStep I P Hs d x r := fun us v k => a us v fun b o m => k b o m (n b o m)
theorem oneStep {s : StStep W4} (e : decW (d4 (x.σ 0) 300) = s.root I.o) (h : ∀ kn, (x.1.pub → ∀ o ∈ x.1.g.ks, nr (x.σ o 0) → decW (d4 (x.σ o) 6) ∈ kn) → s.ok I.o P Hs tt d 1 ff ff kn) : AppStep I P Hs d x [s] :=
  fun _ v k => ⟨Bool.and_eq_true_iff.2 ⟨h _ k, v⟩, e ▸ .head _⟩
theorem Link.slot {n l o} (f : Frm x n) (j : Link x l) (m : o ∈ x.1.g.ks) : ∃ y ∈ l, kx (fV realC) 0 (ln n o) (x.σ o) x.1.g.ka = d4 y.2 169 ∧ x.σ o 0 = y.2 173 := by
  rw [Link, f.2.2] at j
  obtain ⟨y, u, e⟩ := j _ (ten_mem _ m)
  simp only [D.l, List.cons_append, List.nil_append, List.cons.injEq] at e
  exact ⟨y, u, D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1, e.2.2.2.2.1⟩
theorem downTop {hs : List (Nat × (Nat → K))} (inj : ∀ a ∈ hs, ∀ b ∈ hs, kx (fV realC) 0 a.1 a.2 ka = kx (fV realC) 0 b.1 b.2 ka → d4 a.2 6 = d4 b.2 6) :
    ∀ l : List O2, (∀ y ∈ l, GoodLeaf I P Hs d ka y ∧ ¬ y.1.Hit) → Links (l.map (·.1)) → heads2 l ⊆ hs → RecursiveSoundness.valid I.o P Hs tt d 1 ff ff (l.flatMap (·.2.2)) ∧
    ∀ a ∈ hs, ∀ y ∈ l.map (·.1), kx (fV realC) 0 a.1 a.2 ka = d4 y.2 169 → nr (y.2 173) → decW (d4 a.2 6) ∈ (l.flatMap (·.2.2)).map (·.root I.o)
  | [], _, _, _ => ⟨rfl, fun _ _ _ => nofun⟩
  | x :: l, g, k, h => by
    have h := List.append_subset.1 h; have ih := downTop inj l (List.forall_mem_cons.1 g).2 k.2 h.2
    obtain ⟨⟨rfl, ⟨f, a⟩ | ⟨i, e⟩⟩, t⟩ := g x (.head _)
    · have a := a _ ih.1 fun b o m n => let ⟨y, u, e⟩ := (k.1 b).slot f m; ih.2 _ (h.1 (.tail _ (List.mem_map_of_mem m))) y u e.1 (e.2 ▸ n)
      refine ⟨a.1, fun b m => List.forall_mem_cons.2 ⟨fun e _ => ?_, fun y u e n => List.map_subset _ (List.subset_append_right ..) (ih.2 b m y u e n)⟩⟩
      rw [inj b m _ (h.1 (.head _)) (e.trans f.1), f.2.1.resolve_right t]; exact a.2
    · rw [flatMap_cons, e]; exact ⟨ih.1, fun b m => List.forall_mem_cons.2 ⟨fun _ n => (i n).elim, ih.2 b m⟩⟩
#print axioms downTop
end CompiledCircuits.FrameRows
