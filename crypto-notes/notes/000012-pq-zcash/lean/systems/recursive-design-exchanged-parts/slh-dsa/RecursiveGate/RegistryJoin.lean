import RecursiveGate.Join
import GenericNodeText.LoggedCalls
import LedgerRules.RegistryWideBlocks
/-! The opening, and the join into the design's Tree for the hash-signer registry. -/
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.BackendDecider List
/-- the real calls that the blocks below cap hold -/
def Blk (cap : ℕ) (w : Asg) : Leaf.Calls := fun t l k p q a b => Leaf.RealLg t l k p q a b ∧ ∃ j < cap, let z := RowChecker.blk w j
  (z 167).getLsbD 56 = true ∧ (t, l, k, p, q) = (z 166, z 167 &&& 0xff000000ff, Leaf.d4 z 176, Leaf.d4 z 168, Leaf.d4 z 172)
theorem blk_bk {cap w} (h : ∀ j < cap, Leaf.BK Leaf.RealLg (RowChecker.blk w j)) : ∀ j < cap, Leaf.BK (Blk cap w) (RowChecker.blk w j) := fun j l => ⟨fun o => ((h j l).1 o).imp fun _ y => ⟨⟨y.1, j, l, o, rfl⟩, y.2⟩, (h j l).2⟩
variable (R : Rg) (c : CompiledCircuits.Cfg) (z : DerivationTables.Fs) (ct : ℕ → CarryBlocks.Ct) (G : CompiledCircuits.Cfg.Lg) (hd : ℕ → Asg → List K) (kd : ℕ → Asg → List Nm)
/-- closed tests: one registry on both sides -/
def Fit : Prop := R.k = z.k ∧ ∀ i ∈ R.ids, i ∈ ids ∧ R.C i = z.b i ∧ (R.sh i).isRight = wide i ∧ cap i + (R.s i).zb ≤ 2 ^ (R.s i).nb ∧ ¬ R.rg i = true
def rdH : Rd := ⟨Rows z.b z.d.xb, rdR z.d.xb ct, fun i w => WB realC (GenericNodeText.On (Blk (cap i) w)), fun i w => i = 1 ∨ i = 5 → Logs G w, fun i => pc (z.d.f i), hd, kd⟩
variable {R c z ct G hd kd} {key : LedgerRules.ChainCircuits.W4} (t : recWide c z ct key = true) (o : R.Ok) (f : Fit R z)
include o f in
theorem real {i x v} (a : i ∈ R.ids) (r : RowsW (R.s i) (R.kl i) (Gm (R.C i)) (1 :: x) v) : Real z.k z.b i v := by
  obtain ⟨-, e, u, l, -⟩ := f.2 i a; have g := hG (o.2.2 i a).2.2.1; rw [← f.1]
  refine ⟨r.1 0 (by omega), fun j m => ?_, ?_⟩
  · have b := r.2.1 j (by omega); unfold Rg.kl at b; rw [← u]; cases s : R.sh i <;> rw [s] at b <;> intro y n <;> replace b := b y n
    · simpa only [Sum.elim_inl, kr, ProductDecider.pm, n, Nat.reduceLT, and_self, ite_true] using b
    · simpa only [Sum.elim_inr, kw_all o.2.1 (q := 0) (by omega) n, kw_all o.2.1 (q := 1) (by omega) n, kw_all o.2.1 (q := 2) (by omega) n] using b
  have all : ∀ y, fmul (lcv v (Gm (R.C i) 0 y)) (lcv v (Gm (R.C i) 1 y)) = lcv v (Gm (R.C i) 2 y) ∧ lcv v (Gm (R.C i) 3 y) = T.zero ∧ dotv v ((range 8).map fun j => (Gm (R.C i) (16 + j) y, Gm (R.C i) (24 + j) y)) = lcv v (Gm (R.C i) 8 y) := fun y => by
    by_cases l : y < 2 ^ ((R.s i).nb + 2); exact r.2.2 y l
    simp only [g.2.1 _ y (not_lt.1 l), lcv]; exact ⟨iF_inj (by rw [iF_mul, iF_zero, mul_zero]), trivial, iF_inj (by simp [iF_dotv, lcv, iF_zero])⟩
  rw [← e]; simp only [glueC, Glue.Sat, forall_mem_map]; exact ⟨fun y _ => (all y).1, fun y _ => (all y).2.1, fun y _ => (all y).2.2⟩
theorem lk : ∀ {l : List _}, (rdH z ct G hd kd).Lk l → FrameRows.Links (l.map (ob c z.b z.d.f true))
  | [], _ => trivial
  | _ :: _, h => ⟨fun _ s m => have ⟨_, u, e⟩ := h.1 s m; ⟨_, mem_map_of_mem u, e⟩, lk h.2⟩
variable (nd : ∀ i ∈ R.ids, ∀ w, Rows z.b z.d.xb i w → R.Node (WB realC (GenericNodeText.On (Blk (cap i) w))) i (kd i w) (pc (z.d.f i)) w (hd i w))
include t o f nd
theorem reads : R.Reads (rdH z ct G hd kd) := have ⟨a, e⟩ := Bool.and_eq_true_iff.1 t; fun i m =>
  ⟨nd i m, fun _ _ r => have r := (congrFun₃ (congrFun (RowsX.no (f.2 i m).2.2.2.2) _) ..).mp r; ⟨(real o f m r).rows (parts a).2.1 (Bool.and_eq_true_iff.1 e).1, fun j l => (rdR_pub (by omega)).trans (r.1 j l)⟩⟩
/-- the join: a seal accepted on a log that is good where the tree goes gives the Tree that goodH takes, of named tables -/
theorem treeH {B X n v} (l : ¬ sig.Col B) (a : R.Acc B n) (i : n.id = 65) (x : R.Named B n v) (u : R.Gd (rdH z ct G hd kd) B X 65 v) : ∃ L, Tree c z ((65, v) :: L) G (uD n.d) ∧ ∀ y ∈ L, R.In (rdH z ct G hd kd) B X (65, v) y := by
  obtain ⟨s, L, k, y⟩ := Rg.joinL o (reads (G := G) t o f nd) l a x (X := X) (by rw [i]; exact u); rw [i] at s k y
  exact ⟨L, ⟨fun _ m => have y := (y _ m).2; ⟨⟨(f.2 _ y.1).1, y.2.1⟩, y.2.2.2.ex⟩, lk k, _, .head _, s.d ▸ rfl⟩, fun _ m => y _ (.tail _ m)⟩
#print axioms treeH
end RecursiveGate
