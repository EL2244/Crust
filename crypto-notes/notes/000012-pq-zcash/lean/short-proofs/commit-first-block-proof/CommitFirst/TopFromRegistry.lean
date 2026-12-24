import CommitFirst.ChainHeadTree
import RecursiveGate.Ends
/-! The part of topF that reads the registry follows from recAll. What is left reads only the layout and the block circuit. -/
set_option autoImplicit false
namespace CommitFirst
open TowerProofs TowerField LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier DerivationTables
/-- The test of a record against the registry's row, which is part of rootB, gives g.top. -/
theorem top_of_topB {g : Gt} {r : Rgy} {i j : ℕ} (f : topB g.key g.S r i j = true) : g.top r i = true := by
  simp only [topB, Bool.and_eq_true, decide_eq_true_eq, Array.any_eq_true', Bool.not_eq_true'] at f
  obtain ⟨⟨⟨s, m, e⟩, n⟩, a, c, d, u, -⟩ := f
  exact decide_eq_true ⟨ids_mem.2 ⟨s, m, e⟩, n, a, c, d, u⟩
variable [S : Shp] {c : CompiledCircuits.Cfg} {z : Fs} {ct a} {key : LedgerRules.ChainCircuits.W4}
attribute [local irreducible] Gt.ok fitF recWide in
/-- With recAll, topF needs fitF on the block circuit at its rank, and room for the calls in that file; n is any length of block proofs. -/
theorem topF_of_recAll {m : Img} {ht : LayoutChecks.Hint} (n : ℕ) (t : recAll c z ct a key = true)
    (f : fitF (LayoutChecks.cnOf m.l) 4 m.b (z.b 65) 65 (rk 65) ht = true) (w : cap 65 ≤ CompiledCircuits.wd (z.b 65) 2) :
    topF (gtH c z ct a key) { rgy key z.k (reg z.b) 65 11 with blk := n } m.s.lane m ht = true := by
  simp only [recAll, rootB, Bool.and_eq_true] at t
  obtain ⟨⟨⟨-, fit⟩, ok⟩, ⟨⟨⟨b, -⟩, -⟩, -⟩, -⟩ := t
  have u : (65 : ℕ) ∈ ids := by decide
  have u' : sp z.b 65 ∈ (gtH c z ct a key).S := List.mem_toArray.2 (List.mem_map_of_mem u)
  have e : spec (gtH c z ct a key).S 65 = sp z.b 65 := spec_mem (regOk_sp (okB_sp (okR_b (Gt.sp ok).1)).1).2.2.2 u'
  have C : (gtH c z ct a key).R.C 65 = z.b 65 := (okB_id (okR_b (Gt.sp ok).1) u').1.1
  have q := (of_decide_eq_true (List.all_eq_true.1 fit _ u)).2
  have k : (rgy key z.k (reg z.b) 65 11).rk + 2 = rk 65 := by
    simp only [topB, Bool.and_eq_true, decide_eq_true_eq] at b
    exact b.2.2.2.2.2.2.trans (congrArg (·.r1) e)
  have p : (gtH c z ct a key).top { rgy key z.k (reg z.b) 65 11 with blk := n } 65 = true :=
    (top_of_topB (g := gtH c z ct a key) b :)
  have r : (gtH c z ct a key).cap 65 = cap 65 := by rw [Gt.cap, e]; exact q
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨p, ?_⟩, decide_eq_true ⟨?_, rfl⟩⟩
  · show fitF _ 4 _ ((gtH c z ct a key).R.C 65) 65 ((rgy key z.k (reg z.b) 65 11).rk + 2) ht = true
    rw [C, k]; exact f
  · show (gtH c z ct a key).cap 65 ≤ CompiledCircuits.wd ((gtH c z ct a key).R.C 65) 2
    rw [C, r]; exact w
/-- The rank and the room of the block circuit in the 81 kB variant. -/
theorem block_numbers : shpBuilt.rk 65 = 3 ∧ shpBuilt.cap 65 = 1984 := by decide
end CommitFirst
#print axioms CommitFirst.top_of_topB
#print axioms CommitFirst.topF_of_recAll
#print axioms CommitFirst.block_numbers
