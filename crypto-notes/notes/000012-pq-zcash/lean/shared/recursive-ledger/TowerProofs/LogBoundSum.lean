import TowerProofs.RankedMergeTower
/-! What a log must hold; pool nodes; the sum of the bounds. -/
set_option maxRecDepth 20000
set_option exponentiation.threshold 300
open Classical
namespace TowerProofs.SliceQuantum.TU
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt TL LedgerRules.Chain
open Rgs (dK0)
variable (t : TU)
/-- the oracle calls of a client: those that it holds, and under a wrap the digest of the child's statement -/
def Need (m : t.Mu) (g : Rows.In × Rows.Out) : Prop := t.Gs m.1 m.2.1 g ∨ t.top m.1 ∧ g ∈ (digP (ctr (t.rk (t.ch m.1)) 6 0) 1 (ivD 2) (fl (two m.2.2))).calls Rows.E
variable {t}
theorem runs_own {I O α} {E : I → O} {p : OP I O α} {a} (r : p.Runs (fun g => g.2 = E g.1) a) : p.Runs (fun g => g ∈ p.calls E ∧ g.2 = E g.1) a := by
  induction r with
  | ret => exact .ret
  | @ask x y _ _ e _ i => obtain rfl : y = E x := e; exact .ask ⟨.head _, rfl⟩ (i.mono fun _ z => ⟨.tail _ z.1, z.2⟩)
variable (h : t.Ok)
include h
/-- Held asks for finitely many true calls, all of the child's rank (a log with these alone is not good: Down needs the tables) -/
theorem held_of {D V} (k : ∀ m ∈ V, ∀ g, t.Need m g → RealB g → g.1.ct.d = LF → rkOf g.1.ct = t.rk (t.ch m.1) → prim t.π (· ∈ D) g) : t.Held D V := fun m u ⟨b, g, p, r, s, e⟩ => by
  refine (mid_low h (B := fun g => t.Need m g ∧ RealB g) (fun g x y z => k m u g z.1 z.2 x y) ⟨b, fun y z => ?_, p, r, s, ?_⟩).2
  · have := (ite_self _).mp (g y z); unfold mix; split; exacts [⟨.inl z, this⟩, this]
  · split_ifs at e ⊢ with q; swap; exact e
    refine ⟨e.1, ?_, e.2.2⟩
    have := e.2.1; rw [show ((fl (two m.2.2)).length + 7) / 8 = 1 by simp [fl_len, two], show (two m.2.2).length = 2 from rfl] at this ⊢
    exact (runs_own this).mono fun g z => ⟨.inr ⟨q, z.1⟩, z.2⟩
/-- Admission is sound: nodes of level j that pass the pool's check (stepN bounds KnowN) -/
theorem pool {D} (k : t.KnowN D) (j) (U : List (Fin (t.n + 1) × Q × Q)) : ∃ V : List t.Mu, (V.length ≤ U.length ∧ ∀ m ∈ V, t.DecN D m) ∧ t.After j V fun V0 A => Floor h V0 fun W =>
    ∀ y ∈ U, t.node y.1 → t.lvl y.1 = j → t.PassN y.1 (prim t.π (· ∈ D)) (two y.2) → t.Tree (t.Cs A) (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) j y.2 := by
  obtain ⟨V, a, b, c⟩ := TShort.pool (A := fun y : Fin (t.n + 1) × Q × Q => (t.node y.1 ∧ t.lvl y.1 = j) ∧ t.PassN y.1 (prim t.π (· ∈ D)) (two y.2))
    (P := fun m => t.DecN D m ∧ t.Mid RealB m ∧ t.node m.1 ∧ t.lvl m.1 = j) (R := fun y l => ∃ m ∈ l, m.2.2 = y.2) (fun _ => 1)
    (fun y a => have ⟨W, u, v⟩ := k.2 _ _ a.1.1 a.2; ⟨[(_, W, _)], le_rfl, List.forall_mem_singleton.2 ⟨u, v, a.1⟩, fun _ s => ⟨_, s (.head _), rfl⟩⟩) U
  exact ⟨V, ⟨by simpa using a, fun m u => (b m u).1⟩, (glue h j V fun m u => (b m u).2).mono fun V0 A i => (floor h V0).mono fun W f y u n l p =>
    have ⟨m, v, e⟩ := c _ (List.Subset.refl _) y u ⟨⟨n, l⟩, p⟩; f _ _ _ (e ▸ i m v)⟩
omit h
/-- The sum of the classical bounds, with Q calls at each step: n steps on BLAKE3's cipher, g under G, two leaf lanes, c children (rounds 2^-140) with the collisions of TurboSHAKE128, collisions and preimages of 0 of BLAKE3; collisions at their generic value; no signature term -/
noncomputable def tot (n g c Q : ℝ) : ℝ := n * NF.b1 (1 / 2 ^ 132) (5 / 6) Q + g * (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) + 2 * NF.b1 (1 / 2 ^ 132) (1 / 2) Q +
  c * (BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) + Q ^ 2 / 2 ^ 257) + (Q ^ 2 / 2 ^ 257 + Q / 2 ^ 256)
theorem bits : tot 6 0 1 (0.333 * 2 ^ 128) < 1 ∧ 1 < tot 6 0 1 (0.334 * 2 ^ 128) ∧ tot 6 0 0 (0.355 * 2 ^ 128) < 1 ∧ tot 5 1 1 (0.34 * 2 ^ 128) < 1 ∧ tot 6 0 1 (15.9 * 2 ^ 105) < 1 / 2 ^ 20 ∧
    tot 1 1 1 (0.479 * 2 ^ 128) < 1 ∧ tot 1 1 1 (15.9 * 2 ^ 106) < 1 / 2 ^ 20 := by
  simp only [tot, NF.b1, BlakeCipher.ρ]; norm_num
#print axioms held_of
#print axioms pool
#print axioms bits
end TowerProofs.SliceQuantum.TU
