import Vrf.Hash.ChainTree.Proof.Bytes
import Common.Hops.Witness.Attackers
/-! # Witnesses, a broken verifier, and pins -/
noncomputable section
namespace Vrf.Hash.ChainTree.Witness
open Classical Common Quantum Vrf.Core
variable {X : Type}
/-- The points as inputs of SHA-256. -/
def asBytes (a b : ℕ) : Point (Str a) (Str b) Bytes ↪ Bytes := ⟨Point.bytes, fun x y => (separated a b x y).1⟩
def two : Shape := ⟨1, 1, by decide, by decide⟩
def at' (c : Fin 2) : two.Pos := (c, (0 : Fin 1))
abbrev e := asBytes 32 32
/-- Names two proofs with no call. -/
def pair (x y : Node) : Unit → Prog Bytes (Nodes _) ((scheme e two).Claim × Proof) :=
  fun _ => pure ((0, (at' 0, []), x, [0]), y, [0])
/-- Under the constant hash two proofs open, and the reduction finds a collision. Equal proofs do not count, and the
reduction needs its four calls. -/
def Pins : Prop := let E := Env.fixed (R := Nodes Bytes) fun _ => 0
  Tabled E All ∧ Tabled (rom Bytes) All ∧ reopens e two E (pair 0 1) = 1 ∧ reopens e two E (pair 0 0) = 0 ∧
  collision E (oracle e) ((finder e two).run (pair 0 1) ()) = 1 ∧
  ¬ AddsCalls (finder e two) All All 3 ∧ ¬ AddsQueries (finder e two) All All 3
def row (x y : Half) : Unit → Prog Bytes (Nodes _) ((Table.scheme (asBytes 48 16) 1).Claim × Table.Proof) :=
  fun _ => pure ((0, (0, []), x, [0]), y, [0])
/-- The same for the Merkle table. -/
def TablePins : Prop := let E := Env.fixed (R := Nodes Bytes) fun _ => 0; let e := asBytes 48 16
  Table.reopens e 1 E (row 0 1) = 1 ∧ Table.reopens e 1 E (row 0 0) = 0 ∧
  collision E (oracle e) ((Table.finder e 1).run (row 0 1) ()) = 1 ∧ ¬ AddsCalls (Table.finder e 1) All All 3
/-- A verifier that takes the two chains in either order. -/
@[reducible] def unordered : Verifier Bytes (Nodes _) := { (scheme e two).toVerifier with
  verify := fun pk x π => do
    let a ← opens (oracle e) two pk (at' 0) π; let b ← opens (oracle e) two pk (at' 1) π
    if a || b then some <$> output (oracle e) two pk x.1 π.1 x.2 else pure none }
def swaps : Unit → Prog Bytes (Nodes _) (unordered.Claim × Proof) := fun _ => do
  let a ← oracle e (.step 0); let b ← oracle e (.step 1); let pk ← oracle e (.parent a b)
  pure ((pk, (at' 0, []), 0, [b]), 1, [a])
/-- It is forked with three calls. -/
def Broken : Prop := Law.Calls All (swaps ()) 3 ∧ 1 - birthday 5 ≤ unordered.forks (rom _) swaps ∧
  ¬ RareCalls (unordered.forks (rom _)) All (2 ^ 100) ∧ ¬ RareQueries (unordered.forks (rom _)) All (2 ^ 100)
/-- The types in the claims have members, and each counted program is a quantum adversary. -/
def Inhabited' : Prop := (∀ s : Shape, Nonempty s.Pos) ∧ Nonempty (Point Table.Key Half Bytes ↪ Bytes) ∧
  ∃ A : Attacker Unit Bytes (Nodes _) (unordered.Claim × Proof), A.Caps All 1 0 0 3 ∧ A.shadow = swaps

theorem ne01 : (0 : Node) ≠ 1 := fun h => absurd (congrFun h 0) (by decide)
theorem pr_fixed (g : Bytes → Node) (p) : (Env.fixed (R := Nodes Bytes) g).Pr p = (fixed g p True).toReal := by
  rw [Env.Pr, Env.law_fixed]
theorem reopens_pair (x y : Node) : reopens e two (Env.fixed fun _ => 0) (pair x y) = (PMF.pure (x ≠ y) True).toReal := by
  rw [reopens, pr_fixed]
  have H := sim_oracle e fun _ => 0
  simp only [pair, fixed_bind, fixed_pure, PMF.pure_bind, show ∀ a b c, fixed _ _ = _ from sim_opens _ H two]
  have (z : Node) : opens (M := Id) (Msg := Bytes) (fun _ => (0 : Node)) two 0 (at' 0) (z, [0]) = true := (opens_iff ..).2 ⟨rfl, rfl⟩
  simp [this]
theorem pins : Pins := by
  have a : reopens e two (Env.fixed fun _ => 0) (pair 0 1) = 1 := by simp [reopens_pair, ne01, PMF.pure_apply]
  refine ⟨Lifting.tabled_fixed .., tabled_rom _, a, by simp [reopens_pair, PMF.pure_apply],
    le_antisymm (Env.pr_le_one ..) (a ▸ reopens_le e two _ _ (Lifting.tabled_fixed ..)), fun h => ?_, fun h => ?_⟩
  · exact absurd ((((h (pair 0 1) 0 trivial).2 0).2 0).2 0).1 (by decide)
  · have := (h ⟨Hop.Witness.cell, fun _ => 1, fun _ => .ret ((0, (at' 0, []), 0, [0]), 1, [0])⟩ 0 0 0
      ⟨Hop.Witness.mass_cell, fun _ => trivial⟩).1.2 ()
    exact absurd (((this.2 0).2 0).2 0).1 (by decide)
theorem reopens_row (x y : Half) : Table.reopens (asBytes 48 16) 1 (Env.fixed fun _ => 0) (row x y) = (PMF.pure (x ≠ y) True).toReal := by
  rw [Table.reopens, pr_fixed]
  have H := sim_oracle (asBytes 48 16) fun _ => 0
  simp only [row, fixed_bind, fixed_pure, PMF.pure_bind, show ∀ a b c, fixed _ _ = _ from Table.sim_opens _ H 1]
  have (z : Half) : Table.opens (M := Id) (Msg := Bytes) (fun _ => (0 : Node)) 1 0 0 (z, [0]) = true := (Table.opens_iff ..).2 ⟨rfl, rfl⟩
  simp [this]
theorem tablePins : TablePins := by
  have n : (0 : Half) ≠ 1 := fun h => absurd (congrFun h 0) (by decide)
  have a : Table.reopens (asBytes 48 16) 1 (Env.fixed fun _ => 0) (row 0 1) = 1 := by simp [reopens_row, n, PMF.pure_apply]
  refine ⟨a, by simp [reopens_row, PMF.pure_apply],
    le_antisymm (Env.pr_le_one ..) (a ▸ Table.reopens_le _ 1 _ _ (Lifting.tabled_fixed ..)), fun h => ?_⟩
  exact absurd ((((h (row 0 1) 0 trivial).2 0).2 0).2 0).1 (by decide)
theorem calls_swaps : Law.Calls All (swaps ()) 3 := ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
theorem forked : 1 - birthday 5 ≤ unordered.forks (rom _) swaps := by
  let c := finally' (X := Bytes) fun u : unordered.Claim × Proof => pure
    ((.output u.1.1 (ix 0) (ix 1) 0 [], .output u.1.1 (ix 0) (ix 1) 1 []) : Point Node Node Bytes × Point Node Node Bytes)
  have := (rare_of e (c := c) (fun _ => le_rfl) (adds_finally (n := 0) fun _ => trivial)).1 swaps 3 calls_swaps
  have t : (rom Bytes).Pr (pure True) ≤ unordered.forks (rom _) swaps + collision _ (oracle e) (c.run swaps ()) :=
    tabled_le₂ (tabled_rom _) fun g => by
      have H := sim_oracle e g
      rw [fixed_collision, run_finally]
      simp only [swaps, fixed_bind, fixed_pure, PMF.pure_bind, show ∀ x, fixed g (oracle e x) = _ from H,
        show ∀ a b c, fixed _ _ = _ from sim_opens _ H two]
      rw [show opens (M := Id) (fun x => g (e x)) two (g (e (.parent (g (e (.step 0))) (g (e (.step 1)))))) (at' 0)
        (0, [g (e (.step 1))]) = true from (opens_iff ..).2 ⟨rfl, rfl⟩,
        show opens (M := Id) (fun x => g (e x)) two (g (e (.parent (g (e (.step 0))) (g (e (.step 1)))))) (at' 1)
        (1, [g (e (.step 0))]) = true from (opens_iff ..).2 ⟨rfl, rfl⟩]
      simp only [Bool.true_or, Bool.or_true, if_true, fixed_map, output, show ∀ x, fixed g (oracle e x) = _ from H,
        PMF.pure_map, PMF.pure_bind, Collides, ← mean_ind_true, mean_pure]
      refine le_trans (ind_mono fun _ => ?_) (ind_or_le ..)
      simpa [ne01, at'] using (Classical.em _).symm
  simp only [Env.Pr, Env.law_pure, PMF.pure_apply, if_true, ENNReal.toReal_one] at t
  norm_num at this; linarith
theorem broken : Broken := by
  have n : birthday ((3 : ℕ) + (2 ^ 100 : ℕ)) < 1 - birthday 5 := by norm_num [birthday]
  refine ⟨calls_swaps, forked, fun h => absurd (forked.trans (h swaps 3 calls_swaps)) (not_le.2 n), fun h => ?_⟩
  obtain ⟨A, c, s⟩ := Hop.Witness.embeds _ _ _ _ _ swaps 3 fun _ => calls_swaps
  refine absurd (forked.trans ((s ▸ h A 0 0 3 c).trans ?_)) (not_le.2 n)
  exact_mod_cast (belowSearch 0 0 (3 + 2 ^ 100) le_rfl).2.1
theorem inhabited' : Inhabited' := ⟨fun s => ⟨(0, ⟨0, s.hL.1⟩)⟩, ⟨asBytes 48 16⟩,
  Hop.Witness.embeds _ _ _ _ _ swaps 3 fun _ => calls_swaps⟩
end Vrf.Hash.ChainTree.Witness
