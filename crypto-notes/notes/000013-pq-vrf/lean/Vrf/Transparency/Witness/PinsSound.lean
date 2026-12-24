import Vrf.Transparency.Witness.Anchored
import Vrf.Transparency.Witness.Trees
import Vrf.Transparency.Main.AsconSystem
/-! # Pins of the games with paths, of the audited run and of the pointers -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Toy Merkle

namespace Anchored.Small
/-- Pin: under the audited keys, agreement with paths is agreement without. -/
theorem rooted_agrees {X Key S F Sh C Sd A P N : Type} [Field F] [AddCommGroup Sh] {n : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd)
    (o : Rooted X Key S F Sh C A P N n) (e : o.pk = (o.g o.j).pk) (e' : o.pk' = (o.g o.j').pk) : o.Agrees c H ↔ o.toFork.Agrees c H := by
  unfold Rooted.Agrees Fork.Agrees; rw [e, e']
/-- A tree whose hash is constant shows anything. -/
def flat : Merkle.Tree (Pk Bool F8) F8 F8 Unit := ⟨fun _ => (), (), F8.bits⟩
def any : List (Merkle.Path F8 F8 Unit) :=
  (List.finRange 8).flatMap fun i => ⟨⟨i⟩, none, [], none⟩ :: (List.finRange 8).map fun j => ⟨⟨i⟩, some ⟨j⟩, [], none⟩
theorem flat_shows (p y v) : flat.Shows () p any y v := by
  refine ⟨⟨y, v, [], none⟩, List.mem_flatMap.2 ⟨y.v, List.mem_finRange _, ?_⟩, ⟨Nat.zero_le _, fun _ => nofun, rfl⟩, rfl, rfl⟩
  cases v with
  | none => exact .head _
  | some d => exact .tail _ (List.mem_map.2 ⟨d.v, List.mem_finRange _, rfl⟩)
/-- The first client is kept from the update of epoch 1, which the second sees after the rotation. -/
def stale : Rooted F8 F8 Bool F8 F8 F8 Unit (F8 × F8) Unit 1 :=
  ⟨{ before with a := .present 3 0 [key H₀ p₀ 3 .registered 1 0] [] }, fun _ => (), p₀, p₁, any, any⟩
/-- Pin: with a constant hash in the tree, a stale answer passes across a rotation and disagrees. -/
theorem stale_passes : stale.Passes c H₀ flat (stale.proofs.map (·.1)) (fun _ => (γ₀, ())) ∧ ¬ stale.Agrees c H₀ := by
  obtain ⟨⟨w, e, p, -⟩, -⟩ := honest
  obtain ⟨p, l1, l2, d1, d2, -, a2⟩ := (lax_nothing ..).1 (e ▸ p)
  refine ⟨⟨p, fun _ _ _ _ => rfl, l1, l2, d1, d2, ⟨by decide +kernel, fun z => absurd (congrArg List.length z) (by decide +kernel), _, _, rfl, by decide +kernel, nofun, ?_,
    fun _ _ => flat_shows .., flat_shows ..⟩, (a2.2.mono fun _ _ _ => flat_shows ..).1⟩, ?_⟩
  · rw [if_neg (by decide +kernel)]
  · rw [rooted_agrees c H₀ stale rfl rfl]; decide +kernel
/-- The same within one generation. -/
def stale₀ : Rooted F8 F8 Bool F8 F8 F8 Unit (F8 × F8) Unit 0 :=
  ⟨⟨![old], 1, [anchorsOf H₀ old], 1, 0, 0, 1, 1, stale.a, before.a, false⟩, fun _ => (), p₀, p₀, any, any⟩
/-- Pin: with a constant hash in the tree, a stale answer wins the game with paths. -/
theorem rooted_won (E) : Rooted.forks (G := Empty) (R := fun _ => Unit) c H₀ flat (sent _) E (pure stale₀) 6 = 1 := by
  have a := audited (H := H₀) (z := .nothing) (g := old) (stop := 2) (shown := [(anchorsOf H₀ old).1]) (.head _) (by decide +kernel)
  refine wins_one E ⟨by decide +kernel, by unfold Fork.Small; decide +kernel,
    ⟨⟨rfl, ⟨a.1 nofun, a.2, a.3, a.4, a.5⟩, nofun⟩, fun _ _ _ _ => rfl, le_rfl, le_rfl, by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, fun z => absurd (congrArg List.length z) (by decide +kernel), _, _, rfl, by decide +kernel, nofun, ?_, fun _ _ => flat_shows .., flat_shows ..⟩,
      ⟨by decide +kernel, fun z => absurd (congrArg List.length z) (by decide +kernel), _, _, rfl, by decide +kernel, by decide +kernel, ?_, fun _ _ => flat_shows .., flat_shows ..⟩⟩, ?_⟩
  · rw [if_neg (by decide +kernel)]
  · rw [if_neg (by decide +kernel)]
  · rw [rooted_agrees c H₀ stale₀ rfl rfl]; decide +kernel
/-- Pin: a client that stops early refuses an answer with no record, though the anchor is in the tree. -/
theorem part_empty (shown e) : ¬ Accepts c H₀ true shown new e 1 (.present 1 2 [key H₀ p₁ 1 .carried 3 2] []) :=
  fun h => h.2.2.1 (List.length_eq_zero_iff.1 (by decide +kernel))
end Anchored.Small

namespace Agreement.Small
def flat : Tree (Bool × F8) F8 Bool Unit := ⟨fun _ => (), (), F8.bits⟩
/-- One rotation of an empty tree, with the answers `v` before and `v'` after. -/
def swing (v v' : Option Bool) : Run F8 F8 (Alternating.Pub Unit F8) (Bool × F8) Bool Unit (F8 × F8) :=
  let o := run none []
  ⟨o.pk, fun _ => [], fun _ => (), fun _ => some [], o.proofs, 1, 0, 1, (o.pk 0, ⟨3, v, [], none⟩), (o.pk 1, ⟨1, v', [], none⟩)⟩
/-- Pin: with a constant hash the audited game is won across a rotation, by losing, adding or changing an entry. -/
theorem run_won (E) {v v'} (n : v ≠ v') : Run.forks (G := Empty) (R := fun _ => Unit) L pub flat (sent _) E (pure (swing v v')) = 1 :=
  wins_one E ⟨proofs none [], ⟨⟨fun _ _ => .nil, fun _ _ => rfl, fun _ _ => nofun, fun _ _ _ e => by
      cases e; exact ⟨⟨by simp [swing, find], by simp [swing, find], nofun⟩, nofun⟩⟩, zero_le_one,
    ⟨⟨_, .head _, .head _⟩, Nat.zero_le _, fun _ => nofun, rfl⟩, ⟨⟨_, .tail _ (.head _), .head _⟩, Nat.zero_le _, fun _ => nofun, rfl⟩⟩,
    fun h => n (h.2 fun _ _ _ => nofun)⟩
end Agreement.Small

namespace Pointers.Small
/-- Pin: in a tree that has grown, a later chain that does not extend the earlier one disagrees. -/
theorem not_prefix : let l := [(0, (), 2, (), 0, true)]; let l' := l ++ [(1, (), 2, (), 0, false)]
    (fork l l' [(2, true)] [(2, false)]).Passes H T 0 1 ∧ ¬ (fork l l' [(2, true)] [(2, false)]).Agrees :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨look (by decide +kernel) (by decide +kernel), look (by decide +kernel) (by decide +kernel)⟩,
    look (by decide +kernel) (by decide +kernel), look (by decide +kernel) (by decide +kernel)⟩, fun h => absurd h.1 (by decide +kernel)⟩
end Pointers.Small

/-- Control: a path that ends at the label's own leaf climbs to the true root, so the client must compare the labels. -/
theorem own_leaf {Pk Y D N : Type} (T : Tree Pk Y D N) (pk : Pk) (y : Y) (d : D) :
    let π : Path Y D N := ⟨y, none, [], some (y, T.hash (.wrap d))⟩
    T.hash (.root pk (T.climb π (T.bits.zip π.sibs)).1) = T.root pk [(y, d)] ∧ ¬ T.Accepts (T.root pk [(y, d)]) pk π :=
  ⟨by cases h : T.bits <;> simp [Merkle.Tree.root, Merkle.Tree.node, Merkle.Tree.climb, Merkle.Tree.bottom, h], fun h => h.2.1 rfl _ rfl rfl⟩
end Vrf.Transparency
