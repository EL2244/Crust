import Vrf.Hash.KeyGen.Witness.Table
/-! # Members of the class with a state, and with coins in the prover and the verifier -/
noncomputable section
namespace Vrf.Hash.KeyGen.Busy
open Classical Common Vrf.Core Vrf.Bounds Function
variable {P D : Type} {Y : P → Type} (S : Scheme P Y)

/-- The prover tosses a coin, keeps all its tosses and adds them to the proof. The verifier tosses a coin, and on heads
it refuses a proof without tosses. -/
@[reducible] def busy : Scheme P Y := { S with
  SK := S.SK × List Bool
  Proof := S.Proof × List Bool
  keygen := (fun k => (k.1, k.2, [])) <$> S.keygen
  eval pk k z := S.eval pk k.1 z
  prove pk k z a := do
    let b ← sample (unif Bool)
    (fun r => ((r.1.1.map (·, b :: k.2), r.1.2), r.2, b :: k.2)) <$> S.prove pk k.1 z a
  verify pk z π := do
    let b ← sample (unif Bool)
    if π.2 = [] ∧ b then pure none else S.verify pk z π.1 }
variable {S} {x : ℕ → S.In} {a : S.Aux} {H : Oracle P Y}
theorem replay_fst {pk k₀ i k} (h : Can H (replay (busy S) x a pk k₀ i) k) : Can H (replay S x a pk k₀.1 i) k.1 := by
  induction i generalizing k with
  | zero => exact can_pure.2 (congrArg _ (can_pure.1 h))
  | succ i ih =>
    obtain ⟨k', h1, h2⟩ := can_bind.1 h; obtain ⟨r, h3, rfl⟩ := can_map.1 h2
    obtain ⟨b, -, h4⟩ := can_bind.1 h3; obtain ⟨r, h5, rfl⟩ := can_map.1 h4
    exact can_bind.2 ⟨_, ih h1, can_map.2 ⟨r, h5, rfl⟩⟩
theorem complete {Q} (c : Complete S x a Q) : Complete (busy S) x a Q := by
  intro H pk k₀ i k b hi hg hr hb
  obtain ⟨g, hg', e⟩ := can_map.1 hg; cases e
  refine c H g.1 g.2 i k.1 b hi hg' (replay_fst hr) ?_
  obtain ⟨y, h1, hb⟩ := can_bind.1 hb; obtain ⟨r, h2, hb⟩ := can_bind.1 hb
  obtain ⟨t, -, h3⟩ := can_bind.1 h2; obtain ⟨⟨⟨π, l⟩, k'⟩, h4, rfl⟩ := can_map.1 h3
  refine can_bind.2 ⟨y, h1, can_bind.2 ⟨_, h4, ?_⟩⟩
  cases π with
  | none => exact hb
  | some π =>
    obtain ⟨v, h5, rfl⟩ := can_map.1 hb; obtain ⟨u, -, h6⟩ := can_bind.1 h5
    rw [if_neg (by simp)] at h6
    exact can_map.2 ⟨v, h6, rfl⟩
theorem accepts {pk z π y V} (h : Can H (noted ((busy S).verify pk z π)) (some y, V)) : Can H (noted (S.verify pk z π.1)) (some y, V) := by
  obtain ⟨u, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  replace h : Can H (noted (if π.2 = [] ∧ u then pure none else S.verify pk z π.1)) (some y, V) := h
  split at h
  · cases (can_pure (b := (none, fun _ => none))).1 h
  · exact h
theorem bound {dig : (x : P) → Y x → D} (c : CollisionBound S dig) : CollisionBound (busy S) dig := by
  intro H pk k z π π' y y' V V' hg h h' n
  obtain ⟨g, hg', e⟩ := can_map.1 hg; cases e
  exact c H g.1 g.2 z _ _ y y' V V' hg' (accepts h) (accepts h') n
def lift (c : Cand S) : Cand (busy S) := ((c.1.1, c.1.2, []), c.2)
theorem sees {C σ} (c : Sees S C σ) : Sees (busy S) (C.image lift) σ := by
  refine ⟨fun H g h => ?_, Finset.card_image_le.trans c.2⟩
  rw [noted, Common.serve_map] at h
  obtain ⟨g, h', rfl⟩ := can_map.1 h
  exact Finset.mem_image_of_mem _ (c.1 H g h')
theorem counts {K E v} (c : Counts S a K E v) : Counts (busy S) a K E v :=
  ⟨c.1.map, fun _ _ _ => c.2.1 .., fun _ _ _ _ => (c.2.2.1 ..).map, fun _ _ _ _ => .ite (.pure ..) (c.2.2.2 ..)⟩
/-- **The class is closed under this change.** -/
theorem inClass {ν shows C} {dig : (x : P) → Y x → D} {β Q K E v σ} (c : InClass S x a ν shows C dig β Q K E v σ) :
    InClass (busy S) x a ν shows (C.image lift) dig β Q K E v σ :=
  ⟨complete c.complete, bound c.bound, sees c.sees, counts c.counts, c.fresh, c.spread, c.nonneg⟩
theorem not_leaves {α : Type} {p : Prog P Y α} (H : Oracle P Y) : ¬ Leaves (fun _ => False) p := by
  induction p with
  | ret a => exact id
  | draw μ k ih => exact fun h => ih μ.support_nonempty.some (h _)
  | ask z k ih => exact fun h => ih (H z) (h _)
theorem leaves_map {α β : Type} {p : Prog P Y α} {f : α → β} {E} (h : Leaves E (f <$> p)) : Leaves (fun a => E (f a)) p := by
  induction p with
  | ret a => exact h
  | draw μ k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
/-- The changed scheme has a state, and its prover and verifier draw. -/
theorem moves (H : Oracle P Y) (z : S.In) (a : S.Aux) : ¬ (busy S).Stateless ∧ (∀ pk k z a, ¬ NoDraw ((busy S).prove pk k z a)) ∧
    ∀ pk z π, ¬ NoDraw ((busy S).verify pk z π) := by
  refine ⟨fun h => ?_, fun _ _ _ _ => id, fun _ _ _ => id⟩
  obtain ⟨k, -⟩ := can_some H S.keygen
  have := leaves_map (h k.1 (k.2, []) z a true)
  simp only [Prod.mk.injEq, List.cons_ne_nil, and_false] at this
  exact not_leaves H this
/-- **The table of 2^20 slots, so changed,** meets the premises of the claim with figures, and has a state. -/
theorem figures : let S := busy (Table.scheme (.refl (Point Table.Key Half ℕ)) 20)
    (∃ C, C.Nonempty ∧ InClass S (fun i => (0, i)) () (fun _ => unif Node) (fun _ _ => False) C (fun _ y => y) (1 / 2 ^ 256)
      (2 ^ 31) (2 ^ 22) (2 ^ 22) (2 ^ 22) (2 ^ 30)) ∧ ¬ S.Stateless := by
  obtain ⟨C, -, c⟩ := Merkle.figures
  exact ⟨⟨_, Merkle.Sees.nonempty (inClass c).sees fun _ _ => 0, inClass c⟩, (moves (fun _ _ => 0) (0, 0) ()).1⟩
end Vrf.Hash.KeyGen.Busy
