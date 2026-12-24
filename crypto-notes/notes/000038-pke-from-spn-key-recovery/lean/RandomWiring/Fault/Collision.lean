import RandomWiring.Fault.Entry
import RandomWiring.Fault.Trail
import RandomWiring.Fault.TwoRuns

/-!
# The encryption through a gadget (Step 4 of Proposition 11.5)

If the side wires have the right values, then the active nodes carry the codewords of the trail. We cancel the words
that they write at the top of the window. What remains depends on the input of the formula only through what the trail
spills.
-/

noncomputable section
namespace RandomWiring
open Complexity Gadget Network

variable {F Ω : Type} [Words F] [Bits Ω] {a h H ℓ : ℕ} {N : Network F a h} {route : Route a} {G : Gadget N.W route H}
  {Φ : Ω → F2}

omit [Words F] in
theorem OnTwoBits.const (c : F) : OnTwoBits fun _ : Ω => c :=
  ⟨_, .inr ⟨0, rfl⟩, _, .inr ⟨0, rfl⟩, fun _ _ _ => rfl⟩

omit [Words F] in
theorem OnTwoBits.map {σ : Ω → F} (twoBits : OnTwoBits σ) (φ : F → F) : OnTwoBits fun x => φ (σ x) :=
  let ⟨f, hf, g, hg, determined⟩ := twoBits
  ⟨f, hf, g, hg, fun _ _ same => congrArg φ (determined same)⟩

namespace Trail

section
variable {key : Position a h → F} (T : Trail N G key Φ)

open Classical in
/-- The values of the wires that the active nodes read at the bottom of the window. -/
def bottom (x : Ω) : State F a h := fun v =>
  if G.ActiveIn 1 (N.W.symm v).1 then N.S.symm (T.inputs (N.W.symm v).1 x 0 (N.W.symm v).2) else 0

open Classical in
/-- The words that the active nodes write at the top of the window. -/
def top (x : Ω) : State F a h := fun v => if G.ActiveIn H v.1 then N.M.mulVec (T.inputs v.1 x 0) v.2 else 0

theorem onTwoBits_bottom (v : Position a h) : OnTwoBits fun x => T.bottom x v := by
  by_cases active : G.ActiveIn 1 (N.W.symm v).1 <;> simp only [bottom, active, ite_true, ite_false]
  · exact (T.first_round _ _ active).map N.S.symm
  · exact .const 0

theorem onTwoBits_top (v : Position a h) : OnTwoBits fun x => T.top x v := by
  by_cases active : G.ActiveIn H v.1 <;> simp only [top, active, ite_true, ite_false]
  · exact T.last_round _ _ active
  · exact .const 0

/-- The state `s` at the bottom of the window feeds the input `x` to the active nodes. -/
def Feeds (x : Ω) (s : State F a h) : Prop := ∀ v, G.ActiveIn 1 (N.W.symm v).1 → s v = T.bottom x v

end

variable {κ κ₀ : RoundKeys F a h} (T : Trail N G (G.keys ℓ κ₀) Φ) {x x' : Ω} {s s' : State F a h}

/-- The active nodes carry the codewords of the trail. -/
theorem carries (keys : G.keys ℓ κ = G.keys ℓ κ₀) (feeds : T.Feeds x s) {n : ℕ} {y : Fin h}
    (active : G.ActiveIn (n + 1) y) (j : Fin a) :
    N.S (N.rounds κ ℓ n s (N.W (y, j))) = T.inputs y x (G.entryWord ℓ κ s) j := by
  induction n generalizing y j with
  | zero =>
    rw [rounds, feeds _ (by simpa using active), T.ends y (.inl active)]
    simp [bottom, show G.ActiveIn 1 y from active]
  | succ n ih =>
    by_cases entry : (y, j) = G.path.entry
    · have round := G.belowEntry_entry.round
      have word := T.entry x (G.entryWord ℓ κ s)
      rw [← entry] at round word
      rw [word, entryWord, entry, show n + 1 = (H - 1) / 2 from Nat.succ.inj (active.2.symm.trans round)]
    rcases wire : N.W (y, j) with ⟨y', i⟩
    have lower := (active.input entry wire).1
    have inside : n + 1 < H := by have := active.2; have := G.round_mem y active.1.mem; omega
    rw [T.wire n y j y' i active entry wire, rounds_succ_apply,
      ← G.keys_apply (v := (y', i)) lower.1.mem lower.2 inside ℓ κ, congrFun keys (y', i)]
    simp only [ih lower]
    rfl

theorem writes (keys : G.keys ℓ κ = G.keys ℓ κ₀) (feeds : T.Feeds x s) {ρ : ℕ} {v : Position a h}
    (active : G.ActiveIn ρ v.1) :
    N.rounds κ ℓ ρ s v = N.M.mulVec (T.inputs v.1 x (G.entryWord ℓ κ s)) v.2 + κ (ℓ + ρ) v := by
  obtain ⟨n, rfl⟩ : ∃ n, ρ = n + 1 := ⟨ρ - 1, by have := active.2; have := G.round_mem _ active.1.mem; omega⟩
  simp only [rounds_succ_apply, T.carries keys feeds active]
  rfl

/-- Two states that feed two inputs to the active nodes, and are otherwise equal, collide at the top of the window if
and only if the formula has the same value on both inputs, or the word at the entry port is zero. -/
theorem collides (mds : IsMDS N.M) (keys : G.keys ℓ κ = G.keys ℓ κ₀) (feeds : T.Feeds x s) (feeds' : T.Feeds x' s')
    (rest : ∀ v, ¬G.ActiveIn 1 (N.W.symm v).1 → s v = s' v) :
    N.rounds κ ℓ H s + T.top x = N.rounds κ ℓ H s' + T.top x' ↔ Φ x = Φ x' ∨ G.entryWord ℓ κ s = 0 := by
  have word : G.entryWord ℓ κ s' = G.entryWord ℓ κ s :=
    G.entryWord_congr rfl fun e leaf => (rest _ fun active => leaf.not_active (by simpa using active.1)).symm
  -- The only wire that enters the active nodes within the window is the one at the entry port.
  have entering (ρ v) (read : G.ActiveIn (ρ + 2) (N.W.symm v).1) (unwritten : ¬G.ActiveIn (ρ + 1) v.1) :
      N.rounds κ ℓ (ρ + 1) s v = N.rounds κ ℓ (ρ + 1) s' v := by
    have entry : N.W.symm v = G.path.entry := by_contra fun other =>
      unwritten (read.input (j := (N.W.symm v).2) (y' := v.1) (i := v.2) other (N.W.apply_symm_apply v)).1
    rw [entry] at read
    rw [N.W.symm_apply_eq.1 entry,
      show ρ + 1 = (H - 1) / 2 from Nat.succ.inj (read.2.symm.trans G.belowEntry_entry.round)]
    exact N.S.injective word.symm
  have outside := agree_outside_iff mds G.ActiveIn rest entering (H - 1)
  rw [Nat.sub_add_cancel (by have := G.eight_le; omega)] at outside
  have same_output {ρ v} (active : G.ActiveIn ρ v.1) : N.rounds κ ℓ ρ s v = N.rounds κ ℓ ρ s' v ↔
      N.M.mulVec (T.inputs v.1 x (G.entryWord ℓ κ s)) v.2 = N.M.mulVec (T.inputs v.1 x' (G.entryWord ℓ κ s)) v.2 := by
    rw [T.writes keys feeds active, T.writes keys feeds' active, word, add_left_inj]
  refine Iff.trans ?top (outside.trans (Iff.trans ?leaving (T.spills x x' _)))
  case top =>
    refine funext_iff.trans (forall_congr' fun v => ?_)
    by_cases active : G.ActiveIn H v.1
    · simp only [Pi.add_apply, top, active, ite_true, T.writes keys feeds active, T.writes keys feeds' active,
        T.ends v.1 (.inr active) _ (G.entryWord ℓ κ _), LinearBits.add_add_cancel_middle, not_true_eq_false,
        false_implies]
    · simp [top, active]
  case leaving =>
    refine ⟨fun agree v ⟨active, inside, unread⟩ => ?_, fun agree ρ lt v written unread => ?_⟩
    · obtain ⟨ρ, round⟩ : ∃ ρ, G.round v.1 = ρ + 1 := ⟨G.round v.1 - 1, by have := G.round_mem _ active.mem; omega⟩
      exact (same_output ⟨active, round⟩).1 (agree ρ (by omega) v ⟨active, round⟩ (by rwa [round] at unread))
    · exact (same_output written).2 (agree v ⟨written.1, by rw [written.2]; omega, by rwa [written.2]⟩)

end Trail

/-- A local collision that depends on a formula. The differences `bottom x` and `top x` are added before and after a
window. If the side wires hold the guess `b`, then the result depends on `x` only through `Φ x`, and it does so if and
only if the guess is wrong. This holds for all round keys whose words inside the gadget are `key`. -/
structure LocalCollision (N : Network F a h) (G : Gadget N.W route H) (ℓ : ℕ) (key : Position a h → F)
    (Φ : Ω → F2) where
  (bottom top : Ω → State F a h)
  guess : F → State F a h
  onTwoBits_bottom : ∀ v, OnTwoBits fun x => bottom x v
  onTwoBits_top : ∀ v, OnTwoBits fun x => top x v
  bottom_target : ∀ x, bottom x G.bottom.target = 0
  collides : ∀ κ, G.keys ℓ κ = key → ∀ b (s : State F a h), (∀ v ∈ G.bottom.sides, s v = guess b v) → ∀ x x',
    N.rounds κ ℓ H (s + bottom x) + top x = N.rounds κ ℓ H (s + bottom x') + top x' ↔ Φ x = Φ x' ∨ b = s G.bottom.target

/-- A trail gives a local collision. Its words at the two ends of the window are the differences, and the side wires
that no active node reads hold the guess. -/
theorem Trail.localCollision (mds : IsMDS N.M) {κ₀ : RoundKeys F a h} (T : Trail N G (G.keys ℓ κ₀) Φ) :
    Nonempty (LocalCollision N G ℓ (G.keys ℓ κ₀) Φ) := by
  classical
  choose side tests using G.exists_guess mds ℓ κ₀
  have bottom_zero (x) {v} (inactive : ¬G.Active (N.W.symm v).1) : T.bottom x v = 0 :=
    ite_eq_right fun active => inactive active.1
  refine ⟨T.bottom, T.top, fun b v => if G.Active (N.W.symm v).1 then 0 else side b v, T.onTwoBits_bottom,
    T.onTwoBits_top, fun x => bottom_zero x G.not_active_target, fun κ keys b s sides x x' => ?_⟩
  have feeds (x) : T.Feeds x (s + T.bottom x) := fun v active => by
    have side : v ∈ G.bottom.sides := Finset.mem_erase.2 ⟨fun same => G.not_active_target (same ▸ active.1),
      by simpa using mem_bottom_of_round active.1.mem active.2⟩
    simp [sides v side, active.1]
  rw [T.collides mds keys (feeds x) (feeds x') fun v inactive => by simp [Trail.bottom, inactive],
    tests b κ keys _ fun v side inactive => by simp [sides v side, inactive, bottom_zero x inactive],
    Pi.add_apply, bottom_zero x G.not_active_target, add_zero]

end RandomWiring
