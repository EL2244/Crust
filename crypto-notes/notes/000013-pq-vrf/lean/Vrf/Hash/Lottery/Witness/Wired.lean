import Vrf.Hash.Lottery.Statement
import Vrf.Hash.Lottery.Proof.Bias
/-! # Pins: the code inside the games, and the predicates in the claims -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook
/-- The games on honest tickets, on forks and on bias use the lottery's verifier. -/
def Verified : Prop := ∀ (X : Type) (T : Terms) (e : Point Node Node Draw ↪ X), T.errs e = T.errsWith e (T.verify (oracle e)) ∧
  (∀ k A, T.forks e k A = pr (random (A >>= fun σ => T.accepted e (fun _ => σ.1) σ.2)) T.Forked) ∧
  (∀ (a k : ℕ) (N : Type) (χ : Terms.Entry a N → PMF Beacons) W,
    T.steers e χ W k = Terms.steersWith χ W fun f => T.accepted e fun i => ((f.1.1 i).1, (f.1.1 i).2, f.2)) ∧
  ∀ (ι : Type) (k : ℕ) (on : ι → Node × Node × Beacons) (l : Fin k → ι × T.Claim) g, fixed g (T.accepted e on l) =
    .pure ((List.ofFn l).filterMap fun c => let u := on c.1
      Option.map ((c.1, c.2.1), ·) (T.verify (M := Id) (g ∘ e) u.1 u.2.1 u.2.2 c.2.1 c.2.2.1 c.2.2.2))
/-- The game on secrecy runs the lottery's owner, and `Near` bounds its distance from the ideal game at each budget. -/
def Owned : Prop := ∀ (X : Type) (T : Terms) (e : Point Node Node Draw ↪ X) (n : ℕ) (account : Fin n → Node),
  let G := T.game e account
  (∀ A, T.real e account A = (rom X).Pr (G.run A ())) ∧
  G.first () = (fun k => (fun i => (k i).1, k, [])) <$> each n (fun _ => (ChainTree.scheme e T.shape).keygen) ∧
  (∀ b s, G.host (.inr (.beacon b)) s = pure ((), s.1, s.2 ++ [b])) ∧
  (∀ i t s, t.1 / T.epoch < s.2.length → G.host (.inr (.value i t)) s = (fun c => (c.map (·.output), s)) <$>
      T.candidate (T.outputs (oracle e) (s.1 i).2 (s.1 i).1) (account i) (Terms.known s.2) t ∧
    ∀ r, G.host (.inr (.claim i t r)) s = (·, s) <$> T.claim (oracle e) (s.1 i).2 (s.1 i).1 (account i) (Terms.known s.2) t r) ∧
  ∀ b, T.Near e account b ↔ ∀ A q d h, Delay.Plays Sum.isLeft q d h A → |T.real e account A - (T.named e account).ideal T A| ≤ b q d h
/-- A clash is a collision among the listed points. A still simulator answers a hash pointwise. -/
def Spelled : Prop := (∀ g l, Clash g l ↔ ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ g a = g b) ∧
  ∀ (X : Type) (T : Terms) n (M : Terms.Sim X n) k, M.Still T k ↔ Law.Pointwise Sum.isLeft (fun _ => true) k (M.game T).host

theorem wired : Verified ∧ Owned ∧ Spelled := by
  refine ⟨fun _ T e => ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ on l g => ?_⟩,
    fun _ _ _ _ _ => ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ h => ⟨if_pos h, fun _ => if_pos h⟩, fun _ => .rfl⟩,
    fun _ _ => .rfl, fun _ _ _ _ _ => .rfl⟩
  rw [Terms.fixed_accepted, List.ofFn_eq_map, List.filterMap_map]
  exact congrArg _ ((congrArg _ List.ofFn_eq_map).trans (List.filterMap_map ..))
end Vrf.Hash.Lottery.Witness
