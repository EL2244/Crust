import Vrf.Hash.Secrecy.Witness.Wired
import Vrf.Hash.ChainTree.Witness.Controls
/-! # Pins: the three systems and the claims on them, written out -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
open ChainTree.Witness (asBytes)
/-- The games have all n owners and corruption where it is allowed. A request opens nothing unless it gives a proof. -/
def Owners : Prop := ∀ X Msg : Type,
  (∀ (e : Point Node Node Msg ↪ X) s n c, chainSystem e s n c = (ChainTree.scheme e s).system
    ⟨n, fun x y => y.1.1 = x.1.1 ∧ y.1.2 ≤ x.1.2, c, false, fun _ => .univ⟩) ∧
  ∀ (e : Point Table.Key Half Msg ↪ X) h n c, Table.system e h n c = (Table.scheme e h).system
    ⟨n, fun x y => y.1 = x.1, c, false, fun _ => .univ⟩
/-- With erasure, a thief gets the owner's whole state at any time, a refused proof opens nothing, an erasure touches one owner,
and each entry has its output, erased or not. -/
def Robbed : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) s n, let S := Forward.system s e n
  (∀ pk u k, S.act pk (.steal u) k = pure ((k u).2, k)) ∧
  (∀ pk u p k, S.act pk (.prove u p) k = (·, k) <$> Forward.prove (oracle e) s (k u).2 p) ∧
  (∀ pk u k, S.act pk (.tick u) k = (fun o => ((), Function.update k u ((k u).1, o))) <$> Forward.tick (oracle e) s (k u).2) ∧
  (∀ u p, S.done (.prove u p) none = false) ∧
  ∀ (g : X → Node) pk y k, fixed g (S.output pk y k) = .pure (some (ChainTree.output (M := Id) (g ∘ e) s (pk y.1) y.2.1
    (Forward.secret (M := Id) (g ∘ e) s [(1, (k y.1).1)] y.2.1.1 (y.2.1.2 + 1)) y.2.2))
/-- The bounds with free parameters, at the inputs of SHA-256. -/
def FreeAtBytes : Prop := let e := asBytes 32 32; let f := asBytes 48 16
  (∀ (s : ChainTree.Shape) (n : ℕ) (c : Bool),
    Secret (chainLayout e s n c).sim (n * 2 ^ s.h * s.L / 2 ^ 256) ((n * (2 ^ s.h * (s.L + 2) + 1)) ^ 2 / 2 ^ 257) ∧
    Secret (Forward.layout s e n).sim (n * 2 ^ s.h * (s.L + 1) / 2 ^ 256) ((n * (2 ^ s.h * (s.L + 4))) ^ 2 / 2 ^ 257)) ∧
  ∀ h ≤ 32, ∀ n ≤ 2 ^ 128, ∀ c : Bool,
    Secret (Table.layout f h n c).sim (1 / 2 ^ 128) ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129) ∧
    SecretOn (Table.layout f h n c false).sim Apart (1 / 2 ^ 128) (((n * (3 * 2 ^ h + 2)) ^ 2 + n ^ 2 * 2 ^ h) / 2 ^ 257)
/-- The figures for 2^40 keys of 2^20 slots, with corruption. -/
def PageAtBytes : Prop := let e := asBytes 32 32; let f := asBytes 48 16
  (∀ s : ChainTree.Shape, 2 ^ s.h * s.L = 2 ^ 20 → Figures (chainLayout e s (2 ^ 40) true).sim (1 / 2 ^ 132) ∧
    Figures (Forward.layout s e (2 ^ 40)).sim (1 / 2 ^ 132)) ∧
  Figures (Table.layout f 20 (2 ^ 40) true).sim (1 / 2 ^ 132 + 1 / 2 ^ 49) ∧
  Figures (Table.layout f 20 (2 ^ 40) true false).sim (1 / 2 ^ 132) Apart
/-- A proof serves all messages and the earlier positions, also after erasures. -/
def HandsAtBytes : Prop := ∀ (g : Point Node Node Bytes → Node) (s : ChainTree.Shape) seed (p p' : s.Pos) m, p'.1 = p.1 → p'.2 ≤ p.2 →
  let walked (π : ChainTree.Proof) := (ChainTree.down (M := Id) g (p.2 - p'.2) π.1, π.2)
  ChainTree.verify (M := Id) g s (ChainTree.key (M := Id) g s seed) p' m (walked (ChainTree.prove (M := Id) g s seed p)) ≠ none ∧
  ∀ t ≤ p.1.1, let k := Forward.keygen (M := Id) g s seed
    ∃ π, Forward.prove (M := Id) g s ((Forward.tick (M := Id) g s)^[t] k) p = some π ∧
      ChainTree.verify (M := Id) g s k.pk p' m (walked π) ≠ none

theorem Figures.mono {X : Type} {S : System X fun _ => Node} [Fintype S.Out] [Nonempty S.Out] {M : S.Sim} {ε ε' : ℝ} {C}
    (h : Figures M ε C) (l : ε ≤ ε') : Figures M ε' C :=
  ⟨h.1, fun A q c => (h.2.1 A q c).trans (by linarith), fun A q k c => (h.2.2 A q k c).trans (by linarith)⟩
theorem robbed : Robbed := fun _ _ e s _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun g _ _ _ =>
  (fixed_bind ..).trans (by rw [Forward.sim_secret (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl)⟩
theorem freeAtBytes : FreeAtBytes := have ⟨a, b, c, d, _⟩ := secrecy
  ⟨fun s n k => ⟨a _ _ _ s n k _ le_rfl, d _ _ _ s n _ le_rfl⟩, fun h x n y k => ⟨b _ _ _ h n k x y, c _ _ _ h n k x y⟩⟩
theorem pageAtBytes : PageAtBytes := by
  obtain ⟨-, -, -, -, ⟨a, b⟩, -⟩ := secrecy
  have b := b _ _ (asBytes 48 16) 20 (2 ^ 40) true le_rfl le_rfl
  refine ⟨fun s h => have a := a _ _ _ s (2 ^ 40) true h.le le_rfl; ⟨Figures.mono a.1 ?_, a.2⟩,
    Figures.mono b.1 ?_, Figures.mono b.2 ?_⟩ <;> norm_num
theorem handsAtBytes : HandsAtBytes := fun g s seed p p' m x y => by
  obtain ⟨-, -, -, -, -, a, b⟩ := secrecy
  refine ⟨fun c => (nomatch ((a _).1 g s seed p p' m x y).symm.trans c), fun t ht => ?_⟩
  obtain ⟨k, -, b⟩ := b _ g s seed t p
  obtain ⟨π, u, v⟩ := b ht
  exact ⟨π, u, fun c => nomatch (k ▸ v p' m x y).symm.trans c⟩
theorem headlines : Owners ∧ Robbed ∧ FreeAtBytes ∧ PageAtBytes ∧ HandsAtBytes :=
  ⟨fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, robbed, freeAtBytes, pageAtBytes, handsAtBytes⟩
end Vrf.Hash.Secrecy.Witness
