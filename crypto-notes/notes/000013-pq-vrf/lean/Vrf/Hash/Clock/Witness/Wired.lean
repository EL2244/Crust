import Vrf.Hash.Clock.Main
/-! # Pins: the scheme in the game, and what the claims cover -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum Vrf.Core
/-- The scheme of the game is the code of the owner and of the verifier, on any mount. -/
def Wired : Prop := ∀ (s : Shape) (X Msg Msg' : Type) (H : Point s Msg' → Calls X Node) (T : Mount s X Msg Msg'),
  let S := clocked H T
  S.slots = s.N ∧ S.tick = tick H ∧ (∀ p u m, S.sign p u m = sign H u (T.label p.1 m)) ∧
  (S.keygen = do let k ← keygen H (← sample (unif Node)); pure ((← T.publish k.1, k.1), k.2)) ∧
  ∀ p t m σ, S.verify p t m σ = root H t (T.label p.1 m) σ.1 >>= fun r => r.elim (pure false) (T.check p.1 (s.tree (σ.1.key t)) σ.2)
/-- In each slot the verifier of the game accepts what the owner of the game releases, on each mount that accepts the true
roots. `ok c` is what the mount needs for the tree c. -/
def Accepts : Prop := ∀ (s : Shape) (X Msg Msg' : Type) (e : Point s Msg' ↪ X) (T : Mount s X Msg Msg') (g : X → Node) x p
  (ok : _ → T.Extra) l m,
  let S := clocked (oracle e) T; let k := keygen (M := Id) (g ∘ e) x; let u := after (g ∘ e) k.2 l
  (∀ c, fixed g (T.check p c (ok c) (k.1 c)) = .pure true) → u.now < s.N → fixed g (do
    let r ← S.sign (p, k.1) u m
    r.1.elim (pure true) fun σ => S.verify (p, k.1) u.now m (σ, ok (s.tree (σ.key u.now)))) = .pure true
/-- With the roots in the public key, just these roots are accepted. -/
def Lists : Prop := ∀ (s : Shape) (X Msg Pk Aux : Type) (other : Calls X Aux) (pk : Aux × s.Roots → Pk),
  let T : Mount s X Msg _ := .listed other pk
  (∀ r, T.publish r = (·, r) <$> other) ∧ (∀ p m, T.label p m = (pk p, m)) ∧ ∀ p c x, T.check p c () x = pure (decide (p.2 c = x))
/-- Under a tree, a root is accepted with any value and any path of the right length that lead to the key. -/
def Hangs : Prop := ∀ (s : Shape) (X Msg Pk Aux : Type) (t : Top ↪ X) (other : Calls X (Aux × (ℕ → Node))) (pk : Node → Pk),
  let T : Mount s X Msg _ := .hung t other pk
  (∀ p m, T.label p m = (pk p.2, m)) ∧ ∀ p c v path x, path.length = s.h - s.g → T.check p c (v, path) x = do
    (fun y => decide (y = p.2)) <$> climb (fun _ _ x y => oracle t (.wide x y)) 0 c (← oracle t (.join v x)) path
/-- The claims on one owner and on many cover each instance. -/
def Covers : Prop :=
  (∀ P : ∀ {I Q α : Type} {R : Q → Type}, Shape → (Q → Bool) → ((I → Prog Q R α) → ℝ) → Prop, Listed P ↔
    ∀ (s : Shape) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point s (Pk × Msg) ↪ X) (other : Calls X Aux) pk,
      Off e other → P s Sum.isLeft ((clocked (oracle e) (.listed other pk)).forges (rom X))) ∧
  ∀ P : ∀ {I Q α : Type} {R : Q → Type}, Shape → ℕ → (Q → Bool) → ((I → Prog Q R α) → ℝ) → Prop, Many P ↔
    ∀ (s : Shape) (n : ℕ) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Fin n → Point s (Pk × Msg) ↪ X)
      (other : Calls X Aux) pk, 0 < n → n ≤ 2 ^ 64 → Salted e → (∀ u, Off (e u) other) →
      P s n Sum.isLeft (Crowd.forges (fun u => clocked (oracle (e u)) (.listed other pk)) (rom X))

theorem accepts' : Accepts := fun s X Msg Msg' e T g x p ok l m a h => by
  have o := sim_oracle e g
  rw [fixed_bind, show fixed g _ = _ from sim_sign (Sim.fixed g) o _ _, PMF.pure_bind]
  cases c : (sign (M := Id) (fun p => g (e p)) (after (g ∘ e) (keygen (M := Id) (g ∘ e) x).2 l) (T.label p m)).1 with
  | none => rfl
  | some σ =>
    have r := (correct s _ (g ∘ e) x l _ σ h c).1
    show fixed g (root (oracle e) _ _ σ >>= _) = _
    rw [fixed_bind, show fixed g _ = _ from sim_root (Sim.fixed g) o _ _ _, PMF.pure_bind]
    erw [r]
    exact a _
theorem wired : Wired ∧ Accepts ∧ Lists ∧ Hangs ∧ Covers :=
  ⟨fun _ _ _ _ _ _ => ⟨rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩, accepts',
    fun _ _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ h => if_neg (not_not.2 h)⟩, fun _ => .rfl, fun _ => .rfl⟩
end Vrf.Hash.Clock
