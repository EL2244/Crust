import Vrf.Hash.Lms.Main
import Vrf.Hash.Lms.Witness.Claims
/-! # Pins: the scheme in the games, and the claims at the page's numbers -/
noncomputable section
namespace Vrf.Hash.Lms.Witness
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
/-- The scheme of the games is the code. The attacker picks the signed message and the randomiser, and a corruption, where it
is allowed, returns the owner's secret. -/
def Wired : Prop := ∀ (Sg Msg X : Type) (s : Shape) (e : Point s.p Sg Msg ↪ X), let S := scheme s e; let H := oracle e
  (S.keygen = do
    let z ← sample (unif (Node × Node × Starts s)); let k := keep s z.2.1 z.2.2; pure (← key s H k (cut 16 z.1), k)) ∧
  (∀ pk k q m, S.eval pk k (q, m) = some <$> eval s H k pk q m) ∧ (∀ pk q m π, S.verify pk (q, m) π = verify s H pk q m π) ∧
  ∀ n b pk u k, let T := system s e n b
    (∀ q m msg C, T.act pk (.prove u (q, m) (msg, C)) k =
      (fun π => ((some π, ()), Function.update k u (k u))) <$> sign s H (k u).2 (pk u) q msg C) ∧
    T.act pk (.corrupt u) k = pure (if b then some (k u).2 else none, k)
/-- The verifier checks the path from K to the root, and `Extract` names the last points that differ on two such paths. -/
def Named : Prop := ∀ (Sg Msg : Type) (s : Shape) (g : Point s.p Sg Msg → Node) (pk : Key) q π π',
  let path (π : Proof s Sg) := (root s (noted g) pk.salt q (extract s (M := Id) g pk.salt q π) π.2.2.2).2
  verify s (M := Id) g pk q = (fun m π => let K := extract s (M := Id) g pk.salt q π
    if π.2.2.2.length = s.h ∧ root s (M := Id) g pk.salt q K π.2.2.2 = pk.root then some (g (.output pk (ix q) K m)) else none) ∧
  clash s g pk q π π' = lastDiff (path π) (path π')
/-- The string of an output is no prefix of another string, and has none as its prefix. -/
def Closed : Prop := ∀ p pk q K (m : Bytes) (b : Point p Bytes Bytes), m.length < 2 ^ 64 →
  (∀ pk q K m', b = .output pk q K m' → m'.length < 2 ^ 64) →
  let a : Point p Bytes Bytes := .output pk q K m
  a.bytes <+: b.bytes ∨ b.bytes <+: a.bytes → a = b
/-- The claims at 2^20 slots, where a verification takes 8,694 calls. -/
def Stated : Prop := ∀ (Sg Msg X : Type) [Fintype Sg] [Fintype Msg] b, let s := stock 20 (by decide) b; ∀ e : Point s.p Sg Msg ↪ X,
  (∀ E A, Tabled E All → (scheme s e).forks E A ≤ collision E (oracle e) ((finder s e).run A ())) ∧
  Adds (finder s e) All All 17388 ∧ Rare ((scheme s e).forks (rom X)) All 17390 ∧
  Bias.Bounds (scheme s e).toVerifier 8694 (3 / 2 ^ 256) ∧
  (∀ n corrupt, Secrecy.Secret (layout s e n corrupt).sim (1 / 2 ^ 256) (n ^ 2 / 2 ^ 129)) ∧
  ∀ (g : Point s.p Sg Msg → Node) pk q m m' π π' y y', verify s (M := Id) g pk q m π = some y → verify s (M := Id) g pk q m' π' = some y' →
    extract s (M := Id) g pk.salt q π = extract s (M := Id) g pk.salt q π' ∨ ∃ u ∈ clash s g pk q π π', u.1 ≠ u.2 ∧ g u.1 = g u.2
/-- The witnesses and controls cover each instance. -/
def Covers : Prop := ∀ P : ∀ {Sg Msg X : Type} (s : Shape), (Point s.p Sg Msg ↪ X) → Prop, Each P ↔
  ∀ (Sg Msg X : Type) [Nonempty Sg] [Nontrivial Msg] (s : Shape) (e : Point s.p Sg Msg ↪ X), P s e

theorem wired : Wired ∧ Named ∧ Closed ∧ Stated ∧ Covers := by
  refine ⟨fun Sg Msg X s e => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun n b pk u k => ⟨fun _ _ _ _ => Functor.map_map .., rfl⟩⟩,
    fun Sg Msg s g pk q π π' => ⟨funext₂ fun m π => ?_, rfl⟩, fun p pk q K m b h h' c => ?_, fun Sg Msg X _ _ b e => ?_,
    fun _ => .rfl⟩
  · by_cases a : π.2.2.2.length = s.h
    · simp only [verify, a, if_true, true_and]
      exact if_congr (by simp) rfl rfl
    · simp only [verify, a, if_false, false_and]; rfl
  · rcases c with c | c
    · rcases main.2.1 p _ b h (by cases b <;> first | trivial | exact h' _ _ _ _ rfl) c with k | ⟨_, _, _, _, _, _, k, _⟩
      exacts [k, nomatch k]
    · rcases main.2.1 p b (.output pk q K m) (by cases b <;> first | trivial | exact h' _ _ _ _ rfl) h c with k | ⟨_, _, _, _, _, _, _, k⟩
      exacts [k.symm, nomatch k]
  · obtain ⟨-, -, x, u, w, z⟩ := main
    let s := stock 20 (by decide) b
    have v : calls s = 8694 := by norm_num [calls, s]
    have u := u Sg Msg X s e
    have w := w Sg Msg X s e
    rw [v] at u w
    exact ⟨u.1, u.2.1, u.2.2, w, z Sg Msg X s e, fun g pk q m m' π π' y y' a a' =>
      or_iff_not_imp_left.2 (x Sg Msg s g pk q m m' π π' (a ▸ nofun) (a' ▸ nofun))⟩
end Vrf.Hash.Lms.Witness
