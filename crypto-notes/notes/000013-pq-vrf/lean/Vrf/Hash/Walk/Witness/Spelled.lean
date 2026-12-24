import Vrf.Hash.Secrecy.Witness.Pins
import Vrf.Hash.Walk.Main
/-! # Pins: the game of the walk, and the claims of main with the page's numbers -/
noncomputable section
namespace Vrf.Hash.Walk.Witness
open Classical Common Quantum Vrf.Core
/-- The scheme runs the algorithms. In the owner's game a proof opens its own input alone, for inputs of any type, and a
request to corrupt is refused. The advantage is the gap in both directions, and the limits count hashes and proofs. -/
def Wired : Prop := ∀ (X Msg : Type) (s : Shape) (e : Point s.k (Key s) Msg ↪ X),
  ((scheme s e).keygen = do
    let seed ← sample (unif Node); let salt ← sample (unif Half); let pk ← key s (oracle e) seed salt; pure (pk, seed)) ∧
  (∀ pk k m, (scheme s e).eval pk k m = some <$> eval s (oracle e) k pk m ∧
    (scheme s e).prove pk k m () = (fun π => ((some π, ()), k)) <$> prove s (oracle e) k pk m) ∧
  (scheme s e).verify = verify s (oracle e) ∧
  (∀ l m, System.Opened (S := owner s e) l (0, m) ↔ (.corrupt 0, true) ∈ l ∨ (.prove 0 m (), true) ∈ l) ∧
  (∀ pk σ, (owner s e).act pk (.corrupt 0) σ = pure (none, σ) ∧ ¬ (owner s e).done (.corrupt 0) none) ∧
  (∀ A b, advantage s e A ≤ b ↔ let p (real : Bool) := (rom X).Pr (((owner s e).test (fun _ => unif Node) real).run A ())
    p true - p false ≤ b ∧ p false - p true ≤ b) ∧
  ∀ q Q A, Limits s e q Q A ↔ ∀ pk, Law.Calls Sum.isLeft (A pk) q ∧ Law.Calls (proves s e) (A pk) Q
/-- The claims for every shape, and at the page's two shapes on inputs that are byte strings. -/
def Spelled : Prop :=
  (∀ (X Msg : Type) (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (m : Msg),
    (∀ g, (scheme s e).gapAt (.fixed g) m () = 0) ∧ (scheme s e).gapAt (rom X) m () = 0) ∧
  (∀ (Msg : Type) (s : Shape) (g : Point s.k (Key s) Msg → Node) pk m π π', π ≠ π' → verify (M := Id) s g pk m π ≠ none →
    verify (M := Id) s g pk m π' ≠ none → ∃ u ∈ clash s g pk m π π', u.1 ≠ u.2 ∧ g u.1 = g u.2 ∧
      u.1 ∈ (verify s (noted g) pk m π).2 ∧ u.2 ∈ (verify s (noted g) pk m π').2) ∧
  (∀ (X Msg : Type) (s : Shape) (e : Point s.k (Key s) Msg ↪ X), Adds (finder s e) All All (added s - 2) ∧
    Rare ((scheme s e).forks (rom X)) All (added s) ∧
    ∀ E A, Tabled E All → (scheme s e).forks E A ≤ collision E (oracle e) ((finder s e).run A ())) ∧
  (∃ _ : Fintype Input, ∀ X : Type,
    (∀ e : Point short.k (Key short) Input ↪ X, Bias.Bounds (scheme short e).toVerifier 310 (17 / 2 ^ 256)) ∧
    ∀ e : Point long.k (Key long) Input ↪ X, Bias.Bounds (scheme long e).toVerifier 72 (38 / 2 ^ 256)) ∧
  (∀ (X Msg : Type) [Finite X] (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (q Q : ℕ) A, s.hides →
    Limits s e q Q A → advantage s e A ≤ q / 2 ^ 128 + survives (2 ^ s.h) Q s.k q) ∧
  (∀ (t Q m z : ℕ) [NeZero t], Q ≤ t → let tail := Textbook.pr (table t Q m) (z ≤ ·); let B := trials t m (fun _ => Q) z
    tail ≤ t.choose Q * B ∧ tail ≤ (Real.exp 1 * m / min Q (min z m)) ^ min Q (min z m) * B ∧ tail ≤ trials t m (Q + ·) z) ∧
  (∀ q : ℕ, survives (2 ^ 20) (2 ^ 10) 14 q ≤ q / 2 ^ 128 ∧ survives (2 ^ 14) (2 ^ 10) 35 q ≤ q / 2 ^ 128) ∧
  (∀ (X Msg : Type) [Finite X] (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (target : Msg) (n : ℕ) (other : Fin n ↪ Msg), ¬ s.hides →
    target ∉ Set.range other → Limits s e (s.k * (n + 1) + 1) s.k (aims s e target other) ∧
    1 - s.k * (1 - 1 / 2 ^ s.h) ^ n - 1 / 2 ^ 256 ≤ advantage s e (aims s e target other)) ∧
  (∀ (X Msg : Type) [Finite X] (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (Q n : ℕ) (x : Fin Q ⊕ Fin n ↪ Msg), 0 < s.k →
    let p : ℝ := (1 - (1 - 1 / 2 ^ s.h) ^ Q) ^ s.k; Limits s e (s.k * Q + n * (s.k + 1)) Q (searches s e x) ∧
    n * p / (1 + n * (Q / 2 ^ s.h) ^ s.k) - n / 2 ^ 256 ≤ advantage s e (searches s e x)) ∧
  Sizes ∧ Encoded ∧ Trials ∧ Means ∧ Theorem6 ∧ Figures
/-- No point's string begins another's, so a hash by blocks cannot be extended from one point to another. -/
def PrefixFree : Prop := ∀ (s : Shape) (x y : Point s.k (Key s) Input), x.bytes s <+: y.bytes s → x = y
theorem prefixFree : PrefixFree := fun s x y e => bytes_inj s (e.eq_of_length (by
  have split {a a' b b' : Bytes} (e : a ++ b <+: a' ++ b') (h : a.length = a'.length := by simp [key_length, strs_length]) :=
    (prefix_app h).1 e
  cases x <;> cases y <;> simp only [Point.bytes, List.cons_prefix_cons] at e <;> try exact absurd e.1 (by decide)
  case index.index pk j m x pk' j' m' x' =>
    obtain ⟨-, e⟩ := split e.2; obtain ⟨b, e⟩ := split e; obtain ⟨c, -⟩ := split e
    have lt (j : Fin s.k) : (j : ℕ) < 256 ^ 4 := j.2.trans_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans s.small)
    simp [Point.bytes, key_length, strs_length, be_length, be_inj (lt j) (lt j') b, be_inj m.2 m'.2 c]
  case output.output pk m x pk' m' x' =>
    obtain ⟨-, e⟩ := split e.2; obtain ⟨-, e⟩ := split e; obtain ⟨c, -⟩ := split e
    simp [Point.bytes, key_length, strs_length, be_length, be_inj m.2 m'.2 c]
  all_goals simp [Point.bytes, strs_length, be_length, -List.ofFn_succ]))
theorem spelled : Wired ∧ Spelled ∧ PrefixFree := by
  refine and_assoc.1 ⟨?_, prefixFree⟩
  obtain ⟨a, b, c, d, f, g, h, i, j, k, l', o, p, r, t'⟩ := main
  refine ⟨fun X Msg s e => ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩, rfl, fun l m => ?_, fun _ _ => ⟨rfl, by simp⟩, fun A b => ?_, fun _ _ _ => .rfl⟩,
    a, fun Msg s g pk m π π' n v w => ?_, f, ?_, h, fun t Q m z _ l => by simpa only [Nat.cast_min] using i t Q m z l,
    l', p, fun X Msg _ s e Q n x y => ?_, b, c, j, k, o, t'⟩
  · exact (Secrecy.Witness.opened_users _ _ (fun _ => rfl) ..).trans
      (or_congr_right ⟨by rintro ⟨_, _, x, rfl | y⟩; exacts [x, y.elim], fun x => ⟨_, _, x, .inl rfl⟩⟩)
  · exact abs_sub_le_iff
  · obtain ⟨u, x, y, z⟩ := d Msg s g pk m π π' n v w; exact ⟨u, x, y.1, y.2, z⟩
  · obtain ⟨N, _, e, -⟩ := c one
    have : Finite Input := .of_injective (fun m => e (.output (0, fun _ _ => 0) m 0)) fun _ _ q => by simpa using e.injective q
    refine ⟨.ofFinite _, fun X => ⟨fun e => ?_, fun e => ?_⟩⟩
    · convert @g X Input (.ofFinite _) short e using 2 <;> first | rfl | norm_num
    · convert @g X Input (.ofFinite _) long e using 2 <;> first | rfl | norm_num
  · simpa only [survives_one, Nat.mul_comm Q, Nat.cast_pow, Nat.cast_ofNat] using r X Msg s e Q n x y
end Vrf.Hash.Walk.Witness
