import Vrf.Hash.Bias.Main
/-! # Pins: the predicates in the bounds, and the bounds at full size -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- The two halves bind each program and each quantum attacker, of any size and depth. The terms are those of the page. -/
def Spelled : Prop := (∀ (Q α : Type) (R : Q → Type) o (c p : Prog Q R α → ℕ → Prop), Both o c p ↔
    (∀ A q, Law.Calls o A q → c A q) ∧ ∀ (A : Attacker Unit Q R α) q d h, A.Caps o 1 q d h → p (A.shadow ()) (q + h)) ∧
  (∀ N c μ P e, (Within N c μ false P e ↔ P ≤ e + N ^ 2 * c + N * μ) ∧
    (Within N c μ true P e ↔ √P ≤ √e + √(10 * N ^ 3 * c) + 2 * √(N * μ))) ∧
  ∀ (Lab O : Type) (W : List (Lab × O) → Prop), (∀ L, Holds W L ↔ ∃ w, W w ∧ ∀ z ∈ w, z ∈ L) ∧
    ∀ f, Meets W f ↔ ∃ w, W w ∧ ∀ z ∈ w, f z.1 = z.2
/-- The games read whole lists, the verifier's result and the first registration. -/
def Games : Prop := ∀ (X Y Key In Lab O Show K B : Type) [Fintype Y] [Nonempty Y] [Fintype Lab] [Fintype O] [Nonempty O],
  (∀ (V : Show → Program X Y (List ((Key × In) × O))) W A, shows V W A =
    pr (random (A >>= V)) fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, ((pk, z.1), z.2) ∈ L) ∧
  ∀ (β : K → PMF B), (∀ last (A : Owner X Y K B Show), late β last A =
      pr (random do let r ← A.serve (register β) none; r.2.elim (pure False) (last · r.1)) id) ∧
    (∀ x s, register (Y := Y) β (.inl x : X ⊕ K) s = (·, s) <$> call x) ∧
    (∀ k, register (X := X) (Y := Y) β (.inr k) none = (fun b => (b, some (k, b))) <$> sample (β k)) ∧
    ∀ W : K × B → List (Lab × O) → Prop, (∀ V : K × B → Show → Program X Y _, steers β V W = late β fun f σ => Holds (W f) <$> V f σ) ∧
      allowed (X := X) (Y := Y) (Show := Show) β W = late β fun f _ => Meets (W f) <$> sample (unif (Lab → O))
section
variable {X : Type} (S : Verifier X fun _ => Node) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out]
/-- P holds for programs with 2^100 calls, and P' for quantum attackers with 2^60 calls in all. -/
def Large {Q α : Type} {R : Q → Type} (o : Q → Bool) (P P' : Prog Q R α → Prop) : Prop :=
  (∀ A, Law.Calls o A (2 ^ 100) → P A) ∧ ∀ (A : Attacker Unit Q R α) q d h, A.Caps o 1 q d h → q + h ≤ 2 ^ 60 → P' (A.shadow ())
/-- With 2^20 claims, a list of chance 2^-128 is shown with chance at most 2^-27, or 2^-4. With up to 2^40 accounts and 2^20
beacons, or 2^20 late inputs of chance 2^-200, the gain is at most 2^-54, or 2^-35 in the root. -/
def Full : Prop :=
  (∀ W : S.PK → List (S.In × S.Out) → Prop, (∀ pk, ¬ W pk [] ∧ pr (unif (S.In → S.Out)) (Meets (W pk)) ≤ 1 / 2 ^ 128) →
    let P A := S.displays (rom X) (fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, (pk, z) ∈ L) fun _ => A
    Large (fun _ => true) (fun A => Leaves (·.length ≤ 2 ^ 20) A → P A ≤ 1 / 2 ^ 27)
      fun A => Leaves (·.length ≤ 2 ^ 20) A → P A ≤ 1 / 2 ^ 4) ∧
  (∀ (a : ℕ) (account : S.In → Fin a) (beacon : S.In → Node) W (ε : ℝ), a ≤ 2 ^ 40 → 0 ≤ ε →
    (∀ keys, pr (unif ((Fin (2 ^ 20) → Node) × (S.In → S.Out))) (fun u => Meets (W (keys, u.1)) u.2) ≤ ε) →
    let P := registered S account beacon (2 ^ 20) (2 ^ 20) W
    Large Sum.isLeft (fun A => P A ≤ ε + 1 / 2 ^ 54) fun A => √(P A) ≤ √ε + 1 / 2 ^ 35) ∧
  ∀ (N : Type) (χ : PMF (Fin (2 ^ 20) → S.In)) (want : S.Fixed (2 ^ 20) N → (Fin (2 ^ 20) → Option S.Out) → Prop),
    (∀ i, pr χ (fun x => ∃ j, x j = i) ≤ 1 / 2 ^ 200) →
    let P A := S.steers (rom X) χ want fun _ => A; let I A := S.allowed (rom X) χ want (fun _ => A) (unif S.Out)
    Large Sum.isLeft (fun A => P A ≤ I A + 1 / 2 ^ 54) fun A => √(P A) ≤ √(I A) + 1 / 2 ^ 35
end
/-- Chain trees whose check takes at most 2^21 hashes, and Merkle tables of up to 2^32 slots. -/
def AtPage : Prop := ∀ (X Msg : Type) [Fintype Msg],
  (∀ (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape), s.L + s.h + 1 ≤ 2 ^ 21 → Full (ChainTree.scheme e s).toVerifier) ∧
  ∀ (e : Point Table.Key Half Msg ↪ X) (h : ℕ), h ≤ 32 → Full (Table.scheme e h).toVerifier

theorem spelled : Spelled := ⟨fun _ _ _ _ _ _ => .rfl, fun _ _ _ _ _ => ⟨.rfl, .rfl⟩, fun _ _ _ => ⟨fun _ => .rfl, fun _ => .rfl⟩⟩
theorem cubes {N : ℝ} (h0 : 0 ≤ N) (h : N ≤ 2 ^ 60 + 2 ^ 42) : √(10 * N ^ 3 * (3 / 2 ^ 256)) ≤ 6 / 2 ^ 38 :=
  Real.sqrt_le_iff.2 ⟨by positivity, (show _ ≤ 10 * (2 ^ 60 + 2 ^ 42) ^ 3 * (3 / 2 ^ 256 : ℝ) by gcongr).trans (by norm_num)⟩
theorem guesses {N : ℝ} (h : N ≤ 2 ^ 60 + 2 ^ 42) : √(N * (1 / 2 ^ 200)) ≤ 1 / 2 ^ 60 :=
  Real.sqrt_le_iff.2 ⟨by positivity, (show _ ≤ (2 ^ 60 + 2 ^ 42) * (1 / 2 ^ 200 : ℝ) by gcongr).trans (by norm_num)⟩
theorem full {X : Type} (S : Verifier X fun _ => Node) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out] {v : ℕ}
    (b : Bounds S v (3 / 2 ^ 256)) (hv : v ≤ 2 ^ 21) : Full S := by
  have hv : (v : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hv
  have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  refine ⟨fun W hW => ?_, fun a account beacon W ε ha h0 hε => ?_, fun N χ want hχ => ?_⟩
  · have k := b.1 (2 ^ 20) W _ (by positivity) hW
    refine ⟨fun A c l => (k.1 A _ c l).trans ?_, fun A q d h c hq l => (k.2 A q d h c l).trans ?_⟩
    · push_cast
      calc _ ≤ (2 ^ 100 + 2 ^ 20 * 2 ^ 21) * (1 / 2 ^ 128) + (2 ^ 100 + 2 ^ 20 * 2 ^ 21) ^ 2 * (3 / 2 ^ 256 : ℝ) := by
            gcongr <;> norm_num
        _ ≤ _ := by norm_num
    · have hq : ((q + h : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
      rw [show ((2 ^ 20 : ℕ) : ℝ) = 2 ^ 20 by norm_num]
      calc _ ≤ 10 * (2 ^ 60 + 2 ^ 20 * 2 ^ 21) ^ 2 * (1 / 2 ^ 128) + 10 * (2 ^ 60 + 2 ^ 20 * 2 ^ 21) ^ 3 * (3 / 2 ^ 256 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
  · have k := b.2.1 (Fin a) account beacon (2 ^ 20) (2 ^ 20) W ε h0 hε
    have ha : (a : ℝ) ≤ 2 ^ 40 := by exact_mod_cast ha
    refine ⟨fun A c => (k.1 A _ c).trans ?_, fun A q d h c hq => (k.2 A q d h c).trans ?_⟩ <;>
      rw [Fintype.card_fin, show ((2 ^ 20 : ℕ) : ℝ) = 2 ^ 20 by norm_num, add_assoc _ _ (2 ^ 20 * _)] <;> refine add_le_add_right ?_ _
    · rw [show ((2 ^ 100 : ℕ) : ℝ) = 2 ^ 100 by norm_num]
      calc _ ≤ (2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 40) ^ 2 * (3 / 2 ^ 256 : ℝ) +
            2 ^ 20 * ((2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 40) / 2 ^ 256) := by gcongr
        _ ≤ _ := by norm_num
    · have hq : ((q + h : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
      have n : ((q + h : ℕ) : ℝ) + 2 ^ 20 * v + a ≤ 2 ^ 60 + 2 ^ 42 := by linarith
      calc _ ≤ 6 / 2 ^ 38 + 2 ^ 20 * (2 * (2 ^ 60 + 2 ^ 42) / 2 ^ 128 : ℝ) := add_le_add (cubes (by positivity) n) (by gcongr)
        _ ≤ _ := by norm_num
  · have k := b.2.2 (2 ^ 20) N χ want _ hχ (by positivity)
    refine ⟨fun A c => (show _ ≤ _ from k.1 A _ c).trans ?_, fun A q d h c hq => (show _ ≤ _ from k.2 A q d h c).trans ?_⟩ <;>
      rw [show ((2 ^ 20 : ℕ) : ℝ) = 2 ^ 20 by norm_num, add_assoc] <;> refine add_le_add_right ?_ _
    · rw [show ((2 ^ 100 : ℕ) : ℝ) = 2 ^ 100 by norm_num]
      calc _ ≤ (2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 20) ^ 2 * (3 / 2 ^ 256 : ℝ) + (2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 20) * (1 / 2 ^ 200) := by
            gcongr
        _ ≤ _ := by norm_num
    · have hq : ((q + h : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
      have n : ((q + h : ℕ) : ℝ) + 2 ^ 20 * v + 2 ^ 20 ≤ 2 ^ 60 + 2 ^ 42 := by linarith
      have := cubes (by positivity) n; have := guesses n
      linarith [show (6 / 2 ^ 38 + 2 * (1 / 2 ^ 60) : ℝ) ≤ 1 / 2 ^ 35 by norm_num]
theorem games : Games := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => ⟨fun _ => rfl, rfl⟩⟩⟩
theorem page : Spelled ∧ Games ∧ AtPage := ⟨spelled, games, fun X Msg _ =>
  ⟨fun e s h => full _ (main.2.2.2.1 X Msg e s) h, fun e h k => full _ (main.2.2.2.2 X Msg e h k) (by omega)⟩⟩
end Vrf.Hash.Bias.Witness
