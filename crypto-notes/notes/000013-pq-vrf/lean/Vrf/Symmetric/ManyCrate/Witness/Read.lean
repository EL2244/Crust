import Vrf.Symmetric.ManyCrate.Proof.Joined
/-! # The claims read as written for any number of owners, and the wrappers are what they say -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Common Vole Vole.Cipher Qrom Quantum Quantum.Puncture Quantum.Textbook Fintype
open Vrf.Core hiding Played
open Keys (Key)
set_option exponentiation.threshold 400

/-- The bounds, with all counts free and each term written out. -/
def Written : Prop := (∀ m, keyErr m = (2 * m + m * (m - 1) / 2) / 2 ^ 128) ∧ keyErr (2 ^ 64) ≤ 1 / 2 + 1 / 2 ^ 63 ∧
  ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m q d h n : ℕ), u.Crate → u.Wired →
  let E := beside (aesWorld In u) (.random fun _ : Point In => unif Dg); let S := probed In u m; let T := probedOn In u m
  let G := (crate In u).system ((crate In u).lasting m false true); let v := nvHide (params In u)
  let e ν := quantumErr (params In u) ν n (work q d (h + 1280 * m + n * npHide (params In u) : ℕ))
  let W := work q (max d (n + 2 : ℕ)) (h + 1280 * m + n * (2 * v) + 1 : ℕ)
  let p B := T.chance (idealWorld expand In (ideal _)) (T.predicts (q + 1)) B
  let γ B := T.chance (beside (aesWorld In u) (.fixed (both Ascon.P))) (T.predicts (q + 1)) B - p B
  let rt ν A := √((4 * d + 1) * (S.chance (aesWorld In u) (S.predicts (q + 1)) (predictor ν A) + e ν))
  (∀ ν (A : Foe In u m), 0 < ν → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
    (honestly In u m).delta E (fun _ => unif Dg) A.shadow ≤ rt ν A + keyErr m ∧
    ∀ pk, Qrom.Counted S.mark onZ (2 ^ ν) q d (640 * m + 2 ^ ν * (h + n * (2 * v))) (predictor ν A pk) ∧ Law.Calls asks (predictor ν A pk) n) ∧
  (∀ ν (A : QuantumTester In u m), 0 < ν → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
    |G.pseudorandom E (fun _ => unif Dg) A.shadow| ≤ rt ν (answering A true) + rt ν (answering A false) + 2 * keyErr m) ∧
  ∀ z : ℝ, n ≤ 2 ^ 64 ∧ z = 1 / 2 ^ 34 + m * card In / 2 ^ 320 ∨ n ≤ 2 ^ 32 ∧ z = 1 / 2 ^ 54 + m * card In / 2 ^ 320 →
    n + m < 2 ^ 64 → W ≤ 2 ^ 122 →
    (∀ A : Caller In u m, A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
      (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) →
      let B := predictorOn A 2; let δ := (honestly In u m).delta E (fun _ => unif Dg) A.real.shadow
      p B + e 2 ≤ 499 * W / 2 ^ 128 + z ∧ δ ≤ √((4 * d + 1) * (499 * W / 2 ^ 128 + z + γ B)) + keyErr m ∧
      ((4 * d + 1) * W ≤ 2 ^ 117 → (4 * d + 1) * z ≤ 1 / 2 ^ 8 → δ ≤ 1 / 2 + √((4 * d + 1) * γ B) + keyErr m)) ∧
    ∀ A : TesterOn In u m, A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
      (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) →
      let r b := √((4 * d + 1) * (499 * W / 2 ^ 128 + z + γ (predictorOn (A.answering b) 2)))
      |G.pseudorandom E (fun _ => unif Dg) A.real.shadow| ≤ r true + r false + 2 * keyErr m
theorem written : Written := by
  refine ⟨fun m => by rw [keyErr, Nat.cast_choose_two], by rw [keyErr, Nat.cast_choose_two]; norm_num, fun In _ u _ _ m q d h n a b => ?_⟩
  intro E S T G v e W p γ rt
  refine ⟨fun ν A c f g => ⟨(crateQuantum In u m ν A q d h n a b c f g).2, fun pk =>
    ⟨(predictorLifts In u m ν A q d h n a b c f g pk).2.1, (predictorLifts In u m ν A q d h n a b c f g pk).2.2.1⟩⟩,
    fun ν A c f g => (crateTester In u m ν A q d h n a b c f g).2, fun z hz hm hW => ?_⟩
  rcases hz with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
  · exact ⟨fun A f g => crateJoined In u m A q d h n a b f g hm (64, 34) (by simp) hn hW,
      fun A f g => testerJoined In u m A q d h n a b f g hm (64, 34) (by simp) hn hW⟩
  · exact ⟨fun A f g => crateJoined In u m A q d h n a b f g hm (32, 54) (by simp) hn hW,
      fun A f g => testerJoined In u m A q d h n a b f g hm (32, 54) (by simp) hn hW⟩

/-- The game is the crate's for m owners. A padded check reads the key and the pads of the entry it names. The predictor only runs the
attacker, and each branch of its answers is as written. -/
def Wrappers : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m ν : ℕ) (pk : Fin m → PK),
  outputs In u m = (crate In u).system ((crate In u).lasting m false true) ∧
  honestly In u m = Normal.toScheme (Normal.honest (valued In u m) Dg id Normal.named) ∧
  (∀ k a e j f y, (probed In u m).peek pk (.inl (.inr (e, j, f, y))) (k, a) =
    pure (if a e j + f (k e.1) = y then some (k e.1, a e) else none)) ∧
  (∀ (k : Fin m → Key) (a : Fin m × In → Padded.Pads (params In u)) e,
    (∀ δ, padded (In := In) (some (k, a)) (.inl (e, δ)) = if offset (k e.1) = δ then some (k e.1, a e) else none) ∧
    ∀ j f y, padded (some (k, a)) (.inr (e, j, f, y)) = if a e j + f (k e.1) = y then some (k e.1, a e) else none) ∧
  (∀ A : Foe In u m, predictor ν A pk = do
    let d ← left (each m fun i => (frameOf In u).read (pk i)); let t ← sample (unif (Own In m))
    Prod.fst <$> ((watching (front pk t) (guess pk) (fun g => call (R := Inner In u m) (.inr (.inr g))) (A.tree pk) []).shadow
      (Unrolled.beside unflag 0 A.start)).serve (back pk ν d) []) ∧
  (∀ L r, guess (In := In) (u := u) pk L (.inr r) = none) ∧ (∀ L g, guess (In := In) (u := u) pk L (.inl (.inl (.inl g))) = none) ∧
  (∀ t L e, front (In := In) (u := u) pk t (.inr (.output e)) L = pure (some (t.2 (.inr e)), L)) ∧
  (∀ t z, front (In := In) (u := u) pk t (.inl (.inr z)) [] = pure (t.2 (.inl z), [])) ∧
  (∀ sd c, trials (In := In) (u := u) (m := m) sd (.inl (.inl c)) = Core.left (call c)) ∧
  (∀ (sd : Fin m → _) (s : St In) g, (∀ i, sd i ≠ s.pk.1) → trials (In := In) (u := u) sd (.inr (.inl (s, g))) = pure none) ∧
  (∀ (sd : Fin m → _) (s : St In) g, (∀ i, sd i ≠ s.pk.1) → trials (In := In) (u := u) sd (.inr (.inr (s, g))) = pure none) ∧
  (∀ (sd : Fin m → _) (s : St In) j φ y i, Function.Injective sd → sd i = s.pk.1 → ∃ f, trials (u := u) sd (.inr (.inr (s, j, φ, y))) =
    .ask (.inr (.peek (.inl (.inr ((i, s.x), j, fun k => φ (witness s k), y))))) f) ∧
  (∀ (A : QuantumTester In u m) b, answering A b = A.inside ((outputs In u m).answers (fun _ => unif Dg) b)) ∧
  (∀ A : Caller In u m, A.real = ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩) ∧
  ∀ A : TesterOn In u m, A.real = ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩
theorem wrappers : Wrappers := fun In _ u _ _ m ν pk => by
  refine ⟨rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => ⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun t z => ?_, fun _ _ => rfl, fun sd s g e => ?_, fun sd s g e => ?_, fun sd s j φ y i h e => ?_, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl⟩
  · simp only [front]; cases holder pk z.1.1 <;> simp
  · simp [trials, holder, e]
  · simp [trials, holder, e]
  · simp only [trials]; rw [← e, holder_self h]; exact ⟨_, rfl⟩
end Vrf.Symmetric.AsconVrf.Owners
