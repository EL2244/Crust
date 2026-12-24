import Vrf.Symmetric.ManyCrate.Proof.Top
import Vrf.Symmetric.Crate.Witness.Pins
/-! # The premises hold for two owners, and the game and the reduction mean what they say -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Common Vrf.Core Vole Vole.Cipher Quantum
open Keys (Key)

/-- One slot with one layer on H′ at the second owner's key, then a request to each of two owners. -/
def busy (u : Setting) : Foe Bool u 2 :=
  ⟨{ X := Unit, V := Dg, W := Unit, K := 1 }, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inl (.inr ((k 1, true), 0))) .ret)
    (.ask (.inr (.act (.prove 0 true ()))) fun _ => .ask (.inr (.act (.prove 1 false ()))) fun r => .ret r.1.isSome)⟩
theorem busy_fits (u : Setting) : (busy u).Caps Sum.isLeft 1 1 1 0 ∧ ∀ k, Law.Calls Sum.isRight ((busy u).tree k).skel 2 := by
  refine ⟨⟨?_, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun k => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  unfold busy
  rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
/-- At each of the crate's sets this attacker meets the premises and fails smaller counts, and the bound and the counts of the
predictor read as written here. -/
def Applied : Prop := ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ (u : Setting) (_ : Fintype (Pt (params Bool u)))
  (_ : Fintype (St Bool)), u.b = s.2.1 ∧ u.Crate ∧ u.Wired ∧ ¬ (busy u).Caps Sum.isLeft 1 0 0 0 ∧
  (∀ k, ¬ Law.Calls Sum.isRight ((busy u).tree k).skel 1) ∧ let S := probed Bool u 2; let B := predictor 2 (busy u)
  (honestly Bool u 2).Still (fun _ => unif Dg) 3 ∧
  (honestly Bool u 2).delta (beside (aesWorld Bool u) (.random fun _ => unif Dg)) (fun _ => unif Dg) (busy u).shadow ≤
    √(5 * (S.chance (aesWorld Bool u) (S.predicts 2) B + quantumErr (params Bool u) 2 2 (work 1 1 (2560 + 2 * npHide (params Bool u) : ℕ)))) +
      5 / 2 ^ 128 ∧
  ∀ pk, Qrom.Counted S.mark tests 6 3 3 (24 * nvHide (params Bool u)) (B pk) ∧
    Qrom.Counted S.mark onZ 4 1 1 (1280 + 16 * nvHide (params Bool u)) (B pk) ∧ Law.Calls asks (B pk) 2 ∧
    Qrom.Counted S.mark (· matches .inl (.inl _) | .inr (.output _) | .inr (.peek (.inr _))) 1 3 3 10 (B pk)
theorem applied : Applied := fun s hs => by
  obtain ⟨u, a, b, c, d⟩ := secretPremises.1 s hs
  have e : Finite (St Bool) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have f : Finite (Pt (params Bool u)) := finite_pt _
  let _ := Fintype.ofFinite (St Bool); let _ := Fintype.ofFinite (Pt (params Bool u))
  have q := crateQuantum Bool u 2 2 (busy u) 1 1 0 2 b c two_pos (busy_fits u).1 (busy_fits u).2
  have l := predictorLifts Bool u 2 2 (busy u) 1 1 0 2 b c two_pos (busy_fits u).1 (busy_fits u).2
  refine ⟨u, inferInstance, inferInstance, a, b, c, fun h => absurd (h.2 fun _ => (0 : PK)).2.1 (by simp [busy]),
    fun k h => absurd (h.2 (none, ())).1 (Nat.not_succ_le_zero 0), q.1, q.2.trans_eq ?_, fun pk => ⟨counted_eq (l pk).1 rfl rfl (by ring),
      counted_eq (l pk).2.1 rfl rfl (by ring), (l pk).2.2.1, (congrArg (Qrom.Counted _ · 1 3 3 10 _) (funext fun c => by
        rcases c with (c | c) | c | c | c | c <;> first | rfl | exact c.elim)).mp (l pk).2.2.2⟩⟩
  simp only [root, keyErr]; norm_num
/-- The tester's bound is two roots and twice the error of keys, which is that of one owner at m = 1 and 2^-64 at most up to 2^32 owners. -/
def Sums : Prop := keyErr 1 = 2 / 2 ^ 128 ∧ (∀ m ≤ 2 ^ 32, keyErr m ≤ 1 / 2 ^ 64) ∧ 1 / 4 ≤ keyErr (2 ^ 64) ∧
  ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (A : QuantumTester In u 2) (q d h n : ℕ),
  u.Crate → u.Wired → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
  (∀ b, (answering A b).Caps Sum.isLeft 1 q d h) ∧ (∀ b k, Law.Calls Sum.isRight ((answering A b).tree k).skel n) ∧
  |(outputs In u 2).pseudorandom (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.shadow| ≤
    root 2 (answering A true) q d h n + root 2 (answering A false) q d h n + 10 / 2 ^ 128
theorem sums : Sums := by
  refine ⟨by norm_num [keyErr], fun m hm => ?_, by rw [keyErr, Nat.cast_choose_two]; norm_num, fun In _ u _ _ A q d h n a b c e => ?_⟩
  · have : (m : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hm
    have z : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [keyErr, Nat.cast_choose_two, div_le_iff₀ (by positivity)]; nlinarith
  · have := crateTester In u 2 2 A q d h n a b two_pos c e
    exact ⟨fun b => (this.1 b).1, fun b => (this.1 b).2, this.2.trans_eq (by norm_num [keyErr])⟩
/-- Peeks pass just for the owner they name. A listed value wins unless that owner was asked for it. -/
def ProbedPins : Prop := ∀ (In : Type) [Fintype In] (u : Setting) (m : ℕ) (g) (pk : Fin m → PK) (k : Fin m → Key) (i : Fin m) (x : In),
  let S := probed In u m; let y := fn (k i) (g (.inl (.inr (pk i, x))))
  (∀ a δ, fixed g (S.peek pk (.inl (.inl ((i, x), δ))) (k, a)) = .pure (if offset (k i) = δ then some (k i, a (i, x)) else none)) ∧
  (∀ a v, fixed g (S.peek pk (.inr ((i, x), v)) (k, a)) = .pure (decide (y = v))) ∧
  (∀ j f v, Core.mass (unif (Padded.Pads (params In u)))
    {b | fixed g (S.peek pk (.inl (.inr ((i, x), j, f, v))) (k, fun _ => b)) ≠ .pure none} = 1 / 2 ^ 128) ∧
  (∀ a v, fixed g (S.predicts 1 [((i, x), v)] (pk, (k, a), [])) = .pure (y = v) ∧
    fixed g (S.predicts 1 [((i, x), v)] (pk, (k, a), [⟨.output (i, x), some y⟩])) = .pure False ∧
    ∀ j r, j ≠ i → fixed g (S.predicts 1 [((i, x), v)] (pk, (k, a), [⟨.output (j, x), r⟩])) = .pure (y = v)) ∧
  S.start = do
    let y ← each m fun _ => (frameOf In u).keygen; let a ← sample (unif _); pure (fun i => (y i).1, fun i => (y i).2, a)
theorem probedPins : ProbedPins := fun In _ u m g pk k i x => by
  refine ⟨fun _ _ => rfl, fun _ _ => congrArg PMF.pure (decide_eq_decide.2 Iff.rfl), fun j f v => ?_, fun a v => ⟨?_, ?_, fun j r h => ?_⟩, ?_⟩
  · rw [← Padded.share (params In u) ⟨pk i, x, 0, 0, 0, ()⟩ j (fun _ => f (k i)) v 0]
    congr 1; ext b
    have one {α : Type} (r : Option α) : (PMF.pure r ≠ .pure none) ↔ r.isSome := by
      cases r; · simp
      · exact iff_of_true (fun e => by have := congrArg PMF.support e; simp at this) rfl
    exact (one _).trans (by simp [Padded.Trial.Passes])
  · exact congrArg PMF.pure (by simp [Core.System.Fresh, System.Opened])
  · exact congrArg PMF.pure (by simp [Core.System.Fresh])
  · exact congrArg PMF.pure (by simp [Core.System.Fresh, System.Opened, h.symm])
  · exact bind_map_left ..
/-- For distinct seeds, a call of H′ is a guess for the owner of its key until that entry is open, and for no one under another key. A
request opens the entry it names, a test goes to the owner of the seed, and a check is passed on. -/
def Branches : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] (m ν : ℕ) (pk : Fin m → PK) (i : Fin m) (x : In) v,
  (Function.Injective fun i => (pk i).1) →
  guess (u := u) pk [] (.inl (.inr ((pk i, x), v))) = some ((i, x), v) ∧
  (∀ j (s : St In), s.x = x → guess (u := u) pk [(j, s)] (.inl (.inr ((pk i, x), v))) = if j = i then none else some ((i, x), v)) ∧
  (∀ p L, (∀ j, pk j ≠ p) → guess (u := u) pk L (.inl (.inr ((p, x), v))) = none) ∧
  (∀ s : St In, s.pk = pk i → guess (u := u) pk [] (.inl (.inl (.inr (.inl (.salt s.name))))) = some ((i, s.x), s.y)) ∧
  (∀ t L, ∃ f, front (u := u) pk t (.inr (.act (.prove i x ()))) L = .ask (.inr (.inl (i, x))) f) ∧
  (∀ (s : St In) δ, s.pk = pk i → ∃ f, trials (u := u) (fun i => (pk i).1) (.inr (.inl (s, δ))) = .ask (.inr (.peek (.inl (.inl ((i, s.x), δ))))) f) ∧
  (∀ d l, ∃ f, back (u := u) pk ν d (.inr (.inl (i, x))) l = .ask (.inr (.output (i, x))) f) ∧
  ∀ d l, back (u := u) pk ν d (.inr (.inr ((i, x), v))) l = .ask (.inr (.peek (.inr ((i, x), v)))) fun b => .ret (b, l)
theorem branches : Branches := fun In _ u _ m ν pk i x v h => by
  have inj : Function.Injective pk := fun a b e => h (congrArg (·.1) e)
  refine ⟨by simp [guess, holder_self inj], fun j s e => ?_, fun p L e => ?_, fun s e => ?_, fun _ _ => ⟨_, rfl⟩, fun s δ e => ?_,
    fun _ _ => ⟨_, rfl⟩, fun _ _ => rfl⟩
  · by_cases a : j = i <;> simp [guess, holder_self inj, e, a]
  · simp [guess, holder, e]
  · simp only [guess, show s.name.pk = pk i from e, holder_self inj, Option.bind_some]
    exact if_pos ⟨rfl, by simp⟩
  · simp only [trials, e]; rw [holder_self h]; exact ⟨_, rfl⟩
end Vrf.Symmetric.AsconVrf.Owners
