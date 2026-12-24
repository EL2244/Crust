import Vrf.Hash.Signed.Main
import Vrf.Hash.Clock.Main
/-! # Pins, witnesses and controls -/
noncomputable section
namespace Vrf.Hash.Signed.Witness
open Classical Common Quantum Quantum.Textbook Clock Lottery
/-- Under each hash, a claim counts exactly if its ticket passes under the lottery's key and its signature leads to the key's root. -/
def Verified : Prop := ∀ (X Msg Pk ι : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X)
  (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk (k : ℕ) (on : ι → Key s × Node × Beacons) (l : Fin k → ι × Claim T s Msg) g,
  fixed g (accepted T f E pk on l) = .pure (List.ofFn fun j => let c := (l j).2; let u := on (l j).1
    if root (M := Id) (g ∘ E u.1.2.1) c.1.1 (pk (u.1.1, u.1.2.2), c.2.1) c.2.2 = some (u.1.2.2 (s.tree (c.2.2.key c.1.1))) then
      Option.map (((l j).1, c.1.1.val), ·) (T.verify (M := Id) (g ∘ f) u.1.1 u.2.1 u.2.2 c.1.1 c.1.2.1 c.1.2.2) else none).reduceOption
/-- A ticket that passes, with the signature that the owner releases in its slot, is accepted with its output. -/
def Honest : Prop := ∀ (X Msg Pk : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X)
  (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk g key ρ x a β (c : T.Claim) m σ y l,
  let z := keygen (M := Id) (g ∘ E ρ) x; let u := after (g ∘ E ρ) z.2 l
  T.verify (M := Id) (g ∘ f) key a β c.1 c.2.1 c.2.2 = some y → u.now = c.1 → u.now < s.N →
  (sign (M := Id) (g ∘ E ρ) u (pk (key, z.1), m)).1 = some σ →
  fixed g (accepted T f E pk (fun _ => ((key, ρ, z.1), a, β)) fun _ : Fin 1 => ((), c, m, σ)) = .pure [(((), c.1), y)]
/-- The signers are the owners of Theorem 7, and the prices of the page cover theirs. -/
def Signers : Prop :=
    (∀ (I X Msg Pk Aux : Type) (s : Shape) n (e : Fin n → Clock.Point s (Pk × Msg) ↪ X) (other : I → Fin n → Calls X Aux) pk,
  let S := signers e other pk; let C i u := clocked (Msg := Msg) (oracle (e u)) (.listed (other i u) pk)
  (∀ i, S.first i = (fun y => (y.1, ⟨i, y.2⟩)) <$> (Crowd.game (C i)).first ()) ∧ ∀ j i τ,
    let up {γ : Type} (r : γ × (C i j).Time) : γ × S.σ := (r.1, ⟨i, Function.update τ j r.2⟩)
    (∀ m, S.answer (j, .sign m) ⟨i, τ⟩ = up <$> (C i j).answer (.sign m) (τ j)) ∧
    S.answer (j, .tick) ⟨i, τ⟩ = up <$> (C i j).answer .tick (τ j) ∧ S.answer (j, .steal) ⟨i, τ⟩ = up <$> (C i j).answer .steal (τ j)) ∧
  makes (eights 13) = 50356241 ∧ serves (eights 13) = 77841 ∧ makes (eights 13) + oneBeacon.makes ≤ 2 ^ 26 ∧ oneBeacon.shape.L = 1498
/-- The joint game runs G and then S, and sends each call to its owner. The budgets mark hashes and requests. -/
def Joined : Prop := ∀ (I X Q α β : Type) (R : Q → Type) (S : Side I X) (G : Code I R α Unit (fun _ : X => Node) β),
  (S.beside G).first () = (G.first () >>= fun y => (fun z => ((y.1, z.1), z.2, y.2)) <$> S.first y.1) ∧
  (∀ c u v, (S.beside G).host (.inl c) (u, v) = (fun r => (r.1, u, r.2)) <$> G.host c v) ∧
  (∀ c u v, (S.beside G).host (.inr c) (u, v) = (fun r => (r.1, r.2, v)) <$> S.answer c u) ∧
  (∀ a u v, (S.beside G).last a (u, v) = G.last a v) ∧ ∀ o q d h r (A : S.Player R α),
    (Side.Counts o h r A ↔ ∀ i, Law.Calls (Sum.elim o fun _ => false) (A i) h ∧ Law.Calls Sum.isRight (A i) r) ∧
    (Side.Plays o q d h r A ↔ Delay.Plays (Sum.elim o fun _ => false) q d h A ∧ ∀ i, Law.Calls Sum.isRight (A i) r) ∧
    (Side.Counts o h r A → Side.Plays o 0 0 h r A)
/-- A program that does nothing, and an attacker that never turns to it. -/
@[reducible] def idle (I X : Type) : Side I X := ⟨Unit, Unit, Empty, fun _ => Unit, fun _ => pure ((), ()), nofun⟩
def deaf {I X Q α : Type} {R : Q → Type} (A : I → Prog Q R α) : (idle I X).Player R α :=
  fun y => (A y.1).via fun c => .ask (Sum.inl c) .ret
/-- Beside the idle program the games on secrecy and the ideal chance on bias are those of Theorem 3. An owner that
publishes its seed loses there: the attacker is always right, and half of the time in the ideal game. -/
def Idle : Prop := ∀ (X : Type) (f : Hash.Point Node Node Draw ↪ X), (∀ I, (idle I X).Costs 0 0) ∧
  (∀ (T : Terms) n (account : Fin n → Node) A, real T f _ account (deaf A) = T.real f account A ∧
    ideal T f _ account (deaf A) = (T.named f account).ideal T A) ∧
  (∀ (T : Terms) s a (N α : Type) χ W (A : Bias.Owner X Node (Entry s a N) Beacons α),
    allowed T _ χ W (deaf fun _ => A) = T.allowed χ W A) ∧
  (rom X).Pr (((idle _ X).beside (careless f)).run (deaf (seer f)) ()) = 1 ∧ ideal _ f _ (fun _ _ => 0) (deaf (seer f)) = 1 / 2
/-- A program that hashes on request. -/
@[reducible] def relay (X : Type) : Side Unit X := ⟨Unit, Unit, X, fun _ => Node, fun _ => pure ((), ()), fun x u => (·, u) <$> call x⟩
/-- Requests must be paid for: one request and no hash cost the reduction one hash. -/
def Paid : Prop := ∀ (X : Type) (x : X), let A : (relay X).Player (fun _ : X => Node) Node := fun _ => .ask (.inr x) .ret
  (relay X).Costs 0 1 ∧ ¬ (relay X).Costs 0 0 ∧ Side.Counts (fun _ => true) 0 1 A ∧ ¬ Side.Counts (fun _ => true) 0 0 A ∧
  ¬ Law.Calls (fun _ => true) (((relay X).inside call).run A ()) 0
/-- The games on forks and bias score the signed verifier's list, and the claims bind each budget. -/
def Scored : Prop := ∀ (X Msg Pk N : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X)
  (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk (k a : ℕ),
  (∀ σ, forks T f E pk (idle _ X) k (fun _ => pure σ) = pr (random (accepted T f E pk (fun _ => σ.1) σ.2)) T.Forked) ∧
  (∀ (χ : Entry s a N → PMF Beacons) W A, steers T f E pk _ χ W k (deaf fun _ => A) = Terms.steersWith χ W
    (fun z => accepted T f E pk fun i => (((z.1.1 i).1, z.1.2.1 i), (z.1.1 i).2, z.2)) A) ∧
  (∀ (S : Side Unit X) c b (P : Bool → S.Player (fun _ : X => Node) N → ℝ → Prop), Both S (fun _ => true) c b P ↔
    (∀ A h r, Side.Counts (fun _ => true) h r A → P false A (h + c + b * r)) ∧
    ∀ A q d h r, Side.Plays (fun _ => true) q d h r A → P true A (q + h + c + b * r)) ∧
  ∀ n (S : Side (Fin n → Node) X) account b, Near T f S account b ↔
    ∀ A q d h r, Side.Plays Sum.isLeft q d h r A → |real T f S account A - ideal T f S account A| ≤ b q d h r
/-- The page's figures at the inputs of the Rust crate and of ref.py, where the key is the lottery's, the salt and the root. -/
def Stated : Prop := let T := oneBeacon; let s := eights 13
  ∀ L, L + 4 < 2 ^ 64 → ∃ (E : Half → Clock.Point s ((Str 32 × Str 16) × Short L) ↪ Bytes) (f : Hash.Point Node Node Draw ↪ Bytes),
  (∀ ρ p, E ρ p = (p.keyed ρ).bytes ρ) ∧ ⇑f = Lottery.bytes ∧ ∀ (n : ℕ) (ρ : Fin n → Half),
  let pk (y : Node × s.Roots) : Str 32 × Str 16 := (y.1, y.2 ⟨0, by decide⟩)
  let S := signers (fun u => E (ρ u)) (fun (_ : Unit) _ => (ChainTree.scheme f T.shape).keygen) fun y => pk (y.1.1, y.2)
  let S' := signers (fun u => E (ρ u)) (fun y u => pure (y u)) pk
  let N (q : ℝ) (r k : ℕ) : ℝ := q + (n * 2 ^ 26 : ℕ) + (2 ^ 17 : ℕ) * r + k * T.checks
  (∀ k A (h r : ℕ), Side.Counts (fun _ => true) h r A → forks T f E pk S k A ≤ 3 * N h r k ^ 2 / 2 ^ 256) ∧
  (∀ k A (q d h r : ℕ), Side.Plays (fun _ => true) q d h r A → forks T f E pk S k A ≤ 30 * N (q + h) r k ^ 3 / 2 ^ 256) ∧
  (∀ (a k : ℕ) (χ : Entry s a Unit → PMF Beacons) W (μ : ℝ), 0 ≤ μ → (∀ z y, pr (χ z) (· 0 = y) ≤ μ) →
    let e A := allowed T S χ W A + a * T.slots * T.slip
    (∀ A (h r : ℕ), Side.Counts Sum.isLeft h r A → steers T f E pk S χ W k A ≤ e A +
        (N h r k + a) ^ 2 * (3 / 2 ^ 256) + (N h r k + a) * μ) ∧
    ∀ A (q d h r : ℕ), Side.Plays Sum.isLeft q d h r A → √(steers T f E pk S χ W k A) ≤
      √(e A) + √(10 * (N (q + h) r k + a) ^ 3 * (3 / 2 ^ 256)) + 2 * √((N (q + h) r k + a) * μ)) ∧
  ∀ account A q d h r, n ≤ 2 ^ 36 → r ≤ 2 ^ 64 → Side.Plays Sum.isLeft q d h r A →
    |real T f S' account A - ideal T f S' account A| ≤ 2 * √(q * d) / 2 ^ 64 + (h + 1) / 2 ^ 128 + 2 ^ (-140 : ℤ)

theorem stated : Stated := fun L l => by
  choose E h using fun ρ : Half => many_witnesses.2.1 (eights 13) 1 32 16 L (fun _ => ρ) l
  refine ⟨fun ρ => E ρ 0, ⟨_, Lottery.encoded⟩, fun ρ => (h ρ).1 0, rfl, fun n ρ => ?_⟩
  intro pk S S' N
  obtain ⟨⟨a, b⟩, c⟩ := lottery.2.2 _ _ _ ⟨_, Lottery.encoded⟩ (fun ρ => E ρ 0) pk n ρ
  refine ⟨fun k A h r u => (a k).1 A h r u, fun k A q d h r u => (a k).2 A q d h r u,
    fun a k χ W μ h0 hμ => ?_, fun account A q d h r hn hr u => (c account hn A q d h r u).trans ?_⟩
  · have := b Unit a k χ W μ h0 fun z j hj y => by
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      exact hμ z y
    exact ⟨fun A h r u => this.1 A h r u,
      fun A q d h r u => this.2 A q d h r u⟩
  · have : (r : ℝ) / 2 ^ 64 ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hr)
    dsimp only; gcongr
theorem verified : Verified := fun X Msg Pk ι s T f E pk k on l g => by
  have a (key : Key s) (t m σ) :
      fixed g (signs E pk key t m σ) = .pure (decide (root (M := Id) (g ∘ E key.2.1) t (pk (key.1, key.2.2), m) σ =
      some (key.2.2 (s.tree (σ.key t))))) := by
    have := sim_root (Sim.fixed g) (H := oracle (E key.2.1)) (H' := g ∘ E key.2.1) (fun _ => rfl) t (pk (key.1, key.2.2), m) σ
    rw [signs]; dsimp only; rw [fixed_bind, show fixed g _ = _ from this, PMF.pure_bind]
    cases root (M := Id) (g ∘ E key.2.1) t (pk (key.1, key.2.2), m) σ with
    | none => exact congrArg PMF.pure (by simp)
    | some r => exact congrArg PMF.pure (decide_eq_decide.2 ⟨fun e => congrArg some e.symm, fun e => (Option.some.inj e).symm⟩)
  rw [accepted, fixed_bind, fixed_each g fun j => by rw [fixed_map, Terms.fixed_verify, PMF.pure_map], PMF.pure_bind, fixed_bind,
    fixed_each g fun j => a .., PMF.pure_bind]
  simp only [decide_eq_true_eq]; rfl
theorem honest' : Honest := fun X Msg Pk s T f E pk g key ρ x a β c m σ y l v n w r => by
  have := (honest.1 s _ (g ∘ E ρ) x l _ σ w r).1
  rw [n] at this
  rw [verified]; simp [this, v, List.reduceOption]
theorem inside_deaf {I X Q α : Type} {R : Q → Type} (hash : X → Prog Q R Node) (A : I → Prog Q R α) :
    ((idle I X).inside hash).run (deaf A) = A := funext fun i => by
  show ((A i).via _).serve _ _ >>= _ = _
  induction A i with
  | ret x => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem idles : Idle := fun X f => by
  refine ⟨fun _ => ⟨fun _ => True, fun _ => ⟨trivial, trivial⟩, nofun⟩, fun T n account A => ⟨?_, by rw [ideal, inside_deaf]⟩,
    fun T s a N α χ W A => ?_, ?_, ?_⟩
  · rw [real, joint _ (fun x => .ask (Sum.inl x) .ret) _ _ fun _ _ => rfl, inside_deaf]; rfl
  · rw [allowed, joint _ (fun x => .ask (Sum.inl x) .ret) _ _ fun _ _ => rfl, inside_deaf, late_eq]; rfl
  · rw [joint _ (fun x => .ask (Sum.inl x) .ret) _ _ fun _ _ => rfl, inside_deaf]; exact (variants.2.2.2.2.2 X f).2.1
  · rw [ideal, inside_deaf]; exact ((variants.2.2.2.2.2 X f).2.2.2 _).1
theorem paid : Paid :=
    fun X x => ⟨⟨fun _ => True, fun _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => trivial⟩⟩,
  fun ⟨_, a, b⟩ => absurd (b x () (a ()).2).1.1 Nat.one_pos.not_ge, fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩,
  fun h => absurd (h ((), ())).2.1 (by simp), fun h => absurd h.1 Nat.one_pos.not_ge⟩
theorem wired : Verified ∧ Honest ∧ Signers ∧ Joined ∧ Idle ∧ Paid ∧ Scored ∧ Stated := by
  refine ⟨verified, honest', ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ _ => ⟨fun _ => Functor.map_map .., Functor.map_map ..,
    Functor.map_map ..⟩⟩, prices.1, prices.2, by rw [prices.1]; decide, by decide⟩, fun _ _ _ _ _ _ S G => ⟨?_, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ A => ⟨.rfl, .rfl, fun h => ⟨(Delay.playsAll ..).1 A _ fun i => (h i).1,
    fun i => (h i).2⟩⟩⟩, idles, paid, fun X _ _ _ _ T f E pk k a => ⟨fun σ => rom_map .., fun χ W A => ?_, fun _ _ _ _ => .rfl,
    fun _ _ _ _ => .rfl⟩, stated⟩
  · simp only [Side.beside, bind_pure_comp]
  · rw [steers, joint _ (fun x => .ask (Sum.inl x) .ret) _ _ fun _ _ => rfl, inside_deaf, late_eq]; rfl
end Vrf.Hash.Signed.Witness
