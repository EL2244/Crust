import Vrf.Hash.Signed.Witness.Wired
/-! # The games beside each program, and the claims written out -/
noncomputable section
namespace Vrf.Hash.Signed.Witness
open Classical Common Quantum Quantum.Textbook Clock Lottery
/-- The reduction runs S with `hash`, passes the game's calls on and returns the attacker's result. The price covers each hash of S. -/
def Inside : Prop := ∀ (I X Q α : Type) (R : Q → Type) (S : Side I X) (hash : X → Prog Q R Node),
  let M := S.inside (α := α) hash
  (∀ i, M.first i = (fun z => ((i, z.1), z.2)) <$> (S.first i).via hash) ∧ (∀ c u, M.host (.inl c) u = (·, u) <$> call c) ∧
  (∀ c u, M.host (.inr c) u = (S.answer c u).via hash) ∧ (∀ a u, M.last a u = pure a) ∧
  ∀ a b, S.Costs a b ↔ ∃ reach : S.σ → Prop, (∀ i, Law.Calls (fun _ => true) (S.first i) a ∧ Leaves (reach ·.2) (S.first i)) ∧
    ∀ c u, reach u → Law.Calls (fun _ => true) (S.answer c u) b ∧ Leaves (reach ·.2) (S.answer c u)
/-- Beside each S and for each attacker, the five chances are those of Theorem 3 against the reduction, with the signed verifier. -/
def Against : Prop := ∀ (X Msg Pk N α : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X)
  (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk (k a : ℕ),
  (∀ (S : Side Unit X) A, forks T f E pk S k A =
    pr (random ((S.inside call).run A () >>= fun σ => accepted T f E pk (fun _ => σ.1) σ.2)) T.Forked) ∧
  (∀ (S : Side Unit X) (χ : Entry s a N → PMF Beacons) W,
    (∀ A, steers T f E pk S χ W k A = Terms.steersWith χ W
      (fun z => accepted T f E pk fun i => (((z.1.1 i).1, z.1.2.1 i), (z.1.1 i).2, z.2))
      ((S.inside fun x => .ask (Sum.inl x) .ret).run A ())) ∧
    ∀ A : Owner S s a N α, allowed T S χ W A = T.allowed χ W ((S.inside fun x => .ask (Sum.inl x) .ret).run A ())) ∧
  ∀ n (S : Side (Fin n → Node) X) account A, let B := (S.inside fun x => .ask (Sum.inl x) .ret).run A
    real T f S account A = T.real f account B ∧ ideal T f S account A = (T.named f account).ideal T B
/-- `side`, with the budgets written out. -/
def Lemma : Prop := ∀ (I X Q α β : Type) (R : Q → Type) (S : Side I X) (hash : X → Prog Q R Node) (A : S.Player R α),
  (∀ G : Code I R α Unit (fun _ : X => Node) β, (∀ x s, (hash x).serve G.host s = (·, s) <$> call x) →
    (S.beside G).run A () = G.run ((S.inside hash).run A) ()) ∧
  ∀ (o : Q → Bool) (a b q d h r : ℕ), S.Costs a b → (∀ x, Law.Calls o (hash x) 1) → (∀ i, Law.Calls Sum.isRight (A i) r) →
    ((∀ i, Law.Calls (Sum.elim o fun _ => false) (A i) h) → ∀ i, Law.Calls o ((S.inside hash).run A i) (h + a + b * r)) ∧
    ∀ [Nonempty α] [∀ c, Nonempty (Two R S.Reply c)], Delay.Plays (Sum.elim o fun _ => false) q d h A →
      Delay.Plays o q d (h + a + b * r) ((S.inside hash).run A)
/-- `lottery` at all terms, shapes, notes and programs, with each bound written out. -/
def General : Prop := ∀ (X Msg Pk N : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (c b : ℕ),
  (∀ (S : Side Unit X) [∀ x, Nonempty (S.Reply x)] (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk (k : ℕ), S.Costs c b →
    let M (q : ℝ) (r : ℕ) : ℝ := q + c + b * r + k * T.checks
    (∀ A (h r : ℕ), Side.Counts (fun _ => true) h r A → forks T f E pk S k A ≤ 3 * M h r ^ 2 / 2 ^ 256) ∧
    (∀ A (q d h r : ℕ), Side.Plays (fun _ => true) q d h r A → forks T f E pk S k A ≤ 30 * M (q + h) r ^ 3 / 2 ^ 256) ∧
    ∀ (a : ℕ) (χ : Entry s a N → PMF Beacons) W (μ : ℝ), 0 ≤ μ → (∀ z, ∀ j < T.slots / T.epoch, ∀ y, pr (χ z) (· j = y) ≤ μ) →
      let e A := allowed T S χ W A + a * T.slots * T.slip
      (∀ A (h r : ℕ), Side.Counts Sum.isLeft h r A →
        steers T f E pk S χ W k A ≤ e A + (M h r + a) ^ 2 * (3 / 2 ^ 256) + (M h r + a) * μ) ∧
      ∀ A (q d h r : ℕ), Side.Plays Sum.isLeft q d h r A → √(steers T f E pk S χ W k A) ≤
        √(e A) + √(10 * (M (q + h) r + a) ^ 3 * (3 / 2 ^ 256)) + 2 * √((M (q + h) r + a) * μ)) ∧
  ∀ n (S : Side (Fin n → Node) X) [∀ x, Nonempty (S.Reply x)] account A (q d h r : ℕ), S.Costs c b → Side.Plays Sum.isLeft q d h r A →
    let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
    |real T f S account A - ideal T f S account A| ≤ 2 * √(q * d * δ) + (h + c + b * r) * δ +
      (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip
/-- The price of n owners at each shape, and the distance on secrecy at 514 B for any number of requests. -/
def Prices : Prop := (∀ (I X Msg Pk Aux : Type) (s : Shape) (n c : ℕ) (e : Fin n → Clock.Point s (Pk × Msg) ↪ X)
    (other : I → Fin n → Calls X Aux) pk, (∀ i u, Law.Calls (fun _ => true) (other i u) c) → (signers e other pk).Costs
    (n * (2 ^ s.h * (2 ^ (s.h - s.a) + s.w + s.c.v * s.c.L + 3) + 2 * s.m + 1 + c))
    (s.tries * s.m + s.c.v * s.c.L + 2 ^ s.g + 2 * s.m + 1)) ∧
  ∀ (X Msg Pk : Type) (f : Hash.Point Node Node Draw ↪ X) (E : Half → Clock.Point (eights 13) (Pk × Msg) ↪ X) pk n (ρ : Fin n → Half)
    account (q d h r : ℕ), let S := signers (fun u => E (ρ u)) (fun y u => pure (y u)) pk
    ∀ A : Player oneBeacon S, n ≤ 2 ^ 36 → Side.Plays Sum.isLeft q d h r A →
      |real oneBeacon f S account A - ideal oneBeacon f S account A| ≤ 2 * √(q * d) / 2 ^ 64 + (h + r / 2 ^ 64) / 2 ^ 128 + 2 ^ (-140 : ℤ)
/-- The games with corruption are those of Theorem 3 against the reduction, and `corruption` bounds their distance. -/
def Seized : Prop := ∀ (X : Type) (T : Terms) (f : Hash.Point Node Node Draw ↪ X) n account,
  let gap (S : Side (Fin n → Node) X) (A : Raider T S) := let B := (S.inside fun x => .ask (Sum.inl x) .ret).run A
    |T.raided f account B - (T.robber f account).ideal T B|
  (∀ S A, raided T f S account A = T.raided f account ((S.inside fun x => .ask (Sum.inl x) .ret).run A)) ∧
  (∀ S [∀ x, Nonempty (S.Reply x)] A (c b q d h r : ℕ), S.Costs c b → Side.Plays Sum.isLeft q d h r A →
    let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
    gap S A ≤ 2 * √(q * d * δ) + (h + c + b * r) * δ + (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip) ∧
  ∀ (Msg Pk : Type) (E : Half → Clock.Point (eights 13) (Pk × Msg) ↪ X) pk (ρ : Fin n → Half) A (q d h r : ℕ),
    T = oneBeacon → n ≤ 2 ^ 36 → Side.Plays Sum.isLeft q d h r A → gap (signers (fun u => E (ρ u)) (fun y u => pure (y u)) pk) A ≤
      2 * √(q * d) / 2 ^ 64 + (h + r / 2 ^ 64) / 2 ^ 128 + 2 ^ (-140 : ℤ)
/-- Beside each program some attacker hashes once and makes a request, and some attacker hashes once in superposition. -/
def Lives : Prop := ∀ (I X Q α : Type) (R : Q → Type) [∀ x, Nonempty (R x)] (S : Side I X) (o : Q → Bool) (x : Q) (_ : S.Ask) (_ : α), o x →
  (∃ A : S.Player R α, Side.Counts o 1 1 A ∧ Side.Plays o 0 0 1 1 A ∧ ∀ i, ¬ Law.Calls Sum.isRight (A i) 0 ∧
    ¬ Law.Calls (Sum.elim o fun _ => false) (A i) 0) ∧
  ∃ B : Attacker (I × S.Pub) (Q ⊕ S.Ask) (Two R S.Reply) α, Side.Plays o 1 1 0 0 B.shadow ∧
    ∀ i, ¬ (B.tree i).Caps (Sum.elim o fun _ => false) (Law.Plain (Sum.elim o fun _ => false) · 1) 0 1 0

theorem none_each {Q α : Type} {R : Q → Type} {o : Q → Bool} {n} {f : Fin n → Prog Q R α} (h : ∀ i, Law.Calls o (f i) 0) :
    Law.Calls o (each n f) 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_seq (b := 0) (h _) fun _ => calls_seq (b := 0) (ih fun _ => h _) fun _ => trivial
theorem lives : Lives := fun I X Q α R _ S o x c a h => by
  have k : Side.Counts (S := S) (R := R) o 1 1 fun _ => .ask (.inl x) fun _ => .ask (.inr c) fun _ => .ret a :=
    fun _ => ⟨⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨⟨_, k, ⟨(Delay.playsAll ..).1 _ _ fun i => (k i).1, fun i => (k i).2⟩,
    fun i => ⟨fun u => ?_, fun u => ?_⟩⟩,
    ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .layer {0} (fun _ => .ask (.inl x) fun _ => .ret ()) (.ret a)⟩,
    ⟨(Delay.playsAll ..).2 _ _ _ _ ⟨by simp [mass], fun _ => ⟨fun _ => ⟨h, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩,
      fun i => ?_⟩, fun _ u => by cases u.2.1⟩
  · obtain ⟨y⟩ : Nonempty (R x) := ‹∀ x, Nonempty (R x)› x
    exact absurd (u.2 y).1 (by simp)
  · exact absurd u.1 (by simp [h])
  · exact calls_seq (b := 0) (Law.calls_map.2 (none_each fun _ => ⟨le_rfl, fun _ => trivial⟩)) fun _ => trivial
theorem seized : Seized := fun X T f n account => by
  have e S A : raided T f S account A = T.raided f account ((S.inside fun x => .ask (Sum.inl x) .ret).run A) := by
    rw [raided, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]; rfl
  refine ⟨e, fun S _ A c b q d h r hc u => ?_, fun Msg Pk E pk ρ A q d h r t hn u => ?_⟩
  · have := Signed.corruption.1 X T f c b n S account A q d h r hc u
    rwa [e] at this
  · subst t
    have := Signed.corruption.2 X Msg Pk f E pk n ρ account q d h r A hn u
    rwa [e] at this
theorem against : Against := fun X Msg Pk N α s T f E pk k a => by
  refine ⟨fun S A => ?_, fun S χ W => ⟨fun A => ?_, fun A => ?_⟩, fun n S account A => ⟨?_, rfl⟩⟩
  · rw [forks, joint S call A _ fun _ _ => rfl, ← rom_map, Code.run, pure_bind, serve_unit, bind_map_left, _root_.map_bind]
  · rw [steers, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]; exact late_eq ..
  · rw [allowed, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]; exact late_eq ..
  · rw [real, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]; rfl
theorem general : General := fun X Msg Pk N s T f c b => by
  obtain ⟨u, v⟩ := lottery.2.1 X Msg Pk s T f c b
  refine ⟨fun S _ E pk k hc => ?_, fun n S _ account A q d h r hc w => v n S account hc A q d h r w⟩
  obtain ⟨x, y⟩ := u S E pk hc
  exact ⟨(x k).1, (x k).2, fun a χ W μ h0 hμ => y N a k χ W μ h0 hμ⟩
theorem pinned : Inside ∧ Against ∧ Lemma ∧ General ∧ Prices ∧ Seized ∧ Lives :=
  ⟨fun _ _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl⟩, against,
    fun I X Q α β R S hash A => ⟨(side I X Q α R S hash A).1 β, fun o a b q d h r hc h1 w =>
      have := (side I X Q α R S hash A).2 o a b q d h r hc h1
      ⟨fun u => this.1 fun i => ⟨u i, w i⟩, fun u => this.2 ⟨u, w⟩⟩⟩, general,
    ⟨lottery.1, fun X Msg Pk f E pk n ρ account q d h r A hn w =>
        (lottery.2.2 X Msg Pk f E pk n ρ).2 account hn A q d h r w⟩, seized, lives⟩
end Vrf.Hash.Signed.Witness
