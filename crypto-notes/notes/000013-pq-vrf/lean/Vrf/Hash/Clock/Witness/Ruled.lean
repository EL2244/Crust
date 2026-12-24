import Vrf.Hash.Clock.Main
/-! # Pins: the rules of the games for any scheme, slot and owner, and the runs that the claims on honest owners read -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum
/-- The game of one owner. Before a theft and up to the last slot, each request reaches the scheme. -/
def Rules : Prop := ∀ (Q Msg : Type) (R : Q → Type) (S : Evolving Q R Msg) (u : S.Time),
  (¬ u.stolen → u.now < S.slots →
    (∀ m, S.answer (.sign m) u = (fun r => (r.1, ⟨u.pub, r.2, u.now + r.1.toList.length, r.1.toList.map (fun _ => (u.now, m)) ++ u.signed,
      u.stolen⟩)) <$> S.sign u.pub u.st m) ∧
    S.answer .tick u = (fun r => ((), ⟨u.pub, r, u.now + 1, u.signed, u.stolen⟩)) <$> S.tick u.st) ∧
  (u.stolen ∨ S.slots ≤ u.now → (∀ m, S.answer (.sign m) u = pure (none, u)) ∧ S.answer .tick u = pure ((), u)) ∧
  S.answer .steal u = pure (u.st, ⟨u.pub, u.st, u.now, u.signed, True⟩) ∧
  (∀ t m σ, S.Wins (t, m, σ) u = (fun b => b = true ∧ t < S.slots ∧ (t, m) ∉ u.signed ∧ (u.stolen → t < u.now)) <$> S.verify u.pub t m σ) ∧
  ∀ E A, S.forges E A = E.Pr do
    let k ← S.keygen
    let r ← (A k.1).serve (fun | .inl x, u => (·, u) <$> call x | .inr c, u => S.answer c u) ⟨k.1, k.2, 0, [], False⟩
    S.Wins r.1 r.2
/-- The game of n owners. Each owner draws its own key, a request changes the owner that it names, and a forgery against any
owner counts. -/
def Crowds : Prop := ∀ (Q Msg : Type) (R : Q → Type) (n : ℕ) (S : Fin n → Evolving Q R Msg), let G := Crowd.game S
  G.first () = (fun k : (u : Fin n) → (S u).Pub × (S u).St => (fun u => (k u).1, fun u => ⟨(k u).1, (k u).2, 0, [], False⟩)) <$>
    every n (fun u => (S u).keygen) ∧
  (∀ x τ, G.host (.inl x) τ = (·, τ) <$> call x) ∧
  (∀ u c τ, G.host (.inr (u, c)) τ = (fun r => (r.1, Function.update τ u r.2)) <$> (S u).answer c (τ u)) ∧
  (∀ u f τ, G.last ⟨u, f⟩ τ = (S u).Wins f (τ u)) ∧ (∀ E A, Crowd.forges S E A = E.Pr (G.run A ())) ∧
  ∀ (α : Type) (p : Fin n → Prog Q R α), every n p = each n p
/-- `after`, `slot` and `served` run the owner's code on each request in turn, and `after` reaches each slot. -/
def Reaches : Prop := ∀ (s : Shape) (Msg : Type) (g : Point s Msg → Node),
  (∀ u l m, after g u [] = u ∧ after g u (none :: l) = after g (tick (M := Id) g u) l ∧
    after g u (some m :: l) = after g (sign (M := Id) g u m).2 l) ∧
  (∀ x t, t < s.N → (after g (keygen (M := Id) g x).2 (.replicate t none)).now = t) ∧
  (∀ u m, slot g u none = tick (M := Id) g u ∧
    slot g u (some m) = tick (M := Id) g { u with keys := (spend (M := Id) g u m u.keys).2 }) ∧
  ∀ u l m, served g u [] = 0 ∧ served g u (none :: l) = served g (slot g u none) l ∧
    (served g u (some m :: l)).1 = (served g (slot g u (some m)) l).1 + (if (sign (M := Id) g u m).1 = none then 0 else 1) ∧
    (served g u (some m :: l)).2 = (served g (slot g u (some m)) l).2 +
      (u.keys.takeWhile fun e => least (M := Id) g e.1 e.2.2 u.now m = none).length
/-- One key for three slots, each won with chance 1/2: two wins lose one and three lose two, of 3/2 wins on average. -/
def Loss : Prop := forfeit 3 1 (1 / 2) = (3 / 8 * 1 + 1 / 8 * 2) / (3 / 2)
/-- Under a tree the thief gets all that `other` returns, and a path of another length is refused. -/
def Publishes : Prop := ∀ (s : Shape) (X Msg Pk Aux : Type) (t : Top ↪ X) (other : Calls X (Aux × (ℕ → Node))) (pk : Node → Pk),
  let T : Mount s X Msg _ := .hung t other pk
  (∀ r, T.publish r = other >>= fun v => (v, ·) <$> node (fun _ _ x y => oracle t (.wide x y))
    (fun c => oracle t (.join (v.2 c) (r (.ofNat _ c)))) (s.h - s.g) 0) ∧
  ∀ p c v path x, path.length ≠ s.h - s.g → T.check p c (v, path) x = pure false
/-- An accepted signature has the stated size. Under the VRF's tree, the keys of slot t hang at the leaf that the VRF opens
for t, so both share one path: chains of 2,048 slots at 658 B, of 1,024 slots at 674 B and 786 B, and one slot at 930 B. -/
def Shares : Prop :=
  (∀ (s : Shape) (Msg : Type) (g : Point s Msg → Node) t m σ, root (M := Id) g t m σ ≠ none → σ.bytes.length = s.c.size + 16 * s.g) ∧
  ∀ t < 2 ^ 20, (∀ σ : Sig (eights 4), ((eights 4).tree (σ.key t)).val = t / 2048) ∧
    (∀ σ : Sig (eights 3), ((eights 3).tree (σ.key t)).val = t / 1024) ∧
    (∀ σ : Sig (singles 10), ((singles 10).tree (σ.key t)).val = t / 1024) ∧ ∀ σ : Sig (singles 0), ((singles 0).tree (σ.key t)).val = t

theorem rules : Rules := fun Q Msg R S u => by
  refine ⟨fun a b => ⟨fun m => ?_, if_neg (not_or.2 ⟨a, not_le.2 b⟩)⟩, fun h => ⟨fun _ => if_pos h, if_pos h⟩, rfl, fun _ _ _ => rfl,
    fun E A => ?_⟩
  · refine (if_neg (not_or.2 ⟨a, not_le.2 b⟩)).trans (congrArg (· <$> _) (funext fun r => ?_))
    rcases r with ⟨_ | _, _⟩ <;> rfl
  · simp only [Evolving.forges, Code.run, Evolving.game, bind_map_left]
    rfl
theorem every_each {Q α : Type} {R : Q → Type} (n : ℕ) (p : Fin n → Prog Q R α) : every n p = each n p := by
  induction n with
  | zero => exact congrArg pure (funext fun i => i.elim0)
  | succ n ih => simp only [every, each, ih]
theorem every_map {Q : Type} {R : Q → Type} (n : ℕ) {α β : Fin n → Type} (f : ∀ i, α i → β i) (p : ∀ i, Prog Q R (α i)) :
    every n (fun i => f i <$> p i) = (fun k i => f i (k i)) <$> every n p := by
  induction n with
  | zero => exact congrArg pure (funext fun i => i.elim0)
  | succ n ih =>
    simp only [every, ih, bind_map_left, _root_.map_bind, map_pure]
    congr; funext a; congr; funext v; congr; funext i
    cases i using Fin.cases <;> rfl
theorem crowds : Crowds := fun Q Msg R n S =>
  ⟨by simp only [Crowd.game, Evolving.game, every_map, Functor.map_map], fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ => every_each n⟩
theorem reaches : Reaches := fun s Msg g => by
  refine ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun x t h => ?_, fun u m => ⟨rfl, Runs.slot_eq u _⟩, fun u l m => ⟨rfl, add_zero _, ?_, rfl⟩⟩
  · have e : ∀ t u, after g u (.replicate t none) = (List.replicate t none).foldl (slot g) u := fun t => by
      induction t with
      | zero => exact fun _ => rfl
      | succ t ih => exact fun u => ih _
    have z : (keygen (M := Id) g x).2.now = 0 := Nat.zero_mul _
    have := (Runs.enters (g := g) (.replicate t none) (keygen (M := Id) g x).2 (by simpa [z] using h) fun _ =>
      (congrArg List.length (mapM_id ..)).trans (by simp)).1
    simpa [e, z] using this
  · show _ + (sign (M := Id) g u m).1.toList.length = _
    cases (sign (M := Id) g u m).1 <;> simp
theorem shares : Shares := by
  refine ⟨fun s Msg g t m σ h => sizes.1 s σ (by_contra fun c => h (if_pos c)),
    fun t h => ⟨fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_⟩⟩
  · have : σ.o.1 < 8 := σ.o.2
    show (t / 1024 * 8 + σ.o.1) % 8192 / 16 % 512 = _
    omega
  · have : σ.o.1 < 8 := σ.o.2
    show (t / 1024 * 8 + σ.o.1) % 8192 / 8 % 1024 = _
    omega
  · have : σ.o.1 < 1 := σ.o.2
    show (t / 1 * 1 + σ.o.1) % 1048576 / 1024 % 1024 = _
    omega
  · have : σ.o.1 < 1 := σ.o.2
    show (t / 1 * 1 + σ.o.1) % 1048576 / 1 % 1048576 = _
    omega
theorem loss : Loss := by
  rw [Loss, forfeit, show (Finset.univ : Finset (Finset (Fin 3))) = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.card_insert_of_notMem]
  norm_num
theorem ruled : Rules ∧ Crowds ∧ Reaches ∧ Loss ∧ Publishes ∧ Shares :=
  ⟨rules, crowds, reaches, loss, fun _ _ _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ _ _ _ h => if_pos h⟩, shares⟩
end Vrf.Hash.Clock
