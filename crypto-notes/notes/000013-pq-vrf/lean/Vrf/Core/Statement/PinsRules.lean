import Vrf.Core.Statement.Pins
/-! # Pins at every scheme: tags, rings and committees, rule by rule

The toys of the other pins ignore some of their arguments. These claims hold for all schemes, oracles and states, and give each
answer, next state and verdict of a game as a rule. A premise such as `T.request k = pure z` names the value that a routine returns. -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Function

/-! ## Tags -/
/-- The normal form runs the code of `T`, carries the key beside the verifier's state, and hashes key, input and value. -/
def TagForm : Prop := ∀ (Q Y : Type) (R : Q → Type) (T : Tag Q R) pk k x, let H := T.hashed Y
  H.keygen = left T.keygen ∧ (∀ q, H.reply k q = left (T.reply k q)) ∧ (∀ u a, H.prove k u x a = left (T.prove k u x a)) ∧
  H.eval pk k x = outer Y (pure (pk, x)) (T.eval pk k x) ∧ H.request pk = (fun (q, w) => (q, pk, w)) <$> left (T.request pk) ∧
  (∀ w r, H.check (pk, w) r = (fun (v, t) => (v.map (pk, ·), t)) <$> left (T.check w r)) ∧
  ∀ v p, H.verify (pk, v) x p = left (T.verify v x p) >>= fun ((y, t), u) =>
      (fun z => ((z, t), u.map (pk, ·))) <$> outer Y (pure (pk, x)) (pure y)
/-- Owners: what each act answers and changes, when it counts, and what it opens. -/
def OwnerSteps : Prop := ∀ (Q : Type) (R : Q → Type) (T : Tag Q R) n b pk (s : Fin n → T.SK × T.SK × List T.Link) i x,
  let S := T.system n b; let put k l := update s i ((s i).1, k, l)
  T.system n = T.system n false ∧ S.output pk (i, x) s = T.eval (pk i) (s i).1 x ∧
  S.start = (fun k => (Prod.fst ∘ k, fun j => ((k j).2, (k j).2, []))) <$> each n (fun _ => T.keygen) ∧
  (∀ q, S.act pk (.reply i q) s = (fun | ((some (r, u), t), k) => ((some r, t), put k ((s i).2.2 ++ [u]))
                                       | ((none, t), k) => ((none, t), put k (s i).2.2)) <$> T.reply (s i).2.1 q) ∧
  (∀ l u l' a, (s i).2.2 = l ++ u :: l' →
    S.act pk (.prove i l.length x a) s = (fun (y, k, u') => (some y, put k (l ++ u' :: l'))) <$> T.prove (s i).2.1 u x a) ∧
  (∀ j a, (s i).2.2.length ≤ j → S.act pk (.prove i j x a) s = pure (none, s)) ∧
  (∀ q r, S.done (.reply i q) r ↔ r.1 ≠ none) ∧ (∀ j a r, S.done (.prove i j x a) r ↔ b ∨ ∃ p t, r = some (some p, t)) ∧
  ∀ l, S.opens l (i, x) ↔ ∃ c ∈ l, c.2 ∧ ∃ j a, c.1 = .prove i j x a
/-- Verifiers: each move on a link in each state, among any other links and after any accepted outputs. -/
def DeskSteps : Prop := ∀ (Q : Type) (R : Q → Type) (T : Tag Q R) (l l' : List (T.PK × T.Side)) k a r x p,
  let s (u : T.Side) : T.Desk := (l ++ (k, u) :: l', a)
  let reply := T.desk (.inr (.reply l.length r)); let claim := T.desk (.inr (.claim l.length x p))
  (∀ win, (T.judged win).host = T.desk) ∧ (∀ z d, T.desk (.inl z) d = (·, d) <$> call z) ∧
  T.desk (.inr (.open k)) (l, a) = (fun (q, w) => (q, l ++ [(k, .waiting w)], a)) <$> T.request k ∧
  (∀ w, reply (s (.waiting w)) =
    (fun | (some v, t) => (some (true, t), s (.live v)) | (none, t) => (some (false, t), s .closed)) <$> T.check w r) ∧
  (∀ v, claim (s (.live v)) = (fun ((y, t), u) => (some ((y, t), u.isSome), (s (u.elim .closed .live)).1,
    y.elim a fun y => (k, x, y) :: a)) <$> T.verify v x p) ∧
  (∀ v, reply (s (.live v)) = pure (none, s (.live v))) ∧ (∀ w, claim (s (.waiting w)) = pure (none, s (.waiting w))) ∧
  reply (s .closed) = pure (none, s .closed) ∧ claim (s .closed) = pure (none, s .closed) ∧
  reply (l, a) = pure (none, l, a) ∧ claim (l, a) = pure (none, l, a)
/-- Forks, wrong outputs and hits read all accepted outputs, and nothing else of the desk. -/
def DeskGoals : Prop := ∀ (Q : Type) (R : Q → Type) (T : Tag Q R) E A,
  let J (P : List (T.PK × T.In × T.Out) → Prop) := E.Pr ((T.judged fun s => pure (P s.2)).run A ())
  T.forks E A = J (fun l => ∃ c ∈ l, ∃ d ∈ l, c.1 = d.1 ∧ c.2.1 = d.2.1 ∧ c.2.2 ≠ d.2.2) ∧
  (∀ t : _ → _ → _, T.wrong E ⟨fun k x => pure (t k x), fun _ _ => trivial⟩ A = J fun l => ∃ c ∈ l, t c.1 c.2.1 ≠ some c.2.2) ∧
  ∀ W, T.hits E W A = J fun l => ∃ k x, ∃ y ∈ W k x, (k, x, y) ∈ l
/-- Each input in turn has an output `e x`, a proof from `f` and that output as the verdict of `g`, on a link that is still live. -/
def Through {X A Y P S V : Type} (e : X → Option Y) (f : S → X → A → Option P × S) (g : V → X → P → Option Y × Option V) :
    List (X × A) → S → Option V → Prop
  | [], _, _ => True
  | (x, a) :: l, s, v => ∃ u ∈ v, ∃ y ∈ e x, ∃ p ∈ (f s x a).1, (g u x p).1 = some y ∧ Through e f g l (f s x a).2 (g u x p).2
/-- For a tag given by tables, there is no gap exactly if the link opens and all inputs go through. -/
def TagGaps : Prop := ∀ (pk k : ℕ) (e : ℕ → ℕ → ℕ → Option ℕ) (q w : ℕ → ℕ) (r : ℕ → ℕ → Option (ℕ × ℕ) × ℕ)
    (c : ℕ → ℕ → Option ℕ) (f : ℕ × ℕ → ℕ → ℕ → Option ℕ × ℕ × ℕ) (g : ℕ → ℕ → ℕ → Option ℕ × Option ℕ) xs,
  let T : Tag Empty Nothing := ⟨ℕ, ℕ, ℕ, ℕ, ℕ, ℕ, Unit, Unit, ℕ, ℕ, ℕ, ℕ, ℕ, pure (pk, k), fun pk k x => pure (e pk k x),
    fun pk => pure (q pk, w pk), fun k m => pure (((r k m).1, ()), (r k m).2), fun w m => pure (c w m, ()),
    fun k u x a => pure (((f (k, u) x a).1, ()), (f (k, u) x a).2), fun v x p => pure (((g v x p).1, ()), (g v x p).2)⟩
  Sure (T.gapAt .closed xs) (¬ ∃ z ∈ (r k (q pk)).1, ∃ v ∈ c (w pk) z.1, Through (e pk k) f g xs ((r k (q pk)).2, z.2) (some v))

/-! ## Rings -/
/-- Members: what each act answers, when it counts, and what it opens. -/
def RingSteps : Prop := ∀ (Q : Type) (R : Q → Type) (S : Ring Q R) n c pk (k : Fin n → S.SK) i l x m a, let Y := S.system n c
  Y.start = (fun k => (Prod.fst ∘ k, Prod.snd ∘ k)) <$> each n (fun _ => S.keygen) ∧ Y.output pk (i, x) k = S.eval (k i) x ∧
  (pk i ∈ l → Y.act pk (.prove i l x m a) k = (some ·, k) <$> S.prove (k i) l x m a) ∧
  (pk i ∉ l → Y.act pk (.prove i l x m a) k = pure (none, k)) ∧
  (S.system n true).act pk (.corrupt i) k = pure (some (k i), k) ∧ (S.system n false).act pk (.corrupt i) k = pure (none, k) ∧
  (∀ r, Y.done (.prove i l x m a) r ↔ ∃ p t, r = some (some p, t)) ∧ (∀ r, Y.done (.corrupt i) r ↔ r ≠ none) ∧
  ∀ h, Y.opens h (i, x) ↔ ∃ d ∈ h, d.2 ∧ (d.1 = .corrupt i ∨ ∃ l m a, d.1 = .prove i l x m a)
/-- Gaps, forgery and framing after any history. `y` is the output of member `i` on `x`, and `v` the verdict. -/
def RingGoals : Prop := ∀ (Q : Type) (R : Q → Type) (S : Ring Q R) n c pk k (h : (S.system n c).Log) i l x m y v,
  let did d := (d, true) ∈ System.acts h
  S.eval (k i) x = pure y →
  (∀ a p t, S.prove (k i) l x m a = pure (p, t) → (∀ u ∈ p, S.verify l x m u = pure v) →
    S.gaps (i, l, x, m, a) (pk, k, h) = pure (pk i ∈ l ∧ ¬ (p.isSome ∧ y.isSome ∧ v = y))) ∧
  ∀ x' p, S.verify l x' m p = pure v →
    S.forges (l, x', m, p) (pk, k, h) =
      pure (v.isSome ∧ (∀ u ∈ l, u ∈ Set.range pk) ∧ ∀ j, (pk j ∈ l → ¬ did (.corrupt j)) ∧ ∀ a, ¬ did (.prove j l x' m a)) ∧
    S.frames (i, x, l, x', m, p) (pk, k, h) =
      pure (v.isSome ∧ v = y ∧ ¬ did (.corrupt i) ∧ (x ≠ x' ∨ ∀ a, ¬ did (.prove i l x m a)))
/-- Outputs accepted on two messages count together against the keys of the rings. -/
def Messages : Prop :=
  let S : Ring Empty Nothing := ⟨Unit, Unit, Unit, Bool, Bool, Unit, Unit, Unit, pure ((), ()), fun _ _ => pure none,
    fun _ _ _ _ _ => pure (none, ()), fun _ _ m _ => pure (some m)⟩
  S.exceeds .closed (fun _ => pure [([()], (), true, ()), ([()], (), false, ())]) = 1
/-- The ideal game of a blind simulator: its oracles, the table of outputs, and the four arguments and one cell that a proof reads. -/
def BlindSteps : Prop := ∀ (Q : Type) (R : Q → Type) (S : Ring Q R) n (M : S.Blind n) μ k t i l x m a, let G := M.game μ
  let ask := call (R := Two R G.V)
  (∀ z, G.ν (.inl z) = M.ν z) ∧ G.ν (.inr (i, x)) = μ ∧ (∀ p, M.start = sample p → G.first () = (fun y => (y.1, y)) <$> sample p) ∧
  (∀ b, G.last b (k, t) = pure b) ∧ G.host (.inr (.output (i, x))) (k, t) = (some ·, k, t) <$> ask (.inr (.inr (i, x))) ∧
  (∀ z t', (∀ z' (f : _ → _), M.oracle z t = (f ·, t') <$> left (call z') → G.host (.inl z) (k, t) = (f ·, k, t') <$> ask (.inl z')) ∧
    ∀ z' (f : _ → _), M.oracle z t = (f ·, t') <$> right (call z') → G.host (.inl z) (k, t) = (f ·, k, t') <$> ask (.inr (.inl z'))) ∧
  (∀ p : S.Out → _, (∀ y, M.prove l x m a y t = sample (p y)) → k i ∈ l → G.host (.inr (.act (.prove i l x m a))) (k, t) =
    ask (.inr (.inr (i, x))) >>= fun y => (fun ((u, z), t') => (some (some u, z), k, t')) <$> sample (p y)) ∧
  (k i ∉ l → G.host (.inr (.act (.prove i l x m a))) (k, t) = pure (none, k, t)) ∧
  G.host (.inr (.act (.corrupt i))) (k, t) = pure (none, k, t) ∧
  ∀ E A, let u := (S.system n false).real E A - E.Pr (G.run A ()); M.delta E μ A = max u (-u)
/-- A blind simulator that answers an oracle call from one real and one private value is still at two values, and not at fewer. -/
def BlindStill : Prop :=
  let S : Ring Unit fun _ => Bool := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, pure ((), ()), fun _ _ => pure none,
    fun _ _ _ _ _ => pure (none, ()), fun _ _ _ _ => pure none⟩
  let M : S.Blind 1 := ⟨Unit, Unit, fun _ => Bool, fun _ => bit, pure (fun _ => (), ()),
    fun _ t => do pure (xor (← left (call ())) (← right (call ())), t), fun _ _ _ _ _ t => (fun _ => (((), ()), t)) <$> sample bit⟩
  ∀ k, M.Still (.pure ()) k ↔ 2 ≤ k

/-! ## Committees -/
open Threshold
/-- Members: what each act answers, changes and logs, when it counts, and what it opens. -/
def MemberSteps : Prop := ∀ (Q : Type) (R : Q → Type) n (T : Threshold Q R n) (ρ : T.Rules) b st w l bad i m k x,
  let S := system ρ; let s : T.State := ⟨st, w, l, bad⟩
  S.start = (fun (st, w) => (T.board w, ⟨st, w, [], ∅⟩)) <$> T.setup ∧
  (s.Held k ↔ some k ∈ (fun j => T.key (st j)) '' badᶜ) ∧
  (s.Held k → S.output b (k, x) s = ρ.truth s k x) ∧ (¬ s.Held k → S.output b (k, x) s = pure none) ∧
  S.act b (.send i m) s = (fun (r, u, w') => (r, ⟨update st i u, w', .send i m :: l, bad⟩)) <$> T.step i (st i) w m ∧
  S.act b (.use m) s = (fun (r, w') => (r, ⟨st, w', .use m :: l, bad⟩)) <$> T.use bad w m ∧
  S.act b (.vote i x) s = (fun (r, u, w') => (r, ⟨update st i u, w', .vote i x :: l, bad⟩)) <$> T.vote (st i) w x ∧
  (ρ.may l i → S.act b (.corrupt i) s = pure (some (st i), ⟨st, w, .corrupt i :: l, bad ∪ {i}⟩)) ∧
  (¬ ρ.may l i → S.act b (.corrupt i) s = pure (none, s)) ∧
  (∀ r, S.done (.send i m) r ∧ S.done (.use m) r) ∧ (∀ r, S.done (.vote i x) r ↔ r.1 ≠ none) ∧ (∀ r, S.done (.corrupt i) r ↔ r ≠ none) ∧
  ∀ h c v, (∀ j, j ∈ c ↔ (.corrupt j, true) ∈ h) → (∀ j, j ∈ v ↔ (.vote j x, true) ∈ h ∨ ∃ x', ρ.shows x' x ∧ (.vote j x', true) ∈ h) →
    (S.opens h (k, x) ↔ ρ.quorum c v)
/-- Quorums at every size, and the budgets of corruption at every history. -/
def Budgets : Prop := ∀ (Q : Type) (R : Q → Type) n (T : Threshold Q R n),
  (∀ t (c v : Set (Fin n)), (atLeast t c v ↔ ∃ s : Finset (Fin n), s.card = t ∧ ∀ i ∈ s, i ∈ c ∨ i ∈ v) ∧
    (honestAtLeast t c v ↔ ∃ s : Finset (Fin n), s.card = t ∧ ∀ i ∈ s, i ∉ c ∧ i ∈ v)) ∧
  ∀ (l : List T.Act) i, (∀ C, static C l i ↔ i ∈ C ∧ ∃ js : List (Fin n), l = js.map .corrupt) ∧ ¬ adaptive 0 l i ∧
    ∀ f j m x, adaptive (T := T) (f + 1) [] i ∧ (adaptive (f + 1) (.corrupt j :: l) i ↔ adaptive f l i) ∧
      ∀ a ∈ [.send j m, .use m, .vote j x], adaptive f (a :: l) i ↔ adaptive f l i
/-- The six goals after any history. `y` is the true output, and `v` and `v'` are verdicts. The board is the present one. -/
def MemberGoals : Prop := ∀ (Q : Type) (R : Q → Type) n (T : Threshold Q R n) (ρ : T.Rules) b (s : T.State) h i k x y v,
  (∀ due, unkeyed ρ due i (b, s, h) = pure (due h i ∧ i ∉ s.bad ∧ ∀ k, T.key (s.st i) ≠ some k)) ∧
  differs ρ () (b, s, h) = pure (¬ {k | s.Held k}.Subsingleton) ∧
  (∀ due, (T.key (s.st i) = none → mutes ρ due (i, x) (b, s, h) = pure False) ∧ ∀ u t st w ok, T.key (s.st i) = some k →
    T.vote (s.st i) s.world x = pure ((u, t), st, w) → (∀ z ∈ u, T.valid (T.board w) k i x z = pure ok) →
    mutes ρ due (i, x) (b, s, h) = pure (due h (i, x) ∧ i ∉ s.bad ∧ (u = none ∨ ok = false))) ∧
  (∀ p p' v', T.verify k x p = pure v → T.verify k x p' = pure v' →
    parts ρ ((k, x, p), p') (b, s, h) = pure (s.Held k ∧ v.isSome ∧ v'.isSome ∧ v ≠ v')) ∧
  (ρ.truth s k x = pure y → (∀ p, T.verify k x p = pure v → lies ρ (k, x, p) (b, s, h) = pure (s.Held k ∧ v.isSome ∧ v ≠ y)) ∧
    ∀ enough u (ok : Fin n → Bool) p, (∀ j, ∀ z ∈ u j, T.valid (T.board s.world) k j x z = pure (ok j)) →
      T.combine (T.board s.world) k x u = pure p → (∀ z ∈ p, T.verify k x z = pure v) → stalls ρ enough (k, x, u) (b, s, h) =
        pure (s.Held k ∧ (∀ j, (u j).isSome → ok j) ∧ enough {j | (u j).isSome} ∧ ¬ (p.isSome ∧ v.isSome ∧ v = y)))

/-! ## Code that draws -/
/-- The value `a` with chance 1/2, and else none. -/
def coin {α : Type} (a : α) : Closed (Option α) := (if · then some a else none) <$> sample bit
/-- Each routine fails by a coin of its own, and each goal runs it once: a second try would move the value. -/
def Once : Prop :=
  (let T : Tag Empty Nothing := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, pure ((), ()),
      fun _ _ _ => coin (), fun _ => pure ((), ()), fun _ _ => (fun r => ((r, ()), ())) <$> coin ((), ()), fun _ _ => (·, ()) <$> coin (),
      fun _ _ _ _ => (fun p => ((p, ()), (), ())) <$> coin (), fun _ _ _ => (fun y => ((y, ()), some ())) <$> coin ()⟩;
    T.gapAt .closed [] = 3 / 4 ∧ T.gapAt .closed [((), ())] = 31 / 32) ∧
  (let S : Ring Empty Nothing := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, pure ((), ()), fun _ _ => coin (),
      fun _ _ _ _ _ => (·, ()) <$> coin (), fun _ _ _ _ => coin ()⟩;
    let w {α : Type} (win : (S.system 1 true).Goal α) g := (S.system 1 true).chance .closed win (asks _ [] g);
    S.wrong .closed (truth fun _ _ => none) (fun _ => pure [([()], (), (), ())]) = 1 / 2 ∧
    S.exceeds .closed (fun _ => pure [([], (), (), ())]) = 1 / 2 ∧
        S.hits .closed (fun _ => .univ) (fun _ => pure ([], (), (), ())) = 1 / 2 ∧
    w S.gaps (0, [()], (), (), ()) = 7 / 8 ∧ w S.forges ([()], (), (), ()) = 1 / 2 ∧ w S.frames (0, (), [()], (), (), ()) = 1 / 4) ∧
  let T : Threshold Empty Nothing 1 :=
    { PK := Unit, In := Unit, Out := Bool, Proof := Bool, Pub := Unit, St := Unit, World := Unit, Vote := Unit, Msg := Unit, Leak := Unit,
      verify := fun _ _ p => coin p, setup := pure (fun _ => (), ()), board := id, step := fun _ _ _ _ => pure ((), (), ()),
      use := fun _ _ _ => pure ((), ()), key := some, vote := fun _ _ _ => (fun v => ((v, ()), (), ())) <$> coin (),
      valid := fun _ _ _ _ _ => sample bit, combine := fun _ _ _ _ => coin true }
  let ρ : T.Rules := ⟨fun _ _ _ => coin true, atLeast 1, fun _ _ => False, adaptive 1⟩
  let w {α : Type} (win : (system ρ).Goal α) g := (system ρ).chance .closed win (asks _ [] g)
  w (mutes ρ fun _ _ => True) (0, ()) = 3 / 4 ∧ w (stalls ρ fun _ => True) ((), (), fun _ => some ()) = 7 / 16 ∧
  w (lies ρ) ((), (), true) = 1 / 4 ∧ w (parts ρ) (((), (), true), false) = 1 / 4
end Vrf.Core.Pins
