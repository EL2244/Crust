import VrfRefine.Raw.Statement.Bridge
/-! # The games of Vrf.Core pass over a bridge

A bridge may ignore the strings, as `frozen` does. So a claim on code names its bridge, and Counts prices it. -/
noncomputable section
namespace VrfRefine.Raw
open Classical Common Quantum Vrf.Core Vrf.Qrom

/-- A claim on all bridges. -/
def All (P : ∀ {S Q : Type} {B : S → Type} {R : Q → Type}, Bridge B R → Prop) : Prop := ∀ S Q B R, ∀ b : @Bridge S Q B R, P b
/-- A claim on all exact bridges. -/
def AllExact (P : ∀ {S Q : Type} {B : S → Type} {R : Q → Type}, Bridge B R → Env S B → Env Q R → Prop) : Prop :=
  All fun b => ∀ E F, b.Exact E F → P b E F

/-- **Any game.** The game on strings and the model's game at the reduction are the two readings of one program, whose calls are
the attacker's and the code's. So they have one value, or differ by at most ε. -/
def AnyGame : Prop := All fun {S Q B R} b => ∀ (I C α : Type) (RC : C → Type) (c : Code I (Two R RC) α Unit R Prop) A, Passes c →
  let p := (joint B c).run A ()
  (through b.read c).run A () = b.real p ∧ c.run (b.turn A) () = b.ideal p ∧
  (∀ E F m n ε, b.Within E F m n ε → Law.Calls m p n → |E.Pr ((through b.read c).run A ()) - F.Pr (c.run (b.turn A) ())| ≤ ε) ∧
  ∀ (m : S ⊕ Q → Bool) (h N n₁ w n₃ : ℕ), (∀ i, Law.Calls (onBelow (m ∘ .inl)) (A i) h) → Sends Sum.isLeft A N →
    Law.Calls (m ∘ .inr) (c.first ()) n₁ → (∀ y t, Law.Calls (m ∘ .inr) (c.host (.inr y) t) w) →
    (∀ a t, Law.Calls (m ∘ .inr) (c.last a t) n₃) → Law.Calls m p (h + n₁ + w * N + n₃)
/-- The same with no honest party: an attacker, and then a judge. -/
def AnyJudge : Prop := All fun {_ Q B R} b => ∀ (α : Type) (A : Unit → Prog _ B α) (f : α → Prog Q R Prop),
  let p := left (A ()) >>= fun a => right (f a)
  (A () >>= fun a => (f a).via b.read) = b.real p ∧ b.layer.run A () >>= f = b.ideal p
/-- The games on honest parties and on links are such games. -/
def Shapes : Prop := ∀ (S Q α : Type) (B : S → Type) (R : Q → Type) (h : (x : Q) → Prog S B (R x)),
  (∀ T : System Q R, (∀ win : T.Goal α, Passes (T.game win) ∧
      (system h T).game (fun a s => (win a s).via h) = through h (T.game win)) ∧
    (∀ μ y, Passes (T.test μ y) ∧ (system h T).test μ y = through h (T.test μ y)) ∧
    Passes T.bare ∧ (system h T).bare = through h T.bare) ∧
  (∀ (T : Tag Q R) win, Passes (T.judged win) ∧ (tag h T).judged (fun s => (win s).via h) = through h (T.judged win)) ∧
  (∀ (T : Scheme Q R) U, (T.via h).system U = system h (T.system U)) ∧
  (∀ (T : Tag Q R) n y, (tag h T).system n y = system h (T.system n y)) ∧
  ∀ (T : Ring Q R) n y, (ring h T).system n y = system h (T.system n y)

/-- **Honest parties:** goals, prediction, the real game, pseudorandomness and δ. -/
def Systems : Prop := AllExact fun {_ Q _ R} b E F => ∀ T : System Q R, let T' := system b.read T
  (∀ (α : Type) (win : T.Goal α) A, T'.chance E (fun a s => (win a s).via b.read) A = T.chance F win (b.turn A)) ∧
  (∀ n A, T'.chance E (T'.predicts n) A = T.chance F (T.predicts n) (b.turn A)) ∧ (∀ A, T'.real E A = T.real F (b.turn A)) ∧
  (∀ μ A, T'.pseudorandom E μ A = T.pseudorandom F μ (b.turn A)) ∧
  ∀ (M : T.Sim) μ, (∀ A, (b.sim M).delta E μ A = M.delta F μ (b.turn A)) ∧
    ∀ j k l r, b.Still k l → (∀ x, Law.Plain (fun _ => true) (b.read x) r) → 1 ≤ l → 1 ≤ j → 1 ≤ r → M.Still μ j → (b.sim M).Still μ (l * j * r)
/-- **Any key.** -/
def Verifiers : Prop := AllExact fun {_ Q _ R} b E F => ∀ T : Verifier Q R, let T' := T.via b.read
  (∀ A, T'.forks E A = T.forks F (b.layer.run A)) ∧ (∀ A, T'.collides E A = T.collides F (b.layer.run A)) ∧
  (∀ W A, T'.hits E W A = T.hits F W (b.layer.run A)) ∧ (∀ w A, T'.displays E w A = T.displays F w (b.layer.run A)) ∧
  (∀ m N χ w (A : T'.Owner m N), T'.steers E χ w A = T.steers F χ w (b.turn A) ∧ ∀ μ, T'.allowed E χ w A μ = T.allowed F χ w (b.turn A) μ) ∧
  (∀ (Y : Type) (list : T.Out → Finset Y) A, T'.splits E list A = T.splits F list (b.layer.run A)) ∧
  ∀ plain : ∀ x, NoDraw (b.read x), (∀ t A, T'.wrong E (truth plain t) A = T.wrong F t (b.layer.run A)) ∧
    ∀ (Y : Type) (list : T.Out → Finset Y) M A, T'.escapes E list (menu plain M) A = T.escapes F list M (b.layer.run A)
/-- **Honest keys.** -/
def Schemes : Prop := AllExact fun {_ Q _ R} b E F => ∀ T : Scheme Q R, let T' := T.via b.read
  (∀ x a, T'.gapAt E x a = T.gapAt F x a) ∧ ∀ U : T.Users, let P := T.system U; let P' := T'.system U
    (∀ due A, P'.chance E (Scheme.gaps (S := T') U due) A = P.chance F (Scheme.gaps U due) (b.turn A)) ∧
    (∀ A, P'.chance E (Scheme.errs (S := T') U) A = P.chance F (Scheme.errs U) (b.turn A)) ∧
    (∀ A, P'.chance E (Scheme.lies (S := T') U) A = P.chance F (Scheme.lies U) (b.turn A)) ∧
    ∀ A, P'.chance E (Scheme.mauls (S := T') U) A = P.chance F (Scheme.mauls U) (b.turn A)
/-- **Designated verifiers.** -/
def Tags : Prop := AllExact fun {_ Q _ R} b E F => ∀ T : Tag Q R, let T' := tag b.read T
  (∀ xs, T'.gapAt E xs = T.gapAt F xs) ∧ (∀ A, T'.forks E A = T.forks F (b.turn A)) ∧
  (∀ W A, T'.hits E W A = T.hits F W (b.turn A)) ∧ ∀ (plain : ∀ x, NoDraw (b.read x)) t A, T'.wrong E (truth plain t) A = T.wrong F t (b.turn A)
/-- **Rings.** -/
def Rings : Prop := AllExact fun {_ Q _ R} b E F => ∀ T : Ring Q R, let T' := ring b.read T
  (∀ A, T'.exceeds E A = T.exceeds F (b.layer.run A)) ∧ (∀ W A, T'.hits E W A = T.hits F W (b.layer.run A)) ∧
  (∀ (plain : ∀ x, NoDraw (b.read x)) t A, T'.wrong E (truth plain t) A = T.wrong F t (b.layer.run A)) ∧ ∀ n,
    (∀ y, let P := T.system n y; let P' := T'.system n y
      (∀ A, P'.chance E T'.gaps A = P.chance F T.gaps (b.turn A)) ∧ (∀ A, P'.chance E T'.forges A = P.chance F T.forges (b.turn A)) ∧
      ∀ A, P'.chance E T'.frames A = P.chance F T.frames (b.turn A)) ∧
    (∀ A, T'.anonymous n E A = T.anonymous n F (b.turn A)) ∧
    ∀ (M : T.Blind n) μ A, (b.blind M).delta E μ A = M.delta F μ (b.turn A)

/-! ## Further oracles, fixed tables, and the cost of the reduction -/
/-- Beside any further environment, such as an ideal cipher, a bridge stays exact. At fixed tables an attacker's calls are values. -/
def Beside : Prop := All fun {S Q B R} b => (∀ (C : Type) (RC : C → Type) (O : Env C RC) E F, b.Exact E F →
    (b.beside RC).Exact (beside E O) (beside F O)) ∧
  ∀ (G : (s : S) → B s) (g : (x : Q) → R x), (frozen G g).Exact (.fixed G) (.fixed g)
/-- **Counts and lift.** Requests pass one for one. Behind a still bridge a quantum attacker keeps its queries and layers, each with k
times the calls, if points have finitely many answers. A' is not named and holds the private tables, and Marked names the
circuit. For k > 1, Quantum.Unrolls gives routines of one call. -/
def Counts : Prop := All fun {S Q B R} b => ∀ (I α : Type),
  (∀ m' m k (A : I → Prog S B α) n, b.Costs m' m k → (∀ i, Law.Calls m' (A i) n) → ∀ i, Law.Calls m (b.layer.run A i) (k * n)) ∧
  (∀ (C : Type) (RC : C → Type), (∀ m' m k, b.Costs m' m k → (b.beside RC).Costs (onBelow m') (onBelow m) k) ∧
    ∀ m : C → Bool, (b.beside RC).Costs (onSide m) (onSide m) 1) ∧
  ∀ k l, b.Still k l → b.Costs all all k ∧ ∀ (C : Type) (RC : C → Type),
    let L : Layer I (Two B RC) α I (Two R RC) α := (b.beside RC).layer; let mark := Sum.elim Sum.isLeft fun _ : b.Z => true
    Law.Pointwise Sum.isLeft mark l L.host ∧ (∀ A, L.Own Sum.isLeft mark A 0) ∧
    ∀ [Nonempty α] [∀ s, Nonempty (B s)] [∀ x, Finite (R x)] j q d h,
      (∀ A : Attacker I S B α, A.Caps all j q d h → ∃ A' : Attacker I Q R α, A'.Caps all (j * k) q d (k * h) ∧
        ∀ i, Same (b.layer.run A.shadow i) (A'.shadow i)) ∧
      ∀ [∀ c, Nonempty (RC c)] (A : Attacker I _ (Two B RC) α), A.Caps Sum.isLeft j q d h →
        ∃ A' : Attacker I _ (Two R RC) α, A'.Caps Sum.isLeft (j * k) q d (k * h) ∧ ∀ i, Same (b.turn A.shadow i) (A'.shadow i)
end VrfRefine.Raw
