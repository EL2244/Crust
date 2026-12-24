import VrfRefine.AsconRing.Statement.Games
import VrfRefine.AsconRingHash.Statement
import VrfRefine.Raw.Statement.Cells
/-! # The games of the crate ascon-ring-vrf, with one random oracle for SHAKE128

In the suite Shake every hash of the crate is SHAKE128 on a string. Here one function G on strings stands for it. The code runs on
any outside calls that compute G's tables, the attacker calls G on strings of its choice, and a value is a mean over all G.
All members and verifiers use the suite Shake, and keys and coins are uniform bytes drawn apart from G. -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open Quantum (Attacker Same)
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash (Stream Use Hash use lead tables)
open VrfRefine.Raw (Mean Under)

/-! ## Strings and points -/
/-- The oracle answers with L bytes. -/
abbrev Long (L : ℕ) : Bytes → Type := fun _ => Fin L → Fin 256
/-- An answer as a stream. The code reads 9,624 bytes at most. -/
def stream {L : ℕ} (v : Fin L → Fin 256) : Stream := fun i => if h : i < L then v ⟨i, h⟩ else 0
def bits (f : Stream) (i : Fin 76992) : Bool := (f (i / 8)).val.testBit (i % 8)
/-- A way to cut the outputs of the crate's calls, as in AsconRingHash.Cuts. -/
structure Cutter where
  ω : setup.Outputs lanes In Bytes
  e : ∀ b j x, use b j = some x → (Fin 76992 → Bool) ≃ ω.U b
  cuts : ∀ (F : Bytes → Stream) (t : (c : (blocks ω).Call) → (blocks ω).Ans c), (∀ b j x h, t ⟨b, j⟩ = e b j x h (bits (F x.string))) →
    ∃ fill, (tables F .Shake fill).g = fun z => Vrf.Vole.val (fun y => Vrf.Vole.val t ((blocks ω).run y)) (AsconRingHash.δ.run z)
variable (κ : Cutter) (L : ℕ)
/-- What the model reads is a list of bits of the outputs, and so is what it does not read. So the reductions only move bits and
draw the others. -/
def Cutter.Bitwise : Prop := ∀ b (x : Fin b.calls → Use) (h : ∀ j, use b j = some (x j)), ∃ (I J : Type) (p : I → Fin b.calls × Fin 76992)
  (q : J → Fin b.calls × Fin 76992) (u : b.Read ≃ (I → Bool)) (v : κ.ω.E b ≃ (J → Bool)), ∀ f : _ → _ → Bool,
    let s := κ.ω.split b fun j => κ.e b j (x j) (h j) (f j); (u s.1 = fun i => f (p i).1 (p i).2) ∧ v s.2 = fun i => f (q i).1 (q i).2
/-- The use of SHAKE128 behind a call, if the code makes it. -/
def named : ((Option In ⊕ Empty) ⊕ Σ b : Hash, Fin b.calls) ⊕ In × Block → Option Use
  | .inl (.inl (.inl a)) => some (.point a) | .inl (.inl (.inr _)) => none
  | .inl (.inr c) => use c.1 c.2 | .inr a => some (.output a.1 a.2)
/-- Its answer, from the stream of its string. -/
def cut : (y : _) → Stream → Calls κ.ω y
  | .inl (.inl (.inl _)), f => block (lead f 40) 0 | .inl (.inl (.inr _)), _ => ()
  | .inl (.inr c), f => if h : ∃ x, use c.1 c.2 = some x then κ.e _ _ _ h.choose_spec (bits f) else Classical.arbitrary _
  | .inr _, f => fun i => f i
def cells : Raw.Cells (Long L) (Calls κ.ω) :=
  Raw.single (named · ≠ none) (fun y => (named y).elim [] Use.string) fun y v => cut κ y (stream v)
abbrev coins : (s : Bytes) → PMF (Long L s) := fun _ => unif _
/-- **The reduction** answers a string of the crate by one call, and draws the other bytes and all other strings in private. -/
abbrev bridge : Raw.Bridge (Long L) (Calls κ.ω) := (cells κ L).bridge (coins L)
variable {L} {α β C : Type} {RC : C → Type}
/-- X gives outside calls for every G, in the form that AsconRingHash.Joins proves for SHAKE128. -/
def Family (X : (Bytes → Fin L → Fin 256) → Ext) : Prop := ∀ G, ∃ fill, Computes (X G) .Shake (tables (stream ∘ G) .Shake fill)
/-- The first byte tells the hash to points (0) and the outer hash (2) from all other strings (1). -/
def kind : Bytes → Fin 3 | 5 :: _ | 6 :: _ => 0 | 7 :: _ => 2 | _ => 1
/-- At most a, h and q calls of the three kinds, and n claims or requests. -/
def Owns (A : Unit → Prog _ (Long L) (List strings.Claim)) (a h q n : ℕ) : Prop :=
  (A ()).Calls (kind · = 0) a ∧ (A ()).Calls (kind · = 1) h ∧ (A ()).Calls (kind · = 2) q ∧ Short n A
def Asks {I : Type} (A : I → Prog _ (Two (Long L) RC) α) (a h q n : ℕ) : Prop := ∀ i,
  (A i).Calls (onBelow (kind · = 0)) a ∧ (A i).Calls (onBelow (kind · = 1)) h ∧ (A i).Calls (onBelow (kind · = 2)) q ∧ (A i).Calls second n
/-- The true output of the model, read from the strings. -/
abbrev truth (still : ∀ y, NoDraw ((bridge κ L).read y)) := Raw.truth still (AsconRing.truth κ.ω)
/-- The attacker on the model's members, with corruption if y is true. For false it is carried f ((bridge κ L).turn A). -/
def onto {n : ℕ} (y : Bool) (f : α → β) (A : strings.Player (Long L) n α) : (model.system n y).Player β :=
  (strings.relay n y f).run fun pk => turn ((bridge κ L).turn A pk)
/-- An owner calls G, shows keys and asks for coins. -/
abbrev Owner (L : ℕ) (B : Type) := Prog (Bytes ⊕ Block ⊕ Unit) (Two (Long L) (Two (fun _ => Unit) fun _ => B))
/-- The events are written down. A call on a string of the outer hash is a try. -/
def logged {B : Type} (μ : PMF B) : (c : Bytes ⊕ Block ⊕ Unit) → List (Event In Block Out B) →
    Prog _ (Long L) (Two (Long L) (Two (fun _ => Unit) fun _ => B) c × List (Event In Block Out B))
  | .inl s, e => (fun v => (v, if h : ∃ a : In × Block, (Use.output a.1 a.2).string = s then .tried h.choose.1 (stream v ·) :: e else e)) <$> call s
  | .inr (.inl k), e => pure ((), .shown k :: e)
  | .inr (.inr _), e => (fun b => (b, .coin b :: e)) <$> sample μ
def announce {B : Type} (u : (owned κ.ω).Sub) : Owner L B Unit := do
  let _ ← forEach ((owned κ.ω).T.keys u.ring) fun k => (call (.inr (.inl k)) : Owner L B _)
  let _ ← (call (.inl (Use.output u.x u.v).string) : Owner L B _)
/-- The game AsconRing.reaches on strings. -/
def reaches {B : Type} (c : strings.Code) (G : Bytes → Fin L → Fin 256) (μ : PMF B) (Φ : Goal In Block Out B)
    (A : Owner L B (List strings.Claim)) : ℝ := (Env.fixed G).Pr <|
  (fun r => Φ r.2 (r.1.filterMap fun d => (c.verify d.1 d.2.1 d.2.2.1 d.2.2.2).map (⟨d.1.map strings.pk, input d.2.1, ·⟩))) <$>
    (do let l ← A; let _ ← forEach (l.filterMap (sub κ.ω)) (announce κ); pure l).serve (logged μ) []
/-- The owner on the crate's calls. -/
def acting {B : Type} (A : Owner L B α) : (owned κ.ω).Owns Out B α := ((bridge κ L).turn (fun _ : Unit => A) ()).via fun
  | .inl (.inl (.inl z)) => (owned κ.ω).act (.world z) | .inl (.inl (.inr z)) => (owned κ.ω).act (.hash z)
  | .inl (.inr a) => (owned κ.ω).act (.out a.1 a.2) | .inr (.inl k) => (owned κ.ω).act (.show k) | .inr (.inr _) => (owned κ.ω).act .coin
/-- A claim for all lengths from 9,624 bytes, where c G is the crate's code at G. -/
def Always (P : Cutter → ∀ {L : ℕ}, ((Bytes → Fin L → Fin 256) → strings.Code) → Prop) : Prop :=
  ∀ κ L, 9624 ≤ L → ∀ X : (Bytes → Fin L → Fin 256) → Ext, Family X → P κ fun G => code (X G) .Shake

/-! ## Claims -/
/-- **No attacker on the crate and G does better than the named attacker on the model,** whatever its calls. -/
def Carries : Prop := Always fun κ {L} c => let b := bridge κ L; let S G := (c G).ring (Long L); let E := design.hashes Out
  (∀ A, let A' := strings.claims (turned (b.layer.run A))
    (∀ still, Under (coins L) (fun G => (S G).wrong (.fixed G) (truth κ still) A)
      (model.wrong E (design.truth Out fun _ _ _ => trivial) A')) ∧
    Under (coins L) (fun G => (S G).exceeds (.fixed G) A) (model.exceeds E A')) ∧
  (∀ T A, Under (coins L) (fun G => (S G).hits (.fixed G) (T ∘ input) A) (model.hits E T fun _ => strings.claim <$> turned (b.layer.run A) ())) ∧
  ∀ U y, let P G := (S G).system U y; let M := model.system U y
    (∀ A : strings.Player (Long L) U _, Under (coins L) (fun G => (P G).chance (.fixed G) (S G).gaps A)
      (M.chance E model.gaps (onto κ y strings.request A))) ∧
    (∀ A : strings.Player (Long L) U _, Under (coins L) (fun G => (P G).chance (.fixed G) (S G).forges A)
      (M.chance E model.forges (onto κ y strings.claim A))) ∧
    (∀ A : strings.Player (Long L) U _, Under (coins L) (fun G => (P G).chance (.fixed G) (S G).frames A)
      (M.chance E model.frames (onto κ y strings.frame A))) ∧
    ∀ A : strings.Player (Long L) U _, Mean (coins L) (fun G => (P G).real (.fixed G) A) (M.real E (onto κ y id A))
/-- **Counts.** A call of G costs one call of its kind. A quantum attacker keeps its queries and layers, each with twice the calls,
and the reduction adds nv + 18 classical calls for each of its n requests. -/
def Counts : Prop := ∀ κ L, let b := bridge κ L
  (∀ A a h q n, Owns A a h q n → AsconRing.Owns (b.layer.run A) a h q n) ∧
  (∀ (I α C : Type) (RC : C → Type) (A : I → Prog _ (Two (Long L) RC) α) a h q n, Asks A a h q n → AsconRing.Asks (b.turn A) a h q n) ∧
  (9624 ≤ L → ∀ (α β : Type) [Nonempty α] [Nonempty β] j q d h,
    (∀ A : Attacker Unit _ (Long L) α, A.Caps Vrf.Qrom.all j q d h → ∃ A' : Attacker Unit _ Hashes α,
      A'.Caps Vrf.Qrom.all (j * 2) q d (2 * h) ∧ Same (turned (b.layer.run A.shadow) ()) (A'.shadow ())) ∧
    ∀ U y n (f : α → β) (A : Attacker _ _ (Two (Long L) (strings.Reply U)) α), A.Caps Sum.isLeft j q d h → Sends Sum.isLeft A.shadow n →
      ∃ A' : Attacker _ _ (Two Hashes (model.system U y).Reply) β, A'.Caps Sum.isLeft (j * 2) q d ((nv + 18) * n + 2 * h) ∧
        ∀ pk, Same (onto κ y f A.shadow pk) (A'.shadow pk))
/-- **Any key,** with the numbers of AsconRing.AnyKey. -/
def AnyKey : Prop := Always fun κ {L} c => let b := bridge κ L; let S G := (c G).ring (Long L)
  (∀ A a h q n, Owns A a h q n → let A' := strings.claims (turned (b.layer.run A)); let B := rings.toOwner A'
    rings.Owns A' (fun _ => true) a (2 * h) q n ∧
    (∀ still, Under (coins L) (fun G => (S G).wrong (.fixed G) (truth κ still) A)
      (ext (2 * h + n * nv) + com (anyLabeller design.F) (design.comR (.pure ()) B))) ∧
    Under (coins L) (fun G => (S G).exceeds (.fixed G) A) (ext (2 * h + n * nv) + coll design.F (design.collR (.pure ()) B))) ∧
  ∀ (T : Slice U8 → Set Out) (p : ℝ) (A : Unit → Prog _ _ strings.Claim) (q : ℕ), (∀ x, mass (unif Out) (T x) ≤ p) →
    (A ()).Calls (kind · = 2) q → Under (coins L) (fun G => (S G).hits (.fixed G) T A) ((q + 1) * p)
/-- **Bias,** with the numbers of AsconRing.Unbiased. The owner shows at most s keys. -/
def Unbiased : Prop := Always fun κ {L} c => ∀ (B : Type) (μ : PMF B) (A : Owner L B (List strings.Claim)) a h q s n,
  A.Calls (onBelow (kind · = 0)) a → A.Calls (onBelow (kind · = 1)) h → A.Calls (onBelow (kind · = 2)) q →
  A.Calls (onSide Sum.isLeft) s → Leaves (·.length ≤ n) A →
  let A' := design.recutOwner _ _ (show Prog _ _ _ from List.filterMap (sub κ.ω) <$> acting κ A)
  A'.Fits (fun _ => true) a (2 * h) q s n 1024 ∧ ∀ (l : Labeller design.F) Φ, Φ.Grows → Under (coins L) (fun G => reaches κ (c G) G μ Φ A)
    (trial μ Φ (design.player l A') + ext (2 * h + n * nv) + com l (design.comR μ A'))
/-- **Honest members,** with the numbers of AsconRing.Honest. -/
def Honest : Prop := Always fun κ {L} c => ∀ U a h q n : ℕ,
  let b := bridge κ L; let S G := (c G).ring (Long L); let P G := (S G).system U false; let h' : ℝ := 2 * h + (nv + 16) * n
  let forge (B : design.Forger U Out) := zk (h' + nv + 16) n + ext (h' + (n + 1) * nv) + coll design.F (design.forgeColl B)
    + prf design.F (design.forgePrf B) + (q + n + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
  (∀ (α β : Type) (f : α → β) (A : strings.Player (Long L) U α), Asks A a h q n →
    rings.Plays (carried f (b.turn A)) (fun _ => true) (a + 2 * n) (2 * h + (nv + 16) * n) q n) ∧
  (∀ A : strings.Player (Long L) U (strings.Request U), Asks A a h q n → (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) →
    Under (coins L) (fun G => (P G).chance (.fixed G) (S G).gaps A) (1 / 2 ^ 744)) ∧
  (n ≤ 2 ^ 94 →
    (∀ d (A : strings.Player (Long L) U strings.Claim), Asks A a h q n →
      Under (coins L) (fun G => (P G).chance (.fixed G) (S G).forges A) (forge (rings.toForger d (carried strings.claim (b.turn A))))) ∧
    ∀ d (A : strings.Player (Long L) U (Fin U × Slice U8 × strings.Claim)), Asks A a h q n → let A' := carried strings.frame (b.turn A)
      Under (coins L) (fun G => (P G).chance (.fixed G) (S G).frames A)
        (forge (rings.toFramer d A') + coll design.F (rings.pairR A') + (q + n + 2) ^ 2 / 2 ^ 257 + U ^ 2 / 2 ^ 160))
/-- **Secrecy with anonymity,** then anonymity and pseudorandomness, with the numbers of AsconRing.Secret. The ideal game answers G from the simulator's oracles. -/
def Secret : Prop := Always fun κ {L} c => ∀ U a h q n : ℕ, n ≤ 2 ^ 94 → let b := bridge κ L; let S G := (c G).ring (Long L)
  let ε (A : strings.Player (Calls κ.ω) U Prop) := let B := rings.toValues (carried id A)
    zk (2 * h + (nv + 16) * n) n + max (prf design.F (design.prfR B)) (prf design.F (design.prfR (design.flip B)))
      + U / 2 ^ 160 + (q + n) * U / 2 ^ 320 + n * U / 2 ^ 256
  (∀ c₀ (A : strings.Player (Long L) U Prop), Asks A a h q n → ∃ p, Mean (coins L) (fun G => ((S G).system U false).real (.fixed G) A) p ∧
    |p - (design.hashes Out).Pr (((strings.blind (rings.blind Out U) c₀).game (unif Out)).run (fun pk => turn (b.turn A pk)) ())|
      ≤ ε (b.turn A)) ∧
  (∀ (c₀ : strings.Code) (A : _ → Prog _ ((c₀.ring (Long L)).Sides U) Prop), Asks A a h q n →
    let side y := ((c₀.ring (Calls κ.ω)).side U y).run (b.turn A)
    (∀ y, AsconRing.Asks (side y) a h q n) ∧ ∃ p, Mean (coins L) (fun G => (S G).anonymous U (.fixed G) A) p ∧ |p| ≤ ε (side true) + ε (side false)) ∧
  ∀ (c₀ : strings.Code) (A : ((c₀.ring (Long L)).system U false).Tester), Asks A a h q n →
    let world y := (((c₀.ring (Calls κ.ω)).system U false).answers (fun _ => unif Out) y).run (b.turn A)
    (∀ y, AsconRing.Asks (world y) a h q n) ∧
      ∃ p, Mean (coins L) (fun G => ((S G).system U false).pseudorandom (.fixed G) (fun _ => unif Out) A) p ∧ |p| ≤ ε (world true) + ε (world false)
end VrfRefine.AsconRingRaw
