import Vrf.Core.Statement.Real
import Vrf.Core.Statement.Ledger
/-! # Pins for the ring VRF, the tag and the committee

The wrappers are fixed at all arguments, the committee and the simulators branch by branch, and the three claims are written out
with their games, budgets and numbers. -/
noncomputable section
namespace Vrf.Core.Designs
open Classical Common Quantum Vrf.Ideal Vrf.Ring Vrf.Ring.Scheme Table
open Vrf.Qrom (all Counted)

/-- The mode with an ideal permutation. -/
abbrev idealMode (X : Type) [Fintype X] := mode (W₀ := .none) (A := Option X) inMap outMap
/-- What the wrappers say of any number, program, list of rings and simulator, and the sizes. -/
def Wrappers : Prop :=
  (∀ (X G : Type) [Fintype X] (RG : G → Type) (E : Env G RG) (x ε : ℝ), Tabled E all →
    (∀ B, UpToTwins E x ε B ↔ x - twin (Setup.F X asconWorld) E B ≤ ε ∧ twin (idealMode X) E (B.via toMode) ≤ 1 / 2 ^ 92) ∧
    ∀ U (D : Teller _ RG U KeyBits (Option X) Block Prop),
      (UpToTelling E x ε D ↔ x - tell (Setup.F X asconWorld) E D ≤ ε ∧ tell (idealMode X) E D.toMode ≤ 1 / 2 ^ 27)) ∧
  (∀ (X M : Type) [Fintype X] u (L : (ascon X M u).Listed),
    Rings L ↔ L.ring = (Ring.table _ Block 1024).spelled ∧ ∀ l v, (L.path l v).prog.Calls all 0) ∧
  (∀ (Q : Type) (R : Q → Type) (S : System Q R) [Fintype S.Out] [Nonempty S.Out] (M : S.Sim) E q d h e, Secrecy M E q d h e ↔
    (∀ A : Attacker _ _ _ Prop, A.Caps Sum.isLeft 1 q d h →
      |S.real E A.shadow - E.Pr ((M.game fun _ => unif S.Out).run A.shadow ())| ≤ e) ∧
    (∀ A : Attacker _ _ S.Tests Prop, A.Caps Sum.isLeft 1 q d h → |S.pseudorandom E (fun _ => unif S.Out) A.shadow| ≤ 2 * e) ∧
    ∀ m (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → S.chance E (S.predicts m) A.shadow ≤ 2 * e + m / Fintype.card S.Out) ∧
  Fintype.card Pad = 2 ^ 256 ∧ Fintype.card Digest = 2 ^ 768 ∧ Fintype.card Value = 2 ^ 256

section
variable (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
/-- A simulator's call of the random oracles. -/
abbrev pass {En : Type} (z : Point N K C) :
    Prog ((_ ⊕ Empty) ⊕ En) (Two (Two (Answer N K C Y) Nothing) fun _ => Option Y) (Answer N K C Y z) := left (left (call z))
/-- The tag's simulator starts with one draw, passes on a call away from its seeds, reads one output at a seed, and acts with no call. -/
def TagBranches : Prop := let M := tagSim N K C Y
  M.start = (do let t ← sample (unif ((Fin N → C) × (Fin N → K))); pure (fun _ => t.1, t, [])) ∧ ∀ c s l,
  (∀ x k, k ≠ s x → M.oracle (.inl (x, k)) ((c, s), l) = (·, (c, s), l) <$> pass N K C Y (.inl (x, k))) ∧
  (∀ c' x k, c' ≠ c ∨ k ≠ s x →
    M.oracle (.inr ((c', x), k)) ((c, s), l) = (·, (c, s), l) <$> pass N K C Y (.inr ((c', x), k))) ∧
  (∀ x, M.oracle (.inl (x, s x)) ((c, s), l) = (·, (c, s), l) <$> do
      (← right (call (0, x))).elim (pass N K C Y (.inl (x, s x))) fun _ => pure (c x)) ∧
  (∀ x, M.oracle (.inr ((c, x), s x)) ((c, s), l) = (·, (c, s), l) <$> do
      (← right (call (0, x))).elim (pass N K C Y (.inr ((c, x), s x))) pure) ∧
  (∀ e, M.defined e ((c, s), l) = pure true) ∧
  (∀ i b, M.agrees (.reply i ()) ((c, s), l) = pure (true, (c, s), l) ∧
    M.act (.reply i ()) b ((c, s), l) = pure ((some (), ()), (c, s), l ++ [()])) ∧
  ∀ i j x b, M.agrees (.prove i j x ()) ((c, s), l) = pure (decide (j < l.length), (c, s), l) ∧
    M.act (.prove i j x ()) b ((c, s), l) = pure (if j < l.length then some (some (s x), ()) else none, (c, s), l)
/-- The table's simulator answers calls as the tag's does, and acts with no call. -/
def TableBranches : Prop := let M := sim N K C Y
  M.start = (do let t ← sample (unif ((Fin N → C) × (Fin N → K))); pure (fun _ => t.1, t)) ∧ ∀ t,
  (∀ z, M.oracle z t = (fun r => (r.1, t)) <$> (tagSim N K C Y).oracle z (t, [])) ∧ (∀ e, M.defined e t = pure true) ∧
  (∀ a, M.agrees a t = pure (true, t)) ∧
  ∀ i b, (∀ x, M.act (.prove i x ()) b t = pure ((some (t.2 x), ()), t)) ∧ M.act (.corrupt i) b t = pure (some t.2, t)
/-- The ledger's simulator starts with one draw, passes on each call, adds its own lines to a check, and proves with no call. -/
def LedgerBranches (X M : Type) [Fintype X] (n : ℕ) : Prop := let B := Ledger.blind K C X M Y n
  B.start = (do let k ← sample (unif (Fin n → C)); pure (k, ∅)) ∧ ∀ t,
  (∀ w, B.oracle (.check w) t = do let b : Bool ← left (Ledger.ask (K := K) (.check w)); pure (b || decide (w ∈ t), t)) ∧
  (∀ z, (∀ w, z ≠ .check w) → B.oracle z t = (·, t) <$> left (Ledger.ask z)) ∧
  ∀ l x m y, B.prove l x m () y t = pure ((y, ()), insert (l, x, m, y) t)
variable {N} {n t : ℕ} {X : Type} (Λ : Layout n t N X) [AddCommGroup Y] [NeZero n]
/-- The threshold is exact. A member gets the seeds of its cells, a vote shows those of its input, and any member may fall at any time.
Verifier, true output and vote check read the cells of the input. A proof is put together from the votes with no call. -/
def CommitteeSteps : Prop := let T := shared K C Y Λ; let S := quorums K C Y Λ; let V := vrf N K C Y
  let sum (x : X) (f : Fin N → Prog _ (Answer N K C Y) (Option Y)) := total <$> each N fun y => if Λ.inp y = x then f y else pure (some 0)
  (∀ x (I : Set (Fin n)), t ≤ I.ncard ↔ ∀ y, Λ.inp y = x → ∃ i ∈ I, Λ.holds i y) ∧
  (∀ l k x, S.opens l (k, x) ↔ t ≤ {i | (.corrupt i, true) ∈ l ∨ (.vote i x, true) ∈ l}.ncard) ∧
  S.start = (do let k ← V.keygen; pure (k.1, ⟨fun i => (k.1, fun y => if Λ.holds i y then some (k.2 y) else none), k, [], ∅⟩)) ∧
  (∀ c s i, S.act c (.corrupt i) s = pure (some (s.st i), ⟨s.st, s.world, .corrupt i :: s.acts, insert i s.bad⟩)) ∧
  (∀ s w x, T.vote s w x = pure ((some fun y => if Λ.inp y = x then s.2 y else none, ()), s, w)) ∧
  (∀ s w, T.key s = some s.1 ∧ (∀ i, T.step i s w () = pure ((), s, w)) ∧ ∀ B, T.use B w () = pure ((), w)) ∧
  (∀ c k x v, ∃ who : Fin N → Fin n, ∃ p, T.combine c k x v = pure (some p) ∧ ∀ y u, (v (who y)).bind (· y) = some u → p y = u) ∧
  (∀ c s k x, s.Held k → S.output c (k, x) s = sum x fun y => V.eval k s.world.2 y) ∧
  (∀ k x, (∀ p, T.verify k x p = sum x fun y => V.verify k y (p y)) ∧
    (sharedTruth K C Y Λ).at' k x = sum x ((truth N K C Y).at' k)) ∧
  ∀ c k i x v, T.valid c k i x v = (fun b => decide (∀ y, b y)) <$> each N fun y =>
    if Λ.inp y = x ∧ Λ.holds i y then (v y).elim (pure false) fun p => Option.isSome <$> V.verify k y p else pure true
/-- The committee's simulator starts with one draw and passes on a call at a cell that is not shown. At a shown cell it answers from its
draw, and at the last one from the output. It acts with no call. -/
def CommitteeBranches [Nonempty (Fin N)] : Prop := let M := sharedSim K C Y Λ
  M.start = (do let u ← sample (unif (((Fin N → C) × (Fin N → K)) × (Fin N → Y))); pure (u.1.1, u, [])) ∧ ∀ c s m l,
  let u : M.τ := (((c, s), m), l)
  (∀ y, Λ.shown l y ↔ ∃ i, Λ.holds i y ∧ ((.corrupt i, true) ∈ l ∨ (.vote i (Λ.inp y), true) ∈ l)) ∧
  (∀ z, tied N K C Y (c, s) z = none → M.oracle z u = (·, u) <$> pass N K C Y z) ∧
  (∀ y, let z : Point N K C := .inr ((c, y), s y)
    (¬ Λ.shown l y → M.oracle z u = (·, u) <$> pass N K C Y z ∧
      M.oracle (.inl (y, s y)) u = (·, u) <$> pass N K C Y (.inl (y, s y))) ∧
    (Λ.shown l y → y ≠ Λ.last (Λ.inp y) l → M.oracle z u = pure (m y, u) ∧ M.oracle (.inl (y, s y)) u = pure (c y, u)) ∧
    (Λ.shown l y → y = Λ.last (Λ.inp y) l → M.oracle z u = (·, u) <$>
      (fun v => v.getD 0 - ∑ y' with Λ.inp y' = Λ.inp y ∧ y' ≠ y, m y') <$> right (call (c, Λ.inp y)))) ∧
  (∀ k x, M.defined (k, x) u = pure (decide (k = c ∧ ∃ i, (.corrupt i, true) ∉ l))) ∧ (∀ a, M.agrees a u = pure (true, u)) ∧
  ∀ i b, (∀ x, M.act (.vote i x) b u =
      pure ((some fun y => if Λ.inp y = x ∧ Λ.holds i y then some (s y) else none, ()), u.1, (.vote i x, true) :: l)) ∧
    M.act (.corrupt i) b u = pure (some (c, fun y => if Λ.holds i y then some (s y) else none), u.1, (.corrupt i, true) :: l)
end
def Branches : Prop := ∀ (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y],
  (TableBranches N K C Y ∧ ∀ (X M : Type) [Fintype X] n, LedgerBranches K C Y X M n) ∧
  TagBranches N K C Y ∧ ∀ (n t : ℕ) (X : Type) (Λ : Layout n t N X) [AddCommGroup Y] [NeZero n],
    CommitteeSteps K C Y Λ ∧ ∀ [Nonempty (Fin N)], CommitteeBranches K C Y Λ

/-! ## The claims, written out -/
/-- The ring VRF. `t` and `a` are the terms at Ascon's permutation, and `t'` and `a'` those at an ideal one. `fits` is a
teller's budget. -/
def OfRing : Prop := ∀ (X M : Type) [Fintype X] [Nonempty X] [Nonempty M],
  Nonempty ((Code.salted 128).Outputs (Code.saltedLanes 128) X M) ∧ ∀ u,
  let C := (Code.salted 128).called (Code.saltedLanes 128) X M asconWorld u
  (∃ L : C.Listed, Rings L) ∧ ∀ L : C.Listed, Rings L → ∀ U ≤ 2 ^ 29, let Y := Fin (2 ^ 256); let P := L.vrf Y
  let E := C.upon (.random C.ν) Y; let F := side (Y := Y) (.random C.ν : Env _ _); let T := Setup.told u asconWorld
  let S := P.system U false; let q := 2 ^ 32; let h := 2 ^ 64
  let t (A : Unit → _) := twin modeAt F ((L.keysOf (A ())).via toMode)
  let t' (A : Unit → _) := twin (idealMode X) F ((L.keysOf (A ())).via toMode)
  let a A := tell modeAt F (L.teller (U := U) T A).toMode; let a' A := tell (idealMode X) F (L.teller (U := U) T A).toMode
  let ok {α : Type} (A : L.Player Y U α) := Qrom.Played Sum.isLeft Sum.isLeft 1 q q h A ∧ Sends Sum.isLeft A q
  let fits A c n := (L.teller (U := U) T A).Fits all 1 q q (c + 2 * n) (U + n) ∧ Law.Calls (Tell.off none) (L.teller (U := U) T A) n
  (∀ A : L.Player Y U _, (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) → S.chance E P.gaps A ≤ 1 / 2 ^ 744) ∧
  (∀ A, Leaves (·.length ≤ q) (A ()) → Counted all all 1 q q h (A ()) → t' A ≤ 1 / 2 ^ 92 ∧ Lists (L.keysOf (A ())) all 1 q q h (2 ^ 42) ∧
    (∃ plain, P.wrong E (C.truth Y plain) A ≤ 1 / 2 ^ 26 + t A) ∧ P.exceeds E A ≤ 1 / 2 ^ 26 + t A) ∧
  (∀ D p A, 0 ≤ p → (∀ x, mass (unif Y) (D x) ≤ p) → Counted all second 1 q q h (A ()) → P.hits E D A ≤ 2 ^ 68 * p) ∧
  (∀ A, ok A → fits (L.forging A) (h + (2 + 2 ^ 18)) q ∧
    S.chance E P.forges A ≤ 1 / 2 ^ 12 + a (L.forging A) ∧ a' (L.forging A) ≤ 1 / 2 ^ 27) ∧
  (∀ A, ok A → fits (L.framing A) (h + (2 + 2 ^ 18)) (q + 1) ∧
    S.chance E P.frames A ≤ 1 / 2 ^ 12 + a (L.framing A) ∧ a' (L.framing A) ≤ 1 / 2 ^ 27) ∧
  (L.told T Y U).Still (unif Y) 1 ∧
  ∀ A, ok A → fits A h q ∧ (L.told T Y U).delta E (unif Y) A ≤ 1 / 2 ^ 12 + a A ∧ a' A ≤ 1 / 2 ^ 27
/-- The tag, at all budgets and at 2^64. -/
def OfTag : Prop := let N := 2 ^ 20; let K := Fin (2 ^ 256); let C := Fin (2 ^ 768); let Y := ZMod (2 ^ 256)
  let T := tag N K C Y; let E := rom N K C Y; let M := tagSim N K C Y; let w := 2 ^ 64
  (∀ xs, T.gapAt E xs = 0) ∧ (∀ A, T.wrong E (truth N K C Y) A ≤ 1 / 2 ^ 236 ∧ T.forks E A ≤ 1 / 2 ^ 236) ∧
  (∀ W p A, 0 ≤ p → (∀ c x, mass (unif Y) (W c x) ≤ p) → Law.Calls all (A ()) w → T.hits E W A ≤ 2 ^ 65 * p) ∧
  M.Still (fun _ => unif Y) 2 ∧ Secrecy M E w w w (1 / 2 ^ 62) ∧ ∀ q d h : ℕ, Secrecy M E q d h √(work q d h / 2 ^ 256)
/-- The committee, for each layout. -/
def OfLayouts : Prop := ∀ (n t N : ℕ) (X K C Y : Type) [Fintype X] [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y]
    [Nonempty Y] [AddCommGroup Y] [NeZero n] [Nonempty (Fin N)] (Λ : Layout n t N X), 0 < t →
  let T := shared K C Y Λ; let ρ := sharedRules K C Y Λ; let S := Threshold.system ρ; let E := rom N K C Y; let M := sharedSim K C Y Λ
  let ε : ℝ := N * Fintype.card K ^ 2 / Fintype.card C
  (∀ A, S.chance E (Threshold.unkeyed ρ fun _ _ => True) A = 0) ∧ (∀ A, S.chance E (Threshold.differs ρ) A = 0) ∧
  (∀ A, S.chance E (Threshold.mutes ρ fun _ _ => True) A = 0) ∧ (∀ A, S.chance E (Threshold.stalls ρ fun I => t ≤ I.ncard) A ≤ ε) ∧
  (∀ A, S.chance E (Threshold.lies ρ) A ≤ ε) ∧ (∀ A, S.chance E (Threshold.parts ρ) A ≤ ε) ∧
  (∀ A, T.wrong E (sharedTruth K C Y Λ) A ≤ ε) ∧ (∀ A, T.forks E A ≤ ε) ∧
  (∀ (q d h : ℕ) W p (A : Attacker Unit _ (Answer N K C Y) _), 0 ≤ p → (∀ c x, mass (unif Y) (W c x) ≤ p) → A.Caps all 1 q d h →
    T.hits E W A.shadow ≤ work q d (h + (N + 1)) * p + ε) ∧
  M.Still (fun _ => unif Y) 1 ∧ (∀ q d h : ℕ, Secrecy M E q d h √(work q d h / Fintype.card K)) ∧
  (X → ∃ A, (∀ c, Law.Calls all (A c) N) ∧ (quorums Unit C Y Λ).chance (rom N Unit C Y) ((quorums Unit C Y Λ).predicts 1) A = 1)
/-- The committee of 3 of 5, with the terms in numbers. -/
def OfFive : Prop := ∃ Λ : Layout 5 3 (10 * 2 ^ 20) (Fin (2 ^ 20)),
  let N := 10 * 2 ^ 20; let K := Fin (2 ^ 256); let C := Fin (2 ^ 768); let Y := ZMod (2 ^ 256); let w := 2 ^ 64
  let T := shared K C Y Λ; let ρ := sharedRules K C Y Λ; let E := rom N K C Y
  (∀ A, (Threshold.system ρ).chance E (Threshold.stalls ρ fun I => 3 ≤ I.ncard) A ≤ 1 / 2 ^ 232) ∧
  (∀ A, T.wrong E (sharedTruth K C Y Λ) A ≤ 1 / 2 ^ 232) ∧
  (∀ W p (A : Attacker Unit _ (Answer N K C Y) _), 0 ≤ p → (∀ c x, mass (unif Y) (W c x) ≤ p) → A.Caps all 1 w w w →
    T.hits E W A.shadow ≤ 2 ^ 132 * p + 1 / 2 ^ 232) ∧
  Secrecy (sharedSim K C Y Λ) E w w w (1 / 2 ^ 62)
def RealRead : Prop := OfRing ∧ OfTag ∧ OfLayouts ∧ OfFive
end Vrf.Core.Designs
