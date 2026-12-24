import VrfRefine.Rotatable.Witness.Pins
/-! # The games are played with the code

The families of outside calls are arbitrary here, so that the model cannot stand in for the code. -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Rust (bytes)
open Play
variable {cap : ℕ}

/-- The three kinds of claim give their predicate at each table, family and size, and on the crate's own functions. -/
theorem kinds_read : (∀ P, ForAll P ↔ ∀ cap (g : Table cap) (X : Ext) long, 2 ^ 25 ≤ cap → Computes X g → @P cap g X long) ∧
    (∀ P, InRom P ↔ ∀ cap (F : Table cap → Ext), 2 ^ 25 ≤ cap → (∀ g, Computes (F g) g) → P F) ∧
    ∀ P, OnShake P ↔ ∀ cap long, 2 ^ 25 ≤ cap → @P cap (RotatableHash.shake cap) RotatableHash.crate long :=
  ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩
/-- Each claim bounds the game of the code's scheme, verdict or server. -/
theorem games_read (F : Table cap → Ext) (h D q m) (long odd : Bool) : let S g := vrf (cap := cap) (X := F g) long odd
    let ε A := err D q m + binds long (binder h D long A)
    (Knows F → ∀ A, Within D A q m →
      Mean (fun g => (Env.fixed g).Pr (mine h D A >>= fun r => fooled (F g) r.items fun b => {k | k ∈ r.keys b})) (err D q m) ∧
      Mean (fun g => (Env.fixed g).Pr (A >>= fun l => fooled (F g) l fun _ => .univ)) (err D q m)) ∧
    (Unique F → ∀ A : Unit → Run cap ((Octets × Octets × Among) × Among),
      let B := (fun a => offer long a.1.1 a.1.2.1 a.1.2.2 ++ offer long a.1.1 a.1.2.1 a.2) <$> A ()
      Within D B q m → Mean (fun g => (S g).forks (.fixed g) A) (ε B + 0)) ∧
    (Apart F → ∀ (A : Run cap (Octets × (Octets × Among) × Octets × Among)) n, Asks A n →
      let B := (fun a => offer long a.1 a.2.1.1 a.2.1.2 ++ offer long a.1 a.2.2.1 a.2.2.2) <$> A
      Within D B q m → Mean (fun g => (S g).collides (.fixed g) fun _ => (fun a => ((a.1, a.2.1), (a.1, a.2.2))) <$> A)
        (ε B + (n + 2) ^ 2 / 2 ^ 321)) ∧
    (Moves F → ∀ A : Run cap Move,
      let B := (fun o => (long, .rotation o.old o.new o.y o.y', o.π) :: offer long o.old o.x o.a ++ offer long o.new o.x o.a') <$> A
      Within D B q m → Mean (fun g => strays long g (F g) A) (ε B + 0)) ∧
    (Hidden F → ∀ t (B : Client cap), D ≤ 2 ^ 16 → 0 < t → Law.Calls Sum.isLeft B q → Law.Calls Sum.isRight B m →
      Mean (fun g => (Env.fixed g).Pr (serving D (F g) B)) (simulated D h t B + recovers D h t B + leak D t q m) ∧
      Mean (fun g => -(Env.fixed g).Pr (serving D (F g) B)) (-simulated D h t B + recovers D h t B + leak D t q m)) ∧
    ∀ g, @Correct cap g (F g) long → (∀ U A, ((S g).system U).chance (.fixed g) (Vrf.Core.Scheme.errs U) A = 0) ∧ (¬ Stalls g →
      (∀ x a, (S g).gapAt (.fixed g) x a = 0) ∧ ∀ U due A, ((S g).system U).chance (.fixed g) (Vrf.Core.Scheme.gaps U due) A = 0) :=
  ⟨fun k A w => (k h D A q m w).2, fun k A w => (k long odd A h D q m w).1, fun k A n a w => (k long odd A n a h D q m w).1,
    fun k A w => (k long A h D q m w).1, fun k t B => k h D t B q m, fun _ k => k odd⟩
/-- The tests of the games read the crate's verdict, for all outside calls. -/
theorem code_reads (g : Table cap) (X : Ext) (long : Bool) :
    (∀ l ks (o : Item → Option (List Vrf.Math.F320)), (∀ c ∈ l, verdict c.1 c.2.1 c.2.2 = ok (o c)) →
      (val g (fooled X l ks) ↔ ∃ c ∈ l, ∃ y ∈ o c, ¬ val g (c.2.1.holds c.1 (ks c.1) y))) ∧
    (∀ (a : Move) o v v', verdict long (.rotation a.old a.new a.y a.y') a.π = ok o →
      (vrf (cap := cap) long false).verify a.old a.x a.a = pure v → (vrf (cap := cap) long false).verify a.new a.x a.a' = pure v' →
      strays long g X (pure a) = (Env.fixed g).Pr
        (pure (o ≠ none ∧ v ≠ none ∧ v' ≠ none ∧ ∃ r ∈ a.y.val.zip a.y'.val, ¬ (v = lab r.1 ↔ v' = lab r.2)))) ∧
    (∀ t y b, Passes g long t y (some b) ↔ ∃ π : Octets, bytes π.val = b ∧ verdict long t π = ok (some y)) ∧
    (∀ t y, Passes g long t y none ↔ Stalls g) ∧
    ∀ pk x (π : Among) h, offer long pk x π = [(long, .labels pk (.from (π.1 ++ x :: π.2.1) h), π.2.2)] := by
  refine ⟨fun l ks o e => (val_anyOf ..).trans (exists_congr fun c => and_congr_right fun m => ?_), fun a o v v' e b c => ?_,
    fun _ _ _ => .rfl, fun _ _ => .rfl, fun _ _ _ h => dif_pos h⟩
  · rw [e c m, got_ok]; cases o c <;> simp
  · cases Prog.ret.inj b; cases Prog.ret.inj c
    simp only [strays, pure_bind, e, got_ok]
end VrfRefine.Rotatable.Witness
