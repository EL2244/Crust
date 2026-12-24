import Vrf.Qrom.Witness.NormalMarks
import Vrf.Qrom.Proof.Normal.BothHashes
/-! # The bounds on the inner hash, evaluated on the small scheme -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
/-- At the test of two values for equality, with r = 384 and |U| = 128, the premises of (d) hold and its whole right side is below 1. -/
def WeakBelow : Prop := ∀ (V : Type) [Fintype V] [Nonempty V], let S := toy (Fin 128) V; let T := Values S Bool 1
  let A := plainly fun _ : T.Pub => do let y ← req (T := T) (.output (0, true)); (y = ·) <$> req (T := T) (.output (0, false))
  let B := Samples.simulator (A.inside (fromRows S Bool 1)) 2 ((384 - 2) / (2 * 2)) 384 False; let fake := pure fun _ : Fin 1 => ()
  A.Meets reading (Law.Plain all · 1) 0 0 2 ∧ (∀ pk k u, NoDraw (S.eval pk k u)) ∧
  weak S 1 384 .closed fake (fun i => aside (fun _ => unif S.In) (B.shadow i)) + 24 * 2 ^ 2 / 384 +
    Real.pi ^ 2 * (2 * 0 + 2) ^ 3 / (3 * Fintype.card S.In) + Env.closed.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each 1 fun _ => S.keygen) +
    Env.closed.Pr ((¬ Injective ·) <$> fake) < 1
/-- The same for (e), at the attacker that hands in an opened value, with r = 192, |V| = 768 and |U| = 256. -/
def PoolBelow : Prop := let S := soft (Fin 256) (Fin 768) ∅ 0
  let W := hashedValues S Bool 1 (fun _ _ _ => trivial) false false; let W' := poolValues S 1 192 (fun _ _ _ => trivial) false false
  let A := plainly fun _ : (probed W true).Pub => (·.1.map ((0, true), ·)) <$> req (T := probed W true) (.act (.prove 0 false ()))
  let B := Samples.simulator (A.inside (fromInputs S Bool 1 192 (fun _ _ _ => trivial) false false ())) 2 ((192 - 2) / (2 * 2)) 192 none
  A.Meets reading (Law.Plain (probed W true).mark · 1) 0 0 1 ∧ (∀ pk k u, Law.Plain all (S.eval pk k u) 0) ∧
  (probed W' true).chance .closed (guesses W' true) (fun k => aside (fun _ => unif S.In) (B.shadow (fun i => (k i).1, fun j i => (k i).2 j))) +
    12 * 2 ^ 2 / 192 + Quantum.collisionBound (0 + 1) (0 + 1) (1 + 1) (1 / Fintype.card S.In) +
    Env.closed.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each 1 fun _ => S.keygen) < 1
/-- With both hashes on a table of 2^256 values of 256 bits, each attacker with 2^64 queries, calls and requests has δ at most 2^-58. -/
def BothBelow : Prop := ∀ (U V X Y : Type) [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] [Fintype X] (μ : PMF Y), let S := toy U V
  ∀ (A : Attacker _ _ (Above (S := Values S X 1) id named (Y := Y)) Prop) (q d h : ℕ), Fintype.card U = 2 ^ 256 → Fintype.card V = 2 ^ 256 →
  A.Meets all (Law.Plain Sum.isLeft · 1) q d h → q + h ≤ 2 ^ 64 → d ≤ q →
  (simulator id named (faked ((inner S X).system ((inner S X).lasting 1)) (left (pure fun _ => ()))) fun _ => unif V).delta
    (world (world .closed _ (unif U)) _ μ) (fun _ => μ) A.shadow ≤ 1 / 2 ^ 58
/-- A simulator of proofs and one of values meet the premises of (a) in the split form together, with Adv_prf = 0 and no clash. -/
def SplitMet : Prop := Sized fun X V _ _ _ c => let P := prover V c (id : X → X); let M : (quiet (users X V 1 c)).Sim := { muteSim X V c with }
  (∀ x t, Law.Plain all (P.oracle x t) 0) ∧ M.Still (fun _ => unif V) 0 ∧ (∀ A, M.delta .closed (fun _ => unif V) A = 0) ∧
  (Fintype.card V = 2 ^ 256 → Spread (unif V) (1 / 2 ^ 256)) ∧ clash (named (X := X)) (P.on M) .closed (fun _ => unif V) = 0
def BoundsClaim : Prop := WeakBelow ∧ PoolBelow ∧ BothBelow ∧ SplitMet
theorem lone {Q K α : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R α) (f : α → Fin 1 → K) : E.Pr ((fun a => ¬ Injective (f a)) <$> p) = 0 :=
  zero_of _ (Hop.leaves_map _ fun _ => not_not.2 fun _ _ _ => Subsingleton.elim ..)
theorem weakBelow : WeakBelow := fun V _ _ => by
  refine ⟨(collides (Fin 128) V true).1, fun _ _ _ => trivial, ?_⟩
  rw [(weakly (Fin 128) V true).1, lone, lone _ _ fun a => a]
  simpa using small.1
theorem poolBelow : PoolBelow := by
  obtain ⟨a, b, -, c⟩ := reuses (Fin 256) (Fin 768) true 0 192
  refine ⟨a, b, ?_⟩
  have := c 2 ((192 - 2) / (2 * 2))
  have s := small.2
  rw [lone]
  simp only [Fintype.card_fin, Nat.cast_ofNat] at this ⊢
  linarith
set_option exponentiation.threshold 400 in
theorem bothBelow : BothBelow := fun U V X Y _ _ _ _ _ μ A q d h cU cV hA l dq => by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 2 ^ 200 := ⟨_, rfl⟩
  have := (bothHashes _ X Y _ (toy U V) 1 r .closed μ (pure fun _ => ()) A q d h (Quantum.Lifting.tabled_fixed _ _) (fun _ _ _ => trivial) hA
    (l.trans (hr ▸ by norm_num))).1
  rw [(weakly U V true).1, lone, lone _ _ fun a => a, ((terms _ _ Y _ _).1 _ (Values (toy U V) X 1) (named (X := X)) fun k a b e =>
    Prod.ext (Subsingleton.elim ..) (Prod.mk.inj e).2).2] at this
  have T : (q + h : ℝ) ≤ 2 ^ 64 := by exact_mod_cast l
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have dq : (d : ℝ) ≤ q := by exact_mod_cast dq
  have a : 24 * ((q + h : ℕ) : ℝ) ^ 2 / r ≤ 24 * (2 ^ 64) ^ 2 / 2 ^ 200 := by rw [hr]; push_cast; gcongr; norm_num
  have b : Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card U) ≤ 3.15 ^ 2 * (2 * 2 ^ 64) ^ 3 / (3 * 2 ^ 256) := by
    rw [show (Fintype.card U : ℝ) = 2 ^ 256 by exact_mod_cast cU]; gcongr
    exacts [Real.pi_lt_d2.le, by linarith]
  have s : √(h : ℝ) ≤ 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have s' : √(q * d : ℝ) ≤ 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]⟩
  have c : √(work q d h / Fintype.card V) ≤ 1 / 2 ^ 62 := by
    rw [show (Fintype.card V : ℝ) = 2 ^ 256 by exact_mod_cast cV]
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (b := (2 ^ 64 + 2 * 2 ^ 64) ^ 2 / 2 ^ 256) (by unfold work; gcongr) (by norm_num)⟩
  refine this.trans ?_
  norm_num at a b c ⊢
  linarith
theorem splitMet : SplitMet := fun X V _ _ _ c =>
  ⟨fun x => x.elim, by rintro (⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) _ ⟨⟩,
    fun A => ((composes.1 _ _ _ (prover V c id) { muteSim X V c with } (fun _ => unif V) 0 0).2.2 (toy X V) _ _ _ _ A).trans ((muted X V c).1 A),
    fun e => (show (Fintype.card V : ℝ) = 2 ^ 256 by exact_mod_cast e) ▸ spread,
    ((terms _ _ Unit _ _).1 _ (users X V 1 c) (named (X := X)) fun _ _ _ e => Prod.ext (Subsingleton.elim ..) (Prod.mk.inj e).2).2 _ _⟩
theorem boundsClaim : BoundsClaim := ⟨weakBelow, poolBelow, bothBelow, splitMet⟩
end Vrf.Qrom.Normal.Witness
