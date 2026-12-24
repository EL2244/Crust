import Vrf.Ring.Quantum.Statement.AnyKey
import Vrf.Ring.Quantum.Statement.Honest
import Vrf.Ring.Quantum.Statement.Hide
import Vrf.Ring.Quantum.Statement.Sound
import Vrf.Ring.Quantum.Statement.Ideal
/-! # Theorem 1 for the Ascon ring VRF on the code's calls, against quantum queries

Rings are the lists of N keys, and outputs have 256 bits. The attacker makes `q` queries in `d` layers and `h` classical calls to all oracles
together. What is left are ε_twin and ε_tell for Ascon's mode, at named programs with their budgets. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Qrom Scheme Fintype
open Vrf.Core (work)
namespace Scheme.Listed
variable {X M : Type} [Fintype X] {W₀ : Ideal.World} {C : Scheme (hashed W₀ (Option X) Block) KeyBits X M Block} (L : C.Listed)
  (T : C.Told) (E₀ : Env C.Z C.RZ)
/-- An attacker beside honest members, with `n` requests. -/
def Within {Y α : Type} {U : ℕ} (A : L.Player Y U α) (q d h n : ℕ) : Prop := Played Sum.isLeft Sum.isLeft 1 q d h A ∧ Sends Sum.isLeft A n
/-- The teller's budget in the game of the mode: one test or call a query, and `n` values beside the public keys. -/
def Lands {Y : Type} {U : ℕ} (A : L.Player Y U Prop) (q d h n : ℕ) : Prop :=
  (L.teller T A).Fits all 1 q d (h + 2 * n) (U + n) ∧ Law.Calls (Tell.off none) (L.teller T A) n
/-- **Parts 1 and 2,** with `n` claims. `ε` bounds a false statement. -/
def Owned (N : ℕ) (ε : (q d h n : ℕ) → ℝ) : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] (q d h n : ℕ),
  let P := L.vrf Y; let E := C.upon E₀ Y
  (∀ A, Core.Short n A → Counted all all 1 q d h (A ()) → let B := L.keysOf (A ()); let t := twin C.F (side E₀) B
    Lists B all 1 q d h (n * N) ∧ (∀ plain, P.wrong E (C.truth Y plain) A ≤ ε q d h n + t) ∧ P.exceeds E A ≤ ε q d h n + t) ∧
  ∀ (N' B' : Type) (β : PMF B') (A : L.QOwner Y N' B') (p : ℝ), Leaves (·.length ≤ n) A → Counted first first 1 q d h A →
    let B := L.pairsOf (Prod.fst <$> A.run β); let t := twin C.F (side E₀) B
    Lists B all 1 q d h (n * (N + 1)) ∧
    (∀ (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * card Y) →
      L.reaches E₀ β (qhitsAll x D) A ≤ work q d (h + n + 1) * p ^ j + ε q d h n + t) ∧
    ∀ (m c : ℕ) (input : B' → X) (D : Said Block N' B' → Finset Y) (η : ℝ), (∀ s, ((D s).card : ℝ) ≤ p * card Y) →
      Core.Spread (β.map input) η → L.reaches E₀ β (qsteers m c input D) A ≤ c * p + √(work q d (h + n) * η) + ε q d h n + t
/-- **Parts 3 and 4.** `z` bounds the simulation, `s` a false statement beside simulated proofs, and the verifier makes `v` calls. -/
def Kept (z s : (q d h n : ℕ) → ℝ) (v : ℕ) : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] (U q d h n : ℕ), card Y = 2 ^ 256 →
  let P := L.vrf Y; let E := C.upon E₀ Y; let t (A : L.Player Y U Prop) := tell C.F (side E₀) (L.teller T A)
  (L.told T Y U).Still (unif Y) 1 ∧
  (∀ A, L.Within A q d h n → L.Lands T A q d h n ∧ Core.Ring.Blind.delta E (L.told T Y U) (unif Y) A ≤
    z q d h n + t A + √(work q d h * (U / 2 ^ 320)) + n * U / 2 ^ 320 + n * U / 2 ^ 256) ∧
  (∀ A, L.Within A q d h n → L.Lands T (L.forging A) q d (h + (2 + v)) n ∧ (P.system U false).chance E P.forges A ≤
    z q d (h + v) n + t (L.forging A) + s q d h n + U / 2 ^ 160) ∧
  ∀ A, L.Within A q d h n → L.Lands T (L.framing A) q d (h + (2 + v)) (n + 1) ∧ (P.system U false).chance E P.frames A ≤
    z q d (h + v) n + t (L.framing A) + s q d h n + work q d (h + n + 1) ^ 2 / 2 ^ 256 + (n + 1) * (2 ^ 160 + U) / 2 ^ 320
/-- **Correctness,** for any number of queries, if the last list has N keys. -/
def Correct (N : ℕ) (η : ℝ) : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] (U : ℕ) (A : L.Player Y U _),
  (∀ pk, Leaves (·.2.1.length = N) (A pk)) → ((L.vrf Y).system U false).chance (C.upon E₀ Y) (L.vrf Y).gaps A ≤ η
/-- The short form, for up to 2^29 members and `n` requests or claims. Hiding is charged at the work W₀, which counts the `v` calls of one
verification, and soundness and the terms of part 2 at the work W, which counts `c` honest calls (`Owned` has part 2 at the owner's own work). -/
def Brief (N n v c : ℕ) (z s : ℝ → ℝ) : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] (U q d h : ℕ), card Y = 2 ^ 256 → U ≤ 2 ^ 29 →
  let P := L.vrf Y; let E := C.upon E₀ Y; let t (A : L.Player Y U Prop) := tell C.F (side E₀) (L.teller T A)
  let W₀ := work q d (h + v); let W := work q d (h + c)
  (∀ A, Core.Short n A → Counted all all 1 q d h (A ()) → let B := L.keysOf (A ()); let t := twin C.F (side E₀) B
    Lists B all 1 q d h (n * N) ∧ (∀ plain, P.wrong E (C.truth Y plain) A ≤ s W + t) ∧ P.exceeds E A ≤ s W + t) ∧
  (∀ (N' B' : Type) (β : PMF B') (A : L.QOwner Y N' B') (p : ℝ), 0 ≤ p → Leaves (·.length ≤ n) A → Counted first first 1 q d h A →
    let B := L.pairsOf (Prod.fst <$> A.run β); let t := twin C.F (side E₀) B
    Lists B all 1 q d h (n * (N + 1)) ∧
    (∀ (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * card Y) →
      L.reaches E₀ β (qhitsAll x D) A ≤ W * p ^ j + s W + t) ∧
    ∀ (m k : ℕ) (input : B' → X) (D : Said Block N' B' → Finset Y) (η : ℝ), 0 ≤ η → (∀ s, ((D s).card : ℝ) ≤ p * card Y) →
      Core.Spread (β.map input) η → L.reaches E₀ β (qsteers m k input D) A ≤ k * p + √(W * η) + s W + t) ∧
  (L.told T Y U).Still (unif Y) 1 ∧
  (∀ A, L.Within A q d h n → L.Lands T A q d h n ∧ Core.Ring.Blind.delta E (L.told T Y U) (unif Y) A ≤ z W₀ + t A) ∧
  (∀ A, L.Within A q d h n → L.Lands T (L.forging A) q d (h + (2 + v)) n ∧
    (P.system U false).chance E P.forges A ≤ z W₀ + s W + t (L.forging A)) ∧
  ∀ A, L.Within A q d h n → L.Lands T (L.framing A) q d (h + (2 + v)) (n + 1) ∧
    (P.system U false).chance E P.frames A ≤ z W₀ + s W + W ^ 2 / 2 ^ 256 + t (L.framing A)
end Scheme.Listed

/-- **The headline on hashed trees.** Finding a place takes no call. -/
def CalledQuantum : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M)
    (L : (S.called ℓ X M W₀ u).Listed), S.Sized → Nonempty X → Nonempty M → 0 < S.z.counters →
  L.ring = (table _ Block S.N).spelled → (∀ l v, (L.path l v).prog.Calls all 0) →
  let E₀ : Env _ _ := .random (S.called ℓ X M W₀ u).ν; let c := S.calls X M
  L.Owned E₀ S.N (fun q d h n => soundErr 13 (work q d (h + n * (2 * c) + (c + S.nv X M)))) ∧
  L.Kept (Setup.told u W₀) E₀ (fun q d h n => let W := work q d h
      √(W / 2 ^ 128) + n * S.stuck X M + 2 * prefixes (card S.z.Sent) W n + 8 * prefixes (2 ^ 256) W n)
    (fun q d h n => let W := work q d (h + (n + 3) * c); soundErr 13 W + W ^ 2 / 2 ^ 256) (2 * c) ∧
  L.Correct E₀ S.N (2 ^ 256 * S.stuck X M)
/-- **At the code's parameters.** With 24 bytes of fresh salt the bounds serve 2^64 requests, and with the code's 16 bytes hiding costs
a factor √n. A gap has chance 2^-744 at most. -/
def CalledQuantumAt : Prop := ∀ (s : ℕ) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : (Code.salted s).Outputs (Code.saltedLanes s) X M)
    (L : ((Code.salted s).called _ X M W₀ u).Listed), Nonempty X → Nonempty M → L.ring = (table _ Block 1024).spelled →
  (∀ l v, (L.path l v).prog.Calls all 0) → let E₀ : Env _ _ := .random ((Code.salted s).called _ X M W₀ u).ν
  let sim (W : ℝ) := soundErr 13 W + W ^ 2 / 2 ^ 256
  L.Correct E₀ 1024 (1 / 2 ^ 744) ∧
  (s = 192 → L.Brief (Setup.told u W₀) E₀ 1024 (2 ^ 64) (2 ^ 18) (2 ^ 83) (fun W => 4 * √(W / 2 ^ 128) + 1 / 2 ^ 62) sim) ∧
  (s = 128 → ∀ n ≤ 2 ^ 64, L.Brief (Setup.told u W₀) E₀ 1024 n (2 ^ 18) ((n + 3) * 2 ^ 18)
    (fun W => (2 + 3 * √n) * √(W / 2 ^ 128) + 2 * n ^ 2 / 2 ^ 128 + 1 / 2 ^ 95) sim)

/-! ## With an ideal permutation in Ascon's place -/
/-- Ascon's permutation as an oracle, in both directions. -/
@[reducible] def asconWorld : Ideal.World := ⟨Block ⊕ Block, fun _ => Block, Unit, .pure (), fun _ z => z.elim Ascon.P Ascon.P.symm⟩
section
variable {X G α : Type} [Fintype X] {RG : G → Type}
/-- The calls of H and of the permutation, in the order of the mode's world. -/
def toMode : (c : (hashed asconWorld (Option X) Block).Z ⊕ G) → Prog _ (Two (ideal .none (Option X) Block).R RG) (Two (hashed asconWorld (Option X) Block).R RG c)
  | .inl z => call (R := Two (ideal .none (Option X) Block).R RG) (.inl (.inl z))
  | .inr g => call (R := Two (ideal .none (Option X) Block).R RG) (.inr g)
def Teller.toMode {U : ℕ} (D : Teller (hashed asconWorld (Option X) Block) RG U KeyBits (Option X) Block α) :
    Teller (ideal .none (Option X) Block) RG U KeyBits (Option X) Block α := D.via fun
  | .inl c => up (Ring.toMode c) | .inr c => call (R := Two (Two _ RG) (Tell U KeyBits (Option X) Block)) (.inr c)
/-- The mode's world with Ascon's permutation, and the mode in it. -/
@[reducible] def atAscon (X : Type) [Fintype X] : Ideal.World :=
  { ideal .none (Option X) Block with μ := (unif (Option X → Block)).map fun H => ((H, Ascon.P), ()) }
def modeAt : Fn (atAscon X) KeyBits (Option X) Block := fun k a => { mode (W₀ := .none) inMap outMap k a with }
end
/-- An attacker may call Ascon's permutation in superposition. The games of its reductions are those of the mode at that permutation. With
an ideal permutation in its place the same programs have these bounds. -/
def LandsIdeal : Prop := ∀ (X G : Type) [Fintype X] (RG : G → Type) (E : Env G RG) (q d h n : ℕ), Quantum.Tabled E all →
  let F := Setup.F X asconWorld; let F' := mode (W₀ := .none) (A := Option X) inMap outMap
  (∀ (U v : ℕ) (D : Teller _ RG U KeyBits (Option X) Block Prop), tell F E D = tell modeAt E D.toMode ∧
    (U ≤ 2 ^ 29 → n ≤ 2 ^ 65 → D.Fits all 1 q d h v → Law.Calls (Tell.off none) D n →
      tell F' E D.toMode ≤ √(8 * work q (max d (n + 1)) h / 2 ^ 128) + 1 / 2 ^ 60)) ∧
  ∀ B, twin F E B = twin modeAt E (B.via toMode) ∧ (Lists B all 1 q d h n → twin F' E (B.via toMode) ≤ work q d (h + 3 * n) / 2 ^ 160)
/-- The same tellers have the bound that counts layers and requests apart. -/
def LandsSplit : Prop := ∀ (X G : Type) [Fintype X] (RG : G → Type) (E : Env G RG) (q d h n U v : ℕ)
    (D : Teller (hashed asconWorld (Option X) Block) RG U KeyBits (Option X) Block Prop), Quantum.Tabled E all →
  U ≤ 2 ^ 29 → n ≤ 2 ^ 65 → D.Fits all 1 q d h v → Law.Calls (Tell.off none) D n →
    tell (mode (W₀ := .none) (A := Option X) inMap outMap) E D.toMode ≤ splitCost q d h n (1 / 2 ^ 128) + 1 / 2 ^ 60
/-- The named tellers and listers of a scheme in that world land there, the tellers with both bounds. -/
def Scheme.Listed.Joined {X M : Type} [Fintype X] {C : Scheme (hashed asconWorld (Option X) Block) KeyBits X M Block} (L : C.Listed) (T : C.Told)
    (E₀ : Env C.Z C.RZ) : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] (U q d h n : ℕ),
  let E : Env _ (C.Side Y) := side E₀; let F' := mode (W₀ := .none) (A := Option X) inMap outMap
  (∀ A : L.Player Y U Prop, U ≤ 2 ^ 29 → n ≤ 2 ^ 65 → L.Lands T A q d h n → let D := L.teller T A
    tell C.F E D = tell modeAt E D.toMode ∧ tell F' E D.toMode ≤ √(8 * work q (max d (n + 1)) (h + 2 * n) / 2 ^ 128) + 1 / 2 ^ 60 ∧
      tell F' E D.toMode ≤ splitCost q d (h + 2 * n) n (1 / 2 ^ 128) + 1 / 2 ^ 60) ∧
  ∀ B, Lists B all 1 q d h n → twin C.F E B = twin modeAt E (B.via toMode) ∧ twin F' E (B.via toMode) ≤ work q d (h + 3 * n) / 2 ^ 160

end Vrf.Ring
