import EitherKEM.Circuits.Shannon.Sampler
import EitherKEM.Circuits.Shannon.Streams
/-!
# ShannonKEM's key generation

The circuit samples all 100 candidates, runs the overlap test on each, and keeps the first that passes. This is done
only once, so we make no effort to save gates.
-/
noncomputable section
namespace EitherKEM.Circuits.Shannon
open Sum ShannonKEM.KEM
open Complexity (IsProj len)
open ShannonKEM (Bit Bits bitAt)
variable {L : Level}

/-- The first candidate that passes a test. -/
theorem hashCircuit_find {A B α β ι : Type} [Wired A] [Wired B] [Wired α] [Wired β] [Zero β] {s t m : ℕ}
    {candidate : ι → (A → B) → α → β} {p : β → Prop} [DecidablePred p] (h : ∀ i, HashCircuit (candidate i) s m)
    (test : Decides p t) (l : List ι) :
    HashCircuit (fun H x => let first := (l.map (candidate · H x)).find? (p ·); (first.isSome, first.getD 0))
      (l.length * (s + t + 3 * len (Bool × β))) (l.length * m) := by
  induction l with
  | nil => exact (HashCircuit.wires (.const (false, 0))).mono (Nat.zero_le _) (Nat.zero_le _)
  | cons i l ih =>
    have both := IsProj.id (α := β × Bool × β)
    rw [List.length_cons, Nat.succ_mul l.length, Nat.succ_mul l.length]
    refine ((((h i).prodMk ih).map ((test.comp_proj both.fst).ite
      (((IsProj.const true).prodMk both.fst).hasCirc (s := 0)) (both.snd.hasCirc (s := 0)))).mono
      (by omega) (by omega)).congr fun H x => ?_
    by_cases passes : p (candidate i H x)
    · simp only [List.map_cons, List.find?_cons, passes, decide_true, ite_true, Option.isSome_some, Option.getD_some]
    · simp only [List.map_cons, List.find?_cons, passes, decide_false, ite_false]

variable (listed : L ∈ levels)
include listed

theorem decides_overlapTest :
    Decides (fun e : Fin L.code.ℓA → L.code.SecretVector => ShannonKEM.Slots.PassesOverlapTest L.code.overlap e)
      (2 ^ 42) := by
  have few : Fintype.card (Fin L.code.k ⊕ Fin L.code.k) ≤ 2 ^ 19 := by count_at listed
  have one (i : Fin L.code.ℓA) (c : Fin L.code.k ⊕ Fin L.code.k) :=
    Decides.eq_const ((isProj_at (isProj_at IsProj.id i) c).hasCirc (s := 0)) (1 : Bit)
  have ν (c) := HasNumber.count (one · c) 7 (by count_at listed)
  have power (c) := (ν c).map (b := 256) (2 ^ ·) fun e => Nat.pow_lt_pow_right one_lt_two ((ν c).lt e)
  have shared (i) := HasNumber.count (fun c => (one i c).and (.of_decide ((ν c).table fun a => decide (2 ≤ a)))) 19 few
  have common (i j) := HasNumber.count (fun c => (one i c).and (one j c)) 19 few
  exact ((Decides.all fun c => (ν c).le_const 5).and <|
    ((HasNumber.sum power 19 few).le_const L.code.overlap.B1).and <|
    (Decides.all fun i => (shared i).le_const L.code.overlap.B2).and <|
    .all fun i => .all fun j => ((common i j).le_const L.code.overlap.B3).given (i ≠ j)).weaken
    (by count_at listed) fun _ => .rfl

/-- **KeyGen.** The circuit says whether it succeeds, and if so it outputs the secret key. -/
theorem exists_keyGen (σ : MasterSeed) : ∃ (found : L.Hash → Bool) (sk : L.Hash → L.code.SecretKey),
    HashCircuit (fun H (_ : Unit) => (found H, (sk H).ζ, (sk H).seed, (sk H).vectors)) (2 ^ 50) (2 ^ 20) ∧
    ∀ H, Params.keyGen H σ = bif found H then some (sk H) else none := by
  classical
  let master (H : L.Hash) := Params.stream H 3 (slice (bitAt σ) 0) (slice (bitAt σ) 320) 0
  let out (H : L.Hash) := Params.stream640 H 4 (slice (master H) 0)
  let start r := 1088 * (1 + r * ShannonKEM.Scheme.blocksFor L.code.ℓA L.code.t)
  let first (H : L.Hash) : Option (Fin L.code.ℓA → L.code.SecretVector) :=
    ((List.range 100).map fun r => L.code.sample (out H) (start r)).find?
      (ShannonKEM.Slots.PassesOverlapTest L.code.overlap ·)
  have fromMaster (p n : ℕ) : HashCircuit (fun H (_ : Unit) => (slice (master H) p : Bits (Fin n))) _ _ :=
    hashCircuit_slice 3 (.const _) (.const _) (.const _) p n
  have fromOut (p n : ℕ) := (hashCircuit_slice640 L.code 4 .id p n).comp (fromMaster 0 640)
  have search := hashCircuit_find (fun r => (fromOut (start r) _).map
    (hasCirc_sampleVectors (k := L.code.k) (t := L.code.t) L.code.ℓA (by count_at listed)))
    (decides_overlapTest listed) (List.range 100)
  refine ⟨fun H => (first H).isSome, fun H => ⟨slice (out H) 0, (first H).getD 0, slice (master H) 640⟩,
    ((search.select IsProj.id.fst).prodMk <| (fromMaster 640 320).prodMk <| (fromOut 0 320).prodMk <|
      search.select IsProj.id.snd).mono (by count_at listed) (by count_at listed), fun H => ?_⟩
  show (first H).map _ = _
  dsimp only
  cases first H <;> rfl

/-- The public key, by the full product with the matrix. -/
theorem hashCircuit_publicKey {α : Type} [Wired α] {sk : α → L.code.SecretKey} (hseed : IsProj fun x => (sk x).seed)
    (hvectors : IsProj fun x => (sk x).vectors) :
    HashCircuit (fun H x => Params.publicKey H (sk x)) (2 ^ 44) (2 ^ 25) := by
  have given := IsProj.id (α := α × (Fin L.code.k → Bits (Fin L.code.k ⊕ Fin L.code.ℓA)))
  have rows := HashCircuit.pi fun c : Fin L.code.k =>
    hashCircuit_row L.code hseed (.const (c := c) (c.2.trans (by count_at listed)))
  have entry (p : Fin L.code.ℓA × Fin L.code.k) :=
    have e := isProj_at (hvectors.comp given.fst) p.1
    hasCirc_add_dot (isProj_at e (inl p.2)) (isProj_comp (isProj_at given.snd p.2) inl) (isProj_comp e inr)
  exact (((HashCircuit.wires hseed).append (rows.andThen (.pi_const entry))).mono (by count_at listed)
    (by count_at listed)).congr fun _ _ => rfl

end EitherKEM.Circuits.Shannon
