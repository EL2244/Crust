import TweakableRounds.Definitions
import Shared.Complexity.Circuit.Bool
import Shared.Cryptography.Ideal.Distinguishing
import Shared.Cryptography.Pseudorandom.OracleCircuits

/-!
# Circuits with `q` queries and `t` gates

Such a circuit is an algorithm with `q` queries, so the bounds for unlimited time apply to it. It is also the shared library's
notion of a circuit with an oracle, except that the library counts gates and queries together.
-/

noncomputable section
namespace TweakableRounds
open Complexity Cryptography Function

variable {Q R Y : Type} [Bits Q] [Bits R] [Bits Y] {q q' t t' : ℕ} {v : (Q → R) → Y} {μ ν ξ : Law (Q → R)} {ε ε' : ℝ}

theorem Within.mono (h : Within q t v) (hq : q ≤ q') (ht : t ≤ t') : Within q' t' v := by
  induction h generalizing q' t' with
  | start => exact .start
  | @gates _ _ s _ _ _ _ _ _ _ hf ih => exact Nat.sub_add_cancel (show s ≤ t' by omega) ▸ (ih hq (by omega)).gates hf
  | query _ ih => exact Nat.sub_add_cancel (show 1 ≤ q' by omega) ▸ (ih (by omega) ht).query

theorem TimedIndist.trans (h : TimedIndist q t ε μ ν) (h' : TimedIndist q t ε' ν ξ) : TimedIndist q t (ε + ε') μ ξ :=
  fun D hD => (abs_sub_le _ _ _).trans (add_le_add (h D hD) (h' D hD))

/-! ## Forgetting the time -/

theorem Within.exists_queryAlg (h : Within q t v) : ∃ A : QueryAlg Q R Y, A.AtMost q ∧ ∀ O, A.run O = v O := by
  induction h with
  | start => exact ⟨.ret (), by simp⟩
  | @gates _ _ _ _ _ _ _ _ f _ _ ih =>
    obtain ⟨A, few, run⟩ := ih
    exact ⟨A.map f, few.map f, by simp [run]⟩
  | query _ ih =>
    obtain ⟨A, few, run⟩ := ih
    exact ⟨A.bind fun y => .ask y.2 fun answer => .ret (y.1, answer), few.bind (by simp), by simp [run]⟩

theorem TimedIndist.of_queryIndist (h : QueryIndist q ε μ ν) : TimedIndist q t ε μ ν := fun D hD => by
  obtain ⟨A, few, run⟩ := hD.exists_queryAlg
  simpa only [QueryAlg.advantage, run] using h A few

/-! ## The shared library's circuits with an oracle -/

/-- The library charges one gate for each bit of an answer. -/
theorem Within.hasOracleCirc (h : Within q t v) : HasOracleCirc (fun O (_ : Unit) => v O) (t + q * len R) := by
  induction h with
  | start => exact IsProj.id.hasCirc.hasOracleCirc
  | gates _ hf ih => exact (hf.hasOracleCirc.comp ih).mono (by omega)
  | query _ ih =>
    exact (((IsProj.id.fst.hasCirc (s := 0)).hasOracleCirc.prodMk (HasOracleCirc.query.comp_proj IsProj.id.snd)).comp ih).mono
      (by rw [add_one_mul]; omega)

/-- The converse, if the queries are all the strings of some length. -/
theorem Within.of_hasOracleCirc (strings : Bijective (bits : Q → _)) {D : (Q → R) → F2}
    (h : HasOracleCirc (fun O (_ : Unit) => D O) t) : Within t t D := by
  obtain ⟨s, le, wires, built, output⟩ := h
  suffices ∃ (Y : Type) (_ : Bits Y) (v : (Q → R) → Y), Within s s v ∧
      ∀ wire ∈ wires, ∃ read : Y → F2, IsProj read ∧ ∀ O, read (v O) = wire O () by
    obtain ⟨Y, _, v, hv, holds⟩ := this
    obtain ⟨read, free, same⟩ := holds _ (output ())
    simpa only [same, bit_F2] using (hv.gates (free.hasCirc (s := 0))).mono le le
  clear le output
  induction built with
  | start => exact ⟨Unit, _, _, .start, by rintro _ ⟨input, -, rfl⟩; exact ⟨_, IsProj.const (input ()), fun _ => rfl⟩⟩
  | gate op _ ha hb ih =>
    obtain ⟨Y, _, v, hv, holds⟩ := ih
    choose read free same using holds
    refine ⟨_, _, _, (hv.gates ((IsProj.id.hasCirc (s := 0)).prodMk (IsProj.op op (free _ ha) (free _ hb)))).mono
      (Nat.le_succ _) le_rfl, ?_⟩
    rintro wire (rfl | old)
    exacts [⟨_, IsProj.id.snd, by simp [same]⟩, ⟨_, (free _ old).comp IsProj.id.fst, same _ old⟩]
  | query x j _ hx ih =>
    obtain ⟨Y, _, v, hv, holds⟩ := ih
    choose read free same using holds
    choose asked spelled using fun y => strings.2 fun i => read _ (hx i) y
    have asked_eq (O) : asked (v O) = x O () := strings.1 ((spelled _).trans (funext fun i => same _ (hx i) O))
    have circuit : HasCirc asked 0 := hasCirc_bits.1 ((IsProj.pi fun i => free _ (hx i)).hasCirc.congr spelled)
    refine ⟨_, _, _, (hv.gates ((IsProj.id.hasCirc (s := 1)).prodMk circuit)).query, ?_⟩
    rintro wire (rfl | old)
    exacts [⟨_, IsProj.id.snd.bit j, by simp [asked_eq]⟩, ⟨_, (free _ old).comp IsProj.id.fst, same _ old⟩]

/-- The library's `StrongPRP` gives what the theorems ask of the block cipher. -/
theorem TimedIndist.of_oracleIndist (h : OracleIndist (t + q * len R) ε μ ν) : TimedIndist q t ε μ ν := fun D hD => by
  simpa using h _ (hD.hasOracleCirc.proj IsProj.id.ofBool)

/-- What the theorems conclude gives the library's notion of security. -/
theorem TimedIndist.oracleIndist (strings : Bijective (bits : Q → _)) (h : TimedIndist t t ε μ ν) : OracleIndist t ε μ ν :=
  fun D hD => by simpa using h _ ((Within.of_hasOracleCirc strings hD).gates (IsProj.id.toBool.hasCirc (s := 0)))

end TweakableRounds
