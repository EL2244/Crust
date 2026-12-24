import Mathlib.Logic.Function.Basic
import Forms.MlDsaLoops

/-! SampleInBall of FIPS 204 under a cap on the bytes that it reads. -/
namespace Words.Ball
open Standards Standards.Fips204

/-- The bytes that the sampler keeps for the places i, i + 1, .., 255. -/
def pick : Nat → List Nat → List Nat
  | _, [] => []
  | i, b :: r => if i ≤ 255 ∧ b ≤ i then b :: pick (i + 1) r else pick i r

/-- The sign bits, from the first eight bytes of the stream, and the next n bytes. -/
def signs (ρ : Bytes) (i : Nat) : Bool := (BytesToBits (H ρ 8)).toList.getD i false
def further (ρ : Bytes) (n : Nat) : List Nat := ((H ρ (8 + n)).toList.drop 8).map (·.toNat)

def coefficients (c : R) (i : Nat) : Int := c[i]?.getD 0

variable [P : ParameterSet]

/-- The output of SampleInBall, if it stops within 8 + n bytes of its stream. -/
def capped (n : Nat) (ρ : 𝔹 (lam / 4)) : Option R :=
  if (pick (256 - τ) (further ρ n)).length = τ then SampleInBall ρ else none

/-! The output as a function of the signs and the kept bytes. -/

section
omit P
variable (t : Nat) (s : Nat → Bool)
/-- Swap number n, of t, at the place j. -/
def step (n j : Nat) (c : Nat → Int) : Nat → Int :=
  Function.update (Function.update c (256 - t + n) (c j)) j (if s n then -1 else 1)
def shuffle : Nat → (Nat → Int) → List Nat → (Nat → Int)
  | _, c, [] => c
  | n, c, j :: js => shuffle (n + 1) (step t s n j c) js
end

open Agree.MlDsa (place stream getElem_H SampleInBall_iff)

theorem foldl_place (h : Bits) (bs : Bytes) (n) (d : R) :
    let r := bs.foldl (place h) (d, 256 - τ + n)
    let l := pick (256 - τ + n) (bs.map (·.toNat))
    r.2 = 256 - τ + n + l.length ∧ coefficients r.1 = shuffle τ (h.getD · false) n (coefficients d) l := by
  have := P.range
  induction bs generalizing n d with
  | nil => exact ⟨rfl, rfl⟩
  | cons j bs ih =>
    rw [List.map_cons, List.foldl_cons, place, pick]
    by_cases c : 256 - τ + n < 256 ∧ j.toNat ≤ 256 - τ + n
    · rw [dif_pos c, if_pos ⟨by omega, c.2⟩]
      obtain ⟨a, b⟩ := ih (n + 1) _
      refine ⟨a.trans (by simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]), b.trans ?_⟩
      rw [shuffle]
      congr 1
      funext x
      have := j.isLt
      simp only [step, coefficients, Function.update_apply, Vector.getElem?_set, show 256 - τ + n + τ - 256 = n by omega,
        eq_comm (a := x), Vector.getElem?_eq_getElem this]
      by_cases b : h.getD n false <;> split <;> (try split) <;> simp_all
    · rw [dif_neg c, if_neg (by omega)]; exact ih n d

omit P in
theorem further_eq (ρ : Bytes) (n) : further ρ n = ((List.range n).map fun t => stream H ρ (8 + t)).map (·.toNat) :=
  congrArg _ (List.ext_getElem (by simp) fun i _ _ => by simp [getElem_H])

theorem SampleInBall_eq_some (ρ : 𝔹 (lam / 4)) (c : R) : SampleInBall ρ = some c ↔
    ∃ n, (pick (256 - τ) (further ρ n)).length = τ ∧
      coefficients c = shuffle τ (signs ρ) 0 (fun _ => 0) (pick (256 - τ) (further ρ n)) := by
  have := P.range
  have zero : coefficients 0 = fun _ => 0 := by funext i; by_cases i < 256 <;> simp [coefficients, *]
  have inj {a b : R} (e : coefficients a = coefficients b) : a = b := by
    ext i hi; simpa [coefficients, hi] using congrFun e i
  rw [SampleInBall_iff]
  refine exists_congr fun n => ?_
  obtain ⟨a, b⟩ := foldl_place (BytesToBits (H ρ 8)).toList ((List.range n).map fun t => stream H ρ (8 + t)) 0 0
  rw [← further_eq, zero, Nat.add_zero] at b
  rw [← further_eq, Nat.add_zero] at a
  exact ⟨fun e => by rw [e] at a b; exact ⟨by simp only at a; omega, b⟩,
    fun e => Prod.ext (inj (b.trans e.2.symm)) (by simp only; omega)⟩

/-- The signs and the n further bytes determine the capped output. -/
theorem capped_eq (n) (ρ : 𝔹 (lam / 4)) : (capped n ρ).map coefficients =
    if (pick (256 - τ) (further ρ n)).length = τ then
      some (shuffle τ (signs ρ) 0 (fun _ => 0) (pick (256 - τ) (further ρ n)))
    else none := by
  have := P.range
  rw [capped]
  split
  next e =>
    obtain ⟨a, b⟩ := foldl_place (BytesToBits (H ρ 8)).toList ((List.range n).map fun t => stream H ρ (8 + t)) 0 0
    rw [← further_eq, show coefficients 0 = fun _ => 0 by funext i; by_cases i < 256 <;> simp [coefficients, *]] at b
    rw [(SampleInBall_eq_some ρ _).2 ⟨n, e, b⟩]; exact congrArg some b
  next => rfl

/-- If the sampler stops, some cap is enough. -/
theorem exists_capped {ρ : 𝔹 (lam / 4)} {c} (h : SampleInBall ρ = some c) : ∃ n, capped n ρ = some c :=
  ((SampleInBall_eq_some ρ c).1 h).imp fun _ e => (if_pos e.1).trans h

theorem of_capped {n} {ρ : 𝔹 (lam / 4)} {c} (h : capped n ρ = some c) : SampleInBall ρ = some c :=
  (Option.ite_none_right_eq_some.1 h).2

end Words.Ball
