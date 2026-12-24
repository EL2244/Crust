import AESIndependence.AES.Design
import AESIndependence.Rounds.Keyed

/-!
# AES is an AES-like cipher, up to linear maps at its ends

The standard applies ShiftRows before MixColumns, and leaves MixColumns out of the last round. Look at each state and
each key through ShiftRows, and at the last ones through MixColumns as well. Then both differences disappear, and the
keys are still independent and uniform.
-/

noncomputable section
namespace AESIndependence
open Equiv

section General

variable {V : Type} [AddCommGroup V] {π π' : ℕ → Perm V} {r t : ℕ} {ε : ℝ}

theorem keyAlternating_eq_foldl (π : ℕ → Perm V) (r : ℕ) (keys : Fin (r + 1) → V) (x : V) :
    keyAlternating π r keys x = Fin.foldl r (fun x j => π j x + keys j.succ) (x + keys 0) := by
  induction r with
  | zero => rw [Fin.foldl_zero]; rfl
  | succ r ih => rw [Fin.foldl_succ_last, keyAlternating, Perm.mul_apply, ih]; rfl

/-- Changing the basis between the rounds does not affect how fast the keys mix. -/
theorem Mixes.relabel [Fintype V] [DecidableEq V] (h : Mixes ((List.range r).map π') t (alternatingGroup V) ε)
    (L : ℕ → V ≃+ V) (hL : ∀ j < r, π' j * (L j).toEquiv = (L (j + 1)).toEquiv * π j) :
    Mixes ((List.range r).map π) t (alternatingGroup V) ε := fun f => by
  have same (n : ℕ) (hn : n ≤ r) : (tuples V t).keyed ((List.range n).map π') (tuples V t (L 0).toEquiv f) =
      tuples V t (L n).toEquiv ((tuples V t).keyed ((List.range n).map π) f) := by
    induction n with
    | zero => exact OrthRep.avg_map_comm _ (linear_normalizes _) f
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, OrthRep.keyed_append]
      rw [ih (by omega), ← OrthRep.keyed_mul_right _ (linear_normalizes _), hL n hn,
        OrthRep.keyed_mul_left _ (linear_normalizes _)]
  simpa only [same r le_rfl, OrthRep.norm_map, OrthRep.avg_map_comm _ (normalizes_alternating _)] using
    h (tuples V t (L 0).toEquiv f)

end General

namespace AES

/-- The states of AES, with their bytes as elements of the field. -/
abbrev FieldState := Fin 4 → Fin 4 → GF256

def shiftLayer : FieldState ≃+ FieldState := ⟨moveWords shift, fun _ _ => rfl⟩

def mixLayer : FieldState ≃+ FieldState := .piCongrRight fun _ => mixColumn

def sboxLayer : Perm FieldState := layer fun _ => layer fun _ => sboxPerm

/-- Round `j` of `r`, counted from zero, without its key. -/
def unkeyedRound (r j : ℕ) : Perm FieldState :=
  if j + 1 = r then sboxLayer.trans shiftLayer.toEquiv else sboxLayer.trans (shiftLayer.trans mixLayer).toEquiv

theorem round_eq (r j : ℕ) (key x : FieldState) : round (j + 1 = r) key x = unkeyedRound r j x + key := by
  have sub : subBytes x = sboxLayer x := funext₂ fun c i => sbox_eq (x c i)
  have mix (x : FieldState) : mixColumns x = mixLayer x := funext₂ fun c i => (mixColumn_apply (x c) i).symm
  unfold round unkeyedRound
  rw [sub]
  by_cases last : j + 1 = r
  · rw [ite_eq_left (decide_eq_true last), ite_eq_left last]; rfl
  · rw [ite_eq_right (mt of_decide_eq_true last), ite_eq_right last]
    exact congrArg (addRoundKey key) (mix (shiftLayer (sboxLayer x)))

theorem encrypt_eq (r : ℕ) (keys : Fin (r + 1) → FieldState) :
    ⇑(keyAlternating (unkeyedRound r) r keys) = encrypt r keys :=
  funext fun x => (keyAlternating_eq_foldl _ r keys x).trans <|
    congrArg (Fin.foldl r · (x + keys 0)) (funext₂ fun x j => (round_eq r j (keys j.succ) x).symm)

theorem rounds_eq (r : ℕ) : rounds r = withRandomKeys (unkeyedRound r) r := congrArg law (funext (encrypt_eq r)).symm

/-- AES mixes as fast as the AES-like cipher with the same components. -/
theorem mixes_of_design {r t : ℕ} {ε : ℝ} (h : Mixes (.replicate r design.round) t (alternatingGroup _) ε) :
    Mixes ((List.range r).map (unkeyedRound r)) t (alternatingGroup _) ε := by
  refine Mixes.relabel (π' := fun _ => design.round) (by rwa [List.map_const', List.length_range])
    (fun j => if j = r then mixLayer.trans shiftLayer else shiftLayer) fun j hj => ?_
  simp only [unkeyedRound, ite_eq_right hj.ne]
  split_ifs <;> exact Equiv.ext fun _ => rfl

end AES
end AESIndependence
