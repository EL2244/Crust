import MaxCutOneWay.Background.BitsPolyTime
import MaxCutOneWay.Function.Strings

/-!
# The function takes polynomial time

One Turing machine computes the function of Construction 8.2, in time polynomial in `k`, `a`, `b`, `B` and the number of
copies. It finds `q` by trial division, compares the large powers that define `κ` and `d` in binary, and evaluates Φ by
Gaussian elimination.
-/

noncomputable section
namespace MaxCutOneWay
open Complexity Cryptography

-- Instance search finds the codes of deeply nested tables.
set_option synthInstance.maxSize 4096

variable {α : Type} {e : α → Tree} {k b q ℓ : α → ℕ}

/-! ## Evaluating Φ -/

-- The library's rule for all binomial coefficients asks that `2 ^ k` be polynomial.
attribute [-ptime] PTime.choose

@[local ptime] theorem ptime_choose_two (hk : PTime e k) : PTime e fun a => (k a).choose 2 := by
  simp only [Nat.choose_two_right]
  ptime

@[local ptime] theorem ptime_nthPair {t : ∀ a, Fin ((k a).choose 2)} (hk : PTime e k) (ht : PTime e t) :
    PTime e fun a => nthPair (t a) := by
  refine .of_unique (by ptime) ?_ fun a p => (eq_nthPair_iff (t a) p).symm
  simp only [Prod.Lex.toLex_lt_toLex]
  ptime

@[local ptime] theorem ptime_weight {V : α → Type} [∀ a, Coded (V a)] [∀ a, AddCommMonoid (V a)]
    {U : ∀ a, EdgeTable (k a) (b a) (V a)} {j : ∀ a, Clique (k a) (b a)} (add : PAdd e V) (hU : PTime e U)
    (hj : PTime e j) : PTime e fun a => weight (U a) (j a) := by
  have := PTime.of_listed_fin hj.listed
  unfold weight
  ptime

theorem ptime_Φ {F : α → Type} [∀ a, Coded (F a)] [∀ a, Field (F a)] {r h : α → ℕ}
    {s : ∀ a, Description (k a) (b a) (r a) (h a) (F a)} {j : ∀ a, Clique (k a) (b a)} (field : PField e F)
    (masks : PTime e r) (rest : PTime e h) (hs : PTime e s) (hj : PTime e j) : PTime e fun a => Φ (s a) (j a) := by
  classical
  have := field.add
  have U' : PTime e fun a (c : Fin (r a)) => weight (s a).1 (j a) (Fin.castAdd (h a) c) := by ptime
  have U'' : PTime e fun a (c : Fin (h a)) => weight (s a).1 (j a) (Fin.natAdd (r a) c) := by ptime
  have R' : PTime e fun a => Matrix.of fun i (c : Fin (r a)) => weight ((s a).2 i) (j a) (Fin.castAdd (h a) c) := by
    ptime
  have R'' : PTime e fun a => Matrix.of fun i (c : Fin (h a)) => weight ((s a).2 i) (j a) (Fin.natAdd (r a) c) := by
    ptime
  have coefficients := PTime.vecMul field.add field.mul (.fin masks) U' (PTime.matrixInv field R')
  have combination := PTime.vecMul field.add field.mul (.fin rest) coefficients R''
  have value := PTime.sub' (by ptime) (PNeg.pi (.fin rest) field.neg) U'' combination
  exact PTime.ite (PDec.isUnitMatrix field R') value.some .none

/-! ## Drawing from bits -/

/-- An integer is read in binary, and only its residue is written in unary. -/
theorem ptime_integer_mod [∀ a, NeZero (q a)] {s : ∀ a, Str (ℓ a)} (hq : PTime e q) (hs : PTime e s) :
    PTime e fun a => integer (s a) % q a :=
  have place : PTime (ext e fun a => Fin (ℓ a)) fun p => p.2.val := by ptime
  have binary := BTime.sumNat (f := fun a (i : Fin (ℓ a)) => (s a i).val * 2 ^ i.val) (PTime.univ hs.listed)
    (hs.unlam.zmodVal.btime.mulNat ((PTime.const 2).btime.powNat place))
  (PTime.modBinary binary hq fun _ => NeZero.pos _).congr fun _ => by rw [integer_eq_sum]

theorem ptime_residue [∀ a, NeZero (q a)] {s : ∀ a, Str (ℓ a)} (hq : PTime e q) (hs : PTime e s) :
    PTime e fun a => (integer (s a) : ZMod (q a)) :=
  .of_val ((ptime_integer_mod hq hs).congr fun _ => ZMod.val_natCast ..)

theorem ptime_vertex [∀ a, NeZero (b a)] {s : ∀ a, Str (ℓ a)} (hb : PTime e b) (hs : PTime e s) :
    PTime e fun a => Fin.ofNat (b a) (integer (s a)) := ptime_integer_mod hb hs

/-! ## Construction 8.2 -/

variable (e) in
/-- The five parameters are computed in polynomial time, in unary. -/
structure Parameters.Computed (P : α → Parameters) : Prop where
  k : PTime e fun x => (P x).k
  a : PTime e fun x => (P x).a
  b : PTime e fun x => (P x).b
  B : PTime e fun x => (P x).B
  copies : PTime e fun x => (P x).copies

namespace Parameters.Computed
variable {P : α → Parameters} (h : Computed e P)
include h

theorem weaken (ι : α → Type) [∀ a, Coded (ι a)] : Computed (ext e ι) fun p => P p.1 :=
  ⟨h.k.weaken, h.a.weaken, h.b.weaken, h.B.weaken, h.copies.weaken⟩

/-- By Bertrand's postulate, the search for the prime ends soon. -/
protected theorem q : PTime e fun x => (P x).q := by
  obtain ⟨_, _, _, _, _⟩ := h
  have bound : PTime e fun x => 2 * ((P x).k.choose 2 * (P x).B + 1) := by ptime
  exact PTime.find (p := fun x i => (P x).k.choose 2 * (P x).B ≤ i ∧ i.Prime) _ (by ptime)
    (bound.pbound.of_le fun x => (P x).q_le)

protected theorem κ : PTime e fun x => (P x).κ :=
  have secrets : BTime e fun x => (P x).b ^ (P x).k := h.b.btime.powNat h.k
  BTime.clog h.q.btime ((PTime.const 100).btime.mulNat secrets)

protected theorem d : PTime e fun x => (P x).d :=
  have third : BTime e fun x => (P x).a ^ ((P x).k / 3) := h.a.btime.powNat (h.k.divNat (.const 3))
  (h.κ.addNat (.const 1)).maxNat (BTime.clog h.q.btime ((PTime.const 16).btime.mulNat third))

protected theorem D : PTime e fun x => (P x).D := h.d.subNat h.κ

protected theorem ℓ : PTime e fun x => (P x).ℓ := by
  unfold Parameters.ℓ Parameters.m
  ptime [h.k, h.b, h.q, h.d, h.D]

protected theorem draw {z : ∀ x, (P x).Seed} (hz : PTime e z) : PTime e fun x => (P x).draw (z x) := by
  unfold Parameters.draw
  ptime [ptime_residue, ptime_vertex, h.k, h.b, h.q, h.κ, h.D]

/-- **The function takes polynomial time.** -/
protected theorem f {z : ∀ x, Fin (P x).copies → (P x).Seed} (hz : PTime e z) : PTime e fun x => (P x).f (z x) := by
  have copy := h.weaken fun x => Fin (P x).copies
  have drawn := copy.draw hz.unlam
  have value := ptime_Φ (.of_listed (.zmod copy.q) (.zmod copy.q) (.zmod copy.q)) (copy.D.subNat (.const 1))
    (copy.κ.addNat (.const 1)) drawn.fst drawn.snd
  exact PTime.lam (.fin h.copies) (drawn.fst.pair value)

theorem read_input : PolyRead e fun x => Fin (P x).copies → (P x).Seed :=
  have number := PolyRead.bit.array h.ℓ
  have masks := h.D.subNat (.const 1)
  have rest := h.κ.addNat (.const 1)
  have table := (((number.array (masks.addNat rest)).array h.b).array h.b).array (ptime_choose_two h.k)
  ((table.prod (table.array masks)).prod (number.array h.k)).array h.copies

theorem write_output : PolyWrite e fun x => Fin (P x).copies → (P x).Puzzle :=
  have number := PolyWrite.zmod h.q
  have masks := h.D.subNat (.const 1)
  have rest := h.κ.addNat (.const 1)
  have table := (((number.array (masks.addNat rest)).array h.b).array h.b).array (ptime_choose_two h.k)
  ((table.prod (table.array masks)).prod (number.array rest).option).array h.copies

/-- So does the function on strings. -/
protected theorem onStrings {L : α → ℕ} {z : ∀ x, Str (L x)} (hz : PTime e z) :
    PTime e fun x => (P x).onStrings (L x) (z x) :=
  have length := PTime.of_listed_fin hz.listed
  have input := ptime_resize ((PolyWrite.zmod (m := fun _ => 2) (.const 2)).array length) h.read_input hz
  ptime_resize h.write_output (PolyRead.bit.array length) (h.f input)

end Parameters.Computed
end MaxCutOneWay
