import CircuitMinimization.Sums.Plantings.Basic

/-! # Plantings compose

Let P plant f with the oracle O, and let R plant O with the oracle O'. Then f can be planted with the oracle O'. The answer to each
query of P becomes a hidden bit: the output of a copy of R whose input is the point of that query. The reduction does not know these
points, but it has their labels, and the ciphertext of R is an affine function of the point. So it garbles this function.

Only the points are garbled, and that is why the costs add up and do not multiply. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

variable {C : Cipher} {G G' Z : Str} {O : G → F2} {O' : G' → F2} {f : Z → F2} {cost q cost' q' n : ℕ}
  (P : Planting C O f cost q) (R : Planting C O' O cost' q')

namespace Composition

/-- The bits of the points at which P queries its oracle. -/
abbrev PointBit : Type := P.format.Q × Idx G

/-- What is garbled: new labels for these bits, and a ciphertext of R for each query. -/
abbrev Message : Str := .of ((PointBit P → C.Key) × (P.format.Q → R.format.Ct))

/-- The bits of the new witness: those of P, its points, and those of the copies of R. -/
abbrev NewBit : Type := P.format.X ⊕ PointBit P ⊕ P.format.Q × R.format.X

variable (Γ : Garbling C (fun (x : PointBit P → F2) (i : Option (PointBit P)) => i.elim 1 x) (Message P R) n)

/-- What the new decoder reads: a ciphertext, a witness, and the answers of O'. -/
abbrev Input : Type := (P.format.Ct × Γ.Ct) × ((NewBit P R → F2) × (P.format.Q × R.format.Q → G')) × (P.format.Q × R.format.Q → F2)

/-- The decoder first runs that of P, with answers that it reads off the witness. -/
def outer (v : Input P R Γ) : P.format.Ct × P.format.Witness × (P.format.Q → F2) :=
  (v.1.1, (fun a => v.2.1.1 (.inl a), strings G fun i => v.2.1.1 (.inr (.inl i))), fun k => v.2.1.1 (.inr (.inr (k, R.out))))

/-- The labels that this yields open the garbling. -/
def message (v : Input P R Γ) : Message P R :=
  Γ.eval (fun i => v.2.1.1 (.inr (.inl i)), fun i => (P.format.dec (outer P R Γ v)).2.2 i.1 i.2, v.1.2)

/-- Then it opens the copies of R. -/
def inner (v : Input P R Γ × Message P R) (k : P.format.Q) : R.format.Selection :=
  (R.format.dec (v.2.2 k, (fun a => v.1.2.1.1 (.inr (.inr (k, a))), fun r => v.1.2.1.2 (k, r)), fun r => v.1.2.2 (k, r))).2

abbrev format : Format C G' (.of (V 0)) where
  Ct := .of (P.format.Ct × Γ.Ct)
  X := NewBit P R
  Q := P.format.Q × R.format.Q
  dec v :=
    let Λ := inner P R Γ (v, message P R Γ v)
    (0, Sum.elim (P.format.dec (outer P R Γ v)).2.1 (Sum.elim (message P R Γ v).1 fun i => (Λ i.1).1 i.2), fun i => (Λ i.1).2 i.2)

theorem circuit : HasCirc (format P R Γ).dec (cost + n + Fintype.card P.format.Q * cost') := by
  have first : HasCirc (fun v => P.format.dec (outer P R Γ v)) cost := P.small.circuit.comp_proj
    (.prodMk (by fun_prop) (.prodMk (.prodMk (by fun_prop) ((isProj_strings G).comp (by fun_prop))) (by fun_prop)))
  let S := Input P R Γ × V 0 × P.format.Selection
  have second : HasCirc (fun s : S => Γ.eval (fun i => s.1.2.1.1 (.inr (.inl i)), fun i => s.2.2.2 i.1 i.2, s.1.1.2)) n :=
    Γ.circuit.comp_proj (by unfold S; fun_prop)
  have third : HasCirc (fun s : S × Message P R => inner P R Γ (s.1.1, s.2)) (Fintype.card P.format.Q * cost') :=
    .pi_const fun k => IsProj.id.snd.comp_circ (R.small.circuit.comp_proj (by unfold S; fun_prop))
  have last : IsProj fun s : (S × Message P R) × (P.format.Q → R.format.Selection) =>
      ((0 : V 0), Sum.elim s.1.1.2.2.1 (Sum.elim s.1.2.1 fun i : P.format.Q × R.format.X => (s.2 i.1).1 i.2),
        fun i : P.format.Q × R.format.Q => (s.2 i.1).2 i.2) := by unfold S; fun_prop
  exact (first.share (second.share (third.share (last.hasCirc (s := 0))))).mono (by omega)

/-- The coins of the simulator: those of P and the labels of its points, those of the garbling, and those of the copies of R. -/
abbrev SimCoins (z : Z) : Type :=
  ((P.simulator z).Ξ × (PointBit P → C.Key)) × Γ.Ξ × (P.format.Q → ∀ g, (R.simulator g).Ξ)

def simulator (z : Z) : (format P R Γ).Simulator O' where
  Ξ := .of (SimCoins P R Γ z)
  witness ξ :=
    let w := (P.simulator z).witness ξ.1.1
    let w' k := (R.simulator (w.2 k)).witness (ξ.2.2 k _)
    (Sum.elim w.1 (Sum.elim (fun i => bit i.2 (w.2 i.1)) fun i => (w' i.1).1 i.2), fun i => (w' i.1).2 i.2)
  write ξ Λ _ :=
    let w := (P.simulator z).witness ξ.1.1
    ((P.simulator z).write ξ.1.1 (fun a => Λ.1 (.inl a), fun k j => ξ.1.2 (k, j)) 0,
      Γ.simulate ξ.2.1 (fun i => bit i.2 (w.2 i.1)) ξ.1.2 (fun i => Λ.1 (.inr (.inl i)), fun k =>
        (R.simulator (w.2 k)).write (ξ.2.2 k _) (fun a => Λ.1 (.inr (.inr (k, a))), fun r => Λ.2 (k, r)) 0))
  shift _ _ := .const _
  opens ξ Y a := by
    have old := (P.simulator z).opens ξ.1.1 (fun a => Y.1 (.inl a), fun k j _ => ξ.1.2 (k, j)) 0
    have new (k g) := (R.simulator g).opens (ξ.2.2 k g) (fun a => Y.1 (.inr (.inr (k, a))), fun r => Y.2 (k, r)) 0
    simp only [Format.select] at old new
    refine Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun a => ?_) ?_)
    · rcases a with a | a | a <;>
        simp only [inner, message, outer, Format.select, Sum.elim_inl, Sum.elim_inr, strings_bits, R.value, Prod.mk.eta, old,
          Γ.correct, new]
    · simp only [inner, message, outer, Format.select, Sum.elim_inl, Sum.elim_inr, strings_bits, R.value, Prod.mk.eta, old,
        Γ.correct, new]

theorem prepared (Y : (format P R Γ).Labels) :
    Prepared C (cost + n + Fintype.card P.format.Q * cost') fun z => law ((simulator P R Γ z).run Y 0) := by
  -- The labels U of the points are drawn afresh, and serve only as the keys of the garbling.
  obtain ⟨Ω, enc, affine, near⟩ := Prepared.together fun U : PointBit P → F2 → C.Key =>
    P.prepared (fun a => Y.1 (.inl a), fun k j => U (k, j))
  obtain ⟨Ω', enc', affine', near'⟩ := Prepared.together fun k : P.format.Q =>
    R.prepared (fun a => Y.1 (.inr (.inr (k, a))), fun r => Y.2 (k, r))
  choose coef sum using fun r : P.format.Q → Ω' => affine_coefficients (A := Message P R)
    (F := fun x : PointBit P → F2 => (fun i => when (x i) (Y.1 (.inr (.inl i))), fun k => enc' k (r k) (strings G x k)))
    (.prodMk (affine_of_shift (.pi fun i => isShift_when _ (.apply i)))
      (.pi fun k => (affine' k _).comp (isProj_ofBits _).isAffine))
  refine ⟨.of (((PointBit P → F2 → C.Key) × Ω) × Γ.Ω × (P.format.Q → Ω')),
    fun p z => (enc p.1.1 p.1.2 z, Γ.garble p.2.1 (p.1.1, coef p.2.2)), fun p => (affine _ _).prodMk (.const _), fun z => ?_⟩
  let I := P.simulator z
  let x (ξ : I.Ξ) (i : PointBit P) : F2 := bit i.2 ((I.witness ξ).2 i.1)
  let o (p : I.Ξ × (PointBit P → C.Key)) : P.format.Ct :=
    I.write p.1 (fun a => when ((I.witness p.1).1 a) (Y.1 (.inl a)), fun k j => p.2 (k, j)) 0
  refine Γ.deliver (fun p : (PointBit P → F2 → C.Key) × Ω => enc p.1 p.2 z) (·.1) o (fun p => x p.1) (·.2) (fun r _ => coef r)
    (fun p (η : P.format.Q → ∀ g, (R.simulator g).Ξ) => (fun i => when (x p.1 i) (Y.1 (.inr (.inl i))), fun k =>
      (R.simulator ((I.witness p.1).2 k)).run (fun a => Y.1 (.inr (.inr (k, a))), fun r => Y.2 (k, r)) 0 (η k _)))
    (fun _ => .const _) ?_ fun p => ?_
  · -- The simulator of P reads only the selected labels, so the others are uniform.
    have simulated : C.Near cost (law fun p : (PointBit P → F2 → C.Key) × Ω => (enc p.1 p.2 z, p.1))
        (law fun p : (PointBit P → F2 → C.Key) × I.Ξ => (o (p.2, fun i => p.1 i (x p.2 i)), p.1)) :=
      Indist.law_prod fun U => by
        have := Indist.map_proj (near U z) (f := fun c => (c, U)) (by fun_prop)
        rwa [law_map, law_map] at this
    have split : (law fun p : (I.Ξ × (PointBit P → C.Key)) × (PointBit P → F2 → C.Key) =>
        (plant₂ p.1.2 (x p.1.1) p.2, p.1.1)) = unif _ :=
      (law_comp (reorder (fun p : (I.Ξ × (PointBit P → C.Key)) × (PointBit P → F2 → C.Key) => ((p.2, p.1.2), p.1.1))
        fun p => ((p.2, p.1.2), p.1.1)) fun p => (plant₂ p.1.2 (x p.2) p.1.1, p.2)).trans
        ((law_comp_fst (fun ξ => law_plant₂ (P := C.Key) (x ξ)) fun p => p).trans law_id)
    have selected (Λ : PointBit P → C.Key) (y U i) : plant₂ Λ y U i (y i) = Λ i := ite_eq_left rfl
    simpa only [selected] using simulated.recoin law_id split
  · -- At the hidden points, the copies of R can be simulated.
    have copies := Cipher.Near.pi fun k => (near' k ((I.witness p.1).2 k)).recoin law_id
      (law_apply (K := fun g => (R.simulator g).Ξ) ((I.witness p.1).2 k))
    have := Indist.map_proj copies (f := fun c => (fun i => when (x p.1 i) (Y.1 (.inr (.inl i))), c)) (by fun_prop)
    rw [law_map, law_map] at this
    simp only [sum, x, strings_bits]
    exact this

end Composition

/-- **Plantings compose.** The numbers of queries multiply. -/
def Planting.comp (Γ : Garbling C (fun (x : Composition.PointBit P → F2) (i : Option _) => i.elim 1 x) (Composition.Message P R) n) :
    Planting C O' f (cost + n + q * (cost' + len G)) (q * q') :=
  have copies : Fintype.card P.format.Q * cost' ≤ q * (cost' + len G) := Nat.mul_le_mul P.small.few_queries (by omega)
  { format := Composition.format P R Γ
    simulator := Composition.simulator P R Γ
    out := .inl P.out
    value := fun z ξ => P.value z _
    prepared := fun Y =>
      let ⟨Ω, enc, affine, near⟩ := Composition.prepared P R Γ Y
      ⟨Ω, enc, affine, fun z => (near z).mono (by omega)⟩
    small :=
      { short := len_prod.trans_le ((Nat.add_le_add P.small.short Γ.short).trans (Nat.le_add_right ..))
        few_bits := by
          have := P.small.few_bits
          have := Nat.mul_le_mul P.small.few_queries (Nat.add_le_add_right R.small.few_bits (len G))
          rw [mul_add] at this
          simp only [Fintype.card_sum, Fintype.card_prod, card_idx]
          omega
        few_queries := (Fintype.card_prod ..).trans_le (Nat.mul_le_mul P.small.few_queries R.small.few_queries)
        circuit := (Composition.circuit P R Γ).mono (by omega) } }

end CircuitMinimization.Sums
