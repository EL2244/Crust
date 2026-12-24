import OneUnknown.Rounding.Repair
import OneUnknown.Background.Hybrid

/-!
# The second rounding (Step 1 of Theorem 5.3)

Bob rounds twice, from `q` to `p` for his message and from `p` to `t` for his pad. If the offsets are compatible, then
each interval of the second rounding is a union of intervals of the first. So an LWR sample from `q` to `p` can be
turned into one from `p` to `t`, and one LWR instance accounts for a column of both.
-/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

variable {q k p t : ℕ} [NeZero q] [NeZero p] {o o' : ℤ} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

/-- The conditions of Theorem 5.3 on the moduli and the offsets. -/
structure Compatible (q k p t : ℕ) (o o' : ℤ) : Prop where
  width : q = k * p
  moduli : k * t ∣ p
  offsets : (k : ℤ) ∣ o' / t - o / p

omit [NeZero p] in
theorem Compatible.fact_le (h : Compatible q k p t o o') : Fact (t ≤ q) :=
  ⟨Nat.le_of_dvd (NeZero.pos q) (((Dvd.intro_left k rfl).trans h.moduli).trans (Dvd.intro_left k h.width.symm))⟩

/-- Turn a label modulo `p` into one modulo `t`: take the lowest residue that rounds to `w`, and round it from `p` to
`t`. -/
def coarsen (q k t : ℕ) (o o' : ℤ) (w : ZMod p) : ZMod t :=
  roundTo t o' ((lift q k w - ((o / p : ℤ) : ZMod q)).cast : ZMod p)

variable [NeZero k] [NeZero t]

theorem coarsen_roundTo (h : Compatible q k p t o o') (x : ZMod q) :
    coarsen q k t o o' (roundTo p o x) = roundTo t o' (x.cast : ZMod p) := by
  obtain ⟨hq, ⟨j, hj⟩, ⟨a, ha⟩⟩ := h
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  have second (y : ℤ) : roundTo t o' ((y : ZMod q).cast : ZMod p) = (((y + o / p) / k + a) / j : ℤ) := by
    rw [ZMod.cast_intCast (Dvd.intro_left k hq.symm), roundTo_intCast_of_dvd (k := k * j) (by rw [hj]; ring),
      Nat.cast_mul, ← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg k), show y + o' / t = y + o / p + k * a by omega,
      Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 (NeZero.ne k))]
  rw [coarsen, roundTo_intCast_of_dvd hq, lift_intCast hq, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_sub,
    second, second, sub_add_cancel, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (NeZero.ne k))]

/-- One column of Bob's message and the same column of his pad, given `(A, C)`. His secret is drawn from `σ`. -/
def bobColumn (t : ℕ) (o o' : ℤ) (σ : Law (κ → ZMod q)) (x : Matrix ι κ (ZMod q) × Matrix ι' κ (ZMod p)) :
    Law ((ι → ZMod p) × (ι' → ZMod t)) :=
  σ.map fun s => (roundTo p o ∘ (x.1 *ᵥ s), roundTo t o' ∘ (x.2 *ᵥ (ZMod.cast ∘ s)))

/-- Keep the first block of rows, and read the second modulo `p`. -/
def splitRows (p : ℕ) (A : Matrix (ι ⊕ ι') κ (ZMod q)) : Matrix ι κ (ZMod q) × Matrix ι' κ (ZMod p) :=
  (A.toRows₁, A.toRows₂.map ZMod.cast)

def splitLabels (q k t : ℕ) (o o' : ℤ) (w : ι ⊕ ι' → ZMod p) : (ι → ZMod p) × (ι' → ZMod t) :=
  (fun i => w (.inl i), fun i => coarsen q k t o o' (w (.inr i)))

theorem ex_splitRows (dvd : p ∣ q) (F : _ → ℝ) :
    𝔼 A : Matrix (ι ⊕ ι') κ (ZMod q), F (splitRows p A) = 𝔼 x : _, F x :=
  ex_additive (splitRows p) (fun _ _ => Prod.ext rfl (Matrix.ext fun _ _ => ZMod.cast_add dvd _ _))
    (fun x => ⟨fromRows x.1 (x.2.map ZMod.cast),
      Prod.ext rfl (Matrix.ext fun _ _ => ZMod.cast_cast_zmod_of_le (Nat.le_of_dvd (NeZero.pos q) dvd) _)⟩) F

theorem ex_splitLabels (h : Compatible q k p t o o') (F : _ → ℝ) :
    𝔼 w : ι ⊕ ι' → ZMod p, F (splitLabels q k t o o' w) = 𝔼 y : _, F y := by
  have dvd := Dvd.intro_left k h.width.symm
  obtain ⟨j, hj⟩ := h.moduli
  have : NeZero j := ⟨right_ne_zero_of_mul (hj ▸ NeZero.ne p)⟩
  rw [← ex_roundTo h.width o, ex_unif_pair, ← ex_roundTo h.width o]
  simp only [splitLabels, Function.comp_apply, coarsen_roundTo h,
    ← ex_roundTo (q := p) (k := k * j) (p := t) (by rw [hj]; ring) o']
  exact (ex_additive (fun x : ι ⊕ ι' → ZMod q => (x ∘ .inl, (ZMod.cast ∘ x ∘ .inr : ι' → ZMod p)))
    (fun _ _ => Prod.ext rfl (funext fun _ => ZMod.cast_add dvd _ _))
    (fun y => ⟨Sum.elim y.1 (ZMod.cast ∘ y.2),
      Prod.ext rfl (funext fun _ => ZMod.cast_cast_zmod_of_le (Nat.le_of_dvd (NeZero.pos q) dvd) _)⟩)
    fun y => F (roundTo p o ∘ y.1, roundTo t o' ∘ y.2)).trans (ex_unif_pair _)

/-- If LWR is hard and `A` and `C` are uniform, then one column of Bob's message and pad looks uniform. -/
theorem second_rounding (h : Compatible q k p t o o') (σ : Law (κ → ZMod q)) :
    Reduces (decision σ (rounded p o (.pure (0 : ι ⊕ ι' → ZMod q))))
      (versusUniform (withPublic (bobColumn (ι := ι) (ι' := ι') (p := p) t o o' σ))) ⟨q, card ι' * (card κ + 7), 1, 1⟩
      fun ε => ε := by
  have dvd := Dvd.intro_left k h.width.symm
  have := fact_le_of_eq_mul h.width
  have := h.fact_le
  refine .of_eq (fun x => .pure (splitRows p x.1, splitLabels q k t o o' x.2)) (by program; cost)
    (Law.ext' fun F => ?_) (Law.ext' fun F => ?_)
  · calc 𝔼 s ← σ, 𝔼 A : _, F (splitRows p A, splitLabels q k t o o' (roundTo p o ∘ (A *ᵥ s + 0)))
      _ = 𝔼 A : _, 𝔼 s ← σ, F (splitRows p A, roundTo p o ∘ ((splitRows p A).1 *ᵥ s),
            roundTo t o' ∘ ((splitRows p A).2 *ᵥ (ZMod.cast ∘ s))) := by
        fix A s
        refine congrArg F (Prod.ext rfl (Prod.ext (by rw [add_zero]; rfl) (funext fun i => ?_)))
        refine (coarsen_roundTo h _).trans (congrArg (roundTo t o') ?_)
        rw [add_zero]
        exact (ZMod.castHom dvd (ZMod p)).map_mulVec A s _
      _ = _ := ex_splitRows dvd fun x => 𝔼 y ← bobColumn t o o' σ x, F (x, y)
  · rw [Law.ex_bind, ex_unif_pair, ex_unif_pair F, ← ex_splitRows dvd]
    exact Law.ex_congr _ fun A => ex_splitLabels h fun y => F (splitRows p A, y)

end OneUnknown
