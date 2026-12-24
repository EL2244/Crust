import ManyRounds.Cipher.Normalization
import ManyRounds.Cipher.Strings
import ManyRounds.SumOfProducts.Networks

/-! # The cipher as a network

There is a wire for each bit that passes from one round to the next. Every column sends the same number of bits to every
column, so it is enough to deal the columns out evenly among the sites. (The paper places the nodes at random, which works
for any network.) -/

noncomputable section
namespace ManyRounds
open Finset Function Classical Complexity
open CircuitMinimization.Identity (arcs logProducts card_slice)

variable {D u R Q J d : ℕ} (C : Design D u)

namespace Design

/-- The column of round j in which a bit of the state lies. -/
def columnOf (j : ℕ) (b : Idx (State D C.K)) : Fin D := C.column j b.1

/-- The column of the previous round from which it comes. -/
def sourceOf (b : Idx (State D C.K)) : Fin D := b.1 b.2.1

/-- The state that enters round j, according to the wires v. -/
def claimed (p : State D C.K) (v : Fin R × Idx (State D C.K) → F2) : ℕ → State D C.K
  | 0 => p
  | j + 1 => if h : j < R then (bitsEquiv (State D C.K)).symm fun b => v (⟨j, h⟩, b) else 0

theorem bit_claimed (p : State D C.K) (v : Fin R × Idx (State D C.K) → F2) (j : Fin R) (b : Idx (State D C.K)) :
    bit b (C.claimed p v (j + 1)) = v (j, b) := by
  rw [claimed, dite_eq_left j.2, bit_bitsEquiv_symm]

/-- The column c checks the bits that it sends in each round, and that the output bit o is 1 if it holds that bit. -/
def Checks (o : Idx (State D C.K)) (key : Fin (R + 1) → Cell D → Equiv.Perm (Word C.K)) (p : State D C.K)
    (v : Fin R × Idx (State D C.K) → F2) (c : Fin D) : Prop :=
  (∀ (j : Fin R) b, C.sourceOf b = c → v (j, b) = bit b (C.mix j fun β => key j.castSucc β (C.claimed p v j β))) ∧
    (C.columnOf R o = c → bit o (fun β => key (Fin.last R) β (C.claimed p v R β) : State D C.K) = 1)

variable {C} {o : Idx (State D C.K)} {key : Fin (R + 1) → Cell D → Equiv.Perm (Word C.K)}

theorem Checks.congr {p p' : State D C.K} {v v' : Fin R × Idx (State D C.K) → F2} {c : Fin D} (h : C.Checks o key p v c)
    (inputs : ∀ b, C.columnOf 0 b = c → bit b p = bit b p')
    (wires : ∀ (j : Fin R) b, C.sourceOf b = c ∨ C.columnOf (j + 1) b = c → v (j, b) = v' (j, b)) :
    C.Checks o key p' v' c := by
  have same (j) (hj : j ≤ R) (β) (here : C.column j β = c) : C.claimed p v j β = C.claimed p' v' j β := by
    refine Faithful.inj (funext fun i => ?_)
    cases j with
    | zero => exact inputs ⟨β, i⟩ here
    | succ j =>
      exact (C.bit_claimed p v ⟨j, hj⟩ ⟨β, i⟩).trans
        ((wires ⟨j, hj⟩ ⟨β, i⟩ (.inr here)).trans (C.bit_claimed p' v' ⟨j, hj⟩ ⟨β, i⟩).symm)
  refine ⟨fun j b here => ?_, fun here => ?_⟩
  · rw [← wires j b (.inl here), h.1 j b here]
    exact congrArg (bit b.2.2) (C.mix_congr fun γ hγ => by rw [same j j.2.le γ (hγ.trans here)])
  · exact (congrArg (fun σ => bit o.2 (key (Fin.last R) o.1 σ)) (same R le_rfl o.1 here)).symm.trans (h.2 here)

/-- A wrong guess always fails some check. -/
theorem checks_iff (p : State D C.K) :
    ∃ value, ∀ v, (∀ c, C.Checks o key p v c) ↔ v = value ∧ bit o (C.cipher (R + 1) key p) = 1 := by
  let x (j : ℕ) : State D C.K := j.rec p fun j x => if h : j < R + 1 then C.mix j fun β => key ⟨j, h⟩ β (x β) else 0
  have step (j : Fin R) : x (j + 1) = C.mix j fun β => key j.castSucc β (x j β) := dite_eq_left j.castSucc.2
  have output : C.cipher (R + 1) key p = fun β => key (Fin.last R) β (x R β) := network_eq x step
  refine ⟨fun w => bit w.2 (x (w.1 + 1)), fun v => ⟨fun h => ?_, fun ⟨wires, one⟩ c => ?_⟩⟩
  · have honest (j) (hj : j ≤ R) : C.claimed p v j = x j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        refine Faithful.inj (funext fun b => (C.bit_claimed p v ⟨j, hj⟩ b).trans ?_)
        rw [(h _).1 ⟨j, hj⟩ b rfl, ih (by omega), ← step ⟨j, hj⟩]
        rfl
    exact ⟨funext fun w => by rw [← honest _ w.1.2, bit_claimed], by rw [output, ← honest R le_rfl]; exact (h _).2 rfl⟩
  · have honest (j) (hj : j ≤ R) : C.claimed p v j = x j := by
      cases j with
      | zero => rfl
      | succ j => exact Faithful.inj (funext fun b => (C.bit_claimed p v ⟨j, hj⟩ b).trans (congrFun wires _))
    exact ⟨fun j b _ => by rw [honest j j.2.le, ← step, wires], fun _ => by rw [honest R le_rfl, ← output, one]⟩

/-- Deal the columns out among 2^(JQ) sites, at most d to a site. -/
theorem isSumOfProducts (C : Design D u) (o : Idx (State D C.K)) (R : ℕ) {w : ℕ} (pos : 0 < Q) (hops : 0 < w)
    (room : D ≤ 2 ^ (J * Q) * d) (even : 2 ^ (J * Q) * d ≤ 2 * D) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 ^ logProducts (arcs Q J (R * (2 * u) * d ^ 2)) Q (2 ^ J) w ∧
      IsSumOfProducts (fun key p => bit o (C.cipher (R + 1) key p)) m (2 ^ J) (2 * (2 * u * D ^ 2) / 2 ^ J) := by
  have sites : Fintype.card (Site Q J) = 2 ^ (J * Q) := by simp [pow_mul]
  have word : Fintype.card (Idx (Word C.K)) = 2 * u := by
    rw [card_idx, len_fun, show len C.K = u from Nat.card_fin u, Fintype.card_fin]
  obtain ⟨deal⟩ : Nonempty (Fin D ↪ Site Q J × Fin d) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod, Fintype.card_fin, sites])
  obtain ⟨number⟩ : Nonempty (Fin R × Idx (Word C.K) × Fin d × Fin d ↪ Fin (R * (2 * u) * d ^ 2)) :=
    Embedding.nonempty_of_card_le (le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin, word]; ring))
  have : Nonempty (Idx (State D C.K)) := ⟨o⟩
  refine Network.isSumOfProducts (Wire := Fin R × Idx (State D C.K))
    { arc := fun (j, b) => ((deal (C.sourceOf b)).1, (deal (C.columnOf (j + 1) b)).1,
        number (j, b.2, (deal (C.sourceOf b)).2, (deal (C.columnOf (j + 1) b)).2))
      distinct := ?_
      input := fun b => (deal (C.columnOf 0 b)).1
      accepts := fun key site p v => ∀ c, (deal c).1 = site → C.Checks o key p v c
      locally := fun key site p p' v v' inputs wires h c here => (h c here).congr (fun b hb => inputs b (by rw [hb, here]))
        fun j b hb => wires (j, b) (hb.imp (fun hb => by rw [← here, ← hb]) fun hb => by rw [← here, ← hb])
      verifies := fun key p => (checks_iff p).imp fun _ h v =>
        Iff.trans ⟨fun all c => all _ c rfl, fun all _ c _ => all c⟩ (h v) } pos hops fun q g => ?_
  · rintro ⟨j, β, i⟩ ⟨j', β', i'⟩ same
    simp only [Prod.mk.injEq, number.injective.eq_iff] at same
    obtain ⟨source, target, rfl, rfl, source', target'⟩ := same
    obtain rfl : β = β' := (C.latin (j + 1) i.1).1
      (Prod.ext (deal.injective (Prod.ext source source')) (deal.injective (Prod.ext target target')))
    rfl
  · let code (b : {b : Idx (State D C.K) // (deal (C.columnOf 0 b)).1 q = g}) :
        {e : Site Q J × Fin d × Fin D × Idx (Word C.K) // e.1 q = g} :=
      ⟨((deal (C.columnOf 0 b.1)).1, (deal (C.columnOf 0 b.1)).2, b.1.1 0, b.1.2), b.2⟩
    have inj : Injective code := by
      rintro ⟨⟨β, i⟩, _⟩ ⟨⟨β', i'⟩, _⟩ same
      simp only [code, Subtype.mk.injEq, Prod.mk.injEq] at same
      obtain ⟨site, rank, row, rfl⟩ := same
      obtain rfl : β = β' := (C.latin 0 0).1 (Prod.ext row (deal.injective (Prod.ext site rank)))
      rfl
    refine (Nat.card_le_card_of_injective code inj).trans ?_
    rw [Nat.card_eq_fintype_card, Nat.le_div_iff_mul_le (Nat.two_pow_pos J)]
    refine (card_slice q g).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin, sites, word]
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ even).trans (le_of_eq (by ring))

end Design

end ManyRounds
