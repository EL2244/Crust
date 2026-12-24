import RandomizedEncodings.Protocols.Privacy

/-! # The real and the simulated messages have degree at most 3 -/

noncomputable section

namespace RandomizedEncodings.Protocols

open Complexity Finset

variable {K ι : Type} [Field K] {ℓ k parties d : ℕ} {z : (ι → Bool) → Str ℓ}

theorem Sharing.degree_share (sh : Sharing K parties) {s : (ι → Bool) → K} {c : (ι → Bool) → Fin sh.coins → K}
    (hs : HasCubeDegreeLE s d) (hc : ∀ i, HasCubeDegreeLE (fun x => c x i) 1) (hd : 1 ≤ d) (q : Fin parties) :
    HasCubeDegreeLE (fun x => sh.share (s x) (c x) q) d :=
  hs.add (HasDegreeLEIn.sum fun i _ => ((hc i).mono hd).const_mul _)

theorem BitsOfDegree.inputsOf (hz : BitsOfDegree z d) (owner : Fin ℓ → Fin parties) (T : Finset (Fin parties)) :
    BitsOfDegree (fun x => inputsOf owner T (z x)) d := fun i => by
  by_cases h : owner i ∈ T <;> simp only [RandomizedEncodings.inputsOf, h, ite_true, ite_false]
  exacts [hz i, HasDegreeLEIn.const _]

namespace Cubic

variable [Algebra F2 K] {E : RandomizedEncoding ℓ k} (S : Cubic K E parties) {a : (ι → Bool) → Var E → K}

theorem degree_product (ha : ∀ v, HasCubeDegreeLE (fun x => a x v) 1) (p : Fin parties) (v : Var E × Var E) :
    HasCubeDegreeLE (fun x => S.product p (a x) v) 2 := ((ha v.1).mul (ha v.2)).const_mul _

theorem degree_term {b : (ι → Bool) → Var E × Var E → K} (ha : ∀ v, HasCubeDegreeLE (fun x => a x v) 1)
    (hb : ∀ v, HasCubeDegreeLE (fun x => b x v) d) (p : Fin parties) (j : Fin E.length) :
    HasCubeDegreeLE (fun x => S.term p (a x) (b x) j) (d + 1) :=
  HasDegreeLEIn.sum fun m _ => (((hb (m 0, m 1)).mul (ha (m 2))).const_mul _).const_mul _

variable [Fintype ι]

theorem degree_part {r : (ι → Bool) → Fin E.coins → K} (hz : BitsOfDegree z 1)
    (hr : ∀ c, HasCubeDegreeLE (fun x => r x c) 1) (p : Fin parties) :
    ∀ v, HasCubeDegreeLE (fun x => S.part p (z x) (r x) v) 1
  | none => HasDegreeLEIn.const (if p = S.first then 1 else 0)
  | some (.inl i) => (hz i).map (algebraMap F2 K)
  | some (.inr c) => (degree_map S.χ (hr c)).map (algebraMap F2 K)

theorem degree_send {r : (ι → Bool) → S.Tape → K} {got : (ι → Bool) → Fin 3 → Fin parties → Slot E → K}
    (hz : BitsOfDegree z 1) (hr : ∀ i, HasCubeDegreeLE (fun x => r x i) 1)
    (hgot : ∀ round p slot, HasCubeDegreeLE (fun x => got x round p slot) 1) (round : Fin 3) (p q : Fin parties)
    (slot : Slot E) : HasCubeDegreeLE (fun x => S.protocol.send round p (z x) (r x) (got x) q slot) 3 :=
  have held (round slot) : HasCubeDegreeLE (fun x => ∑ p, got x round p slot) 1 :=
    HasDegreeLEIn.sum fun p _ => hgot round p slot
  match round, slot with
  | 0, .inl v => (S.sharing.degree_share (S.degree_part hz (fun c => hr (.inl c)) p v)
      (fun i => hr (.inr (.inl (v, i)))) le_rfl q).mono (by omega)
  | 0, .inr (.inr j) => (hr (.inr (.inr (.inr (q, j))))).mono (by omega)
  | 1, .inr (.inl v) => (S.sharing.degree_share (S.degree_product (fun v => held 0 (.inl v)) p v)
      (fun i => hr (.inr (.inr (.inl (v, i))))) (by omega) q).mono (by omega)
  | 2, .inr (.inr j) =>
    ((S.degree_term (fun v => held 0 (.inl v)) (fun v => held 1 (.inr (.inl v))) p j).mono (by omega)).add
      (((HasDegreeLEIn.sum (I := univ) fun q _ => hr (.inr (.inr (.inr (q, j))))).sub (held 0 (.inr (.inr j)))).mono
        (by omega))
  | 0, .inr (.inl _) | 1, .inl _ | 1, .inr (.inr _) | 2, .inl _ | 2, .inr (.inl _) => HasDegreeLEIn.const 0

theorem degree_total {got : (ι → Bool) → Fin 3 → Fin parties → Slot E → K}
    (hgot : ∀ round p slot, HasCubeDegreeLE (fun x => got x round p slot) 1) :
    BitsOfDegree (fun x => S.total (got x)) 1 := fun j =>
  (degree_map S.χ (HasDegreeLEIn.sum (I := univ) fun p _ => hgot 2 p (.inr (.inr j)))).congr
    fun _ => (F2.ofBool_toBool _).symm

theorem degree_jointCoins {r : (ι → Bool) → Fin parties → Fin E.coins → K}
    (hr : ∀ p c, HasCubeDegreeLE (fun x => r x p c) 1) : BitsOfDegree (fun x => S.jointCoins (r x)) 1 := fun c =>
  (HasDegreeLEIn.sum (I := univ) fun p _ => degree_map S.χ (hr p c)).congr fun _ => (F2.ofBool_toBool _).symm

theorem degree_forged {r : (ι → Bool) → Fin parties → S.Tape → K} {w : (ι → Bool) → Str E.length}
    (hz : BitsOfDegree z 1) (hr : ∀ p i, HasCubeDegreeLE (fun x => r x p i) 1) (hw : BitsOfDegree w 1)
    (owner : Fin ℓ → Fin parties) (honest q : Fin parties) (round : Fin 3) (p : Fin parties) (slot : Slot E) :
    HasCubeDegreeLE (fun x => S.messages owner (z x) (S.sorted (r x))
      (S.forgedTerms owner honest (z x) (S.sorted (r x)) (w x)) q round p slot) 3 := by
  have first (p q v) := S.sharing.degree_share (S.degree_part (hz.inputsOf owner {p}) (fun c => hr p (.inl c)) p v)
    (fun i => hr p (.inr (.inl (v, i)))) le_rfl q
  have held (q v) := HasDegreeLEIn.sum (I := univ) fun p _ => first p q v
  have second (p q v) := S.sharing.degree_share (S.degree_product (held p) p v)
    (fun i => hr p (.inr (.inr (.inl (v, i))))) (by omega) q
  have terms (q j) : HasCubeDegreeLE (fun x => S.terms owner (z x) (S.sorted (r x)) q j) 3 :=
    S.degree_term (held q) (fun v => HasDegreeLEIn.sum (I := univ) fun p _ => second p q v) q j
  have forged (j) : HasCubeDegreeLE (fun x => S.forgedTerms owner honest (z x) (S.sorted (r x)) (w x) p j) 3 := by
    refine (terms p j).add ?_
    by_cases h : p = honest <;> simp only [h, ite_true, ite_false]
    · exact ((((hw j).map (algebraMap F2 K)).congr fun _ => algebraMap_ofBool _).mono (by omega)).sub
        (HasDegreeLEIn.sum fun q _ => terms q j)
    · exact HasDegreeLEIn.const 0
  have pad (p q j) := (hr p (.inr (.inr (.inr (q, j))))).mono (by omega : 1 ≤ 3)
  match round, slot with
  | 0, .inl v => exact (first p q v).mono (by omega)
  | 0, .inr (.inr j) => exact pad p q j
  | 1, .inr (.inl v) => exact (second p q v).mono (by omega)
  | 2, .inr (.inr j) =>
    exact (forged j).add ((HasDegreeLEIn.sum fun q _ => pad p q j).sub (HasDegreeLEIn.sum fun q _ => pad q p j))
  | 0, .inr (.inl _) | 1, .inl _ | 1, .inr (.inr _) | 2, .inl _ | 2, .inr (.inl _) => exact HasDegreeLEIn.const 0

end Cubic

end RandomizedEncodings.Protocols
