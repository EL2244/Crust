import Mathlib
import ThreeXors.Background.Circuits.ValuesOfLayeredCircuits
import ThreeXors.IndependentFactors.Shifts.Reduction.ProgramVertices

/-! # The decryption circuit (a form of Construction 26.12 and Lemma 26.13)

A table that depends on at most t hidden bits is encrypted once for each value b of these bits, under the labels that b
would select. The layered circuit `Parts.slot` recomputes the selected labels from the hidden bits and evaluates the
weak pseudorandom function under them. It decrypts if b agrees with the hidden bits, and otherwise outputs 0
(`val_stop`).

The hidden bits in question are laid out on t numbered *places*, some of which may be unused (`places`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Finset Pke.Keys Pke.BiasedNoise Pke.Obf

/-! ## Gates -/

section Gate
variable {Q I W ι A : Type}

/-- The coefficients of a wire whose edges are indexed by `ι`, with tails `σ` and coefficients `f`. -/
noncomputable def gate (σ : ι → Option W × Option W) (f : ι → Q ⊕ F2) (a b : Option W) : Q ⊕ F2 :=
  Function.extend σ f (fun _ => .inr 0) (a, b)

variable [Fintype W] [Fintype ι] [CommRing A] [Algebra F2 A]

/-- A gate evaluates to the sum of the terms of its edges. -/
theorem val_gate {Γ : Layered Q I W} {σ : ι → Option W × Option W} (hσ : σ.Injective) {f : ι → Q ⊕ F2} {e : ℕ} {w : W}
    (h : Γ.coef e w = gate σ f) (ρ : Q → A) (c : I → A) : Γ.val ρ c (e + 1) w =
      ∑ x, (f x).elim ρ (algebraMap F2 A) * (Γ.optVal ρ c e (σ x).1 * Γ.optVal ρ c e (σ x).2) := by
  rw [Layered.val_succ, ← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective σ hσ _ _ (fun p hp => ?_) fun x => ?_).symm
  · rw [Layered.coefVal, h, gate, Function.extend_apply' _ _ _ hp]
    simp
  · rw [Layered.coefVal, h, gate, hσ.extend_apply]

/-- The tails of the edges of a circuit, after its wires are mapped by `j`. -/
def tails {W' : Type} (j : W' → W) (x : Option W' × Option W') : Option W × Option W := (x.1.map j, x.2.map j)

omit [Fintype W] in
theorem tails_injective {W' : Type} {j : W' → W} (hj : j.Injective) : (tails j).Injective :=
  (Option.map_injective hj).prodMap (Option.map_injective hj)

/-- A wire that has the edges of a wire of another circuit takes the value of that wire. -/
theorem val_gate_tails {Q' I' W' : Type} [Fintype W'] {Γ : Layered Q I W} {Γ' : Layered Q' I' W'} {j : W' → W}
    (hj : j.Injective) {q : Q' → Q} {e e' : ℕ} {w : W} {w' : W'}
    (h : Γ.coef e w = gate (tails j) fun x => (Γ'.coef e' w' x.1 x.2).map q id) {ρ : Q → A} {c : I → A} {c' : I' → A}
    (ih : ∀ a, Γ.val ρ c e (j a) = Γ'.val (fun x => ρ (q x)) c' e' a) :
    Γ.val ρ c (e + 1) w = Γ'.val (fun x => ρ (q x)) c' (e' + 1) w' := by
  have opt (a : Option W') : Γ.optVal ρ c e (a.map j) = Γ'.optVal (fun x => ρ (q x)) c' e' a := by
    cases a
    exacts [rfl, ih _]
  rw [val_gate (tails_injective hj) h, Layered.val_succ, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun x _ => ?_
  simp only [tails, opt, Layered.coefVal]
  cases Γ'.coef e' w' x.1 x.2 <;> rfl

/-- The coefficients that make a wire a copy of `a`. -/
noncomputable def copy (a : Option W) : Option W → Option W → Q ⊕ F2 := gate (fun _ : Unit => (a, none)) fun _ => .inr 1

theorem val_copy {Γ : Layered Q I W} {e : ℕ} {w : W} {a : Option W} (h : Γ.coef e w = copy a) (ρ : Q → A) (c : I → A) :
    Γ.val ρ c (e + 1) w = Γ.optVal ρ c e a := by
  rw [val_gate (Function.injective_of_subsingleton _) h]
  simp

end Gate

/-! ## The wires -/

/-- The wires of the decryption circuit: those of the label circuit, a copy of the pad circuit for each place, the
hidden bit at each place, the test that all these bits have their prescribed values, and the output. -/
inductive SlotW (W₀ W₁ : Type) (t : ℕ) : Type
  | dc (w : W₀)
  | pad (i : Fin t) (w : W₁)
  | inp (i : Fin t)
  | sel
  | stop

namespace SlotW
variable {W₀ W₁ : Type} {t : ℕ}

/-- The type of wires written as a sum type. -/
def equiv : W₀ ⊕ Fin t × W₁ ⊕ Fin t ⊕ Bool ≃ SlotW W₀ W₁ t where
  toFun := Sum.elim dc (Sum.elim (fun p => pad p.1 p.2) (Sum.elim inp fun z => bif z then stop else sel))
  invFun
    | dc w => .inl w
    | pad i w => .inr (.inl (i, w))
    | inp i => .inr (.inr (.inl i))
    | sel => .inr (.inr (.inr false))
    | stop => .inr (.inr (.inr true))
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

instance [Fintype W₀] [Fintype W₁] : Fintype (SlotW W₀ W₁ t) := .ofEquiv _ equiv

theorem card [Fintype W₀] [Fintype W₁] :
    Fintype.card (SlotW W₀ W₁ t) = Fintype.card W₀ + t * Fintype.card W₁ + t + 2 := by
  rw [← Fintype.card_congr equiv]
  simp [add_assoc]

theorem card_le [Fintype W₀] [Fintype W₁] :
    Fintype.card (SlotW W₀ W₁ t) ≤ (t + 1) * (Fintype.card W₀ + Fintype.card W₁ + t + 2) :=
  Nat.le.intro (k := t * Fintype.card W₀ + Fintype.card W₁ + t * t + 2 * t) (by rw [card]; ring)

/-- The wire that holds, on level `e`, the result of testing the first `e` places. On level 0 it is the constant 1. -/
def selAt : ℕ → Option (SlotW W₀ W₁ t)
  | 0 => none
  | _ + 1 => some sel

end SlotW

/-! ## The circuit -/

/-- The label circuit and the pad circuit, as under (Circuits) in Definition 26.8. A label holds one key of the weak
pseudorandom function for each element of `U`. -/
structure Parts (Pb V W₀ Pt K W₁ U : Type) : Type where
  /-- The label circuit, which computes the selected labels from the parameter and the hidden bits. -/
  dc : Layered Pb V W₀
  /-- The depth of the label circuit. -/
  e₀ : ℕ
  /-- Its output wires, indexed by a position, a key and a bit of the key. -/
  out : V → U × K → W₀
  /-- The pad circuit, which computes the weak pseudorandom function from an evaluation point and a key. -/
  pad : Layered Pt K W₁
  /-- The depth of the pad circuit. -/
  d : ℕ
  /-- Its output wire. -/
  top : W₁
  /-- An arbitrary position, read by the wires whose input does not matter. -/
  v₀ : V

/-- The public bits of the decryption circuit: those of the label circuit, an evaluation point for each place, and the
ciphertext. -/
abbrev DecPublic (Pb Pt : Type) (t : ℕ) : Type := Pb ⊕ (Fin t × Pt) ⊕ Unit

/-- Values for the public bits of the decryption circuit, from the parameter `ρ`, the evaluation points and the
ciphertext. -/
def slotPub {Pb Pt A : Type} {t : ℕ} (ρ : Pb → A) (P : Fin t → Pt → A) (ct : A) : DecPublic Pb Pt t → A :=
  Sum.elim ρ (Sum.elim (fun p => P p.1 p.2) fun _ => ct)

namespace Parts
variable {Pb V W₀ Pt K W₁ U : Type} (T : Parts Pb V W₀ Pt K W₁ U) {t : ℕ} (vs : Fin t → Option V) (b : Fin t → F2)
  (j : U)

/-- The output wire of the label circuit that feeds the wire `w` of the pad circuit at place `i`. -/
def keyWire (i : Fin t) (w : W₁) : W₀ := T.out ((vs i).getD T.v₀) (j, T.pad.inp w)

/-- The decryption circuit that expects the values `b` at the positions `vs` and uses key number `j` of each label. Up
to level `e₀`, a wire of a pad circuit computes the label bit that is its input. It then follows the pad circuit for `d`
levels, and keeps its value from there on. -/
noncomputable def slot : Layered (DecPublic Pb Pt t) V (SlotW W₀ W₁ t) where
  inp
    | .dc w => T.dc.inp w
    | .pad i w => T.dc.inp (T.keyWire vs j i w)
    | .inp i => (vs i).getD T.v₀
    | _ => T.v₀
  coef e
    | .dc w => gate (tails .dc) fun x => (T.dc.coef e w x.1 x.2).map .inl id
    | .pad i w =>
      if e < T.e₀ then gate (tails .dc) fun x => (T.dc.coef e (T.keyWire vs j i w) x.1 x.2).map .inl id
      else if e < T.e₀ + T.d then
        gate (tails (.pad i)) fun x => (T.pad.coef (e - T.e₀) w x.1 x.2).map (fun p => .inr (.inl (i, p))) id
      else copy (some (.pad i w))
    | .inp i => copy (some (.inp i))
    | .sel =>
      if h : e < t then
        gate (fun z : Bool => (SlotW.selAt e, bif z then some (.inp ⟨e, h⟩) else none)) fun z =>
          .inr ((vs ⟨e, h⟩).elim (bif z then 0 else 1) fun _ => bif z then 1 else 1 + b ⟨e, h⟩)
      else copy (SlotW.selAt e)
    | .stop => gate (fun x : Option (Fin t) => (SlotW.selAt e, x.map (.pad · T.top))) fun x =>
        x.elim (.inl (.inr (.inr ()))) fun i => .inr ((vs i).elim 0 fun _ => 1)

variable [Fintype W₀] [Fintype W₁] {A : Type} [CommRing A] [Algebra F2 A] (ρ : Pb → A) (P : Fin t → Pt → A) (ct : A)
  (c : V → A)

/-- The wires for the labels follow the label circuit. -/
theorem val_label_wire (e : ℕ) (w : W₀) : (T.slot vs b j).val (slotPub ρ P ct) c e (.dc w) = T.dc.val ρ c e w := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih => exact val_gate_tails (q := Sum.inl) (fun _ _ => SlotW.dc.inj) rfl ih

/-- While the labels are being computed, a wire of a pad circuit follows the label wire that will feed it. -/
theorem val_pad_of_le {e : ℕ} (he : e ≤ T.e₀) (i : Fin t) (w : W₁) :
    (T.slot vs b j).val (slotPub ρ P ct) c e (.pad i w) = T.dc.val ρ c e (T.keyWire vs j i w) := by
  cases e with
  | zero => rfl
  | succ e =>
    exact val_gate_tails (q := Sum.inl) (fun _ _ => SlotW.dc.inj) (ite_eq_left he) (T.val_label_wire vs b j ρ P ct c e)

/-- Key number `j` in the selected label of the position `v`. -/
def key (v : V) (o : K) : A := T.dc.val ρ c T.e₀ (T.out v (j, o))

/-- Once the labels are computed, each place evaluates the pad circuit at its own key and evaluation point. -/
theorem val_pad {e : ℕ} (he : e ≤ T.d) (i : Fin t) (w : W₁) :
    (T.slot vs b j).val (slotPub ρ P ct) c (T.e₀ + e) (.pad i w) =
      T.pad.val (P i) (T.key j ρ c ((vs i).getD T.v₀)) e w := by
  induction e generalizing w with
  | zero => exact T.val_pad_of_le vs b j ρ P ct c le_rfl i w
  | succ e ih =>
    refine val_gate_tails (j := SlotW.pad i) (q := fun p => Sum.inr (Sum.inl (i, p))) (e := T.e₀ + e)
      (fun _ _ h => (SlotW.pad.inj h).2) ?_ (ih (by omega))
    simp only [slot]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- A pad circuit that has finished keeps its values. -/
theorem val_pad_of_ge {e : ℕ} (he : T.e₀ + T.d ≤ e) (i : Fin t) (w : W₁) :
    (T.slot vs b j).val (slotPub ρ P ct) c e (.pad i w) =
      T.pad.val (P i) (T.key j ρ c ((vs i).getD T.v₀)) T.d w := by
  induction e, he using Nat.le_induction with
  | base => exact T.val_pad vs b j ρ P ct c le_rfl i w
  | succ e he ih =>
    exact (val_copy (a := some (SlotW.pad i w)) ((ite_eq_right (by omega)).trans (ite_eq_right (by omega))) _ _).trans ih

/-- The hidden bit at each place is available on every level. -/
theorem val_inp (q : DecPublic Pb Pt t → A) (e : ℕ) (i : Fin t) :
    (T.slot vs b j).val q c e (.inp i) = c ((vs i).getD T.v₀) := by
  induction e with
  | zero => rfl
  | succ e ih => exact (val_copy (a := some (SlotW.inp i)) rfl _ _).trans ih

/-- The test at place `i`: it is 1 if the hidden bit there has its prescribed value, or if the place is unused. -/
def lit (i : Fin t) : A := (vs i).elim 1 fun v => 1 + algebraMap F2 A (b i) + c v

/-- The circuit tests one place on each level. -/
theorem optVal_selAt (q : DecPublic Pb Pt t → A) (e : ℕ) :
    (T.slot vs b j).optVal q c e (SlotW.selAt e) = ∏ i : Fin t with i.val < e, lit vs b c i := by
  induction e with
  | zero => simp [SlotW.selAt]
  | succ e ih =>
    change (T.slot vs b j).val q c (e + 1) .sel = _
    by_cases h : e < t
    · have : (univ.filter fun i : Fin t => i.val < e + 1) = insert ⟨e, h⟩ (univ.filter fun i => i.val < e) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [val_gate (by rintro (_ | _) (_ | _) <;> simp) (dite_eq_left h), this, prod_insert (by simp)]
      simp only [Fintype.sum_bool, ih, Bool.cond_true, Bool.cond_false, Layered.optVal_some, Layered.optVal_none,
        val_inp, lit]
      cases vs ⟨e, h⟩ <;> simp
      ring
    · rw [val_copy (dite_eq_right h), ih]
      exact prod_congr (filter_congr fun i _ => by omega) fun _ _ => rfl

/-- A form of Lemma 26.13: the output is the product of all tests, times the ciphertext plus its one-time pad. -/
theorem val_stop {L : ℕ} (hL : T.e₀ + T.d ≤ L) (ht : t ≤ L) :
    (T.slot vs b j).val (slotPub ρ P ct) c (L + 1) .stop =
      (∏ i, lit vs b c i) * (ct + ∑ i, (vs i).elim 0 fun v => T.pad.val (P i) (T.key j ρ c v) T.d T.top) := by
  have inj : Function.Injective fun x : Option (Fin t) =>
      (SlotW.selAt (W₀ := W₀) (W₁ := W₁) (t := t) L, x.map (SlotW.pad (W₀ := W₀) · T.top)) := by
    rintro (_ | _) (_ | _) <;> simp
  rw [val_gate (f := fun x => x.elim (.inl (.inr (.inr ()))) fun i => .inr ((vs i).elim 0 fun _ => 1)) inj rfl,
    Fintype.sum_option]
  simp only [optVal_selAt, filter_true_of_mem fun (i : Fin t) _ => i.is_lt.trans_le ht, Option.map_some,
    Layered.optVal_some, T.val_pad_of_ge vs b j ρ P ct c hL, mul_add, mul_sum]
  congr 1
  · simp [slotPub, mul_comm]
  · exact sum_congr rfl fun i _ => by cases h : vs i <;> simp [h]

/-- `val_stop` when the parameter and the hidden bits are bits, while the ciphertext and the evaluation points may be
tables. -/
theorem val_stop_bits (ρ : Pb → F2) (c : V → F2) {L : ℕ} (hL : T.e₀ + T.d ≤ L) (ht : t ≤ L) :
    (T.slot vs b j).val (slotPub (fun q => algebraMap F2 A (ρ q)) P ct) (fun v => algebraMap F2 A (c v)) (L + 1) .stop =
      (∏ i, (vs i).elim 1 fun v => 1 + b i + c v) • (ct + ∑ i, (vs i).elim 0 fun v =>
        T.pad.val (P i) (fun o => algebraMap F2 A (T.dc.val ρ c T.e₀ (T.out v (j, o)))) T.d T.top) := by
  rw [T.val_stop vs b j _ P ct _ hL ht, Algebra.smul_def, map_prod]
  simp only [← Layered.val_algebraMap]
  exact congrArg₂ _ (prod_congr rfl fun i _ => by unfold lit; cases vs i <;> simp) rfl

end Parts

/-! ## Sets of positions -/

/-- The elements of `S` laid out on `t` places, with `none` at the places left over. -/
noncomputable def places {V : Type} (S : Finset V) (t : ℕ) (i : Fin t) : Option V :=
  (BiasedNoise.Shift.listing S)[i.val]?

section Places
variable {V : Type} {S : Finset V} {t : ℕ}

theorem mem_of_places {i : Fin t} {v : V} (h : places S t i = some v) : v ∈ S :=
  BiasedNoise.Shift.mem_listing.1 (List.mem_of_getElem? h)

theorem nodup_listing : (BiasedNoise.Shift.listing S).Nodup := sort_nodup ..

theorem places_inj {i j : Fin t} {v : V} (h : places S t i = some v) (h' : places S t j = some v) : i = j :=
  Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 nodup_listing).1 (h.trans h'.symm))

theorem exists_places (hS : #S ≤ t) {v : V} (hv : v ∈ S) : ∃ i, places S t i = some v :=
  let ⟨i, hi, e⟩ := List.getElem_of_mem (BiasedNoise.Shift.mem_listing.2 hv)
  ⟨⟨i, (hi.trans_eq BiasedNoise.Shift.length_listing).trans_le hS⟩, List.getElem?_eq_some_iff.2 ⟨hi, e⟩⟩

end Places

end Pke.IndependentFactors.Shift
