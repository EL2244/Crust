import CipherToDecoding.Garbling.Wires
import CipherToDecoding.Programs.Weights

/-!
# The columns of the garbled program

Steps 2 and 4 of Proposition 13.1. Every wire gets a column, and the *total* is the sum of the columns of the wires with
the value 1. Columns are made by *attaching* vectors to forms, and all the vectors come from planted systems `w = H e`.

* Each gate has a *gadget*. Its `e` is split into shares of weight at most 1, and `H` times the share `b` is attached to
  the form `b`. Auxiliary wires, with the columns of `H`, cancel the one share that enters the total.
* Each input wire has two *pads*, one for each value of one of its key bits. The pad's `w` is attached to a form that
  vanishes unless the key bit has this value, and its `H` is attached to the outputs of the program, which decrypts `e`.
  (The paper uses masks here, but planted systems serve as well.)

Everything that depends on the key cancels, so that the total can be computed from the text alone.
-/

noncomputable section
namespace CipherToDecoding.Garbling
open Complexity Matrix

variable {J B W R C X : Type} [Fintype J] [Fintype B] [Fintype W] [Fintype R] [Fintype C]

/-! ## Attaching vectors to forms -/

/-- The columns that result when the vector `v j b` is attached to the form `coeff j b`, for all `j` and `b`. -/
def attach (coeff : J → B → W → F2) (v : J → B → R → F2) (w : W) : R → F2 := ∑ j, ∑ b, coeff j b w • v j b

/-- The sum of the columns of the wires that have the value 1. -/
def total (values : W → F2) (columns : W → R → F2) : R → F2 := ∑ w, values w • columns w

theorem total_attach (x : W → F2) (coeff : J → B → W → F2) (v : J → B → R → F2) :
    total x (attach coeff v) = ∑ j, ∑ b, (coeff j b ⬝ᵥ x) • v j b := by
  simp only [total, attach, Finset.smul_sum, dotProduct, Finset.sum_smul, smul_smul, mul_comm (x _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)

/-- A wire that occurs in all its own forms, and otherwise only in later ones, receives the sum of its own vectors. -/
theorem attach_triangular {coeff : J → B → W → F2} (v : J → B → R → F2) (rank : J → ℕ) (l : J) (w : W)
    (own : ∀ j b, rank j ≤ rank l → (coeff j b w = 1 ↔ l = j)) :
    attach coeff v w = ∑ b, v l b + ∑ j with rank l < rank j, ∑ b, coeff j b w • v j b := by
  rw [attach, ← Finset.sum_filter_add_sum_filter_not _ fun j => rank l < rank j, add_comm]
  congr 1
  rw [Finset.sum_eq_single_of_mem l (by simp) fun j hj ne => Finset.sum_eq_zero fun b _ => ?_]
  · exact Finset.sum_congr rfl fun b _ => by rw [(own l b le_rfl).2 rfl, one_smul]
  · rw [F2.ne_one_iff.1 (mt (own j b (by simpa using hj)).1 ne.symm), zero_smul]

theorem affine_combination [Bits X] {a : J → B → X → F2} (h : ∀ j b, IsAffine (a j b)) (v : J → B → R → F2) :
    IsAffine fun x => ∑ j, ∑ b, a j b x • v j b :=
  .sum _ fun j => .sum _ fun b => (IsAffine.of_F2 (· • v j b)).comp (h j b)

/-- A sample `((H, w), e)` of a planted system. -/
abbrev Sample (R C : Type) : Type := (Matrix R C F2 × (R → F2)) × (C → F2)

theorem mulVec_eq_total (H : Matrix R C F2) (e : C → F2) : H *ᵥ e = total e fun c r => H r c := by
  funext r
  simp [total, mulVec, dotProduct, mul_comm]

/-! ## Gates -/

theorem exists_shares (B : Type) [Fintype B] (e : C → F2) :
    ∃ share : B → C → F2, (∀ b, hammingNorm (share b) ≤ 1) ∧ (hammingNorm e ≤ Fintype.card B → ∑ b, share b = e) := by
  classical
  by_cases fits : hammingNorm e ≤ Fintype.card B
  · obtain ⟨place, sum⟩ := Weight.exists_sum_of_units fits
    exact ⟨fun b => (place (Fintype.equivFin B b)).elim 0 (Pi.single · 1), fun _ => Weight.unit_or_zero_le _,
      fun _ => Eq.trans (Fintype.sum_equiv (Fintype.equivFin B) _ _ fun _ => rfl) sum⟩
  · exact ⟨0, fun _ => by simp, fun h => (fits h).elim⟩

/-- The shares of Corollary 11.2. -/
def share (b : B) (e : C → F2) : C → F2 := (exists_shares B e).choose b

theorem hammingNorm_share (b : B) (e : C → F2) : hammingNorm (share b e) ≤ 1 := (exists_shares B e).choose_spec.1 b

theorem sum_share {e : C → F2} (h : hammingNorm e ≤ Fintype.card B) : ∑ b : B, share b e = e :=
  (exists_shares B e).choose_spec.2 h

variable {n t cost width : ℕ} [NeZero n] {T : Type} [Bits T] {P : Program (Block n × T) cost width}

def Forms.columns (G : Forms P t) (gadget : Gate P t → Sample R C) (c : T) : Wire P t → R → F2 :=
  attach (fun j b => G.coeff j b c) fun j b => (gadget j).1.1 *ᵥ share b (gadget j).2

/-- The one share of each gadget that the solution may reveal. -/
def Forms.shares (G : Forms P t) (gadget : Gate P t → Sample R C) (k : Block n) (j : Gate P t) : C → F2 :=
  share (G.pick j k) (gadget j).2

/-- The values of the auxiliary wires. -/
def Forms.auxiliary (G : Forms P t) (shares : Gate P t → C → F2) (z : Block n × T) (a : Gate P t × C) : F2 :=
  P.value z a.1.1 * G.full a.1 * shares a.1 a.2

theorem Forms.total_columns (G : Forms P t) (gadget : Gate P t → Sample R C) : ∃ known : T → R → F2, IsAffine known ∧
    ∀ z, total (wires P t z) (G.columns gadget z.2) =
      known z.2 + total (G.auxiliary (G.shares gadget z.1) z) fun a r => (gadget a.1).1.1 r a.2 := by
  refine ⟨_, affine_combination G.affine_const fun j b => (gadget j).1.1 *ᵥ share b (gadget j).2, fun z => ?_⟩
  simp only [Forms.columns, total_attach, G.value, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [total, Fintype.sum_prod_type fun a : Gate P t × C => _]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mulVec_eq_total, total, Finset.smul_sum, smul_smul, Forms.auxiliary, Forms.shares, mul_comm (G.full j)]

/-! ## Input wires -/

/-- The key bit of an input wire that selects its pad. -/
def keyBit (S : Monomial n t) : ZMod n := (Finset.card_pos.1 S.2.1).choose

theorem keyBit_mem (S : Monomial n t) : keyBit S ∈ S.val := (Finset.card_pos.1 S.2.1).choose_spec

/-- The value of the form to which the pad `b` of the input wire `S` is attached. -/
def selector (S : Monomial n t) (b : F2) (k : Block n) : F2 :=
  (k (keyBit S) + (b + 1)) * monom (S.val.erase (keyBit S)) k

/-- This form consists of the wire and possibly one wire of lower degree. -/
def selectorCoeff (S : Monomial n t) (b : F2) (l : Monomial n t) : F2 :=
  (if l = S then 1 else 0) + if l.val = S.val.erase (keyBit S) then b + 1 else 0

theorem selectorCoeff_dotProduct (S : Monomial n t) (b : F2) (k : Block n) :
    selectorCoeff S b ⬝ᵥ mon t k = selector S b 0 + selector S b k := by
  have own : mon t k S = k (keyBit S) * monom (S.val.erase (keyBit S)) k :=
    (Finset.mul_prod_erase _ _ (keyBit_mem S)).symm
  simp only [dotProduct, selectorCoeff, add_mul _ (ite _ _ _), Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, selector]
  rw [own]
  rcases (S.val.erase (keyBit S)).eq_empty_or_nonempty with empty | ⟨i, hi⟩
  · rw [empty, Finset.sum_eq_zero fun l _ => ite_eq_right (Finset.card_pos.1 l.2.1).ne_empty]
    simp only [monom, Finset.prod_empty, Pi.zero_apply]
    linear_combination -(b + 1) * CharTwo.two_eq_zero (R := F2)
  · let lower : Monomial n t := ⟨S.val.erase (keyBit S), Finset.card_pos.2 ⟨i, hi⟩, Finset.card_erase_le.trans S.2.2⟩
    rw [Finset.sum_eq_single_of_mem lower (Finset.mem_univ _) fun l _ ne => ite_eq_right fun h => ne (Subtype.ext h),
      ite_eq_left rfl, show monom (S.val.erase (keyBit S)) 0 = 0 from Finset.prod_eq_zero hi rfl]
    simp only [mon, monom, lower]
    ring

def padColumns (pad : Monomial n t × F2 → Sample R C) : Monomial n t → R → F2 :=
  attach selectorCoeff fun S b => (pad (S, b)).1.2

/-! ## Outputs -/

variable (P) in
/-- Forms for the outputs `dec` of the program, each multiplied by the selector of a pad. -/
structure Outputs (dec : Block n × T → Monomial n t × C → F2) where
  coeff : Monomial n t × F2 → C → T → Wire P t → F2
  const : Monomial n t × F2 → C → T → F2
  affine_coeff : ∀ q i, IsAffine (coeff q i)
  affine_const : ∀ q i, IsAffine (const q i)
  value : ∀ q i z, coeff q i z.2 ⬝ᵥ wires P t z = const q i z.2 + selector q.1 q.2 z.1 * dec z (q.1, i)

theorem nonempty_outputs (out : Matrix (Monomial n t × C) P.Node F2) :
    Nonempty (Outputs P fun z => out *ᵥ P.value z) := by
  have degree (S : Monomial n t) (b) : DegLE (selector S b) t :=
    (((DegLE.apply _).add (.const _)).mul (degLE_monom le_rfl)).mono
      (by rw [add_comm, Finset.card_erase_add_one (keyBit_mem S)]; exact S.2.2)
  have form (q : Monomial n t × F2) (i : C) :
      IsForm P t ((t + 1) * cost + t + 1) fun z => selector q.1 q.2 z.1 * (out *ᵥ P.value z) (q.1, i) := by
    refine (IsForm.sum Finset.univ fun v => .poly (.const (out (q.1, i) v)) (some v) (degree q.1 q.2) le_rfl
      fun u _ => ?_).congr fun z => ?_
    · have := Nat.mul_le_mul_left (t + 1) (P.depth_lt u).le
      omega
    · rw [mul_comm]
      simp only [mulVec, dotProduct, Finset.sum_mul, Option.elim, mul_assoc]
  choose a a₀ affine affine₀ _ value using form
  exact ⟨⟨a, a₀, affine, affine₀, fun q i z => by rw [show _ * _ = _ from value q i z, add_comm, add_add_cancel_right]⟩⟩

variable {dec : Block n × T → Monomial n t × C → F2}

def Outputs.columns (O : Outputs P dec) (H : Monomial n t × F2 → Matrix R C F2) (c : T) : Wire P t → R → F2 :=
  attach (fun q i => O.coeff q i c) fun q i r => H q r i

/-- The program decrypts the solution of every pad that the key selects. -/
def Opens (dec : Block n × T → Monomial n t × C → F2) (pad : Monomial n t × F2 → Sample R C) (z : Block n × T) : Prop :=
  ∀ S, (pad (S, z.1 (keyBit S))).1.1 *ᵥ (fun i => dec z (S, i)) = (pad (S, z.1 (keyBit S))).1.2

/-- Then the outputs cancel the pads. -/
theorem Outputs.total_columns (O : Outputs P dec) (pad : Monomial n t × F2 → Sample R C) :
    ∃ known : T → R → F2, IsAffine known ∧ ∀ z, Opens dec pad z →
      total (mon t z.1) (padColumns pad) + total (wires P t z) (O.columns (fun q => (pad q).1.1) z.2) = known z.2 := by
  refine ⟨_, (IsAffine.const (∑ S, ∑ b, selector S b 0 • (pad (S, b)).1.2)).add
    (affine_combination O.affine_const fun q i r => (pad q).1.1 r i), fun z opens => ?_⟩
  have cancel (q : Monomial n t × F2) :
      ∑ i, (selector q.1 q.2 z.1 * dec z (q.1, i)) • (fun r => (pad q).1.1 r i) =
        selector q.1 q.2 z.1 • (pad q).1.2 := by
    obtain ⟨S, b⟩ := q
    by_cases active : z.1 (keyBit S) = b
    · simp only [← active, ← opens S, mulVec_eq_total, total, Finset.smul_sum, smul_smul]
    · simp [selector, F2.add_one_eq_of_ne active, CharTwo.add_self_eq_zero]
  simp only [padColumns, Outputs.columns, total_attach, selectorCoeff_dotProduct, O.value, add_smul,
    Finset.sum_add_distrib, cancel]
  rw [Fintype.sum_prod_type fun q : Monomial n t × F2 => selector q.1 q.2 z.1 • (pad q).1.2, add_add_add_comm,
    ZModModule.add_self, add_zero]

/-! ## The whole system -/

variable (G : Forms P t) (O : Outputs P dec) (pad : Monomial n t × F2 → Sample R C) (gadget : Gate P t → Sample R C)

/-- The columns of all the wires, the auxiliary ones included. -/
def columns (c : T) : Wire P t ⊕ Gate P t × C → R → F2 :=
  Sum.elim (Sum.elim (padColumns pad) 0 + G.columns gadget c + O.columns (fun q => (pad q).1.1) c)
    fun a r => (gadget a.1).1.1 r a.2

/-- The values of all the wires. -/
def solution (shares : Gate P t → C → F2) (z : Block n × T) : Wire P t ⊕ Gate P t × C → F2 :=
  Sum.elim (wires P t z) (G.auxiliary shares z)

/-- The total does not depend on the key. -/
theorem total_columns : ∃ known : T → R → F2, IsAffine known ∧ ∀ z, Opens dec pad z →
    total (solution G (G.shares gadget z.1) z) (columns G O pad gadget z.2) = known z.2 := by
  obtain ⟨a, affine_a, gates⟩ := G.total_columns gadget
  obtain ⟨b, affine_b, pads⟩ := O.total_columns pad
  refine ⟨_, affine_a.add affine_b, fun z opens => ?_⟩
  rw [← pads z opens, ← add_add_cancel_right (a z.2) (total (G.auxiliary (G.shares gadget z.1) z) _), ← gates z]
  simp only [total, solution, columns, wires, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.zero_apply, smul_add, Finset.sum_add_distrib, smul_zero, Finset.sum_const_zero]
  abel

end CipherToDecoding.Garbling
