import CipherToDecoding.Programs.Calls

/-!
# Rules for building programs

The cost in each rule is a polynomial in the costs of the parts. To prove `SmallProgram f`, give `SmallProgram.intro` a
term that is built from these rules, and leave the polynomials to the tactics `small` and `feasible`.
-/

namespace CipherToDecoding
open Complexity Filter Fintype

section Concrete
variable {X Y Z I J K L : Type} [Bits X] [Bits Y] [Bits Z] {c c' m m' n : ℕ}

/-! ## Wide programs -/

namespace HasProgram

theorem affine [Fintype K] {f : X → K → F2} (h : IsAffine f) : HasProgram f (card K) (card K) :=
  of_values f (fun _ => 0) (fun k => .source ((IsAffine.apply k).comp h)) (fun k => card_pos_iff.2 ⟨k⟩)
    (fun _ => hammingNorm_le_card_fintype) le_rfl

theorem const (v : K → F2) : HasProgram (fun _ : X => v) 1 1 :=
  ((affine (K := Unit) (.const fun _ => 1)).linear (fun u => u () • v) fun _ _ => add_smul _ _ _).congr
    fun _ => (one_smul F2 v).symm

theorem reindex {f : X → K → F2} (h : HasProgram f c m) (e : L → K) : HasProgram (fun x l => f x (e l)) c m :=
  h.linear (fun v l => v (e l)) fun _ _ => rfl

theorem sum [Fintype I] (hn : card I ≤ n) {f : I → X → K → F2} (h : ∀ i, HasProgram (f i) c m) :
    HasProgram (fun x => ∑ i, f i x) (1 + (n + 1) * c) (1 + (n + 1) * m) :=
  (((const fun _ : I => 1).call n.succ_pos (fun _ => hammingNorm_le_card_fintype.trans (by omega)) h).mono le_rfl
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun x => by simp only [one_smul]

/-- Programs run side by side. -/
theorem pi [Fintype I] (hn : card I ≤ n) {f : I → X → K → F2} (h : ∀ i, HasProgram (f i) c m) :
    HasProgram (fun x (p : I × K) => f p.1 x p.2) (1 + (n + 1) * c) (1 + (n + 1) * m) := by
  classical
  refine (sum hn fun i => (h i).linear (fun v (p : I × K) => (if p.1 = i then 1 else 0) * v p.2)
    fun _ _ => funext fun _ => mul_add _ _ _).congr fun x => funext fun p => ?_
  simp [Finset.sum_apply]

/-- A program can read some bits into its state, and continue in a different way for each of their values. This
multiplies the width by the number of values, but hardly changes the cost. -/
theorem cases [Fintype J] {f : X → J → F2} (hf : IsAffine f) {b : (J → F2) → X → K → F2}
    (hb : ∀ v, HasProgram (b v) c m) : HasProgram (fun x => b (f x) x) (2 * card J + c) ((m + 2) * 2 ^ card J) := by
  classical
  have read (S : Finset J) : ∀ v : J → F2, HasProgram (fun x => b (fun j => if j ∈ S then f x j else v j) x)
      (2 * S.card + c) ((m + 2) * 2 ^ S.card - 2) := by
    induction S using Finset.induction_on with
    | empty => exact fun v => by simpa using hb v
    | insert j S hj ih =>
      intro v
      have bit : HasProgram (fun x => (Pi.single (f x j) 1 : F2 → F2)) _ _ :=
        affine ((IsAffine.of_F2 fun β : F2 => (Pi.single β 1 : F2 → F2)).comp ((IsAffine.apply j).comp hf))
      have large : 2 * 1 ≤ (m + 2) * 2 ^ S.card := Nat.mul_le_mul (by omega) Nat.one_le_two_pow
      refine ((bit.call one_pos (fun _ => Weight.single_le _ _) fun β => ih (Function.update v j β)).mono ?_ ?_).congr
        fun x => ?_
      · rw [Finset.card_insert_of_notMem hj, ZMod.card]
        omega
      · rw [Finset.card_insert_of_notMem hj, ZMod.card, pow_succ, ← mul_assoc]
        omega
      · rw [Finset.sum_eq_single (f x j) (fun β _ ne => by simp [ne]) (by simp), Pi.single_eq_same, one_smul]
        refine congrArg (b · x) (funext fun i => ?_)
        by_cases e : i = j <;> simp [e]
  exact ((read Finset.univ 0).mono le_rfl (Nat.sub_le _ _)).congr fun x => by simp

/-- A vector is multiplied by a bit. -/
theorem smul {a : X → F2} {f : X → K → F2} (ha : HasProgram (fun x (_ : Unit) => a x) c m) (hf : HasProgram f c' m') :
    HasProgram (fun x => a x • f x) (c + c') (m + m') := by
  simpa using ha.call one_pos (fun _ => hammingNorm_le_card_fintype) fun _ => hf

end HasProgram

/-! ## Narrow programs -/

/-- All bits of `f` are computed by one program with at most `c` nodes. -/
def ProgramSize (f : X → Y) (c : ℕ) : Prop := HasProgram (fun x => bits (f x)) c c

theorem programSize_iff [Finite K] {f : X → K → F2} : ProgramSize f c ↔ HasProgram f c c :=
  ⟨fun h => HasProgram.reindex h fun k => (⟨k, ()⟩ : Σ _ : K, Unit), fun h => h.reindex fun i : Σ _ : K, Unit => i.1⟩

namespace ProgramSize

theorem hasProgram [Finite K] {f : X → K → F2} (h : ProgramSize f c) : HasProgram f c c := programSize_iff.1 h

theorem smul {a : X → F2} {f : X → K → F2} (ha : ProgramSize a c) (hf : HasProgram f c' m') :
    HasProgram (fun x => a x • f x) (c + c') (c + m') := HasProgram.smul ha hf

theorem mono {f : X → Y} (h : ProgramSize f c) (le : c ≤ c') : ProgramSize f c' := HasProgram.mono h le le

theorem congr {f g : X → Y} (h : ProgramSize f c) (e : ∀ x, g x = f x) : ProgramSize g c := funext e ▸ h

theorem affine {f : X → Y} (h : IsAffine f) : ProgramSize f (len Y) := by
  rw [← card_idx]
  exact HasProgram.affine (IsProj.id.bits.isAffine.comp h)

theorem comp_affine {g : Y → Z} {f : X → Y} (hg : ProgramSize g c) (hf : IsAffine f) :
    ProgramSize (fun x => g (f x)) c :=
  HasProgram.comp_affine hg hf

theorem apply [Finite I] {f : X → I → Y} (h : ProgramSize f c) (i : I) : ProgramSize (f · i) c :=
  HasProgram.reindex h fun j : Idx Y => (⟨i, j⟩ : Σ _ : I, Idx Y)

theorem pi [Fintype I] (hn : card I ≤ n) {f : X → I → Y} (h : ∀ i, ProgramSize (f · i) c) :
    ProgramSize f (1 + (n + 1) * c) :=
  (HasProgram.pi hn (f := fun i x => bits (f x i)) h).reindex fun p : Σ _ : I, Idx Y => (p.1, p.2)

theorem prodMk {f : X → Y} {g : X → Z} (hf : ProgramSize f c) (hg : ProgramSize g c') :
    ProgramSize (fun x => (f x, g x)) (1 + 3 * (c + c')) := by
  refine (HasProgram.sum (I := Bool) (K := Idx Y ⊕ Idx Z) (n := 2) (c := c + c') (m := c + c') le_rfl
    (f := fun b x => bif b then Sum.elim (bits (f x)) 0 else Sum.elim 0 (bits (g x))) ?_).congr fun x => ?_
  · rintro (_ | _)
    · exact HasProgram.linear (hg.mono (Nat.le_add_left _ _)) (Sum.elim 0)
        fun _ _ => funext (by rintro (_ | _) <;> rfl)
    · exact HasProgram.linear (hf.mono (Nat.le_add_right _ _)) (Sum.elim · 0)
        fun _ _ => funext (by rintro (_ | _) <;> rfl)
  · rw [Fintype.sum_bool]
    funext i
    rcases i with i | i
    exacts [(add_zero _).symm, (zero_add _).symm]

section Spaces
variable [AddCommGroup Y] [LinearBits Y]

theorem subst {g : Y × X → Z} {f : X → Y} (hg : ProgramSize g c) (hf : ProgramSize f c') :
    ProgramSize (fun x => g (f x, x)) ((c + 1) * (c' + 1)) := by
  have decode : IsAffine (bitsEquiv Y).symm := .of_additive (map_add _)
  exact ((HasProgram.comp_affine hg ((decode.comp IsAffine.id.fst).prodMk IsAffine.id.snd)).subst hf).congr fun x =>
    congrArg (fun y => bits (g (y, x))) ((bitsEquiv Y).symm_apply_apply (f x)).symm

theorem comp {g : Y → Z} {f : X → Y} (hg : ProgramSize g c) (hf : ProgramSize f c') :
    ProgramSize (fun x => g (f x)) ((c + 1) * (c' + 1)) :=
  (hg.comp_affine (IsAffine.id (α := Y × X)).fst).subst hf

/-- Sizes multiply along a loop. -/
theorem iterate {state : ℕ → X → Y} {step : ℕ → Y × X → Y} (start : ProgramSize (state 0) c')
    (steps : ∀ i < n, ProgramSize (step i) c) (next : ∀ i < n, ∀ x, state (i + 1) x = step i (state i x, x)) :
    ProgramSize (state n) ((c' + 1) * (2 * c + 2) ^ n) := by
  induction n with
  | zero => exact start.mono (by simp)
  | succ n ih =>
    refine (((steps n n.lt_succ_self).subst (ih (fun i hi => steps i (by omega)) fun i hi => next i (by omega))).mono
      ?_).congr (next n n.lt_succ_self)
    have pos : 0 < (c' + 1) * (2 * c + 2) ^ n := by positivity
    rw [pow_succ, ← mul_assoc]
    generalize (c' + 1) * (2 * c + 2) ^ n = B at pos
    nlinarith

theorem sum [Fintype I] (hn : card I ≤ n) {f : I → X → Y} (h : ∀ i, ProgramSize (f i) c) :
    ProgramSize (fun x => ∑ i, f i x) (1 + (n + 1) * c) :=
  (HasProgram.sum hn (f := fun i x => bits (f i x)) h).congr fun _ => map_sum (bitsEquiv Y) _ _

theorem add {f g : X → Y} (hf : ProgramSize f c) (hg : ProgramSize g c') :
    ProgramSize (fun x => f x + g x) (1 + 3 * (c + c')) := by
  refine (sum (I := Bool) (n := 2) (c := c + c') le_rfl (f := fun b => bif b then f else g) ?_).congr fun x => ?_
  · rintro (_ | _)
    exacts [hg.mono (Nat.le_add_left _ _), hf.mono (Nat.le_add_right _ _)]
  · rw [Fintype.sum_bool]
    rfl

end Spaces

theorem bit {f : X → F2} (h : IsAffine f) : ProgramSize f 1 := (affine h).mono len_F2.le

theorem mul {f g : X → F2} (hf : ProgramSize f c) (hg : ProgramSize g c') : ProgramSize (fun x => f x * g x) (c + c') :=
  hf.smul hg

theorem prod [Fintype I] (hn : card I ≤ n) {f : I → X → F2} (h : ∀ i, ProgramSize (f i) c) :
    ProgramSize (fun x => ∏ i, f i x) (1 + n * c) := by
  have partial_product (S : Finset I) : ProgramSize (fun x => ∏ i ∈ S, f i x) (1 + S.card * c) := by
    induction S using Finset.cons_induction with
    | empty => exact (bit (.const 1)).mono (Nat.le_add_right _ _)
    | cons i S hi ih =>
      exact (((h i).mul ih).mono (by rw [Finset.card_cons]; linarith)).congr fun _ => Finset.prod_cons hi
  exact (partial_product _).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

/-- Any function of a few bits. -/
theorem table [Fintype J] (hn : card J ≤ n) (g : (J → F2) → Y) : ProgramSize g (2 * n + 3 * 2 ^ n) := by
  have := Nat.pow_le_pow_right two_pos hn
  have := Nat.one_le_two_pow (n := n)
  exact (HasProgram.cases IsAffine.id fun v => .const (bits (g v))).mono (by omega) (by omega)

end ProgramSize

end Concrete

/-! ## Small programs at a scale -/

theorem SmallProgram.intro {X K : ℕ → Type} [∀ s, Bits (X s)] {f : ∀ s, X s → K s → F2} {cost width : ℕ → ℕ}
    (h : ∀ᶠ s in atTop, HasProgram (f s) (cost s) (width s)) (small_cost : Small cost := by small)
    (feasible_width : Feasible width := by feasible) : SmallProgram f :=
  ⟨cost, width, small_cost, feasible_width, h⟩

end CipherToDecoding
