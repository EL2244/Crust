import TriangleKeys.Cost.Formula

/-!
# Formulas in the bits of an object

A map is *local* if one formula gives all the bits of its result from the bits of its argument. Local maps can be composed,
because one formula can be substituted for the input of another.
-/

namespace TriangleKeys
open Complexity Finset Shared

/-! ## Easy operations -/

namespace Easy

private theorem first : BTime enc fun p : Binary ℕ × Binary ℕ => p.1.val := by polytime
private theorem second : BTime enc fun p : Binary ℕ × Binary ℕ => p.2.val := by polytime

private theorem of_le {g : ℕ → ℕ → ℕ} (time : BTime enc fun p : Binary ℕ × Binary ℕ => g p.1.val p.2.val)
    (le : ∀ x y, g x y ≤ x) : Easy g :=
  ⟨time, 1, fun x y => (le x y).trans (by rw [pow_one]; omega)⟩

theorem add : Easy (· + ·) := ⟨first.addNat second, 1, by simp⟩
theorem sub : Easy (· - ·) := of_le (first.subNat second) Nat.sub_le
theorem mul : Easy (· * ·) := ⟨first.mulNat second, 2, fun _ _ => by grind⟩
theorem div : Easy (· / ·) := of_le (first.divNat second) Nat.div_le_self
theorem mod : Easy (· % ·) := of_le (first.modNat second) Nat.mod_le

theorem shift : Easy fun x y => x / 2 ^ y := by
  refine of_le ((first.div_two_pow (.minBinary second first.log2.succ)).congr fun p => ?_) fun _ _ => Nat.div_le_self ..
  rcases le_total p.2.val (p.1.val.log2 + 1) with small | large
  · rw [min_eq_left small]
  · rw [min_eq_right large, Nat.div_eq_of_lt Nat.lt_log2_self,
      Nat.div_eq_of_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos large))]

theorem pair : Easy Nat.pair :=
  ⟨.ite (.ltBinary first second) ((second.mulNat second).addNat first) (((first.mulNat first).addNat first).addNat second),
    2, fun x y => (Nat.pair_lt_max_add_one_sq x y).le.trans (Nat.pow_le_pow_left (by omega) 2)⟩

private theorem excess : BTime enc fun p : Binary ℕ × Binary ℕ => p.1.val - p.1.val.sqrt * p.1.val.sqrt :=
  first.subNat (first.sqrt.mulNat first.sqrt)

theorem unpair_fst : Easy fun k _ => k.unpair.1 :=
  of_le (.congr (.ite (.ltBinary excess first.sqrt) excess first.sqrt) fun _ => by simp only [Nat.unpair, apply_ite Prod.fst])
    fun k _ => k.unpair_left_le

theorem unpair_snd : Easy fun k _ => k.unpair.2 :=
  of_le (.congr (.ite (.ltBinary excess first.sqrt) first.sqrt (excess.subNat first.sqrt)) fun _ => by
    simp only [Nat.unpair, apply_ite Prod.snd]) fun k _ => k.unpair_right_le

theorem param {N : ℕ → ℕ} {a : ℝ} (h : Param N a) : Easy fun x _ => N x :=
  let ⟨c, le⟩ := polyBounded_iff_le_pow.1 h.polyBounded
  ⟨PTime.pull h.time Prod.fst first, c, fun x _ => (le x).trans (Nat.pow_le_pow_left (by omega) c)⟩

end Easy

/-! ## Substitution -/

variable {a b c : ℝ}

namespace Formula
variable {F G : ℕ → (ℕ → F2) → ℕ → ℕ}

theorem congr (h : Formula b F) (eq : ∀ n x k, G n x k = F n x k) : Formula b G := (funext₃ eq : G = F) ▸ h

theorem mono (h : Formula b F) (le : b ≤ c) : Formula c F := by
  induction h generalizing c with
  | size => exact size
  | arg => exact arg
  | read => exact read
  | op easy _ _ first second => exact op easy (first le) (second le)
  | comp _ _ outer inner => exact (outer le).comp (inner le)
  | sum terms few _ term => exact sum terms (few.trans le) (term (sub_le_sub_right le _))

/-- The input of `F` is computed on demand by `G`. The left half of the argument is passed on to `G`. -/
theorem subst (hF : Formula b F) (hG : Formula c G) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Formula (b + c) fun n x k => F n (fun t => G n x (Nat.pair k.unpair.1 t)) k.unpair.2 := by
  have left {b : ℝ} : Formula b fun _ _ k => k.unpair.1 := (op .unpair_fst arg arg :)
  have right {b : ℝ} : Formula b fun _ _ k => k.unpair.2 := (op .unpair_snd arg arg :)
  induction hF with
  | size => exact size
  | arg => exact right
  | read =>
    exact (op .mod ((hG.mono (le_add_of_nonneg_left hb)).comp (op .pair left right))
      (op (.param (.const 2)) arg arg)).congr fun _ _ _ => ZMod.val_natCast ..
  | op easy _ _ first second => exact op easy (first hb) (second hb)
  | comp _ _ outer inner => exact ((outer hb).comp (op .pair left (inner hb))).congr (by simp)
  | @sum b d N F terms few _ term =>
    have count : Formula (b + c - d) fun n _ _ => N n := op (.param terms) size size
    have before := op .div arg count
    have address := op .pair (left.comp before) (op .add (op .mul (right.comp before) count) (op .mod arg count))
    refine (sum terms (le_add_of_le_of_nonneg few hc)
      (((term (sub_nonneg.2 few)).mono (by linarith)).comp address)).congr fun n x k => sum_congr rfl fun j hj => ?_
    have lt := mem_range.1 hj
    have quotient : (k * N n + j) / N n = k := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, add_zero]
    simp [quotient, Nat.mod_eq_of_lt lt]

end Formula

/-! ## Formulas for families of objects -/

variable {X Y Z : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (Z n)]

/-- A formula with `Õ(n ^ b)` terms gives `v n x k` from the bits of `x`. (Nothing is asked if `b` is negative, which saves a side
condition in every rule.) -/
structure Known (b : ℝ) (v : ∀ n, X n → ℕ → ℕ) : Prop where
  formula : 0 ≤ b → ∃ F, Formula b F ∧ ∀ n x k, F n (bit x) k = v n x k

/-- Each bit of `f n x` is given by a formula with `Õ(n ^ b)` terms. -/
structure Local (b : ℝ) (f : ∀ n, X n → Y n) : Prop where
  known : Known b fun n x k => (bit (f n x) k).val

/-- The number `v n x` is given by a formula with `Õ(n ^ b)` terms. -/
structure LocalNat (b : ℝ) (v : ∀ n, X n → ℕ) : Prop where
  known : Known b fun n x _ => v n x

namespace Known
variable {u v i j : ∀ n, X n → ℕ → ℕ}

theorem of_nonneg (h : 0 ≤ b → Known b u) : Known b u := ⟨fun hb => (h hb).formula hb⟩

theorem congr (h : Known b u) (eq : ∀ n x k, v n x k = u n x k) : Known b v := (funext₃ eq : v = u) ▸ h

theorem mono (h : Known b u) (hb : 0 ≤ b) (le : b ≤ c) : Known c u :=
  ⟨fun _ => (h.formula hb).imp fun _ => And.imp_left (·.mono le)⟩

theorem arg : Known b fun n (_ : X n) k => k := ⟨fun _ => ⟨_, .arg, fun _ _ _ => rfl⟩⟩

theorem input : Known b fun n (x : X n) k => (bit x k).val := ⟨fun _ => ⟨_, .read, fun _ _ _ => rfl⟩⟩

theorem param {N : ℕ → ℕ} (h : Param N a) : Known b fun n (_ : X n) _ => N n :=
  ⟨fun _ => ⟨_, .op (.param h) .size .size, fun _ _ _ => rfl⟩⟩

theorem const (c : ℕ) : Known b fun n (_ : X n) _ => c := param (.const c)

theorem op {g : ℕ → ℕ → ℕ} (easy : Easy g) (hu : Known b u) (hv : Known b v) :
    Known b fun n x k => g (u n x k) (v n x k) := ⟨fun hb =>
  let ⟨_, hF, first⟩ := hu.formula hb
  let ⟨_, hG, second⟩ := hv.formula hb
  ⟨_, .op easy hF hG, fun n x k => by rw [first, second]⟩⟩

theorem call (hu : Known b u) (hv : Known b v) : Known b fun n x k => u n x (v n x k) := ⟨fun hb =>
  let ⟨_, hF, first⟩ := hu.formula hb
  let ⟨_, hG, second⟩ := hv.formula hb
  ⟨_, hF.comp hG, fun n x k => by rw [first, second]⟩⟩

theorem ite_lt (hi : Known b i) (hj : Known b j) (hu : Known b u) (hv : Known b v) :
    Known b fun n x k => if i n x k < j n x k then u n x k else v n x k := by
  have no := op .sub (const 1) (op .sub hj hi)
  refine (op .add (op .mul (op .sub (const 1) no) hu) (op .mul no hv)).congr fun n x k => ?_
  split_ifs with lt
  · simp [show 1 - (j n x k - i n x k) = 0 by omega]
  · simp [show j n x k - i n x k = 0 by omega]

theorem sum {N : ℕ → ℕ} (terms : Param N c) (le : c ≤ b) (h : Known (b - c) u) :
    Known b fun n x _ => ∑ j ∈ range (N n), u n x j := ⟨fun _ =>
  let ⟨_, hF, term⟩ := h.formula (sub_nonneg.2 le)
  ⟨_, (hF.sum terms le).comp (.op .sub .arg .arg), fun n x k => by simp [term]⟩⟩

/-- Suppose that `u` gives the bits of an object `y` that depends on a number `j`. Then one formula gives `v` at all these
objects. -/
theorem subst {v : ∀ n, Y n → ℕ → ℕ} (hv : Known b v) (hu : Known c u) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ w : ∀ n, X n → ℕ → ℕ, Known (b + c) w ∧
      ∀ n x j y, (∀ t, u n x (Nat.pair j t) = (bit y t).val) → ∀ k, w n x (Nat.pair j k) = v n y k := by
  obtain ⟨F, hF, outer⟩ := hv.formula hb
  obtain ⟨G, hG, inner⟩ := hu.formula hc
  exact ⟨_, ⟨fun _ => ⟨_, hF.subst hG hb hc, fun _ _ _ => rfl⟩⟩, fun n x j y gives k => by simp [inner, gives, ← outer]⟩

/-- The same, when `v` also sees the input. -/
theorem bind [hX : Sized X a] {v : ∀ n, X n × Y n → ℕ → ℕ} (hv : Known b v) (hu : Known 0 u) (hb : 0 ≤ b) :
    ∃ w : ∀ n, X n → ℕ → ℕ, Known b w ∧
      ∀ n x j y, (∀ t, u n x (Nat.pair j t) = (bit y t).val) → ∀ k, w n x (Nat.pair j k) = v n (x, y) k := by
  have t : Known 0 fun n (_ : X n) k => k.unpair.2 := op (g := fun k _ => k.unpair.2) .unpair_snd arg arg
  have both := ite_lt t (param hX.param) (input.call t)
    (hu.call (op .pair (op .unpair_fst arg arg) (op .sub t (param hX.param))))
  obtain ⟨w, hw, spec⟩ := hv.subst both hb le_rfl
  exact ⟨w, add_zero b ▸ hw, fun n x j y gives => spec n x j (x, y) fun t => by simp [bit_pair, gives, apply_ite ZMod.val]⟩

/-- A variable below `N` becomes a numerical argument. -/
theorem bind_fin [Sized X a] {N : ℕ → ℕ} {v : ∀ n, X n × Fin (N n) → ℕ → ℕ} (hv : Known b v) (hb : 0 ≤ b) :
    ∃ w : ∀ n, X n → ℕ → ℕ, Known b w ∧ ∀ n x (i : Fin (N n)), w n x i = v n (x, i) 0 := by
  obtain ⟨w, hw, spec⟩ := hv.bind (op .mod (op .shift (op .unpair_fst arg arg) (op .unpair_snd arg arg)) (const 2)) hb
  exact ⟨_, hw.call (op .pair arg (const 0)), fun n x i => spec n x i i (fun t => by simp [bit_eq_digit, ZMod.val_natCast]) 0⟩

theorem comp {v : ∀ n, Y n → ℕ → ℕ} {f : ∀ n, X n → Y n} (hv : Known b v) (hf : Local c f) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Known (b + c) fun n x => v n (f n x) := by
  obtain ⟨w, hw, spec⟩ := hv.subst (hf.known.call (op .unpair_snd arg arg)) hb hc
  exact (hw.call (op .pair arg arg)).congr fun n x k => (spec n x k (f n x) (by simp) k).symm

end Known
end TriangleKeys
