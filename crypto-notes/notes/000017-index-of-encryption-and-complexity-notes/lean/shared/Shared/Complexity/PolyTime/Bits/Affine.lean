import Shared.Complexity.PolyTime.Bits.Positions

/-! Uniform families of affine maps and of projections, that is, families with polynomial-time computable
coefficients. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y Z ι : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]
  [∀ a, Coded (ι a)]

/-- Given the position of an output bit, its affine form can be computed. -/
def UAffine (e : α → Tree) (f : ∀ a, X a → Y a) : Prop := Described e (fun _ c x => affForm c (bits x)) f

/-- Given the position of an output bit, its wire can be computed. -/
def UProj (e : α → Tree) (f : ∀ a, X a → Y a) : Prop := Described e (fun _ => wire) f

/-! ## Uniform projections -/
section Proj
variable {f : ∀ a, X a → Y a}
theorem UProj.isProj (h : UProj e f) (a : α) : IsProj (f a) := fun j =>
  let ⟨w, _, eq⟩ := h
  funext (eq a · j) ▸ wire_mem_inputs (w a j)
theorem UProj.congr {g : ∀ a, X a → Y a} (h : UProj e f) (eq : ∀ a x, g a x = f a x) : UProj e g :=
  Described.congr h eq
theorem UProj.pull (h : UProj e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UProj e' fun a => f (φ a) :=
  Described.pull h φ hφ
theorem UProj.uAffine (h : UProj e f) (hX : Listed e fun a => Idx (X a)) : UAffine e f := by
  classical
  obtain ⟨w, hw, eq⟩ := h
  refine ⟨fun a j => Sum.elim (fun i => Pi.single (some i) 1) (fun c => Pi.single none c) (w a j), by ptime,
    fun a x j => ?_⟩
  rw [eq]
  dsimp only
  cases w a j <;> simp [wire, affForm_single, bits]
theorem UProj.id : UProj e fun a (x : X a) => x := ⟨fun _ => .inl, PTime.var.inl, fun _ _ _ => rfl⟩
theorem UProj.wire {w : ∀ a, Idx (X a) ⊕ F2} (hw : PTime e w) : UProj e fun a x => wire (w a) x :=
  Described.iff_F2.2 ⟨w, hw, fun _ _ => rfl⟩
theorem UProj.fixed [∀ a, Coded (Y a)] {c : ∀ a, Y a} (hY : PBits e Y) (hc : PTime e c) :
    UProj e fun a (_ : X a) => c a := ⟨fun a j => .inr (Bits.bit j (c a)), by ptime, fun _ _ _ => rfl⟩
theorem UProj.comp {g : ∀ a, Y a → Z a} (hg : UProj e g) (hf : UProj e f) : UProj e fun a x => g a (f a x) := by
  obtain ⟨v, hv, eq⟩ := hg
  obtain ⟨w, hw, eq'⟩ := hf
  refine ⟨fun a k => Sum.elim (w a) .inr (v a k),
    hv.sumElim (PTime.substAlong (f := w) hw _ (ptree_ext.pull _ ptree_ext) .var) PTime.var.inr, fun a x k => ?_⟩
  rw [eq]
  dsimp only
  cases v a k with
  | inl j => exact eq' a x j
  | inr c => rfl
@[ptime] theorem UProj.fst {f : ∀ a, X a → Y a × Z a} (h : UProj e f) : UProj e fun a x => (f a x).1 :=
  Described.fst h
@[ptime] theorem UProj.snd {f : ∀ a, X a → Y a × Z a} (h : UProj e f) : UProj e fun a x => (f a x).2 :=
  Described.snd h
@[ptime] theorem UProj.prodMk {g : ∀ a, X a → Z a} (hf : UProj e f) (hg : UProj e g) :
    UProj e fun a x => (f a x, g a x) := Described.prodMk hf hg
@[ptime] theorem UProj.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → X a → Y a}
    {g : ∀ a, ¬c a → X a → Y a} (hc : PDec e c) (hf : UProj (sub e c) fun p => f p.1 p.2)
    (hg : UProj (sub e fun a => ¬c a) fun p => g p.1 p.2) :
    UProj e fun a x => if h : c a then f a h x else g a h x := Described.dite hc hf hg
@[ptime] theorem UProj.ite {c : α → Prop} [∀ a, Decidable (c a)] {g : ∀ a, X a → Y a} (hc : PDec e c)
    (hf : UProj e f) (hg : UProj e g) : UProj e fun a x => if c a then f a x else g a x := Described.ite hc hf hg
@[ptime] theorem UProj.bit {j : ∀ a, Idx (Y a)} (hj : PTime e j) (h : UProj e f) :
    UProj e fun a x => bit (j a) (f a x) := Described.bit hj h
@[ptime] theorem UProj.bits (h : UProj e f) : UProj e fun a x => bits (f a x) := Described.bits h
@[ptime] theorem UProj.optionElim {o : ∀ a, Option (ι a)} {g : ∀ a, ι a → X a → Y a} (ho : PTime e o) (hf : UProj e f)
    (hg : UProj (ext e ι) fun p => g p.1 p.2) : UProj e fun a x => (o a).elim (f a x) fun i => g a i x :=
  Described.optionElim ho hf hg
section
variable [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)] [∀ a i, Coded (Idx (δ a i))]
theorem UProj.lam {f : ∀ a, X a → ∀ i, δ a i} (h : UProj (ext e ι) fun p x => f p.1 x p.2) : UProj e f :=
  Described.lam h
theorem UProj.app (f : ∀ a, X a → ∀ i, δ a i) (i : ∀ a, ι a) (hf : UProj e f) (hi : PTime e i) :
    UProj e fun a x => f a x (i a) := Described.app hf hi
end
@[ptime] theorem UProj.sumElim {κ : α → Type} [∀ a, Coded (κ a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
    {f : ∀ a, X a → ι a → Y a} {g : ∀ a, X a → κ a → Y a} (hf : UProj e f) (hg : UProj e g) :
    UProj e fun a x => Sum.elim (f a x) (g a x) := Described.sumElim hf hg
@[ptime] theorem UProj.append {m n : α → ℕ} {f : ∀ a, X a → Fin (m a) → Y a} {g : ∀ a, X a → Fin (n a) → Y a}
    (hm : PTime e m) (hf : UProj e f) (hg : UProj e g) : UProj e fun a x => Fin.append (f a x) (g a x) :=
  UProj.congr (f := fun a x i => Sum.elim (f a x) (g a x) (finSumFinEquiv.symm i)) (by ptime) fun _ _ =>
    funext fun i => by induction i using Fin.addCases <;> simp
end Proj

/-! ## Uniform affine maps -/

@[ptime] theorem PTime.affForm [∀ a, Fintype (ι a)] {c : ∀ a, Option (ι a) → F2} {z : ∀ a, ι a → F2} (hc : PTime e c)
    (hz : PTime e z) : PTime e fun a => affForm (c a) (z a) := by
  have := hc.listed
  unfold Complexity.affForm
  ptime

section Affine
variable {f : ∀ a, X a → Y a}
theorem UAffine.exists_coeff (h : UAffine e f) : ∃ c : ∀ a, Idx (Y a) → Option (Idx (X a)) → F2,
    PTime (ext e fun a => Idx (Y a)) (fun p => c p.1 p.2) ∧ ∀ a x j, bit j (f a x) = affForm (c a j) (bits x) := h
theorem UAffine.isAffine (h : UAffine e f) (a : α) : IsAffine (f a) := fun j => by
  obtain ⟨c, -, eq⟩ := h
  exact funext (eq a · j) ▸ IsProj.id.bits.isAffine.affForm (c a j) ()
theorem UAffine.congr {g : ∀ a, X a → Y a} (h : UAffine e f) (eq : ∀ a x, g a x = f a x) : UAffine e g :=
  Described.congr h eq
theorem UAffine.pull (h : UAffine e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UAffine e' fun a => f (φ a) :=
  Described.pull h φ hφ
theorem uAffine_F2 {f : ∀ a, X a → F2} :
    UAffine e f ↔ ∃ c : ∀ a, Option (Idx (X a)) → F2, PTime e c ∧ ∀ a x, f a x = affForm (c a) (bits x) :=
  Described.iff_F2
theorem UAffine.listed {f : ∀ a, X a → F2} (h : UAffine e f) : Listed e fun a => Idx (X a) :=
  let ⟨_, hc, _⟩ := uAffine_F2.1 h
  hc.listed.of_option
/-- A single table holds the coefficients of a listed family of affine functions. -/
theorem UAffine.exists_table [∀ a, Finite (ι a)] {f : ∀ a, ι a → X a → F2} (h : UAffine (ext e ι) fun q => f q.1 q.2)
    (hι : Listed e ι) :
    ∃ c : ∀ a, ι a → Option (Idx (X a)) → F2, PTime e c ∧ ∀ a i x, f a i x = affForm (c a i) (Complexity.bits x) :=
  let ⟨c, hc, eq⟩ := uAffine_F2.1 h
  ⟨fun a i => c ⟨a, i⟩, .lam hι hc, fun a i => eq ⟨a, i⟩⟩
theorem UAffine.id (hX : Listed e fun a => Idx (X a)) : UAffine e fun a (x : X a) => x := UProj.id.uAffine hX
theorem UAffine.fixed [∀ a, Coded (Y a)] {c : ∀ a, Y a} (hX : Listed e fun a => Idx (X a)) (hY : PBits e Y)
    (hc : PTime e c) : UAffine e fun a (_ : X a) => c a := (UProj.fixed hY hc).uAffine hX

theorem UAffine.zero [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] (hX : Listed e fun a => Idx (X a)) :
    UAffine e fun a (_ : X a) => (0 : Y a) :=
  ⟨fun _ _ => 0, by ptime, fun _ _ _ => by simp [bit_zero]⟩
/-- For an affine map on a cube with polynomial-time evaluation, interpolate from its values at zero and at
the unit vectors. -/
theorem UAffine.of_eval [∀ a, Finite (ι a)] {f : ∀ a, (ι a → F2) → Y a} (h : ∀ a, IsAffine (f a)) (hι : Listed e ι)
    (ev : PTime (ext e fun a => (ι a → F2) × Idx (Y a)) fun p => bit p.2.2 (f p.1 p.2.1)) : UAffine e f := by
  classical
  let value (a : α) (p : (ι a → F2) × Idx (Y a)) : F2 := Bits.bit p.2 (f a p.1)
  have hvalue : PTime (ext e fun a => (ι a → F2) × Idx (Y a)) fun p => value p.1 p.2 := ev
  refine ⟨fun a j o => o.elim (value a (0, j)) fun i => value a (Pi.single i.1 1, j) + value a (0, j),
    by ptime, fun a x j => ?_⟩
  obtain ⟨c, r, eq⟩ := (isAffine_iff (f := fun x => Bits.bit j (f a x))).1 fun _ => h a j
  have bit_eq (i : Idx (ι a → F2)) (y : ι a → F2) : Bits.bit i y = y i.1 := rfl
  have single (i k : Idx (ι a → F2)) : (Pi.single i.1 1 : ι a → F2) k.1 = if k = i then 1 else 0 := by
    rw [Pi.single_apply]
    exact if_congr ⟨fun h => Sigma.ext h .rfl, congrArg _⟩ rfl rfl
  simp [value, affForm_eq, bits, eq, bit_eq, single, add_comm c, add_assoc, CharTwo.add_self_eq_zero]
/-- A single output bit is evaluated in polynomial time. -/
theorem UAffine.ptime [∀ a, Coded (X a)] (h : UAffine e f) (hX : PBits e X) {x : ∀ a, X a} {j : ∀ a, Idx (Y a)}
    (hx : PTime e x) (hj : PTime e j) : PTime e fun a => bit (j a) (f a (x a)) := by
  obtain ⟨c, hc, eq⟩ := h
  have row := PTime.subst (f := c) hc hj
  exact (row.affForm (.bits hX row.listed.of_option hx)).congr fun a => eq ..
@[ptime] theorem UAffine.fst {f : ∀ a, X a → Y a × Z a} (h : UAffine e f) : UAffine e fun a x => (f a x).1 :=
  Described.fst h
@[ptime] theorem UAffine.snd {f : ∀ a, X a → Y a × Z a} (h : UAffine e f) : UAffine e fun a x => (f a x).2 :=
  Described.snd h
@[ptime] theorem UAffine.prodMk {g : ∀ a, X a → Z a} (hf : UAffine e f) (hg : UAffine e g) :
    UAffine e fun a x => (f a x, g a x) := Described.prodMk hf hg
@[ptime] theorem UAffine.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → X a → Y a}
    {g : ∀ a, ¬c a → X a → Y a} (hc : PDec e c) (hf : UAffine (sub e c) fun p => f p.1 p.2)
    (hg : UAffine (sub e fun a => ¬c a) fun p => g p.1 p.2) :
    UAffine e fun a x => if h : c a then f a h x else g a h x := Described.dite hc hf hg
@[ptime] theorem UAffine.ite {c : α → Prop} [∀ a, Decidable (c a)] {g : ∀ a, X a → Y a} (hc : PDec e c)
    (hf : UAffine e f) (hg : UAffine e g) : UAffine e fun a x => if c a then f a x else g a x :=
  Described.ite hc hf hg
@[ptime] theorem UAffine.bit {j : ∀ a, Idx (Y a)} (hj : PTime e j) (h : UAffine e f) :
    UAffine e fun a x => bit (j a) (f a x) := Described.bit hj h
@[ptime] theorem UAffine.bits (h : UAffine e f) : UAffine e fun a x => bits (f a x) := Described.bits h
@[ptime] theorem UAffine.optionElim {o : ∀ a, Option (ι a)} {g : ∀ a, ι a → X a → Y a} (ho : PTime e o)
    (hf : UAffine e f) (hg : UAffine (ext e ι) fun p => g p.1 p.2) :
    UAffine e fun a x => (o a).elim (f a x) fun i => g a i x := Described.optionElim ho hf hg
section
variable [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)] [∀ a i, Coded (Idx (δ a i))]
theorem UAffine.lam {f : ∀ a, X a → ∀ i, δ a i} (h : UAffine (ext e ι) fun p x => f p.1 x p.2) : UAffine e f :=
  Described.lam h
theorem UAffine.app (f : ∀ a, X a → ∀ i, δ a i) (i : ∀ a, ι a) (hf : UAffine e f) (hi : PTime e i) :
    UAffine e fun a x => f a x (i a) := Described.app hf hi
end
@[ptime] theorem UAffine.sumElim {κ : α → Type} [∀ a, Coded (κ a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
    {f : ∀ a, X a → ι a → Y a} {g : ∀ a, X a → κ a → Y a} (hf : UAffine e f) (hg : UAffine e g) :
    UAffine e fun a x => Sum.elim (f a x) (g a x) := Described.sumElim hf hg
section
variable [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)]
@[ptime] theorem UAffine.add {g : ∀ a, X a → Y a} (hf : UAffine e f) (hg : UAffine e g) :
    UAffine e fun a x => f a x + g a x := by
  obtain ⟨c, hc, eq⟩ := hf.exists_coeff
  obtain ⟨d, hd, eq'⟩ := hg.exists_coeff
  exact ⟨fun a j => c a j + d a j, .add (.pi hc.listed (.const _)) hc hd,
    fun a x j => by simp only [LinearBits.bit_add, affForm_add, eq, eq']⟩
@[ptime] theorem UAffine.sum {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → X a → Y a} (hX : Listed e fun a => Idx (X a))
    (hs : PTime e s) (h : UAffine (ext e ι) fun p => f p.1 p.2) : UAffine e fun a x => ∑ i ∈ s a, f a i x := by
  obtain ⟨c, hc, eq⟩ := h.exists_coeff
  have swapped := hc.pull (fun p : Σ p : Σ a, Idx (Y a), ι p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap
  refine ⟨fun a j => ∑ i ∈ s a, c ⟨a, i⟩ j, .sum (by ptime) hs.weaken swapped, fun a x j => ?_⟩
  simp only [bit_sum, affForm_sum, ← eq]
end
@[ptime] theorem UAffine.const_mul {c : α → F2} {f : ∀ a, X a → F2} (hc : PTime e c) (h : UAffine e f) :
    UAffine e fun a x => c a * f a x := by
  obtain ⟨d, hd, eq⟩ := uAffine_F2.1 h
  exact uAffine_F2.2 ⟨fun a => c a • d a, by ptime, fun a x => by rw [affForm_smul, eq]⟩
@[ptime] theorem UAffine.mul_const {c : α → F2} {f : ∀ a, X a → F2} (h : UAffine e f) (hc : PTime e c) :
    UAffine e fun a x => f a x * c a := (h.const_mul hc).congr fun _ _ => mul_comm ..
@[ptime] theorem UAffine.mulVec {κ : α → Type} [∀ a, Coded (κ a)] [∀ a, Fintype (ι a)] [∀ a, Finite (κ a)]
    {M : ∀ a, Matrix (κ a) (ι a) F2} {f : ∀ a, X a → ι a → F2} (hX : Listed e fun a => Idx (X a)) (hM : PTime e M)
    (h : UAffine e f) : UAffine e fun a x => (M a).mulVec (f a x) := by
  have row : PTime (ext e κ) fun p => M p.1 p.2 := .app (fun (p : Σ a, κ a) k => M p.1 k) _ hM.weaken .var
  have := PTime.univ row.listed
  exact .lam (show UAffine (ext e κ) fun p x => ∑ i, M p.1 p.2 i * f p.1 x i by ptime)
@[ptime] theorem UAffine.affForm [∀ a, Fintype (ι a)] {c : ∀ a, Option (ι a) → F2} {z : ∀ a, X a → ι a → F2}
    (hX : Listed e fun a => Idx (X a)) (hc : PTime e c) (hz : UAffine e z) :
    UAffine e fun a x => affForm (c a) (z a x) :=
  .sum hX (.univ hc.listed) (.const_mul hc.unlam (.optionElim .var (by ptime) (by ptime)))
theorem UAffine.comp {g : ∀ a, Y a → Z a} (hg : UAffine e g) (hf : UAffine e f) (hX : Listed e fun a => Idx (X a)) :
    UAffine e fun a x => g a (f a x) :=
  let ⟨_, hc, eq⟩ := hg
  Described.iff_bit.2 ((UAffine.affForm (hX.pull _ ptree_ext) hc (hf.bits.pull _ ptree_ext)).congr fun p _ =>
    eq p.1 _ p.2)
end Affine

end Complexity
