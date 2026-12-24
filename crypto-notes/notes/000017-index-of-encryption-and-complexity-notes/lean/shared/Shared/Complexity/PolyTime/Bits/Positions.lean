import Shared.Complexity.Bits.Renaming
import Shared.Complexity.PolyTime.Calculus.Strings

/-! Bit positions as coded types: listing the positions, reading bits, and computing descriptions of
output bits. -/

noncomputable section

namespace Complexity

universe u v

section Positions
variable {X Y : Type} [Bits X] [Bits Y] [Coded (Idx X)] [Coded (Idx Y)]
instance : Coded (Idx F2) := inferInstanceAs (Coded Unit)
instance : Coded (Idx Bool) := inferInstanceAs (Coded Unit)
instance : Coded (Idx Unit) := inferInstanceAs (Coded Empty)
instance : Coded (Idx (X × Y)) := inferInstanceAs (Coded (Idx X ⊕ Idx Y))
instance {ι : Type} [Finite ι] [Coded ι] {δ : ι → Type} [∀ i, Bits (δ i)] [∀ i, Coded (Idx (δ i))] :
    Coded (Idx (∀ i, δ i)) := inferInstanceAs (Coded (Σ i, Idx (δ i)))
instance {ι κ : Type} [Finite ι] [Coded ι] [Finite κ] [Coded κ] : Coded (Idx (Matrix ι κ X)) :=
  inferInstanceAs (Coded (Idx (ι → κ → X)))
end Positions

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y Z ι : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]
  [∀ a, Coded (ι a)]

/-- Reading a bit of an element takes polynomial time. -/
def PBits (e : α → Tree) (Y : α → Type) [∀ a, Coded (Y a)] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] : Prop :=
  PTime (ext e fun a => Y a × Idx (Y a)) fun p => bit p.2.2 p.2.1

/-! ## Enumeration of the positions -/
@[ptime] theorem Listed.idxProd (h : Listed e fun a => Idx (X a)) (h' : Listed e fun a => Idx (Y a)) :
    Listed e fun a => Idx (X a × Y a) := Listed.sum h h'
@[ptime] theorem Listed.idxPi [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)]
    [∀ a i, Coded (Idx (δ a i))] (h : Listed e ι) (h' : Listed (ext e ι) fun p => Idx (δ p.1 p.2)) :
    Listed e fun a => Idx (∀ i, δ a i) := Listed.sigma h h'

@[ptime] theorem PTime.len (h : Listed e fun a => Idx (X a)) : PTime e fun a => len (X a) := PTime.natCard h

/-! ## Access to bits -/
section
variable [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
theorem PBits.pull (h : PBits e Y) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PBits e' fun a => Y (φ a) :=
  PTime.pull h _ (hφ.ext_map _)
theorem PBits.const (Y : Type) [Finite Y] [Coded Y] [Bits Y] [Coded (Idx Y)] : PBits e fun _ => Y :=
  PTime.of_finite fun p : Y × Idx Y => bit p.2 p.1
@[ptime] theorem PTime.bit {j : ∀ a, Idx (Y a)} {y : ∀ a, Y a} (h : PBits e Y) (hj : PTime e j) (hy : PTime e y) :
    PTime e fun a => bit (j a) (y a) :=
  PTime.subst (f := fun a (p : Y a × Idx (Y a)) => Bits.bit p.2 p.1) h (hy.pair hj)
@[ptime] theorem PBits.prod (h : PBits e X) (h' : PBits e Y) : PBits e fun a => X a × Y a :=
  PTime.sumCases (f := fun p : Σ a, (X a × Y a) × Idx (X a × Y a) => fun j => bit (α := X p.1 × Y p.1) j p.2.1)
    PTime.var.snd (.bit (h.pull _ (ptree_ext.pull _ ptree_ext)) .var (by ptime))
    (.bit (h'.pull _ (ptree_ext.pull _ ptree_ext)) .var (by ptime))
@[ptime] theorem PBits.pi [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] [∀ a i, Bits (δ a i)]
    [∀ a i, Coded (Idx (δ a i))] (h : PBits (ext e ι) fun p => δ p.1 p.2) : PBits e fun a => ∀ i, δ a i := by
  have at_ := h.pull (e' := ext e fun a => (∀ i, δ a i) × Σ i, Idx (δ a i)) (fun p => ⟨p.1, p.2.2.1⟩)
    (ptree_ext.node PTime.var.snd.sigmaFst)
  exact PTime.bit (y := fun p => p.2.1 p.2.2.1) at_ PTime.var.snd.sigmaSnd (by ptime)
@[ptime] theorem PTime.bits {y : ∀ a, Y a} (h : PBits e Y) (hY : Listed e fun a => Idx (Y a)) (hy : PTime e y) :
    PTime e fun a => bits (y a) := by
  unfold Complexity.bits
  ptime
end

/-! ## Describing output bits -/

/-- From the position of an output bit, a description `c` of that bit is computed; `ev` interprets descriptions.
Taking wires as descriptions gives projections, taking affine forms gives affine maps. -/
def Described (e : α → Tree) {X W : α → Type} [∀ a, Coded (W a)] (ev : ∀ a, W a → X a → F2) (f : ∀ a, X a → Y a) :
    Prop :=
  ∃ c : ∀ a, Idx (Y a) → W a, PTime (ext e fun a => Idx (Y a)) (fun p => c p.1 p.2) ∧
    ∀ a x j, bit j (f a x) = ev a (c a j) x

namespace Described
variable {X W : α → Type} [∀ a, Coded (W a)] {ev : ∀ a, W a → X a → F2} {f : ∀ a, X a → Y a}

theorem congr {g : ∀ a, X a → Y a} (h : Described e ev f) (eq : ∀ a x, g a x = f a x) : Described e ev g :=
  (funext₂ eq : g = f) ▸ h
theorem pull (h : Described e ev f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Described e' (fun a => ev (φ a)) fun a => f (φ a) :=
  let ⟨c, hc, eq⟩ := h
  ⟨fun a => c (φ a), hc.pull _ (hφ.ext_map _), fun a => eq (φ a)⟩
/-- Every bit of `g` occurs among the bits of `f`. -/
theorem reindex {g : ∀ a, X a → Z a} (h : Described e ev f) {σ : ∀ a, Idx (Z a) → Idx (Y a)}
    (hσ : PTime (ext e fun a => Idx (Z a)) fun p => σ p.1 p.2) (eq : ∀ a x j, bit j (g a x) = bit (σ a j) (f a x)) :
    Described e ev g :=
  let ⟨c, hc, eq'⟩ := h
  ⟨fun a j => c a (σ a j), hc.substAlong _ ptree_ext hσ, fun a x j => (eq a x j).trans (eq' a x _)⟩
theorem iff_F2 {f : ∀ a, X a → F2} : Described e ev f ↔ ∃ c : ∀ a, W a, PTime e c ∧ ∀ a x, f a x = ev a (c a) x :=
  ⟨fun ⟨c, hc, eq⟩ => ⟨fun a => c a (), hc.pull (fun a => ⟨a, ()⟩) (PTime.const ()).ptree_ext, fun a x => eq a x ()⟩,
    fun ⟨c, hc, eq⟩ => ⟨fun a _ => c a, hc.weaken, fun a x _ => eq a x⟩⟩
/-- The output bits can be considered one by one. -/
theorem iff_bit :
    Described e ev f ↔ Described (ext e fun a => Idx (Y a)) (fun p => ev p.1) fun p x => bit p.2 (f p.1 x) :=
  Iff.trans ⟨fun ⟨c, hc, eq⟩ => ⟨fun p => c p.1 p.2, hc, fun p x => eq p.1 x p.2⟩,
    fun ⟨c, hc, eq⟩ => ⟨fun a j => c ⟨a, j⟩, hc, fun a x j => eq ⟨a, j⟩ x⟩⟩ iff_F2.symm
theorem fst {f : ∀ a, X a → Y a × Z a} (h : Described e ev f) : Described e ev fun a x => (f a x).1 :=
  h.reindex (σ := fun _ => .inl) PTime.var.inl fun _ _ _ => rfl
theorem snd {f : ∀ a, X a → Y a × Z a} (h : Described e ev f) : Described e ev fun a x => (f a x).2 :=
  h.reindex (σ := fun _ => .inr) PTime.var.inr fun _ _ _ => rfl
theorem bit {j : ∀ a, Idx (Y a)} (hj : PTime e j) (h : Described e ev f) :
    Described e ev fun a x => Bits.bit (j a) (f a x) := h.reindex (σ := fun a _ => j a) hj.weaken fun _ _ _ => rfl
theorem bits (h : Described e ev f) : Described e ev fun a x => bits (f a x) :=
  h.reindex (σ := fun _ => Sigma.fst) PTime.var.sigmaFst fun _ _ _ => rfl
theorem prodMk {g : ∀ a, X a → Z a} (hf : Described e ev f) (hg : Described e ev g) :
    Described e ev fun a x => (f a x, g a x) := by
  obtain ⟨c, hc, eq⟩ := hf
  obtain ⟨d, hd, eq'⟩ := hg
  refine ⟨fun a => Sum.elim (c a) (d a),
    PTime.var.sumElim (hc.substAlong _ (ptree_ext.pull _ ptree_ext) .var)
      (hd.substAlong _ (ptree_ext.pull _ ptree_ext) .var), ?_⟩
  rintro a x (j | j)
  exacts [eq a x j, eq' a x j]
theorem dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → X a → Y a} {g : ∀ a, ¬c a → X a → Y a}
    (hc : PDec e c) (hf : Described (sub e c) (fun p => ev p.1) fun p => f p.1 p.2)
    (hg : Described (sub e fun a => ¬c a) (fun p => ev p.1) fun p => g p.1 p.2) :
    Described e ev fun a x => if h : c a then f a h x else g a h x := by
  obtain ⟨w, hw, eq⟩ := hf
  obtain ⟨w', hw', eq'⟩ := hg
  refine ⟨fun a j => if h : c a then w ⟨a, h⟩ j else w' ⟨a, h⟩ j,
    .dite hc.weaken (hw.pull (fun p : {p : Σ a, Idx (Y a) // c p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self)
      (hw'.pull (fun p : {p : Σ a, Idx (Y a) // ¬c p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self), fun a x j => ?_⟩
  dsimp only
  split_ifs with h
  exacts [eq ⟨a, h⟩ x j, eq' ⟨a, h⟩ x j]
theorem ite {c : α → Prop} [∀ a, Decidable (c a)] {g : ∀ a, X a → Y a} (hc : PDec e c) (hf : Described e ev f)
    (hg : Described e ev g) : Described e ev fun a x => if c a then f a x else g a x :=
  dite hc (hf.pull _ ptree_sub) (hg.pull _ ptree_sub)
theorem optionElim {o : ∀ a, Option (ι a)} {g : ∀ a, ι a → X a → Y a} (ho : PTime e o) (hf : Described e ev f)
    (hg : Described (ext e ι) (fun p => ev p.1) fun p => g p.1 p.2) :
    Described e ev fun a x => (o a).elim (f a x) fun i => g a i x := by
  obtain ⟨c, hc, eq⟩ := hf
  obtain ⟨d, hd, eq'⟩ := hg
  refine ⟨fun a j => (o a).elim (c a j) fun i => d ⟨a, i⟩ j,
    ho.weaken.optionElim hc (hd.pull (fun p : Σ p : Σ a, Idx (Y a), ι p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap),
    fun a x j => ?_⟩
  dsimp only
  cases o a with
  | none => exact eq a x j
  | some i => exact eq' ⟨a, i⟩ x j
theorem sumCases {κ : α → Type} [∀ a, Coded (κ a)] {s : ∀ a, ι a ⊕ κ a} {f : ∀ a, ι a ⊕ κ a → X a → Y a}
    (hs : PTime e s) (hl : Described (ext e ι) (fun p => ev p.1) fun p => f p.1 (.inl p.2))
    (hr : Described (ext e κ) (fun p => ev p.1) fun p => f p.1 (.inr p.2)) : Described e ev fun a => f a (s a) := by
  obtain ⟨c, hc, eq⟩ := hl
  obtain ⟨d, hd, eq'⟩ := hr
  refine ⟨fun a j => Sum.elim (fun i => c ⟨a, i⟩ j) (fun k => d ⟨a, k⟩ j) (s a), hs.weaken.sumElim
    (hc.pull (fun p : Σ p : Σ a, Idx (Y a), ι p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap)
    (hd.pull (fun p : Σ p : Σ a, Idx (Y a), κ p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap), fun a x j => ?_⟩
  dsimp only
  cases s a with
  | inl i => exact eq ⟨a, i⟩ x j
  | inr k => exact eq' ⟨a, k⟩ x j
section
variable [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)] [∀ a i, Coded (Idx (δ a i))]
theorem lam {f : ∀ a, X a → ∀ i, δ a i} (h : Described (ext e ι) (fun p => ev p.1) fun p x => f p.1 x p.2) :
    Described e ev f :=
  let ⟨c, hc, eq⟩ := h
  ⟨fun a j => c ⟨a, j.1⟩ j.2,
    hc.pull (fun p : Σ a, Σ i, Idx (δ a i) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma,
    fun a x j => eq ⟨a, j.1⟩ x j.2⟩
theorem app {f : ∀ a, X a → ∀ i, δ a i} {i : ∀ a, ι a} (hf : Described e ev f) (hi : PTime e i) :
    Described e ev fun a x => f a x (i a) :=
  hf.reindex (σ := fun a j => ⟨i a, j⟩) (hi.weaken.sigmaMk .var) fun _ _ _ => rfl
end
theorem sumElim {κ : α → Type} [∀ a, Coded (κ a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
    {f : ∀ a, X a → ι a → Y a} {g : ∀ a, X a → κ a → Y a} (hf : Described e ev f) (hg : Described e ev g) :
    Described e ev fun a x => Sum.elim (f a x) (g a x) :=
  lam (sumCases (f := fun (p : Σ a, ι a ⊕ κ a) s x => Sum.elim (f p.1 x) (g p.1 x) s) .var
    ((hf.pull _ (ptree_ext.pull _ ptree_ext)).app .var) ((hg.pull _ (ptree_ext.pull _ ptree_ext)).app .var))
end Described

end Complexity
