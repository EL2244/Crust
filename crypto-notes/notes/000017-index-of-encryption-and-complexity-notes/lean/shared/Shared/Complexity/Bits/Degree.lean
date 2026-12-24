import Shared.Complexity.Bits.Affine

/-! The degree of a function of bits that takes values in a module over F2. -/

noncomputable section

namespace Complexity

variable {α β : Type} [Bits α] [Bits β] {M N P : Type} [AddCommGroup M] [Module F2 M] [AddCommGroup N] [Module F2 N]
  [AddCommGroup P] [Module F2 P] {d e : ℕ}

section Monomials
variable {ι κ : Type}

/-- The monomial whose support is `S`. -/
def monom (S : Finset ι) (x : ι → F2) : F2 := ∏ i ∈ S, x i

/-- The value at `x` of a monomial described by a list of at most `d` variables. -/
def monVal (T : Fin d → Option ι) (x : ι → F2) : F2 := ∏ q, (T q).elim 1 x

@[simp] theorem monVal_none (x : ι → F2) : monVal (fun _ : Fin d => none) x = 1 := by simp [monVal]

theorem monom_union [DecidableEq ι] (S T : Finset ι) (x : ι → F2) : monom (S ∪ T) x = monom S x * monom T x :=
  F2.prod_union S T x

theorem monom_biUnion {κ : Type} [DecidableEq ι] (T : Finset κ) (P : κ → Finset ι) (x : ι → F2) :
    monom (T.biUnion P) x = ∏ k ∈ T, monom (P k) x := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | insert k T hk ih => rw [Finset.biUnion_insert, monom_union, ih, Finset.prod_insert hk]

open Finset in
/-- A monomial of degree at least `|κ|` times `s` factors into `|κ|` monomials of degree `s` and a remaining one. -/
theorem exists_monom_eq_prod (κ : Type) [Fintype κ] {s : ℕ} {S : Finset ι} (h : Fintype.card κ * s ≤ #S) :
    ∃ (P : κ → Finset ι) (R : Finset ι), (∀ k, #(P k) = s) ∧ #R + Fintype.card κ * s = #S ∧
      ∀ x, monom S x = (∏ k, monom (P k) x) * monom R x := by
  classical
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := κ × Fin s) (s := S) (by simpa using h)
  have hS : univ.map e ⊆ S := fun j hj => by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hj
    exact he ⟨y, rfl⟩
  refine ⟨fun k => ({k} ×ˢ univ).map e, S \ univ.map e, fun k => by simp, ?_, fun x => ?_⟩
  · simpa using card_sdiff_add_card_eq_card hS
  · simp only [monom, ← prod_sdiff hS, prod_map, prod_product, prod_singleton, Fintype.prod_prod_type, mul_comm]

/-- The value of a monomial after its variables are renamed. -/
theorem monVal_map (S : Fin d → Option ι) (f : ι → κ) (z : κ → F2) :
    monVal (fun q => (S q).map f) z = monVal S fun i => z (f i) :=
  Finset.prod_congr rfl fun q _ => by dsimp only; cases S q <;> rfl

/-- A set with at most `d` elements can be listed as a tuple of length `d` with blanks, giving the same monomial. -/
theorem exists_monVal_eq_monom (S : Finset ι) (hS : S.card ≤ d) :
    ∃ T : Fin d → Option ι, ∀ x, monVal T x = monom S x := by
  unfold monVal monom
  induction d generalizing S with
  | zero => exact ⟨nofun, by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)]⟩
  | succ d ih =>
    induction S using Finset.cons_induction with
    | empty => exact ⟨fun _ => none, by simp⟩
    | cons a S ha =>
      obtain ⟨t, ht⟩ := ih S (by simpa using hS)
      exact ⟨Fin.cons (some a) t, fun g => by simp [Fin.prod_univ_succ, ht, Finset.prod_cons]⟩

end Monomials

/-- The submodule of functions whose degree in the bits is at most `d`, with coefficients taken in `M`. -/
def degLE (α : Type) [Bits α] (M : Type) [AddCommGroup M] [Module F2 M] (d : ℕ) : Submodule F2 (α → M) :=
  Submodule.span F2 {f | ∃ (T : Finset (Idx α)) (m : M), T.card ≤ d ∧ f = fun x => monom T (bits x) • m}

/-- The degree of `f` is at most `d`. -/
def DegLE (f : α → M) (d : ℕ) : Prop := f ∈ degLE α M d

theorem degLE_monom_smul {T : Finset (Idx α)} (hT : T.card ≤ d) (m : M) : DegLE (fun x => monom T (bits x) • m) d :=
  Submodule.subset_span ⟨T, m, hT, rfl⟩

/-- Induction principle: every function of degree at most `d` is a sum of terms, each of degree at most `d`. -/
@[elab_as_elim] theorem DegLE.induction {motive : (f : α → M) → DegLE f d → Prop}
    (monomial : ∀ T m hT, motive (fun x => monom T (bits x) • m) (degLE_monom_smul hT m))
    (zero : motive 0 (Submodule.zero_mem _))
    (add : ∀ f g hf hg, motive f hf → motive g hg → motive (f + g) (Submodule.add_mem _ hf hg))
    {f : α → M} (h : DegLE f d) : motive f h := by
  induction h using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨T, m, hT, rfl⟩ := hf
    exact monomial T m hT
  | zero => exact zero
  | add _ _ _ _ hf hg => exact add _ _ _ _ hf hg
  | smul c _ _ hf =>
    rcases F2.eq_zero_or_one c with rfl | rfl
    · simpa only [zero_smul] using zero
    · simpa only [one_smul] using hf

theorem degLE_iff {f : α → M} :
    DegLE f d ↔ ∃ c : Finset (Idx α) → M, (∀ T, d < T.card → c T = 0) ∧ ∀ x, f x = ∑ T, monom T (bits x) • c T := by
  classical
  constructor
  · intro h
    induction h using DegLE.induction with
    | monomial T m hT =>
      refine ⟨Pi.single T m, fun U hU => Pi.single_eq_of_ne (by rintro rfl; omega) _, fun x => ?_⟩
      simp [Pi.single_apply]
    | zero => exact ⟨0, by simp, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨c, hc, ec⟩ := hf
      obtain ⟨c', hc', ec'⟩ := hg
      exact ⟨c + c', fun T hT => by simp [hc T hT, hc' T hT], fun x => by simp [ec, ec', Finset.sum_add_distrib]⟩
  · rintro ⟨c, hc, e⟩
    have hf : f = ∑ T, fun x => monom T (bits x) • c T := by
      funext x
      simp [e]
    refine hf ▸ Submodule.sum_mem _ fun T _ => ?_
    by_cases hT : T.card ≤ d
    · exact degLE_monom_smul hT _
    · simp only [hc T (not_le.1 hT), smul_zero]
      exact Submodule.zero_mem _

theorem DegLE.mono {f : α → M} (h : DegLE f d) (hde : d ≤ e) : DegLE f e :=
  Submodule.span_mono (by rintro _ ⟨T, m, hT, e⟩; exact ⟨T, m, hT.trans hde, e⟩) h

theorem DegLE.congr {f g : α → M} (h : DegLE f d) (e : ∀ x, g x = f x) : DegLE g d := funext e ▸ h
theorem DegLE.const (m : M) : DegLE (fun _ : α => m) d :=
  (degLE_monom_smul (T := ∅) d.zero_le m).congr fun x => by simp [monom, bits]

theorem DegLE.bit (i : Idx α) : DegLE (fun x : α => bit i x) 1 :=
  (degLE_monom_smul (T := {i}) le_rfl (1 : F2)).congr fun x => by simp [monom, bits]

theorem DegLE.add {f g : α → M} (hf : DegLE f d) (hg : DegLE g d) : DegLE (fun x => f x + g x) d :=
  Submodule.add_mem _ hf hg

theorem DegLE.sum {ι : Type} (T : Finset ι) {f : ι → α → M} (h : ∀ i ∈ T, DegLE (f i) d) :
    DegLE (fun x => ∑ i ∈ T, f i x) d :=
  DegLE.congr (Submodule.sum_mem _ h) fun x => (Finset.sum_apply x T f).symm

theorem DegLE.linearMap (L : M →ₗ[F2] N) {f : α → M} (h : DegLE f d) : DegLE (fun x => L (f x)) d := by
  induction h using DegLE.induction with
  | monomial T m hT => exact (degLE_monom_smul hT (L m)).congr fun x => L.map_smul _ _
  | zero => exact (DegLE.const 0).congr fun x => L.map_zero
  | add f g _ _ hf hg => exact (hf.add hg).congr fun x => L.map_add _ _

/-- A degree bound for a function with values in linear maps also holds for its evaluation at a fixed vector. -/
theorem DegLE.apply_linearMap {l : α → M →ₗ[F2] N} (hl : DegLE l d) (v : M) : DegLE (fun u => l u v) d :=
  hl.linearMap (LinearMap.applyₗ v)

theorem degLE_one_iff {f : α → F2} : DegLE f 1 ↔ IsAffine f := by
  constructor
  · intro h
    induction h using DegLE.induction with
    | monomial T m hT =>
      rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 hT).imp Finset.card_eq_zero.1 Finset.card_eq_one.1 with rfl | ⟨i, rfl⟩
      · simpa [monom, bits] using IsAffine.const m
      · simpa [monom, bits] using (IsProj.id.bit i).isAffine.mul_const m
    | zero => exact IsAffine.const 0
    | add f g _ _ hf hg => exact hf.add hg
  · intro h
    obtain ⟨c, a, e⟩ := isAffine_iff.1 h
    exact ((DegLE.const c).add (DegLE.sum _ fun i _ => (DegLE.bit i).linearMap (LinearMap.lsmul F2 F2 (a i)))).congr e

theorem DegLE.bilin (B : M →ₗ[F2] N →ₗ[F2] P) {f : α → M} {g : α → N} (hf : DegLE f d) (hg : DegLE g e) :
    DegLE (fun x => B (f x) (g x)) (d + e) := by
  classical
  induction hf using DegLE.induction with
  | monomial S m hS =>
    induction hg using DegLE.induction with
    | monomial T n hT =>
      refine (degLE_monom_smul ((Finset.card_union_le S T).trans (add_le_add hS hT)) (B m n)).congr fun x => ?_
      simp [monom_union, smul_smul, mul_comm]
    | zero => exact (DegLE.const 0).congr fun x => by simp
    | add g g' _ _ hg hg' => exact (hg.add hg').congr fun x => by simp
  | zero => exact (DegLE.const 0).congr fun x => by simp
  | add f f' _ _ hf hf' => exact (hf.add hf').congr fun x => by simp

theorem DegLE.smul {f : α → F2} {g : α → M} (hf : DegLE f d) (hg : DegLE g e) :
    DegLE (fun x => f x • g x) (d + e) := DegLE.bilin (LinearMap.lsmul F2 M) hf hg
theorem DegLE.mul {R : Type} [Ring R] [Algebra F2 R] {f g : α → R} (hf : DegLE f d) (hg : DegLE g e) :
    DegLE (fun x => f x * g x) (d + e) := DegLE.bilin (LinearMap.mul F2 R) hf hg
theorem DegLE.prod {R : Type} [CommRing R] [Algebra F2 R] {ι : Type} (T : Finset ι) {f : ι → α → R} {d : ι → ℕ}
    (h : ∀ i ∈ T, DegLE (f i) (d i)) : DegLE (fun x => ∏ i ∈ T, f i x) (∑ i ∈ T, d i) := by
  induction T using Finset.cons_induction with
  | empty => exact DegLE.const 1
  | cons a T ha ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self _ _)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

open MvPolynomial in
/-- A function has degree at most `d` exactly if it is a polynomial in the bits of total degree at most `d`. -/
theorem degLE_iff_exists_mvPolynomial {f : α → F2} :
    DegLE f d ↔ ∃ p : MvPolynomial (Idx α) F2, p.totalDegree ≤ d ∧ ∀ x, f x = eval (bits x) p := by
  constructor
  · intro h
    induction h using DegLE.induction with
    | monomial T m hT =>
      refine ⟨m • ∏ i ∈ T, X i, ?_, fun x => by simp [monom, mul_comm]⟩
      exact (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (by simpa using hT))
    | zero => exact ⟨0, by simp, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, hp, ep⟩ := hf
      obtain ⟨q, hq, eq⟩ := hg
      exact ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), fun x => by simp [ep, eq]⟩
  · rintro ⟨p, hp, e⟩
    have power (i : Idx α) (k : ℕ) : DegLE (fun x => bits x i ^ k) k := by
      simpa [bits] using DegLE.prod (Finset.range k) fun _ _ => DegLE.bit i
    refine (DegLE.sum p.support fun s hs => ?_).congr fun x => (e x).trans (eval_eq _ p)
    exact ((DegLE.const (d := 0) _).mul (DegLE.prod s.support fun i _ => power i (s i))).mono
      ((zero_add _).trans_le ((le_totalDegree hs).trans hp))

/-- A determinant has degree at most the sum of the degrees of its columns. -/
theorem degLE_det {R ι : Type} [CommRing R] [Algebra F2 R] [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    {A : α → Matrix ι ι R} (hA : ∀ i j, DegLE (fun u => A u i j) (d j)) :
    DegLE (fun u => (A u).det) (∑ j, d j) :=
  (DegLE.sum Finset.univ fun (σ : Equiv.Perm ι) _ => (DegLE.prod Finset.univ fun j _ => hA (σ j) j).linearMap
    (LinearMap.mulLeft F2 ((Equiv.Perm.sign σ : ℤ) : R))).congr fun u => Matrix.det_apply' (A u)

theorem degLE_pi {ι : Type} [Finite ι] {f : α → ι → M} : DegLE f d ↔ ∀ i, DegLE (fun x => f x i) d := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h i => h.linearMap (LinearMap.proj i), fun h => ?_⟩
  exact (DegLE.sum Finset.univ fun i _ => (h i).linearMap (LinearMap.single F2 (fun _ => M) i)).congr
    fun x => (Finset.univ_sum_single (f x)).symm

/-- Under substitution the degree bounds multiply. -/
theorem DegLE.comp {g : β → M} {f : α → β} (hg : DegLE g d) (hf : ∀ j, DegLE (fun x => Bits.bit j (f x)) e) :
    DegLE (fun x => g (f x)) (d * e) := by
  induction hg using DegLE.induction with
  | monomial T m hT =>
    refine ((DegLE.prod T fun j _ => hf j).smul (DegLE.const (d := 0) m)).mono ?_
    simpa using Nat.mul_le_mul_right e hT
  | zero => exact DegLE.const 0
  | add g g' _ _ hg hg' => exact hg.add hg'

theorem DegLE.comp_affine {g : β → M} {f : α → β} (hg : DegLE g d) (hf : IsAffine f) :
    DegLE (fun x => g (f x)) d := by
  simpa using hg.comp fun j => degLE_one_iff.2 fun _ => hf j

/-- Choosing between two functions according to a bit adds the degree bounds. -/
theorem DegLE.select {χ : α → F2} {f : F2 → α → M} (hχ : DegLE χ d) (hf : ∀ c, DegLE (f c) e) :
    DegLE (fun x => f (χ x) x) (d + e) := by
  refine (((hf 0).mono (Nat.le_add_left e d)).add (hχ.smul ((hf 0).add (hf 1)))).congr fun x => ?_
  rcases F2.eq_zero_or_one (χ x) with h | h <;> simp only [h, zero_smul, add_zero, one_smul, add_add_cancel_left]

/-- If a bit of degree at most `d` selects one of two affine maps, each output bit has degree at most `d + 1`. -/
theorem DegLE.select_affine {χ : α → F2} {f : F2 → α → β} (hχ : DegLE χ d) (hf : ∀ c, IsAffine (f c)) (j : Idx β) :
    DegLE (fun x => Bits.bit j (f (χ x) x)) (d + 1) :=
  hχ.select (f := fun c x => Bits.bit j (f c x)) fun c => degLE_one_iff.2 fun _ => hf c j

theorem DegLE.of_faithful [Faithful α] (f : α → M) : DegLE f (len α) := by
  classical
  -- interpolate: sum, over every bit string `v`, the value at `v` multiplied by the indicator of `v`
  have ind (v : Idx α → F2) : DegLE (fun x : α => ∏ i, (bits x i + v i + 1)) (len α) := by
    simpa [card_idx, bits] using DegLE.prod Finset.univ fun i _ =>
      ((DegLE.bit i).add (DegLE.const (v i))).add (DegLE.const 1)
  refine (DegLE.sum Finset.univ fun v _ =>
    (ind v).smul (DegLE.const (d := 0) (Function.extend bits f 0 v))).congr fun x => ?_
  simp [F2.prod_add_add_one, Faithful.inj.extend_apply]

/-- If the degree of a function is smaller than the number of input bits, its sum over all inputs vanishes. -/
theorem DegLE.sum_eq_zero [AddCommGroup α] [LinearBits α] [Fintype α] {f : α → M} (h : DegLE f d) (hd : d < len α) :
    ∑ x, f x = 0 := by
  classical
  induction h using DegLE.induction with
  | monomial T m hT =>
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := Finset.univ)
      (by rw [Finset.card_univ, card_idx]; omega)
    -- summing over all bit strings gives a product with one factor per position; position `i` gives `1 + 1`
    have e : ∑ x : α, monom T (bits x) = ∏ j, ∑ c : F2, if j ∈ T then c else 1 := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Fintype.sum_equiv (bitsEquiv α).toEquiv _ _ fun x => ?_
      rw [Finset.prod_ite_mem, Finset.univ_inter]
      rfl
    rw [← Finset.sum_smul, e, Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
    simp only [hi, ite_false]
    decide
  | zero => simp
  | add f g _ _ hf hg => simp [Finset.sum_add_distrib, hf, hg]

/-! ## Functions defined on a cube -/

section Cube
variable {ι : Type}

theorem DegLE.apply [Finite ι] (i : ι) : DegLE (fun x : ι → F2 => x i) 1 := degLE_one_iff.2 (IsAffine.apply i)

theorem degLE_linearMap [Finite ι] (L : (ι → F2) →ₗ[F2] M) : DegLE L 1 :=
  ((degLE_pi (f := fun x : ι → F2 => x)).2 DegLE.apply).linearMap L

theorem degLE_monom [Finite ι] {S : Finset ι} (h : S.card ≤ d) : DegLE (monom S) d :=
  (DegLE.prod S fun i _ => DegLE.apply i).mono (by simpa using h)

theorem degLE_monVal [Finite ι] (T : Fin d → Option ι) : DegLE (monVal T) d :=
  (DegLE.prod Finset.univ fun q _ => degLE_one_iff.2 ((IsAffine.const 1).elim (T q) IsAffine.id)).mono (by simp)

variable [Fintype ι]

/-- By interpolation, the number of variables bounds the degree. -/
theorem DegLE.of_card_le (h : Fintype.card ι ≤ d) (f : (ι → F2) → M) : DegLE f d :=
  (DegLE.of_faithful f).mono (by simpa using h)

/-- A function of degree at most `d` has monomial coefficients that vanish on sets of more than `d` variables. -/
theorem DegLE.exists_coeff {f : (ι → F2) → F2} (h : DegLE f d) :
    ∃ c : Finset ι → F2, (∀ S, d < S.card → c S = 0) ∧ ∀ x, f x = ∑ S, c S * monom S x := by
  obtain ⟨c, high, eq⟩ := degLE_iff.1 h
  let φ : ι ≃ Idx (ι → F2) := (Equiv.sigmaPUnit ι).symm
  refine ⟨fun S => c (φ.finsetCongr S), fun S hS => high _ (by simpa using hS), fun x => ?_⟩
  rw [eq, ← φ.finsetCongr.sum_comp]
  exact Finset.sum_congr rfl fun S _ => (mul_comm _ _).trans (congrArg (_ * ·) (Finset.prod_map ..))

/-- Any function on a cube can be written as a sum of monomials. -/
theorem exists_eq_sum_monom (f : (ι → F2) → F2) : ∃ c : Finset ι → F2, ∀ x, f x = ∑ S, c S * monom S x :=
  (DegLE.of_card_le le_rfl f).exists_coeff.imp fun _ h => h.2

variable [DecidableEq ι]

/-- Expansion as a sum indexed by tuples of letters, where the letter none stands for the constant 1. -/
theorem DegLE.exists_tuple {f : (ι → F2) → F2} (h : DegLE f d) :
    ∃ c : (Fin d → Option ι) → F2, ∀ x, f x = ∑ T, c T * monVal T x := by
  induction h using DegLE.induction with
  | monomial S m hS =>
    obtain ⟨t, ht⟩ := exists_monVal_eq_monom S hS
    refine ⟨Pi.single (fun q => (t q).map Sigma.fst) m, fun x => ?_⟩
    simp [Pi.single_apply, monVal_map, ← ht, mul_comm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    rfl
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, ec⟩ := hf
    obtain ⟨c', ec'⟩ := hg
    exact ⟨c + c', fun x => by simp [ec, ec', add_mul, Finset.sum_add_distrib]⟩

end Cube

/-! ## Maps of degree at most two -/

section Quadratic
variable {γ : Type} [Bits γ]

/-- Each bit of the output is a function of degree at most two. -/
def IsQuadratic (f : α → β) : Prop := ∀ j, DegLE (fun x => bit j (f x)) 2

theorem IsAffine.isQuadratic {f : α → β} (h : IsAffine f) : IsQuadratic f :=
  fun j => (degLE_one_iff.2 fun _ => h j).mono one_le_two

theorem IsQuadratic.comp_affine {g : β → γ} {f : α → β} (hg : IsQuadratic g) (hf : IsAffine f) :
    IsQuadratic fun x => g (f x) := fun j => (hg j).comp_affine hf

theorem IsQuadratic.prodMk {f : α → β} {g : α → γ} (hf : IsQuadratic f) (hg : IsQuadratic g) :
    IsQuadratic fun x => (f x, g x) := by
  rintro (j | j)
  exacts [hf j, hg j]

theorem IsQuadratic.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, IsQuadratic fun x => f x i) : IsQuadratic fun x i => f x i := fun p => h p.1 p.2

variable [AddCommGroup β] [LinearBits β]

theorem IsQuadratic.add {f g : α → β} (hf : IsQuadratic f) (hg : IsQuadratic g) : IsQuadratic fun x => f x + g x :=
  fun j => ((hf j).add (hg j)).congr fun _ => LinearBits.bit_add _ _ _

theorem IsQuadratic.smul [Module F2 β] {c : α → F2} {f : α → β} (hc : IsAffine c) (hf : IsAffine f) :
    IsQuadratic fun x => c x • f x :=
  fun j => ((degLE_one_iff.2 hc).mul (degLE_one_iff.2 fun _ => hf j)).congr fun _ => bit_smul _ _ _

theorem IsQuadratic.sum_smul [Module F2 β] {ι : Type} [Fintype ι] {c : α → ι → F2} {f : ι → α → β} (hc : IsAffine c)
    (hf : ∀ i, IsAffine (f i)) : IsQuadratic fun x => ∑ i, c x i • f i x := fun j =>
  (DegLE.sum _ fun i _ => IsQuadratic.smul ((IsAffine.apply i).comp hc) (hf i) j).congr fun _ => bit_sum ..

end Quadratic

end Complexity
