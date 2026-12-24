import ConcreteGap.Extraction.Code.Collisions

/-!
# Checking a large code

If all linear forms are coordinates, the leading terms are monomials, and it is enough that they are different. The check
writes a set of coordinates as the digits of a number. It uses recursors, which the kernel runs fastest.
-/

noncomputable section
namespace ConcreteGap.BaseCode
open Complexity Finset Code

/-- The forms at the leaves of a tree. -/
def formsOf (T : AndTree) : ℕ := T.rec (Nat.pow 2) fun _ _ => Nat.lor

/-- The leaves of a tree are different coordinates. -/
def readsOnce (r : ℕ) (T : AndTree) : Bool :=
  T.rec (·.blt r) fun left right okLeft okRight => ((formsOf left).land (formsOf right)).beq 0 && (okLeft && okRight)

/-- Puts the leading terms of the wires of a subtree in front of a list, given the coordinates outside the subtree. -/
def leadsOfTree (T : AndTree) : (outside : ℕ) → List ℕ → List ℕ :=
  T.rec (fun _ _ rest => rest) fun l r leadsLeft leadsRight outside rest =>
    let left := (formsOf l).lor outside
    let right := (formsOf r).lor outside
    right :: left :: leadsLeft right (leadsRight left rest)

/-- The numbers have different remainders modulo `m`, and none of these is a digit of `seen`. -/
def differModulo (m : ℕ) (l : List ℕ) : (seen : ℕ) → Bool :=
  l.rec (fun _ => true) fun n _ next seen =>
    let more := seen.lor (Nat.shiftLeft 1 (n.mod m))
    (more.beq seen).rec (next more) false

/-- If `c` then `yes` else `no`. A loop that continues through this definition keeps the kernel's stack shallow. -/
def branch (c yes no : Bool) : Bool := c.rec no yes

/-- Sorts numbers into two piles by the property `p`, and applies a test to both piles. -/
def bothPiles (test : List ℕ → Bool) (p : ℕ → Bool) (l : List ℕ) : (yes no : List ℕ) → Bool :=
  l.rec (fun yes no => test yes && test no) fun n _ next yes no => branch (p n) (next (n :: yes) no) (next yes (n :: no))

/-- The numbers are different. The test splits them into `2 ^ k` piles by a hash, and looks for a modulus that
separates each pile. -/
def distinct : (k : ℕ) → List ℕ → Bool
  | 0, l => (List.range 50).any fun i => differModulo (2 * i + 20011) l 0
  | k + 1, l => bothPiles (distinct k) (fun n => ((n.mul 0x9e3779b97f4a7c15).land (2 ^ (63 - k))).beq 0) l [] []

/-- The leading terms are different monomials, of degree at most `r - e`. -/
def distinctMonomials (K : BaseCode) (e : ℕ) : Bool :=
  K.sums.isEmpty && e.ble K.r && K.formulas.all (fun T => readsOnce K.r T && (T.ands + e).ble K.r) &&
    distinct 8 (K.formulas.foldr (leadsOfTree · 0) [0])

theorem nodup_of_differModulo {m seen : ℕ} {l : List ℕ} (h : differModulo m l seen = true) :
    l.Nodup ∧ ∀ n ∈ l, seen.testBit (n % m) = false := by
  induction l generalizing seen with
  | nil => simp
  | cons n l ih =>
    change ((seen ||| 1 <<< (n % m)).beq seen).rec (differModulo m l (seen ||| 1 <<< (n % m))) false = true at h
    cases new : (seen ||| 1 <<< (n % m)).beq seen <;> rw [new] at h
    swap
    · cases h
    obtain ⟨nodup, unseen⟩ := ih h
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_false_iff] at unseen new
    refine ⟨List.nodup_cons.2 ⟨fun mem => by simpa using (unseen n mem).2, nodup⟩,
      List.forall_mem_cons.2 ⟨Bool.eq_false_iff.2 fun bit => ?_, fun n mem => (unseen n mem).1⟩⟩
    exact Nat.ne_of_beq_eq_false new (Nat.eq_of_testBit_eq fun i => by grind)

theorem bothPiles_eq (test : List ℕ → Bool) (p : ℕ → Bool) (l yes no : List ℕ) :
    bothPiles test p l yes no = (test ((l.filter p).reverse ++ yes) && test ((l.filter (!p ·)).reverse ++ no)) := by
  induction l generalizing yes no with
  | nil => rfl
  | cons n l ih =>
    change branch (p n) (bothPiles test p l (n :: yes) no) (bothPiles test p l yes (n :: no)) = _
    rw [ih, ih, List.filter_cons, List.filter_cons]
    cases p n <;> simp [branch]

theorem nodup_of_distinct {k : ℕ} {l : List ℕ} (h : distinct k l = true) : l.Nodup := by
  induction k generalizing l with
  | zero =>
    obtain ⟨_, -, differ⟩ := List.any_eq_true.1 h
    exact (nodup_of_differModulo differ).1
  | succ k ih =>
    rw [distinct, bothPiles_eq, Bool.and_eq_true, List.append_nil, List.append_nil] at h
    refine (List.filter_append_perm _ l).nodup_iff.1 (List.nodup_append.2
      ⟨List.nodup_reverse.1 (ih h.1), List.nodup_reverse.1 (ih h.2), fun a ha b hb same => ?_⟩)
    have := (List.mem_filter.1 hb).2
    rw [← same, (List.mem_filter.1 ha).2] at this
    cases this

variable (K : BaseCode)

/-- The coordinates that a number stands for. -/
def coordinates (m : ℕ) : Finset (Fin K.r) := {i | m.testBit i}

/-- The leaves `c` are the coordinates `m`, each taken once. -/
structure IsMonomial (c : List Leaf) (m : ℕ) : Prop where
  small : m < 2 ^ K.r
  product_eq : product K.form 0 c = monomial (K.coordinates m)
  card_eq : #(K.coordinates m) = c.length

variable {K}

theorem isMonomial_nil : K.IsMonomial [] 0 := by constructor <;> simp [Code.product, coordinates, monomial_empty]

theorem IsMonomial.append {c c' : List Leaf} {m m' : ℕ} (h : K.IsMonomial c m) (h' : K.IsMonomial c' m')
    (disjoint : m &&& m' = 0) : K.IsMonomial (c ++ c') (m ||| m') := by
  have union : K.coordinates (m ||| m') = K.coordinates m ∪ K.coordinates m' := by ext; simp [coordinates]
  refine ⟨Nat.or_lt_two_pow h.small h'.small, by rw [product_append, h.product_eq, h'.product_eq, monomial_mul, union], ?_⟩
  rw [union, card_union_of_disjoint, h.card_eq, h'.card_eq, List.length_append]
  exact disjoint_left.2 fun i => by simpa [coordinates] using congrArg (·.testBit i) disjoint

theorem readsOnce_and {r : ℕ} {left right : AndTree} (h : readsOnce r (.and left right) = true) :
    formsOf left &&& formsOf right = 0 ∧ readsOnce r left = true ∧ readsOnce r right = true := by
  change ((formsOf left &&& formsOf right).beq 0 && (readsOnce r left && readsOnce r right)) = true at h
  simpa only [Bool.and_eq_true, Nat.beq_eq] using h

theorem isMonomial_leaves (noSums : K.sums = []) {T : AndTree} (once : readsOnce K.r T = true) (own base : ℕ) :
    K.IsMonomial (leaves T own base) (formsOf T) := by
  induction T generalizing own base with
  | leaf a =>
    have lt : a < K.r := Nat.blt_eq.mp once
    have single : K.coordinates (formsOf (.leaf a)) = {⟨a, lt⟩} := by
      ext i
      simp [coordinates, show formsOf (.leaf a) = 2 ^ a from rfl, Nat.testBit_two_pow, Fin.ext_iff, eq_comm (a := a)]
    refine ⟨Nat.pow_lt_pow_right Nat.one_lt_two lt, funext fun z => ?_, by rw [single]; rfl⟩
    simp [single, leaves, Code.product, form, forms, noSums, withSums, lt, pad_of_lt z lt, monomial]
  | and l r hl hr =>
    obtain ⟨disjoint, left, right⟩ := readsOnce_and once
    exact (hl left _ _).append (hr right _ _) disjoint

theorem forall₂_leadsOfTree (noSums : K.sums = []) {T : AndTree} (once : readsOnce K.r T = true) {base m : ℕ}
    {outside : List Leaf} (h : K.IsMonomial outside m) (apart : formsOf T &&& m = 0) {wires : List Wire} {leads : List ℕ}
    (rest : wires.Forall₂ (K.IsMonomial ·.outside) leads) :
    (wiresOfTree T base outside ++ wires).Forall₂ (K.IsMonomial ·.outside) (leadsOfTree T m leads) := by
  induction T generalizing base m outside wires leads with
  | leaf a => exact rest
  | and l r hl hr =>
    obtain ⟨disjoint, onceLeft, onceRight⟩ := readsOnce_and once
    change (formsOf l ||| formsOf r) &&& m = 0 at apart
    rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at apart
    have left := (isMonomial_leaves noSums onceLeft base (base + 2)).append h apart.1
    have right := (isMonomial_leaves noSums onceRight (base + 1) (base + 2 + 2 * l.ands)).append h apart.2
    simp only [wiresOfTree, List.cons_append, List.append_assoc]
    refine .cons right (.cons left (hl onceLeft right ?_ (hr onceRight left ?_ rest))) <;>
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
    exacts [⟨disjoint, apart.1⟩, ⟨(Nat.and_comm _ _).trans disjoint, apart.2⟩]

theorem level_le {T : AndTree} {base : ℕ} {outside : List Leaf} {w : Wire} (mem : w ∈ wiresOfTree T base outside) :
    w.level ≤ T.ands + outside.length := by
  induction T generalizing base outside with
  | leaf a => cases mem
  | and l r hl hr =>
    simp only [wiresOfTree, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | rfl | mem | mem <;> [skip; skip; apply (hl mem).trans; apply (hr mem).trans] <;>
      simp only [Wire.level, List.length_append, length_leaves, AndTree.ands] <;> omega

/-- Different monomials are independent. -/
theorem graded_of_nodup {leads : List ℕ} (monomials : K.wires.Forall₂ (K.IsMonomial ·.outside) leads) (nodup : leads.Nodup) :
    K.Graded [] := fun d => independent_iff.2 fun c relation w mem => by
  obtain ⟨length, each⟩ := List.forall₂_iff_get.1 monomials
  obtain ⟨hw, rfl, -⟩ := mem_filter.1 mem
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hw)
  have own := each i i.2 (length ▸ i.2)
  have zero := coefficient_eq_zero (below_mono own.card_eq.ge relation)
  rwa [map_sum, sum_eq_single_of_mem _ mem fun w' mem' ne => ?_, map_smul, lead, own.product_eq, coefficient_monomial,
    ite_eq_left rfl, smul_eq_mul, mul_one] at zero
  obtain ⟨j, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 (mem_filter.1 mem').1)
  have other := each j j.2 (length ▸ j.2)
  rw [map_smul, lead, other.product_eq, coefficient_monomial, ite_eq_right fun same => ne (congrArg _ (Fin.ext ?_)), smul_zero]
  refine Fin.val_eq_of_eq (n := leads.length) (i := ⟨j, length ▸ j.2⟩) (j := ⟨i, length ▸ i.2⟩) <|
    nodup.get_inj_iff.1 <| Nat.eq_of_testBit_eq fun k => ?_
  rcases lt_or_ge k K.r with low | high
  · simpa [coordinates] using Finset.ext_iff.1 same.symm ⟨k, low⟩
  · have := Nat.pow_le_pow_right Nat.two_pos high
    rw [Nat.testBit_lt_two_pow (own.small.trans_le this), Nat.testBit_lt_two_pow (other.small.trans_le this)]

/-- **A code with different monomials is good, and loses nothing.** -/
theorem isGood_of_distinctMonomials {e : ℕ} (h : K.distinctMonomials e = true) : K.IsGood e 0 := by
  simp only [distinctMonomials, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨noSums, le⟩, formulas⟩, different⟩ := h
  have sums (ts : List AndTree) (fine : ∀ T ∈ ts, readsOnce K.r T = true ∧ T.ands + e ≤ K.r) (base : ℕ) :
      (∀ w ∈ wiresOfSum ts base, w.level + e ≤ K.r) ∧
        (wiresOfSum ts base).Forall₂ (K.IsMonomial ·.outside) (ts.foldr (leadsOfTree · 0) [0]) := by
    induction ts generalizing base with
    | nil => exact ⟨by simpa [wiresOfSum, Wire.level] using le, .cons isMonomial_nil .nil⟩
    | cons T ts ih =>
      obtain ⟨⟨once, short⟩, fine⟩ := List.forall_mem_cons.1 fine
      exact ⟨List.forall_mem_append.2 ⟨fun w mem => (Nat.add_le_add_right (level_le mem) e).trans short, (ih fine _).1⟩,
        forall₂_leadsOfTree noSums once isMonomial_nil (Nat.and_zero _) (ih fine _).2⟩
  obtain ⟨low, monomials⟩ := sums K.formulas formulas 0
  refine ⟨word_sub_mem fun w mem => by have := low w mem; omega, Law.ex_le_const _ fun x => ?_⟩
  rw [Rat.cast_zero, Real.rpow_zero, multiplicity, Nat.cast_le_one]
  refine card_le_one.2 fun a ha b hb => (graded_of_nodup monomials (nodup_of_distinct different)).injective ?_
  simp only [mem_filter] at ha hb
  exact ha.2.trans hb.2.symm

end ConcreteGap.BaseCode
