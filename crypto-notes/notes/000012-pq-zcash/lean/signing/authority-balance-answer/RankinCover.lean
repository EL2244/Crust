import Mathlib
/-! The two counts of Lemma 2 in a finite-dimensional inner product space. -/
open Finset Module
namespace TagBindingCount
section cover
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- points of the B-ball pairwise farther than √2 B: at most dim+1. -/
theorem rankin {ι : Type*} (S : Finset ι) (x : ι → E) (B : ℝ) (hx : ∀ i ∈ S, ‖x i‖ ≤ B)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Real.sqrt 2 * B < ‖x i - x j‖) :
    S.card ≤ finrank ℝ E + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have hB : 0 ≤ B := (norm_nonneg _).trans (hx v hv)
  have neg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (x i) (x j) < 0 := by
    intro i hi j hj hij
    have h := far i hi j hj hij
    have h2 : (Real.sqrt 2 * B) ^ 2 < ‖x i - x j‖ ^ 2 :=
      pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sub_sq_real] at h2
    have a := pow_le_pow_left₀ (norm_nonneg _) (hx i hi) 2
    have b := pow_le_pow_left₀ (norm_nonneg _) (hx j hj) 2
    linarith
  have li : LinearIndependent ℝ (fun i : S.erase v => x i) := by
    refine LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero (innerₗ E) ?_
      (-(innerₗ E (x v))) _ ?_ ?_
    · intro y hy
      simpa using real_inner_self_pos.mpr hy
    · intro i
      have := neg v hv i (mem_of_mem_erase i.2) (ne_of_mem_erase i.2).symm
      simpa using this
    · intro i j hij
      exact (neg i (mem_of_mem_erase i.2) j (mem_of_mem_erase j.2)
        (fun h => hij (Subtype.ext h))).le
  have := li.fintype_card_le_finrank
  rw [Fintype.card_coe, card_erase_of_mem hv] at this
  omega

/-- points of the B-ball whose differences of norm at most √2 B lie in Lb: at most (dim+1)·#Lb. -/
theorem cover (S Lb : Finset E) (B : ℝ) (hx : ∀ x ∈ S, ‖x‖ ≤ B)
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ Real.sqrt 2 * B → x - y ∈ Lb) :
    S.card ≤ (finrank ℝ E + 1) * Lb.card := by
  classical
  obtain ⟨T, hT, hmax⟩ := exists_max_image
    (S.powerset.filter fun T => ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Real.sqrt 2 * B < ‖i - j‖) card
    ⟨∅, by simp⟩
  obtain ⟨hTS, far⟩ := mem_filter.mp hT
  rw [mem_powerset] at hTS
  have hr := rankin T id B (fun i hi => hx i (hTS hi)) far
  have near : ∀ s ∈ S, ∃ t ∈ T, ‖s - t‖ ≤ Real.sqrt 2 * B := by
    intro s hs
    by_contra h
    push Not at h
    have hB : 0 ≤ B := (norm_nonneg _).trans (hx s hs)
    have hsT : s ∉ T := fun hh => by
      have := h s hh
      rw [sub_self, norm_zero] at this
      have : 0 ≤ Real.sqrt 2 * B := by positivity
      linarith
    have := hmax (insert s T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs hTS), ?_⟩)
    · rw [card_insert_of_notMem hsT] at this; omega
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
      · exact absurd rfl hij
      · exact h j hj'
      · rw [norm_sub_rev]; exact h i hi'
      · exact far i hi' j hj' hij
  calc S.card ≤ (T.biUnion fun t => Lb.image (· + t)).card := by
        refine card_le_card fun s hs => ?_
        obtain ⟨t, ht, hn⟩ := near s hs
        exact mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨s - t, hL s hs t (hTS ht) hn, by simp⟩⟩
    _ ≤ T.card * Lb.card := card_biUnion_le_card_mul _ _ _ fun t _ => card_image_le
    _ ≤ _ := Nat.mul_le_mul_right _ hr
end cover

/-- The key rows: a submodule Z of integral vectors in a normed space E, a linear map A to K^ι, an arbitrary published key t,
a finite challenge set Cs, a norm bound B, and a finite set U of units with φ u ≠ 0 that preserve Cs and the norm. -/
structure Setup (R K F E ι : Type*) [CommRing R] [CommRing K] [Algebra R K] [Field F]
    [NormedAddCommGroup E] [Module R E] where
  φ : R →+* F
  Z : Submodule R E
  A : E →ₗ[R] (ι → K)
  t : ι → K
  Cs : Finset R
  B : ℝ
  U : Finset R
  inj : Function.Injective (algebraMap R K)
  Uφ : ∀ u ∈ U, φ u ≠ 0
  unit_mul_mem_Cs : ∀ u ∈ U, ∀ c ∈ Cs, u * c ∈ Cs
  Un : ∀ u ∈ U, ∀ y : E, ‖u • y‖ = ‖y‖

variable {R K F E ι : Type*} [CommRing R] [IsDomain R] [CommRing K] [Algebra R K] [Field F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Module R E]
  (P : Setup R K F E ι)

/-- an opening (c, y, I) of the key rows -/
def Opening (c : R) (y : E) (I : ι → R) : Prop :=
  c ∈ P.Cs ∧ P.φ c ≠ 0 ∧ y ∈ P.Z ∧ ‖y‖ ≤ P.B ∧ ∀ l, c • P.t l = P.A y l - algebraMap R K (I l)
/-- the lattice L, with its integer part I -/
def InL (y : E) (I : ι → R) : Prop := y ∈ P.Z ∧ ∀ l, P.A y l = algebraMap R K (I l)

omit [IsDomain R] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem diff {c y I y' I'} (h : Opening P c y I) (h' : Opening P c y' I') :
    InL P (y - y') (I - I') := by
  refine ⟨P.Z.sub_mem h.2.2.1 h'.2.2.1, fun l => ?_⟩
  have a := h.2.2.2.2 l; have b := h'.2.2.2.2 l
  simp only [map_sub, Pi.sub_apply]
  linear_combination b - a

omit [IsDomain R] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- the pair (c, y) of an opening determines its integer part I -/
theorem opening_determines_int {c y I I'} (h : Opening P c y I) (h' : Opening P c y I') : I = I' := by
  funext l
  apply P.inj
  have a := h.2.2.2.2 l; have b := h'.2.2.2.2 l
  linear_combination a - b

omit [IsDomain R] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unit {c y I u} (hu : u ∈ P.U) (h : Opening P c y I) :
    Opening P (u * c) (u • y) (fun l => u * I l) := by
  obtain ⟨a, b, d, e, f⟩ := h
  refine ⟨P.unit_mul_mem_Cs u hu c a, by rw [map_mul]; exact mul_ne_zero (P.Uφ u hu) b, P.Z.smul_mem u d,
    by rw [P.Un u hu]; exact e, fun l => ?_⟩
  rw [mul_smul, f l, map_smul, Pi.smul_apply, map_mul, smul_sub, Algebra.smul_def u (algebraMap R K _)]

omit [IsDomain R] in
theorem open_count (Lb : Finset E) (O : Finset (R × E)) (Q : R → (ι → R) → Prop)
    (hO : ∀ o ∈ O, ∃ I, Opening P o.1 o.2 I ∧ Q o.1 I)
    (hL : ∀ c y I I', Q c I → Q c I' → InL P y (I - I') → ‖y‖ ≤ Real.sqrt 2 * P.B → y ∈ Lb) :
    O.card ≤ (finrank ℝ E + 1) * Lb.card * P.Cs.card := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
    (fun o ho => let ⟨_, h, _⟩ := hO o ho; h.1) _ ?_
  intro c _
  rw [← card_image_of_injOn (f := Prod.snd)]
  · refine cover _ Lb P.B ?_ ?_
    · intro x hx
      obtain ⟨o, ho, rfl⟩ := mem_image.mp hx
      obtain ⟨I, h, -⟩ := hO o (mem_filter.mp ho).1
      exact h.2.2.2.1
    · intro x hx x' hx' hn
      obtain ⟨o, ho, rfl⟩ := mem_image.mp hx
      obtain ⟨o', ho', rfl⟩ := mem_image.mp hx'
      obtain ⟨h1, e1⟩ := mem_filter.mp ho
      obtain ⟨h2, e2⟩ := mem_filter.mp ho'
      obtain ⟨I, h, q⟩ := hO o h1
      obtain ⟨I', h', q'⟩ := hO o' h2
      rw [e1] at h q; rw [e2] at h' q'
      exact hL c _ I I' q q' (diff P h h') hn
  · intro o ho o' ho' e
    exact Prod.ext ((mem_filter.mp ho).2.trans (mem_filter.mp ho').2.symm) e

/-- general form: each opening spoils at most n points, unit multiples spoil the same points. -/
theorem spoil {X : Type*} (bad : Finset X) (Sp : R → (ι → R) → X → Prop) (n : ℕ) (Lb : Finset E)
    (hL : ∀ y I, InL P y I → ‖y‖ ≤ Real.sqrt 2 * P.B → y ∈ Lb)
    (hbad : ∀ x ∈ bad, ∃ c y I, Opening P c y I ∧ Sp c I x)
    (hU : ∀ u ∈ P.U, ∀ c I x, Sp c I x → Sp (u * c) (fun l => u * I l) x)
    (hn : ∀ c I (S : Finset X), (∀ x ∈ S, Sp c I x) → S.card ≤ n) :
    bad.card * P.U.card ≤ n * ((finrank ℝ E + 1) * Lb.card * P.Cs.card) := by
  classical
  choose! c y I hO hS using hbad
  rw [← card_product]
  let f : X × R → R × E := fun p => (p.2 * c p.1, p.2 • y p.1)
  refine (card_le_mul_card_image (f := f) _ n ?_).trans (Nat.mul_le_mul_left _ ?_)
  · intro o ho
    obtain ⟨p0, hp0, rfl⟩ := mem_image.mp ho
    obtain ⟨a0, b0⟩ := mem_product.mp hp0
    rw [← card_image_of_injOn (f := Prod.fst)]
    · refine hn (p0.2 * c p0.1) (fun l => p0.2 * I p0.1 l) _ fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨hp1, e⟩ := mem_filter.mp hp
      obtain ⟨a, b⟩ := mem_product.mp hp1
      have e1 : p.2 * c p.1 = p0.2 * c p0.1 := congrArg Prod.fst e
      have e2 : p.2 • y p.1 = p0.2 • y p0.1 := congrArg Prod.snd e
      have o1 := unit P b (hO _ a)
      have s1 := hU _ b _ _ _ (hS _ a)
      rw [e1, e2] at o1
      rw [e1, opening_determines_int P o1 (unit P b0 (hO _ a0))] at s1
      exact s1
    · intro p hp p' hp' e
      obtain ⟨hp1, e1⟩ := mem_filter.mp hp
      have e2 : p.2 * c p.1 = p'.2 * c p'.1 := congrArg Prod.fst (e1.trans (mem_filter.mp hp').2.symm)
      have c0 : c p.1 ≠ 0 := fun h => (hO _ (mem_product.mp hp1).1).2.1 (by rw [h, map_zero])
      rw [← e] at e2
      exact Prod.ext e (mul_right_cancel₀ c0 e2)
  · refine open_count P Lb _ (fun _ _ => True) ?_ fun _ y I I' _ _ h => hL y _ h
    intro o ho
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ho
    obtain ⟨a, b⟩ := mem_product.mp hp
    exact ⟨_, unit P b (hO _ a), trivial⟩

variable {τ : Type*} (r0 : ι) (r : τ → ι) (o v : F) (w : τ → F)
/-- m' c I = -φ(I r0) + φ(c)·o, the value read off row r0 -/
def m' (c : R) (I : ι → R) : F := -P.φ (I r0) + P.φ c * o
def Meets (c : R) (I : ι → R) (x : τ → F) : Prop :=
  ∀ l, -P.φ (I (r l)) + x l * m' P r0 o c I = P.φ c * (w l + x l * v)
def Bad (x : τ → F) : Prop :=
  ∃ c y I, Opening P c y I ∧ Meets P r0 r o v w c I x ∧ m' P r0 o c I - P.φ c * v ≠ 0

omit [IsDomain R] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- an opening with m' ≠ φ(c)·v meets the tags for exactly one x -/
theorem one_x (c I) (h : m' P r0 o c I - P.φ c * v ≠ 0) (x : τ → F) :
    Meets P r0 r o v w c I x ↔
      x = fun l => (P.φ c * w l - -P.φ (I (r l))) / (m' P r0 o c I - P.φ c * v) := by
  rw [funext_iff]
  refine forall_congr' fun l => ?_
  rw [eq_div_iff h]; constructor <;> intro e <;> linear_combination e

open Classical in
/-- integer form: #bad·#U ≤ (dim+1)·#Lb·#Cs, where Lb holds the lattice points of norm at most √2·B. -/
theorem bad_challenge_count [Fintype F] [Fintype τ] (Lb : Finset E)
    (hL : ∀ y I, InL P y I → ‖y‖ ≤ Real.sqrt 2 * P.B → y ∈ Lb) :
    #{x | Bad P r0 r o v w x} * P.U.card ≤ (finrank ℝ E + 1) * Lb.card * P.Cs.card := by
  have := spoil P {x | Bad P r0 r o v w x}
    (fun c I x => Meets P r0 r o v w c I x ∧ m' P r0 o c I - P.φ c * v ≠ 0) 1 Lb hL
    (fun x hx => (mem_filter.mp hx).2) ?_ ?_
  · simpa using this
  · rintro u hu c I x ⟨a, b⟩
    refine ⟨fun l => ?_, fun h => mul_ne_zero (P.Uφ u hu) b ?_⟩
    · have := a l
      simp only [m', map_mul] at *
      linear_combination P.φ u * this
    · simp only [m', map_mul] at *
      linear_combination h
  · intro c I S h
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [(one_x P r0 r o v w c I (h a ha).2 a).mp (h a ha).1,
      (one_x P r0 r o v w c I (h b hb).2 b).mp (h b hb).1]

open Classical in
/-- probability form: Pr_x[bad] ≤ (#Cs/#U)·(dim+1)·#Lb / |F|^#τ. -/
theorem bad_challenge_density [Fintype F] [Fintype τ] (hU : P.U.Nonempty) (Lb : Finset E)
    (hL : ∀ y I, InL P y I → ‖y‖ ≤ Real.sqrt 2 * P.B → y ∈ Lb) :
    (#{x | Bad P r0 r o v w x} : ℝ) / Fintype.card (τ → F) ≤
      ((P.Cs.card : ℝ) / P.U.card * (finrank ℝ E + 1)) * Lb.card
        / (Fintype.card F : ℝ) ^ Fintype.card τ := by
  have h := bad_challenge_count P r0 r o v w Lb hL
  have u : (0 : ℝ) < P.U.card := by exact_mod_cast hU.card_pos
  rw [Fintype.card_fun, Nat.cast_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ u]
  have : ((#{x | Bad P r0 r o v w x} * P.U.card : ℕ) : ℝ) ≤
    (((finrank ℝ E + 1) * Lb.card * P.Cs.card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- the x-free list of opening_count_bound -/
def Listed (c : R) (I : ι → R) : Prop :=
  -P.φ (I r0) = P.φ c * (v - o) ∧ ∀ l, -P.φ (I (r l)) = P.φ c * w l

omit [IsDomain R] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem opening_count_listed (x) (hx : ¬ Bad P r0 r o v w x) (c y I) (h : Opening P c y I) :
    Meets P r0 r o v w c I x ↔ Listed P r0 r o v w c I := by
  constructor
  · intro m
    have d : m' P r0 o c I - P.φ c * v = 0 := by
      by_contra d; exact hx ⟨c, y, I, h, m, d⟩
    refine ⟨by simp only [m'] at d; linear_combination d, fun l => ?_⟩
    linear_combination m l - x l * d
  · rintro ⟨a, b⟩ l
    simp only [m']
    linear_combination b l + x l * a

omit [IsDomain R] in
/-- opening_count_bound: if no nonzero lattice point of norm at most √2·B has tag rows vanishing under φ, and x is not bad, then any family S of tag-meeting
openings, pairwise inequivalent under U, has #S·#U ≤ (dim+1)·#Cs. -/
theorem opening_count_bound [NoZeroDivisors R] (x) (hx : ¬ Bad P r0 r o v w x)
    (lam : ∀ y I, InL P y I → P.φ (I r0) = 0 → (∀ l, P.φ (I (r l)) = 0) →
      ‖y‖ ≤ Real.sqrt 2 * P.B → y = 0)
    (S : Finset (R × E)) (hS : ∀ s ∈ S, ∃ I, Opening P s.1 s.2 I ∧ Meets P r0 r o v w s.1 I x)
    (ineq : ∀ s ∈ S, ∀ s' ∈ S, ∀ u ∈ P.U, ∀ u' ∈ P.U,
      u * s.1 = u' * s'.1 → u • s.2 = u' • s'.2 → s = s') :
    S.card * P.U.card ≤ (finrank ℝ E + 1) * P.Cs.card := by
  classical
  rw [← card_product, ← card_image_of_injOn (f := fun p : (R × E) × R => (p.2 * p.1.1, p.2 • p.1.2))]
  · have := open_count P {0} ((S ×ˢ P.U).image fun p : (R × E) × R => (p.2 * p.1.1, p.2 • p.1.2))
      (Listed P r0 r o v w) ?_ ?_
    · simpa using this
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      obtain ⟨a, b⟩ := mem_product.mp hp
      obtain ⟨I, h, m⟩ := hS _ a
      obtain ⟨k0, k⟩ := (opening_count_listed P r0 r o v w x hx _ _ I h).mp m
      refine ⟨_, unit P b h, ?_, fun l => ?_⟩
      · simp only [map_mul]; linear_combination P.φ p.2 * k0
      · simp only [map_mul]; linear_combination P.φ p.2 * k l
    · intro c y I I' q q' h hn
      refine mem_singleton.mpr (lam y _ h ?_ (fun l => ?_) hn)
      · simp only [Pi.sub_apply, map_sub]; linear_combination q'.1 - q.1
      · simp only [Pi.sub_apply, map_sub]; linear_combination q'.2 l - q.2 l
  · intro p hp p' hp' e
    obtain ⟨a, b⟩ := mem_product.mp (mem_coe.mp hp)
    obtain ⟨a', b'⟩ := mem_product.mp (mem_coe.mp hp')
    have e1 : p.2 * p.1.1 = p'.2 * p'.1.1 := congrArg Prod.fst e
    have e2 := ineq _ a _ a' _ b _ b' e1 (congrArg Prod.snd e)
    obtain ⟨I, h, -⟩ := hS _ a
    have c0 : p.1.1 ≠ 0 := fun z => h.2.1 (by rw [z, map_zero])
    rw [← e2, ← sub_eq_zero, ← sub_mul] at e1
    exact Prod.ext e2 (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right c0))

/-- non-vacuity: d=1, U={±1}, two rows reading one real coordinate; a bad x exists. -/
noncomputable def toy : Setup ℤ ℝ ℚ ℝ (Fin 2) where
  φ := Int.castRingHom ℚ
  Z := ⊤
  A := LinearMap.pi fun _ => LinearMap.id
  t := fun _ => 0
  Cs := {1, -1}
  B := 1
  U := {1, -1}
  inj := fun a b h => by simpa using h
  Uφ := by simp
  unit_mul_mem_Cs := by simp
  Un := by simp
example : Bad toy 0 (fun _ : Unit => 1) 0 0 (fun _ => 0) (fun _ => -1) :=
  ⟨1, 1, fun _ => 1, by simp [Opening, toy], by simp [Meets, m', toy], by simp [m', toy]⟩
end TagBindingCount
#print axioms TagBindingCount.cover
#print axioms TagBindingCount.one_x
#print axioms TagBindingCount.bad_challenge_count
#print axioms TagBindingCount.bad_challenge_density
#print axioms TagBindingCount.opening_count_listed
#print axioms TagBindingCount.opening_count_bound
