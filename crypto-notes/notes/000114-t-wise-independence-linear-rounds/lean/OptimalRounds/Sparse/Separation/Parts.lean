import OptimalRounds.Sparse.FewWords
import OptimalRounds.Sparse.LightCones.Basic
import OptimalRounds.Sparse.Separation.EfronStein
import OptimalRounds.Sparse.Trails.MarkovCipher

/-!
# Parts with disjoint light cones gain entropy separately

These are Steps 2 and 3 of Lemma 13.6. Sets of output words with disjoint light cones are computed from disjoint words
of the input and of the keys. So the factors by which `h` rounds shrink a function of each set multiply. For a set of at
most eight words, that factor is bounded by the linear potentials of its masks.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence ColumnGraph
open scoped RealInnerProductSpace

variable {Pos : Type} [Fintype Pos] {m a b t h : ℕ} {H : ColumnGraph Pos m a} {R : Perm (State Pos b)}
  {A B : Finset Pos} {c c' : ℝ}

/-- The output words in `A` depend only on the words of the input and of the keys in the light cones of `A`. -/
theorem Columnwise.local (hR : Columnwise H R) {keys keys' : Fin (h + 1) → State Pos b} {x x' : State Pos b}
    (same_keys : ∀ l : Fin (h + 1), ∀ i ∈ H.lightCone (h - l) A, keys l i = keys' l i)
    (same_input : ∀ i ∈ H.lightCone h A, x i = x' i) :
    ∀ i ∈ A, keyAlternating (fun _ => R) h keys x i = keyAlternating (fun _ => R) h keys' x' i := by
  induction h generalizing A with
  | zero => exact fun i hi => congrArg₂ (· + ·) (same_input i hi) (same_keys 0 i hi)
  | succ h ih =>
    have earlier := ih (A := H.lightCone 1 A) (keys := Fin.init keys) (keys' := Fin.init keys')
      (fun l i hi => same_keys l.castSucc i (by
        rwa [← lightCone_add, show 1 + (h - l) = h + 1 - l.castSucc by have := l.2; simp; omega] at hi))
      fun i hi => same_input i (by rwa [← lightCone_add, add_comm] at hi)
    exact fun i hi => congrArg₂ (· + ·)
      ((hR (H.output i) _ _).1 (fun j hj => earlier j (mem_lightCone_succ.2 ⟨i, hi, hj.symm⟩)) i rfl)
      (same_keys (Fin.last _) i (by simpa using hi))

variable [DecidableEq Pos]

/-- Entry `l` takes the words in `C l` from `x`, and the others from `y`. -/
def splice {ι : Type} (C : ι → Finset Pos) (x y : ι → State Pos b) : ι → State Pos b :=
  fun l => (C l).piecewise (x l) (y l)

theorem ex_splice {ι : Type} [Finite ι] (C : ι → Finset Pos) (φ : (ι → State Pos b) → ℝ) :
    (unif _).ex φ = (unif _).ex fun x => (unif _).ex fun y => φ (splice C x y) := by
  have swap : Involutive fun p : (ι → State Pos b) × (ι → State Pos b) => (splice C p.1 p.2, splice C p.2 p.1) :=
    fun p => by refine Prod.ext ?_ ?_ <;> funext l i <;> by_cases hi : i ∈ C l <;> simp [splice, hi]
  simpa only [ex_unif_pair, Law.ex_const] using (ex_unif_comp (law_bijective swap.bijective) fun p => φ p.1).symm

/-- `u` depends only on the words in `A`, and has mean zero in each of them. -/
structure IsComponent (A : Finset Pos) (u : Tuple Pos b t → ℝ) : Prop where
  depends : ∀ x y, (∀ j, ∀ i ∈ A, x j i = y j i) → u x = u y
  mean : ∀ i ∈ A, ∀ x, ∑ w, u (x + atPosition i w) = 0

/-- The mean of a function of the outputs of `h` rounds, as a function of the inputs. -/
def pullback (R : Perm (State Pos b)) (h : ℕ) (u : Tuple Pos b t → ℝ) (x : Tuple Pos b t) : ℝ :=
  (unif (Fin (h + 1) → State Pos b)).ex fun keys => u fun j => keyAlternating (fun _ => R) h keys (x j)

/-- Pulling back through `h` rounds multiplies the squared length of a component on `A` by at most `c`. -/
def Contracts (R : Perm (State Pos b)) (h t : ℕ) (A : Finset Pos) (c : ℝ) : Prop :=
  ∀ u : Tuple Pos b t → ℝ, IsComponent A u → (unif _).ex (pullback R h u · ^ 2) ≤ c * (unif _).ex (u · ^ 2)

theorem contracts_one : Contracts R h t A 1 := fun u _ => by
  refine (Law.ex_mono _ fun x => Law.ex_sq_le _ _).trans ?_
  rw [Law.ex_comm, one_mul]
  exact Law.ex_le_const _ fun keys =>
    (ex_unif_equiv (.piCongrRight fun _ : Fin t => keyAlternating (fun _ => R) h keys) (u · ^ 2)).le

/-- **The factors multiply.** -/
theorem Contracts.union (hA : Contracts R h t A c) (hB : Contracts R h t B c') (hc : 0 ≤ c) (hR : Columnwise H R)
    (apart : Disjoint (H.lightCone h A) (H.lightCone h B)) : Contracts R h t (A ∪ B) (c * c') := fun u hu => by
  have outside {l : ℕ} (le : l ≤ h) {i} (hi : i ∈ H.lightCone l B) : i ∉ H.lightCone l A :=
    disjoint_right.1 (disjoint_lightCone_of_le le apart) hi
  -- Regard `u` as a function of two tuples, one for `A` and one for `B`. It is a component in each.
  let two (y z : Tuple Pos b t) : ℝ := u (splice (fun _ => A) y z)
  have left (x') : IsComponent A fun y => pullback R h (two y) x' := by
    refine ⟨fun y y' same => Law.ex_congr _ fun _ => congrArg u ?_, fun i hi y => ?_⟩
    · funext j i
      by_cases hi : i ∈ A <;> simp [splice, hi, same]
    · have shift (w z) : two (y + atPosition i w) z = u (splice (fun _ => A) y z + atPosition i w) := congrArg u <| by
        funext j l
        by_cases hl : l = i <;> simp [splice, piecewise, atPosition, hl, hi]
      simp only [pullback, ← Law.ex_sum, shift, hu.mean i (mem_union_left _ hi), Law.ex_const]
  have right (y) : IsComponent B (two y) := by
    refine ⟨fun z z' same => hu.depends _ _ fun j i hi => ?_, fun i hi z => ?_⟩
    · by_cases inA : i ∈ A
      · simp [splice, inA]
      · simp [splice, inA, same j i ((mem_union.1 hi).resolve_left inA)]
    · have notA : i ∉ A := outside (Nat.zero_le h) hi
      refine Eq.trans (sum_congr rfl fun w _ => congrArg u ?_)
        (hu.mean i (mem_union_right _ hi) (splice (fun _ => A) y z))
      funext j l
      by_cases hl : l = i <;> simp [splice, piecewise, atPosition, hl, notA]
  -- The two tuples are encrypted with independent keys.
  have factor (x x') : pullback R h u (splice (fun _ => H.lightCone h A) x x') =
      pullback R h (fun y => pullback R h (two y) x') x := by
    rw [pullback, ex_splice fun l : Fin (h + 1) => H.lightCone (h - l) A]
    refine Law.ex_congr _ fun keys => Law.ex_congr _ fun keys' => hu.depends _ _ fun j i hi => ?_
    by_cases inA : i ∈ A
    · exact Eq.trans (hR.local (fun _ _ hi => ite_eq_left hi) (fun _ hi => ite_eq_left hi) i inA) (ite_eq_left inA).symm
    · exact Eq.trans (hR.local (fun _ _ hi => ite_eq_right (outside (Nat.sub_le _ _) hi))
        (fun _ hi => ite_eq_right (outside le_rfl hi)) i ((mem_union.1 hi).resolve_left inA)) (ite_eq_right inA).symm
  calc (unif _).ex (pullback R h u · ^ 2)
    _ = (unif _).ex fun x' => (unif _).ex fun x => pullback R h (fun y => pullback R h (two y) x') x ^ 2 := by
      rw [ex_splice fun _ : Fin t => H.lightCone h A, Law.ex_comm]
      simp only [factor]
    _ ≤ c * (unif _).ex fun y => (unif _).ex fun x' => pullback R h (two y) x' ^ 2 :=
      (Law.ex_mono _ fun x' => hA _ (left x')).trans_eq (by rw [Law.ex_const_mul, Law.ex_comm])
    _ ≤ c * (unif _).ex fun y => c' * (unif _).ex fun z => two y z ^ 2 :=
      mul_le_mul_of_nonneg_left (Law.ex_mono _ fun y => hB _ (right y)) hc
    _ = c * c' * (unif _).ex (u · ^ 2) := by rw [Law.ex_const_mul, mul_assoc, ex_splice (fun _ => A) (u · ^ 2)]

/-! ## A small part -/

/-- One more uniform key at the start changes nothing. -/
theorem ex_iterated_key_add {V : Type} [Fintype V] [AddCommGroup V] (R : Perm V) (r : ℕ) (φ : (V → V) → ℝ) :
    ((iterated R r).ex fun e => (unif V).ex fun v => φ fun x => e (x + v)) = (iterated R r).ex φ := by
  induction r generalizing φ with
  | zero =>
    simp only [ex_iterated_zero, add_assoc]
    exact (Law.ex_congr _ fun u => ex_unif_comp (law_add_right u) fun v => φ (· + v)).trans (Law.ex_const _ _)
  | succ r ih =>
    simp only [ex_iterated_succ]
    exact (Law.ex_congr _ fun e => Law.ex_comm _ _ _).trans (ih fun e => (unif V).ex fun u => φ fun x => R (e x) + u)

/-- A bound on the potentials of an output mask survives when any map is put in front of the cipher. -/
theorem elp_comp_le {β : State Pos b} (small : ∀ α, elp (iterated R h) α β ≤ c) (front : Perm (State Pos b))
    (α : State Pos b) : elp ((iterated R h).map fun e x => e (front x)) α β ≤ c :=
  calc elp ((iterated R h).map fun e x => e (front x)) α β
    _ = ∑ γ, potentialMatrix front α γ * elp (iterated R h) γ β := by
      simp only [elp, ← Law.ex_const_mul]
      rw [Law.ex_map, ← ex_iterated_key_add, ← Law.ex_sum]
      refine Law.ex_congr _ fun e => ?_
      simp only [fun v => correlation_comp front α β fun x => e (x + v), correlation_key_add, ← mul_assoc,
        ex_sum_character_sq, mul_pow, potentialMatrix_apply]
    _ ≤ ∑ γ, potentialMatrix front α γ * c := sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (small γ) (sq_nonneg _)
    _ = c := by
      rw [← sum_mul, sum_row_of_mem_doublyStochastic (potentialMatrix_mem_doublyStochastic front), one_mul]

/-- The squared length compares two independent keys: decrypt with one, and encrypt with the other. -/
theorem contracts_of_elp {y : ℝ} {d : ℕ} (hy : 0 ≤ y) (nonempty : A.Nonempty) (few : #A ≤ d)
    (small : ∀ α, ∀ β ∈ masksOn b A, elp (iterated R h) α β ≤ y ^ 2) :
    Contracts R h t A (((2 ^ b) ^ d) ^ 2 * y) := fun u hu => by
  have ignores : Ignores Aᶜ (.toLp 2 u) := fun x x' same => hu.depends x x' fun j i hi => same j i (by simpa using hi)
  have mean : ∑ x, u x = 0 := by
    obtain ⟨i, hi⟩ := nonempty
    have shift (w) : ∑ x, u (x + atPosition i w) = ∑ x, u x := Equiv.sum_comp (.addRight _) u
    have total := sum_eq_zero (s := univ) fun x _ => hu.mean i hi x
    rw [sum_comm] at total
    simpa [shift] using total
  have two_keys (e e' : Perm (State Pos b)) :
      ((unif (Tuple Pos b t)).ex fun x => (u fun j => e' (x j)) * u fun j => e (x j)) ≤
        totalCorrelation (fun x => e' (e⁻¹ x)) A A * (unif _).ex (u · ^ 2) := by
    have bound := inner_tuples_le ignores ignores (e' * e⁻¹)
    rw [OrthRep.mul_apply, OrthRep.inner_map_right, inner_eq_sum, EuclideanSpace.real_norm_sq_eq, compl_compl,
      add_self_div_two, mean, zero_mul, zero_div, zero_add] at bound
    rw [ex_unif, ex_unif, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)
  have square (x) : pullback R h u x ^ 2 = (unif _).ex fun keys => (unif _).ex fun keys' =>
      (u fun j => keyAlternating (fun _ => R) h keys' (x j)) * u fun j => keyAlternating (fun _ => R) h keys (x j) := by
    simp only [pullback, sq, Law.ex_mul_const, Law.ex_const_mul]
  simp only [square]
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun keys => ?_
  rw [Law.ex_comm]
  refine (Law.ex_mono _ fun keys' => two_keys _ _).trans ?_
  rw [Law.ex_mul_const]
  exact mul_le_mul_of_nonneg_right (ex_totalCorrelation_le
    (fun α β hβ => elp_comp_le (small · β hβ) (keyAlternating (fun _ => R) h keys)⁻¹ α) hy few few)
    (Law.ex_nonneg _ _ fun _ => sq_nonneg _)

/-! ## Many small parts -/

theorem contracts_of_parts (hR : Columnwise H R) (hc : 0 ≤ c)
    (each : ∀ part : Finset Pos, part.Nonempty → #part ≤ 8 → Contracts R h t part c) {parts : Finset (Finset Pos)}
    (small : ∀ part ∈ parts, H.IsSmallPart h A part)
    (apart : Set.Pairwise (parts : Set (Finset Pos)) Disjoint) : Contracts R h t A (c ^ #parts) := by
  induction parts using Finset.induction_on generalizing A with
  | empty => exact pow_zero c ▸ contracts_one
  | insert first others new ih =>
    have hfirst := small first (mem_insert_self _ _)
    rw [card_insert_of_notMem new, pow_succ', ← union_sdiff_of_subset hfirst.subset]
    refine (each first hfirst.nonempty hfirst.card_le).union (ih (fun part mem => ?_)
      (apart.mono (coe_subset.2 (subset_insert _ _)))) hc hR hfirst.disjoint
    have hpart := small part (mem_insert_of_mem mem)
    exact ⟨subset_sdiff.2 ⟨hpart.subset, apart (mem_insert_of_mem mem) (mem_insert_self _ _) fun e => new (e ▸ mem)⟩,
      hpart.nonempty, hpart.card_le,
      hpart.disjoint.mono_right (lightCone_mono (sdiff_subset_sdiff sdiff_subset Subset.rfl))⟩

theorem cipherOp_inv_apply (f : TupleSpace (State Pos b) t) (x : Tuple Pos b t) :
    cipherOp t R⁻¹ h f x = pullback R h (fun y => f y) x := by
  rw [← inner_pointMass x, ← inner_cipherOp, inner_eq_sum]
  simp only [← sends_iterated, sends_eq_mass]
  exact (Law.ex_eq_sum_mass _ fun y => f y).symm

/-- If the backward light cones split `A`, then the inverse cipher shrinks the component on `A` by a factor for each
word. -/
theorem norm_component_le_of_splits {y θ : ℝ} (hR : Columnwise H R) (splits : H.Splits h A) (hy : 0 ≤ y)
    (light : ∀ α β, β ≠ 0 → hammingNorm β ≤ 8 → elp (iterated R h) α β ≤ y ^ 2) (θ_nonneg : 0 ≤ θ) (θ_le : θ ≤ 1)
    (small : ((2 ^ b) ^ 8) ^ 2 * y ≤ θ ^ 16) (f : TupleSpace (State Pos b) t) :
    ‖cipherOp t R⁻¹ h (component A f)‖ ≤ θ ^ #A * ‖f‖ := by
  obtain ⟨parts, many, small_parts, apart⟩ := splits
  have each (part : Finset Pos) (nonempty : part.Nonempty) (few : #part ≤ 8) :
      Contracts R h t part (((2 ^ b) ^ 8) ^ 2 * y) :=
    contracts_of_elp hy nonempty few fun α β hβ => light α β (ne_of_mem_erase hβ) <| le_trans
      (card_le_card fun i hi => not_not.1 (mt (mem_statesOn.1 (mem_of_mem_erase hβ) i) (mem_filter.1 hi).2)) few
  have bound := contracts_of_parts hR (by positivity) each small_parts apart (fun x => component A f x)
    ⟨fun x x' same => ignores_component f A x x' fun j i hi => same j i (by simpa using hi),
      fun i hi x => sum_component_eq_zero f hi x⟩
  simp only [← cipherOp_inv_apply, ex_unif, ← EuclideanSpace.real_norm_sq_eq] at bound
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right card_tuple_pos] at bound
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (bound.trans ?_)
  rw [mul_pow (θ ^ #A)]
  refine mul_le_mul ((pow_le_pow_left₀ (by positivity) small _).trans ?_) ((isProjection_component A).sq_norm_le f)
    (sq_nonneg _) (sq_nonneg _)
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one θ_nonneg θ_le (by omega)

end OptimalRounds.Sparse
