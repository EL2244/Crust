import Mathlib
import NewtonPin
import ListBounds
import ListRecovery
/-! Theorem 4 for one commit cell and one challenge, its value for the Reed–Solomon tree of 191 calls,
and the size of the certified lists from both sides. -/
open Polynomial Finset Classical NewtonChainPin AgreementListBound
set_option linter.unusedSectionVars false
namespace TreeAndPin

/-- Uniform probability on a finite type. -/
noncomputable def pr {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card α

lemma pr_none {α : Type} [Fintype α] {p : α → Prop} (h : ∀ a, ¬ p a) : pr p = 0 := by
  rw [pr, filter_eq_empty_iff.2 fun a _ => h a]; simp

lemma pr_le {α : Type} [Fintype α] {p : α → Prop} (T : Finset α) (h : ∀ a, p a → a ∈ T) :
    pr p ≤ #T / Fintype.card α :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun a ha => h a (mem_filter.1 ha).2))
    (by positivity)

lemma pr_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (p : α × β → Prop)
    (bad : α → Prop) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ a, ¬ bad a → pr (fun b => p (a, b)) ≤ ε) :
    pr p ≤ pr bad + ε := by
  have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have e : ((univ.filter p).card : ℝ) = ∑ a, ((univ.filter fun b => p (a, b)).card : ℝ) := by
    simp only [card_filter]; push_cast; rw [Fintype.sum_prod_type]
  have b : ∀ a, ((univ.filter fun b => p (a, b)).card : ℝ)
      ≤ ((if bad a then 1 else 0) + ε) * Fintype.card β := fun a => by
    split_ifs with hb'
    · have : ((univ.filter fun b => p (a, b)).card : ℝ) ≤ Fintype.card β := by
        exact_mod_cast card_le_univ _
      nlinarith
    · have := h a hb'; rw [pr, div_le_iff₀ hb] at this; linarith
  rw [pr, e, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun a _ => b a).trans (le_of_eq ?_)
  rw [← sum_mul, sum_add_distrib, sum_boole, pr]
  simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- **Lemma 7(a)**, as a probability over one position in each stratum. -/
theorem strata_pass {t : ℕ} (ht : 0 < t) (n : Fin t → ℕ) (T : Finset (Σ s, Fin (n s))) (A : ℕ)
    (h : #T ≤ A) : pr (fun x : ∀ s, Fin (n s) => ∀ s, ⟨s, x s⟩ ∈ T) ≤ ((A : ℝ) / t) ^ t / ∏ s, (n s : ℝ) := by
  have c : ∑ s, #(univ.filter fun i : Fin (n s) => ⟨s, i⟩ ∈ T) = #T := by
    rw [← card_sigma]; congr 1; ext x; simp
  have := strata t ht (fun s => #(univ.filter fun i : Fin (n s) => ⟨s, i⟩ ∈ T)) n
  rw [← Nat.cast_sum, c, prod_div_distrib] at this
  refine (pr_le (Fintype.piFinset fun s => univ.filter fun i => ⟨s, i⟩ ∈ T) (by simp)).trans ?_
  rw [Fintype.card_piFinset, Fintype.card_pi]
  simp only [Fintype.card_fin]; push_cast
  refine this.trans ?_
  gcongr

variable {U S K Ω : Type} [Fintype U] [DecidableEq S] [Field K] [Fintype K] [DecidableEq K]
  [Fintype Ω] [Nonempty Ω] {r t : ℕ} {n : Fin t → ℕ} (parse : Ω → Option (Fin r → K))

/-- The right side of the pin's identity, for the values ys and the last quotient q, at the points
that the chain of ys gives. It is undefined if a point is rejected. -/
noncomputable def rhs : (o : ℕ) → Orc' Ω (Fin r → K) o → List (Fin r → K) → K[X] → Option K[X]
  | 0, _, [], q => some q
  | o + 1, H, y :: ys, q => (parse H.1).bind fun a => (rhs o (H.2 y) ys q).map (form r a y)
  | _, _, _, _ => none

lemma rhs_sends : ∀ o H ys q v, rhs parse o H ys q = some v →
    Sends parse o H v ys ∧ v.natDegree ≤ r * o + q.natDegree
  | 0, _, [], _, _, h => by cases h; exact ⟨rfl, by simp⟩
  | 0, _, _ :: _, _, _, h => by simp [rhs] at h
  | _ + 1, _, [], _, _, h => by simp [rhs] at h
  | o + 1, H, y :: ys, q, v, h => by
    simp only [rhs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, w, hw, rfl⟩ := h
    obtain ⟨h1, h2⟩ := rhs_sends o _ ys q w hw
    obtain ⟨e1, e2⟩ := form_unique r a y w
    refine ⟨⟨a, ha, ys, by rw [e1], by rwa [e1, e2]⟩, (natDegree_form_le r a y w).trans ?_⟩
    rw [mul_add]; omega

variable (enc : U → (Σ s, Fin (n s)) → S) (φ : U → K[X]) (W : (Σ s, Fin (n s)) → Option S) (A k : ℕ)
  {o : ℕ} (H : Orc' Ω (Fin r → K) o)

/-- List(C). -/
noncomputable def list : Finset U := {u | A ≤ #(agr W (enc u))}
/-- Pin(β): the one listed word that the chain of ys carries. -/
noncomputable def Pin (ys : List (Fin r → K)) : Option U :=
  if h : ∃! u, u ∈ list enc W A ∧ Sends parse o H (φ u) ys then some h.choose else none
/-- The checks on (u, ys, q): the opened leaves at x, and the pin's identity at z. -/
def Accepts (b : U × List (Fin r → K) × K[X]) (x : ∀ s, Fin (n s)) (z : K) : Prop :=
  b.2.2.degree < k ∧ (∀ s, W ⟨s, x s⟩ = some (enc b.1 ⟨s, x s⟩)) ∧
    ∃ v, rhs parse o H b.2.1 b.2.2 = some v ∧ (φ b.1).eval z = v.eval z

instance orcNonempty {Y : Type} : ∀ o, Nonempty (Orc' Ω Y o)
  | 0 => ⟨()⟩
  | o + 1 => ⟨(Classical.arbitrary Ω, fun _ => (orcNonempty o).some)⟩

/-- **One commit cell, one challenge.** The leaves W are fixed, the answers H below the commit cell
are drawn, the cheater picks its word, values and quotient by any rule, and the challenge is drawn. -/
theorem tree_and_pin (ht : 0 < t) (hn : ∀ s, 0 < n s) (hφ : Function.Injective φ)
    (hk : ∀ u, (φ u).degree < k) (w : ℕ) (hw : ∀ a, #{ω | parse ω = some a} ≤ w)
    (L : ℕ) (hL : #(list enc W A) ≤ L) (batch : Orc' Ω (Fin r → K) o → U × List (Fin r → K) × K[X]) :
    pr (fun c : Orc' Ω (Fin r → K) o × (∀ s, Fin (n s)) × K =>
      Accepts parse enc φ W k c.1 (batch c.1) c.2.1 c.2.2 ∧
        Pin parse enc φ W A c.1 (batch c.1).2.1 ≠ some (batch c.1).1)
      ≤ L.choose 2 * (k - 1).descFactorial (r * o) * ((w : ℝ) / Fintype.card Ω) ^ o
        + max (((A : ℝ) / t) ^ t / ∏ s, (n s : ℝ)) (((k + r * o : ℕ) : ℝ) / Fintype.card K) := by
  haveI : Nonempty (∀ s, Fin (n s)) := ⟨fun s => ⟨0, hn s⟩⟩
  refine (pr_prod _ (fun H => ∃ u ∈ (list enc W A).image φ, ∃ u' ∈ (list enc W A).image φ, u ≠ u' ∧
    ∃ ys, Sends parse o H u ys ∧ Sends parse o H u' ys) _ (le_max_of_le_right (by positivity))
    fun H hH => ?_).trans (add_le_add ?_ le_rfl)
  · dsimp only
    generalize batch H = b
    obtain ⟨u, ys, q⟩ := b
    by_cases hu : u ∈ list enc W A
    · by_cases hs : Sends parse o H (φ u) ys
      · have e : ∃! u, u ∈ list enc W A ∧ Sends parse o H (φ u) ys := ⟨u, ⟨hu, hs⟩, fun u' h' => by
          by_contra ne
          exact hH ⟨_, mem_image_of_mem _ h'.1, _, mem_image_of_mem _ hu, hφ.ne ne, ys, h'.2, hs⟩⟩
        rw [pr_none fun c hc => hc.2 ((dif_pos e).trans (congrArg some (e.choose_spec.2 u ⟨hu, hs⟩).symm))]
        exact le_max_of_le_right (by positivity)
      · refine le_max_of_le_right ((pr_prod _ (fun _ => False) (((k + r * o : ℕ) : ℝ) / Fintype.card K)
          (by positivity) fun x _ => ?_).trans
          (by rw [pr_none fun _ => id, zero_add]))
        cases hv : rhs parse o H ys q with
        | none => rw [pr_none fun z hz => by obtain ⟨v, h, -⟩ := hz.1.2.2; simp [hv] at h]; positivity
        | some v =>
          by_cases hq : q.degree < k
          swap; · rw [pr_none fun z hz => hq hz.1.1]; positivity
          obtain ⟨h1, h2⟩ := rhs_sends parse o H ys q v hv
          refine (pr_le {z | (φ u).eval z = v.eval z} fun z hz => ?_).trans
            (div_le_div_of_nonneg_right (Nat.cast_le.2
            ((card_agree_le (u := φ u) (u' := v) fun e => hs (e ▸ h1)).trans
              ((natDegree_sub_le _ _).trans (max_le ?_ ?_)))) (by positivity))
          · obtain ⟨v', h, e⟩ := hz.1.2.2
            rw [hv] at h; cases h; simpa using e
          · exact (natDegree_le_iff_degree_le.2 (hk u).le).trans (by omega)
          · have := natDegree_le_iff_degree_le.2 hq.le; omega
    · refine le_max_of_le_left ((pr_prod _ (fun x => ∀ s, ⟨s, x s⟩ ∈ agr W (enc u)) 0 le_rfl
        fun x hx => (pr_none fun z hz => hx fun s => by simpa [agr] using hz.1.2.1 s).le).trans ?_)
      rw [add_zero]
      exact strata_pass ht n _ A (by simp [list] at hu; omega)
  · have := pin_list_parsed parse w hw k o ((list enc W A).image φ) (by
      intro u hu; obtain ⟨v, -, rfl⟩ := mem_image.1 hu; exact hk v)
    have h2 := this.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_image_le.trans hL)))
    have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    rw [pr, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)]
    have h3 := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at h3
    convert h3 using 1
    · congr!
    · ring

lemma quot_lt (hk : 0 < k) : ∀ (t : ℕ) (u : K[X]) (a : Fin t → K), u.degree < k → (quot t u a).degree < k
  | 0, _, _, h => h
  | t + 1, u, a, h => quot_lt hk t _ _ ((degree_divByMonic_le _ _).trans_lt ((degree_sub_le _ _).trans_lt
      (max_lt h (degree_C_le.trans_lt (by exact_mod_cast hk)))))

/-- Completeness: where no point is rejected, honest values and quotient satisfy the identity. So a
word outside the list is stopped by the opened leaves alone. -/
theorem honest_pin (hk : 0 < k) (hp : ∀ ω, parse ω ≠ none) : ∀ (o) (H : Orc' Ω (Fin r → K) o) (u : K[X]),
    u.degree < k → ∃ (ys : List (Fin r → K)) (q : K[X]), q.degree < k ∧ rhs parse o H ys q = some u
  | 0, _, u, h => ⟨[], u, h, rfl⟩
  | o + 1, H, u, h => by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hp H.1)
    obtain ⟨ys, q, h1, h2⟩ := honest_pin hk hp o (H.2 (vals r u a)) _ (quot_lt k hk r u a h)
    exact ⟨vals r u a :: ys, q, h1, by simp [rhs, ha, h2, form_vals]⟩

/-- An honest tree and honest values pass every challenge. -/
theorem honest_accepts (hk : 0 < k) (hp : ∀ ω, parse ω ≠ none) (u : U) (hu : (φ u).degree < k) :
    ∃ ys q, ∀ x z, Accepts parse enc φ (fun i => some (enc u i)) k H (u, ys, q) x z :=
  have ⟨ys, q, h1, h2⟩ := honest_pin parse k hk hp o H _ hu
  ⟨ys, q, fun _ _ => ⟨h1, fun _ => rfl, _, h2, rfl⟩⟩

/-- With no pin calls, two listed words leave Pin undefined, so every accepted word wins. -/
theorem no_pin_loses (H : Orc' Ω (Fin r → K) 0) {u u' : U} (h : u ≠ u') (hu : u ∈ list enc W A)
    (hu' : u' ∈ list enc W A) : Pin parse enc φ W A H [] = none :=
  dif_neg fun e => h (e.unique ⟨hu, rfl⟩ ⟨hu', rfl⟩)

/-! The Reed–Solomon tree of 191 calls: 17 strata of 729 leaves and 5 of 2,187, and 21 pin calls. -/
def sizes (s : Fin 22) : ℕ := if s < 17 then 729 else 2187

lemma list_bits : Nat.choose 23328 747 ≤ 2 ^ 4584 * Nat.choose 777 747 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

variable {F : Type} [Field F] [DecidableEq F]
/-- A leaf is the column of the values of 24 polynomials with 747 coefficients. -/
noncomputable def rs (ξ : (Σ s, Fin (sizes s)) → F) (lay : U → Fin 24 → Fin 747 → F) (u : U)
    (i : Σ s, Fin (sizes s)) (j : Fin 24) : F := (ofFn 747 (lay u j)).eval (ξ i)

lemma agree_lt {ι : Type} {ξ : ι → F} (hξ : Function.Injective ξ) {k : ℕ} {v w : Fin k → F} (h : v ≠ w)
    (T : Finset ι) (hT : ∀ i ∈ T, (ofFn k v).eval (ξ i) = (ofFn k w).eval (ξ i)) : #T < k := by
  have h0 : ofFn k v - ofFn k w ≠ 0 := sub_ne_zero.2 ((injective_ofFn k).ne h)
  refine lt_of_le_of_lt ?_ ((natDegree_lt_iff_degree_lt h0).2 ((degree_sub_le _ _).trans_lt
    (max_lt (ofFn_degree_lt v) (ofFn_degree_lt w))))
  rw [← card_image_of_injective _ hξ]
  refine card_le_degree_of_subset_roots fun z hz => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
  rw [mem_roots h0, IsRoot, eval_sub, hT i hi, sub_self]

lemma rs_list {ξ : (Σ s, Fin (sizes s)) → F} (hξ : Function.Injective ξ)
    {lay : U → Fin 24 → Fin 747 → F} (hl : Function.Injective lay) (W) :
    #(list (rs ξ lay) W 777) ≤ 2 ^ 4584 := by
  have hn : Fintype.card (Σ s, Fin (sizes s)) = 23328 := by
    simp only [Fintype.card_sigma, Fintype.card_fin]; decide +kernel
  have hd : ∀ u u', u ≠ u' → #{i | rs ξ lay u i = rs ξ lay u' i} < 747 := fun u u' h => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hl.ne h)
    exact agree_lt hξ hj _ fun i hi => congrFun (mem_filter.1 hi).2 j
  have hi : Function.Injective (rs ξ lay) := fun u u' e => by
    by_contra h; have := hd u u' h; simp [e, hn] at this
  have := mds_list 747 777 W ((list (rs ξ lay) W 777).image (rs ξ lay))
    (by simp only [mem_image]; rintro _ ⟨u, -, rfl⟩ _ ⟨u', -, rfl⟩ h; exact hd u u' fun e => h (e ▸ rfl))
    (by simp only [mem_image]; rintro _ ⟨u, h, rfl⟩; exact (mem_filter.1 h).2)
  rw [card_image_of_injective _ hi, hn] at this
  exact Nat.le_of_mul_le_mul_right (this.trans list_bits) (Nat.choose_pos (by norm_num))

/-- The pin's term L^2 ε^(4o) / 2 of Theorem 4, which grinding does not lower. -/
noncomputable def pinTerm : ℝ := (2 ^ 4584) ^ 2 * (4479 / 2 ^ 128) ^ (4 * 21) / 2
/-- The challenge's term max((A/n*)^t, ε_z), which grinding lowers. -/
noncomputable def challengeTerm : ℝ :=
  max ((777 / 22) ^ 22 / ∏ s, (sizes s : ℝ)) ((4480 + 4 * 21) / 2 ^ 128)

set_option exponentiation.threshold 20000 in
/-- The two terms, their sum, and the charge of Theorem 4 to one query with 24 bits of grinding. -/
theorem terms_191 : pinTerm ≤ 1 / 2 ^ 566 ∧ pinTerm + challengeTerm ≤ 1 / 2 ^ 104 ∧
    max (challengeTerm / 2 ^ 24) pinTerm ≤ 1 / 2 ^ 128 := by
  have p : ∏ s, (sizes s : ℝ) = 3 ^ 137 := by
    have : ∏ s, sizes s = 3 ^ 137 := by decide +kernel
    exact_mod_cast this
  have a : pinTerm ≤ 1 / 2 ^ 566 := by norm_num [pinTerm]
  have b : challengeTerm = (777 / 22) ^ 22 / 3 ^ 137 := by
    rw [challengeTerm, p, max_eq_left (by norm_num)]
  refine ⟨a, (add_le_add a b.le).trans (by norm_num), max_le (by rw [b]; norm_num) (a.trans (by norm_num))⟩

set_option exponentiation.threshold 20000 in
/-- **The 191-call scheme**: a string of 4,480 elements of a field of size 2^128, laid out in any
injective way in 24 columns. Before grinding, the cheater wins with probability at most the sum of the two terms. -/
theorem tree_191 (hK : Fintype.card K = 2 ^ 128) {ξ : (Σ s, Fin (sizes s)) → F}
    (hξ : Function.Injective ξ) {lay : (Fin 4480 → K) → Fin 24 → Fin 747 → F}
    (hl : Function.Injective lay) (W)
    (batch : Orc' (Fin 4 → K) (Fin 4 → K) 21 → (Fin 4480 → K) × List (Fin 4 → K) × K[X]) :
    pr (fun c : Orc' (Fin 4 → K) (Fin 4 → K) 21 × (∀ s, Fin (sizes s)) × K =>
      Accepts some (rs ξ lay) (ofFn 4480) W 4480 c.1 (batch c.1) c.2.1 c.2.2 ∧
        Pin some (rs ξ lay) (ofFn 4480) W 777 c.1 (batch c.1).2.1 ≠ some (batch c.1).1)
      ≤ pinTerm + challengeTerm := by
  refine (tree_and_pin some (rs ξ lay) (ofFn 4480) W 777 4480 (by norm_num) (by decide)
    (injective_ofFn _) (fun _ => ofFn_degree_lt _) 1 (fun a => by simp [filter_eq']) _
    (rs_list hξ hl W) batch).trans ?_
  have c : (((2 ^ 4584).choose 2 : ℕ) : ℝ) ≤ 2 ^ 9167 := by
    have : (2 ^ 4584).choose 2 ≤ 2 ^ 9167 := by rw [Nat.choose_two_right]; decide +kernel
    exact_mod_cast this
  have d : (((4480 - 1).descFactorial (4 * 21) : ℕ) : ℝ) ≤ 4479 ^ (4 * 21) := by
    exact_mod_cast Nat.descFactorial_le_pow (4480 - 1) (4 * 21)
  rw [Fintype.card_fun, hK, Fintype.card_fin]
  refine add_le_add ((mul_le_mul_of_nonneg_right (mul_le_mul c d (by positivity) (by positivity))
    (by positivity)).trans_eq (by norm_num [pinTerm])) (le_of_eq ?_)
  rw [challengeTerm]; push_cast; congr 1; norm_num

/-- The fields, points and layout of tree_191 exist, with columns over a field of size 2^32. -/
example : ∃ (K F : Type) (_ : Field K) (_ : Fintype K) (_ : Field F) (_ : Fintype F)
    (ξ : (Σ s, Fin (sizes s)) → F) (lay : (Fin 4480 → K) → Fin 24 → Fin 747 → F),
    Fintype.card K = 2 ^ 128 ∧ Fintype.card F = 2 ^ 32 ∧ Function.Injective ξ ∧ Function.Injective lay := by
  letI : Fintype (GaloisField 2 128) := Fintype.ofFinite _
  letI : Fintype (GaloisField 2 32) := Fintype.ofFinite _
  have h1 : Fintype.card (GaloisField 2 128) = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 128 (by norm_num)]
  have h2 : Fintype.card (GaloisField 2 32) = 2 ^ 32 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 32 (by norm_num)]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Σ s, Fin (sizes s)) (β := GaloisField 2 32)
    (by simp only [h2, Fintype.card_sigma, Fintype.card_fin]; decide +kernel)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4480 → GaloisField 2 128)
    (β := Fin 24 → Fin 747 → GaloisField 2 32) (by
      simp only [Fintype.card_fun, Fintype.card_fin, h1, h2, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by norm_num))
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, e, l, h1, h2, e.2, l.2⟩

/-! The certified lists. -/
open MultiplicityRecovery

/-- Fewer than 2^6400 words have 2,308 symbols among 2^128 points, and fewer than 2^2400 have 3,784. -/
theorem lists_upper : Recoverable 65521 48 35841 (2 ^ 128) 2308 (2 ^ 6400 - 1) ∧
    Recoverable 65521 48 35841 (2 ^ 128) 3784 (2 ^ 2400 - 1) :=
  ⟨fun P hP R hR => (stair_65521_s200 P hP R hR).trans (by decide +kernel),
    fun P hP R hR => (stair_65521_s75 P hP R hR).trans (by decide +kernel)⟩

/-- The definition is not empty there: some 2^128 points cover more than 2^116 words on 2,308 positions. -/
theorem lists_lower : ¬ Recoverable 65521 48 35841 (2 ^ 128) 2308 (2 ^ 116) := by
  intro h
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8 → ZMod 65521))) (n := 2 ^ 116 + 1)
    (by rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num)
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod 65521))) (n := 2308)
    (by rw [card_univ, ZMod.card]; norm_num)
  have := h ((T ×ˢ V).image fun c => (c.1, sym 48 (ofFn 8 c.2) c.1))
    (card_image_le.trans (by rw [card_product, hT, hV]; norm_num)) (V.image (ofFn 8)) (by
      intro f hf
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hf
      refine ⟨(ofFn_degree_lt _).trans (by norm_num), hT ▸ card_le_card fun x hx => ?_⟩
      exact mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨(x, v), mem_product.2 ⟨hx, hv⟩, rfl⟩⟩)
  rw [card_image_of_injective _ (injective_ofFn 8), hV] at this
  omega

#print axioms tree_and_pin
#print axioms tree_191
#print axioms terms_191
#print axioms lists_upper
#print axioms lists_lower
end TreeAndPin
