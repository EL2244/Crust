import SeedDeviceProofs.RandomBatching
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.GaloisField
/-! Counting bound for mutual correlated agreement (compare Jo, ePrint 2026/1432). -/
open Finset Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WitnessUpkeep.CorrelatedAgreement

section comb
variable {ι : Type} (k : ℕ) (Lo : Finset ι → Prop)

/-- Sets that are not Lo contain many (k+1)-subsets that are not Lo. B is a common part. -/
theorem many_bad (small : ∀ A, #A ≤ k → Lo A)
    (glue : ∀ A B, Lo A → Lo B → k ≤ #(A ∩ B) → Lo (A ∪ B)) :
    ∀ (n : ℕ) (T B : Finset ι) (j : ℕ), #T = n → Disjoint B T → #B + j = k → ¬ Lo (B ∪ T) →
      (n - 1).choose j ≤ #{Q ∈ powersetCard (j+1) T | ¬ Lo (B ∪ Q)} := by
  intro n
  induction n with
  | zero =>
    intro T B j hT _ hB h
    rw [card_eq_zero.1 hT, union_empty] at h
    exact absurd (small B (by omega)) h
  | succ n ih =>
    intro T B j hT hd hB h
    have hc : #(B ∪ T) = #B + (n+1) := by rw [card_union_of_disjoint hd, hT]
    have hjn : j ≤ n := by
      by_contra hh; exact h (small _ (by omega))
    rcases hjn.eq_or_lt with rfl | hlt
    · simp only [Nat.add_sub_cancel, Nat.choose_self]
      exact card_pos.2 ⟨T, by simp [hT, h]⟩
    have : ∃ x ∈ T, ¬ Lo (B ∪ T.erase x) := by
      by_contra hh
      push Not at hh
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #T by omega)
      have e1 : (B ∪ T.erase x) ∪ (B ∪ T.erase y) = B ∪ T := by
        ext z; simp only [mem_union, mem_erase]; grind
      have e2 : (B ∪ T.erase x) ∩ (B ∪ T.erase y) = B ∪ (T.erase x).erase y := by
        ext z; simp only [mem_union, mem_erase, mem_inter]; grind
      refine h (e1 ▸ glue _ _ (hh x hx) (hh y hy) ?_)
      rw [e2, card_union_of_disjoint (hd.mono_right ((erase_subset _ _).trans (erase_subset _ _))),
        card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
      omega
    obtain ⟨x, hx, hbad⟩ := this
    have hT' : #(T.erase x) = n := by rw [card_erase_of_mem hx]; omega
    have hd' := hd.mono_right (erase_subset x T)
    have i1 := ih _ B j hT' hd' hB hbad
    have s1 : {Q ∈ powersetCard (j+1) (T.erase x) | ¬ Lo (B ∪ Q)}
        ⊆ {Q ∈ powersetCard (j+1) T | ¬ Lo (B ∪ Q)} :=
      filter_subset_filter _ (powersetCard_mono (erase_subset _ _))
    rcases j with _ | j
    · simp only [Nat.choose_zero_right] at i1 ⊢
      exact i1.trans (card_le_card s1)
    have hxB : x ∉ B := fun hb => disjoint_left.1 hd hb hx
    have i2 := ih (T.erase x) (insert x B) j hT' (by simpa using hd')
      (by rw [card_insert_of_notMem hxB]; omega)
      (by rwa [insert_union_comm, insert_erase hx])
    set S2 := {Q ∈ powersetCard (j+1) (T.erase x) | ¬ Lo (insert x B ∪ Q)} with hS2
    have nx : ∀ Q ∈ S2, x ∉ Q := fun Q hQ hq => by
      simpa using (mem_powersetCard.1 (mem_filter.1 hQ).1).1 hq
    have c2 : #(S2.image (insert x)) = #S2 := card_image_of_injOn fun Q hQ Q' hQ' e => by
      rw [← erase_insert (nx Q hQ), e, erase_insert (nx Q' hQ')]
    have s2 : S2.image (insert x) ⊆ {Q ∈ powersetCard (j+1+1) T | ¬ Lo (B ∪ Q)} := by
      intro Q0 hQ0
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hQ0
      obtain ⟨h1, h2⟩ := mem_filter.1 hQ
      obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hx (h3.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem (nx Q hQ), h4]⟩, by rwa [← insert_union_comm]⟩
    have dj : Disjoint {Q ∈ powersetCard (j+1+1) (T.erase x) | ¬ Lo (B ∪ Q)}
        (S2.image (insert x)) := disjoint_left.2 fun Q h1 h2 => by
      obtain ⟨Q', _, rfl⟩ := mem_image.1 h2
      simpa using (mem_powersetCard.1 (mem_filter.1 h1).1).1 (mem_insert_self _ _)
    have := card_le_card (union_subset s1 s2)
    rw [card_union_of_disjoint dj, c2] at this
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at i1 i2 ⊢
    rw [Nat.choose_succ_succ']
    omega

/-- Markov on the number of passing bad sets. -/
theorem markov [Fintype ι] {Γ : Type} [Fintype Γ] (small : ∀ A, #A ≤ k → Lo A)
    (glue : ∀ A B, Lo A → Lo B → k ≤ #(A ∩ B) → Lo (A ∪ B))
    (pass : Γ → Finset ι → Prop) (mono : ∀ g A B, A ⊆ B → pass g B → pass g A) (b : ℕ)
    (hb : ∀ Q, ¬ Lo Q → #{g | pass g Q} ≤ b) (a : ℕ) :
    #{g | ∃ S, a < #S ∧ pass g S ∧ ¬ Lo S} * (max a k).choose k
      ≤ (Fintype.card ι).choose (k+1) * b := by
  set Bad := {Q ∈ powersetCard (k+1) (univ : Finset ι) | ¬ Lo Q}
  calc _ ≤ ∑ g ∈ {g | ∃ S, a < #S ∧ pass g S ∧ ¬ Lo S}, #{Q ∈ Bad | pass g Q} := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun g hg => ?_
        obtain ⟨S, h1, h2, h3⟩ := (mem_filter.1 hg).2
        have hk : k < #S := by by_contra hh; exact h3 (small _ (by omega))
        have := many_bad k Lo small glue _ S ∅ k rfl (by simp) (by simp) (by simpa using h3)
        refine (Nat.choose_le_choose k (by omega)).trans (this.trans (card_le_card fun Q hQ => ?_))
        simp only [Bad, mem_filter, mem_powersetCard, empty_union, subset_univ, true_and] at hQ ⊢
        exact ⟨⟨hQ.1.2, hQ.2⟩, mono g _ _ hQ.1.1 h2⟩
    _ ≤ ∑ g, #{Q ∈ Bad | pass g Q} := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ Q ∈ Bad, #{g | pass g Q} := by simp only [card_filter]; exact sum_comm
    _ ≤ #Bad * b := by
        rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun Q hQ => hb Q (mem_filter.1 hQ).2
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))
end comb

variable {L : Type} [Field L] {ι : Type} (pt : ι → L) (k : ℕ)

/-- w agrees on S with a polynomial of degree < k -/
def Low (S : Finset ι) (w : ι → L) : Prop :=
  ∃ p : L[X], p.degree < k ∧ ∀ x ∈ S, w x = p.eval (pt x)

def lowSub (S : Finset ι) : Submodule L (ι → L) where
  carrier := {w | Low pt k S w}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := fun ⟨p, hp, h⟩ ⟨q, hq, h'⟩ =>
    ⟨p + q, (degree_add_le _ _).trans_lt (max_lt hp hq), fun x hx => by simp [h x hx, h' x hx]⟩
  smul_mem' := fun c _ ⟨p, hp, h⟩ =>
    ⟨c • p, (degree_smul_le _ _).trans_lt hp, fun x hx => by simp [h x hx]⟩

variable {pt k}
theorem Low.mono {A B : Finset ι} {w} (h : A ⊆ B) : Low pt k B w → Low pt k A w :=
  fun ⟨p, hp, h'⟩ => ⟨p, hp, fun x hx => h' x (h hx)⟩

theorem low_small (hpt : Function.Injective pt) {A : Finset ι} (hA : #A ≤ k) (w) : Low pt k A w :=
  ⟨Lagrange.interpolate A pt w,
    (Lagrange.degree_interpolate_lt _ hpt.injOn).trans_le (by exact_mod_cast hA),
    fun _ hx => (Lagrange.eval_interpolate_at_node _ hpt.injOn hx).symm⟩

/-- On at least k points the explaining polynomial is unique (extraction; last-round argument). -/
theorem poly_unique (hpt : Function.Injective pt) {A : Finset ι} (hA : k ≤ #A) {p q : L[X]}
    (hp : p.degree < k) (hq : q.degree < k) (h : ∀ x ∈ A, p.eval (pt x) = q.eval (pt x)) : p = q :=
  eq_of_degrees_lt_of_eval_index_eq A hpt.injOn (hp.trans_le (by exact_mod_cast hA))
    (hq.trans_le (by exact_mod_cast hA)) h

theorem low_glue (hpt : Function.Injective pt) {A B : Finset ι} {w} (hA : Low pt k A w)
    (hB : Low pt k B w) (h : k ≤ #(A ∩ B)) : Low pt k (A ∪ B) w := by
  obtain ⟨p, hp, h1⟩ := hA
  obtain ⟨q, hq, h2⟩ := hB
  obtain rfl := poly_unique hpt h hp hq fun x hx => by
    rw [← h1 x (mem_inter.1 hx).1, ← h2 x (mem_inter.1 hx).2]
  exact ⟨p, hp, fun x hx => (mem_union.1 hx).elim (h1 x) (h2 x)⟩

variable [Fintype ι] {R H Γ : Type} [Fintype R] [Fintype H] [Fintype Γ]

/-- General form. eta = |H| independent challenges from Γ; co g r is the coefficient of row r;
every nonzero error vector is killed by at most b challenges. -/
theorem general (hpt : Function.Injective pt) (u : R → ι → L) (D : H → ι → L) (co : Γ → R → L)
    (b : ℕ) (hb : ∀ (err : R → L) (c : L), (∃ r, err r ≠ 0) →
      #{g | c + ∑ r, co g r * err r = 0} ≤ b) (a : ℕ) :
    #{g : H → Γ | ∃ S, a < #S ∧ (∀ e, Low pt k S fun x => D e x + ∑ r, co (g e) r * u r x) ∧
        ∃ r, ¬ Low pt k S (u r)} * (max a k).choose k
      ≤ (Fintype.card ι).choose (k+1) * b ^ Fintype.card H := by
  have := markov k (fun S => ∀ r, Low pt k S (u r)) (fun A hA r => low_small hpt hA _)
    (fun A B h1 h2 h r => low_glue hpt (h1 r) (h2 r) h)
    (fun (g : H → Γ) S => ∀ e, Low pt k S fun x => D e x + ∑ r, co (g e) r * u r x)
    (fun g A B h h' e => (h' e).mono h) (b ^ Fintype.card H) (fun Q hQ => by
      obtain ⟨r, hr⟩ := not_forall.1 hQ
      obtain ⟨f, hf, hf0⟩ := (lowSub pt k Q).exists_dual_map_eq_bot_of_notMem (x := u r) hr
        inferInstance
      refine le_trans (card_le_card (t := Fintype.piFinset fun e =>
        {g | f (D e) + ∑ r, co g r * f (u r) = 0}) fun g hg => ?_) ?_
      · refine Fintype.mem_piFinset.2 fun e => mem_filter.2 ⟨mem_univ _, ?_⟩
        have h1 : D e + ∑ r, co (g e) r • u r ∈ lowSub pt k Q := by
          simp only [mem_filter, mem_univ, true_and] at hg
          have := hg e
          show Low pt k Q _
          convert this using 1
          ext x; simp
        have h2 := Submodule.mem_map_of_mem (f := f) h1
        rw [hf0] at h2
        simpa using h2
      · rw [Fintype.card_piFinset, ← card_univ]
        exact prod_le_pow_card _ _ _ fun e _ => hb _ _ ⟨r, hf⟩) a
  simp only [not_forall] at this
  convert this

variable [Fintype L]

/-- The event bounded here. Words take values in Option L (none = erased); S = S(Rp) is the set
of non-erased points that agree with all Rp e; row r = 0..nr-1 has exponent nr - r. -/
def EventBadAgreement (pt : ι → L) (k : ℕ) {nr : ℕ} (u : Fin nr → ι → Option L) (D : H → ι → Option L)
    (a : ℕ) (g : H → L) : Prop := ∃ Rp : H → L[X], (∀ e, (Rp e).degree < k) ∧ ∃ S : Finset ι,
        (∀ x, x ∈ S ↔ ∃ (ux : Fin nr → L) (dx : H → L), (∀ r, u r x = some (ux r)) ∧
          (∀ e, D e x = some (dx e)) ∧
          ∀ e, (Rp e).eval (pt x) = dx e + ∑ r, g e ^ (nr - r.val) * ux r) ∧
        a < #S ∧ ∃ r, ¬ ∃ p : L[X], p.degree < k ∧ ∀ x ∈ S, u r x = some (p.eval (pt x))

/-- Sharp form: error C(N,k+1) / C(max a k, k) * (nr/|L|)^eta. -/
theorem mca_sharp (hpt : Function.Injective pt) {nr : ℕ} (u : Fin nr → ι → Option L)
    (D : H → ι → Option L) (a : ℕ) :
    #{g | EventBadAgreement pt k u D a g} * (max a k).choose k
      ≤ (Fintype.card ι).choose (k+1) * nr ^ Fintype.card H := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun g hg => ?_))
    (general (k := k) hpt (fun r x => (u r x).getD 0) (fun e x => (D e x).getD 0)
      (fun (g : L) r => g ^ (nr - r.val)) nr (fun err c h => by
        convert batch_powers err c (fun r : Fin nr => nr - r.val)
          (fun r r' e => by simp only at e; ext; omega) nr (fun r => by omega) h) a)
  obtain ⟨Rp, hR, S, hS, ha, r, hr⟩ := (mem_filter.1 hg).2
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨S, ha, fun e => ⟨Rp e, hR e, fun x hx => ?_⟩, r,
    fun ⟨p, hp, h⟩ => hr ⟨p, hp, fun x hx => ?_⟩⟩
  · obtain ⟨ux, dx, h1, h2, h3⟩ := (hS x).1 hx
    simp [h1, h2, h3]
  · obtain ⟨ux, dx, h1, -, -⟩ := (hS x).1 hx
    have := h x hx
    simp only [h1, Option.getD_some] at this
    rw [h1, this]

/-- Descent to a subfield: on points of F, every F-linear coordinate of a low L-row is a low
F-row (so if an L-row is low on S, so is each of its F-coordinate rows). -/
theorem descent {F : Type} [Field F] [Algebra F L] (pf : ι → F) (π : L →ₗ[F] F) {S : Finset ι}
    {w : ι → L} (h : Low (fun x => algebraMap F L (pf x)) k S w) : Low pf k S fun x => π (w x) := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨∑ i ∈ p.support, monomial i (π (p.coeff i)), ?_, fun x hx => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun i hi => ?_)
    exact ((degree_monomial_le _ _).trans (le_degree_of_mem_supp i hi)).trans_lt hp
  · simp only [h x hx, eval_finset_sum, eval_monomial]
    rw [eval_eq_sum, Polynomial.sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_pow, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The bound is attained. On k + 1 points with a = k it is nr ^ eta, and if the field has a set T of
nr elements, some table has the event at that many vectors of challenges. -/
theorem mca_tight (hpt : Function.Injective pt) (hN : Fintype.card ι = k + 1) {nr : ℕ} (h0 : 0 < nr)
    (T : Finset L) (hT : #T = nr) :
    ∃ (u : Fin nr → ι → Option L) (D : H → ι → Option L),
      #{g | EventBadAgreement pt k u D k g} = nr ^ Fintype.card H := by
  let P : L[X] := ∏ t ∈ T, (X - C t)
  have hm : P.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hd : P.natDegree = nr := by rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C t]; simp [hT]
  refine ⟨fun r x => some (P.coeff (nr - r) * pt x ^ k), fun _ x => some (P.coeff 0 * pt x ^ k),
    le_antisymm (by simpa [hN] using mca_sharp (k := k) (H := H) hpt _ _ k) ?_⟩
  refine le_trans (le_of_eq (by simp [hT])) (card_le_card (s := Fintype.piFinset fun _ : H => T) fun g hg => ?_)
  refine mem_filter.2 ⟨mem_univ _, 0, fun _ => by simp, univ, fun x => ⟨fun _ => ⟨_, _, fun _ => rfl,
    fun _ => rfl, fun e => ?_⟩, fun _ => mem_univ _⟩, by simp [hN], ⟨0, h0⟩, fun ⟨p, hp, h⟩ => ?_⟩
  · have z : P.eval (g e) = 0 := by
      rw [eval_prod]; exact prod_eq_zero (Fintype.mem_piFinset.1 hg e) (by simp)
    rw [eval_eq_sum_range, hd, sum_range_succ', ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range
      (fun r => P.coeff (nr - 1 - r + 1) * g e ^ (nr - 1 - r + 1))] at z
    simp only [show ∀ r : Fin nr, nr - 1 - r + 1 = nr - r from fun r => by omega] at z
    simp only [← mul_assoc, ← sum_mul]
    simp only [mul_comm (g e ^ _)]
    simp only [Pi.zero_apply, eval_zero]
    linear_combination (-pt x ^ k) * z
  · have : (X ^ k : L[X]) = p := poly_unique (k := k + 1) (A := univ) hpt (by simp [hN])
      (by rw [degree_X_pow]; exact_mod_cast k.lt_succ_self)
      (hp.trans (by exact_mod_cast k.lt_succ_self)) fun x _ => by
        have := Option.some.inj (h x (mem_univ _))
        rw [Nat.sub_zero, ← hd, hm.coeff_natDegree, one_mul] at this
        simpa using this
    rw [← this, degree_X_pow] at hp
    exact lt_irrefl _ hp

/-- The default set: 12 rows, 1,056 columns, degree below 78, threshold 77, three challenges from a
field of size 2 ^ 192. The event has probability at most 2 ^ (-164.5). -/
theorem mca_std (hpt : Function.Injective pt) (hL : Fintype.card L = 2 ^ 192)
    (hN : Fintype.card ι = 1056) (hH : Fintype.card H = 3) (u : Fin 12 → ι → Option L)
    (D : H → ι → Option L) :
    #{g | EventBadAgreement pt 78 u D 77 g} ^ 2 * 2 ^ 329 ≤ Fintype.card (H → L) ^ 2 := by
  have := mca_sharp (k := 78) hpt u D 77
  rw [hN, show max 77 78 = 78 from rfl, Nat.choose_self, mul_one, hH,
    Nat.choose_eq_descFactorial_div_factorial] at this
  rw [Fintype.card_fun, hL, hH]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left this 2)).trans ?_
  decide +kernel

/-- Such a field and such points exist. -/
theorem std_exists : ∃ pt : Fin 1056 → GaloisField 2 192, Function.Injective pt ∧
    Nat.card (GaloisField 2 192) = 2 ^ 192 := by
  have h := GaloisField.card 2 192 (by decide)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 1056) (β := Fin (2 ^ 192)) (by simp)
  exact ⟨_, (Finite.equivFinOfCardEq h).symm.injective.comp f.injective, h⟩

end WitnessUpkeep.CorrelatedAgreement
