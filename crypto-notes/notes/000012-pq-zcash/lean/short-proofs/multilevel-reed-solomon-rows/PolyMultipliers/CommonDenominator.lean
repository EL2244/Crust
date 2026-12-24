import PolyMultipliers.CommonDenominatorLemmas
import PolyMultipliers.PointBound
/-! A common denominator for a space of words with coefficients in a finite field. -/
open Polynomial Finset
open scoped Classical
namespace PolyMultLevels
variable {B K E : Type} [Field B] [Field K] [Field E] [Algebra B E] [Algebra K E] {Dom : Finset B}
  {M : Type} {k : ℕ} {S : Finset Dom} {V : M → Dom → E}

lemma Frac.mul {d d' : ℕ} {D : E[X]} {P : M → E[X]} (h : Frac k d S V D P) {G : E[X]} (hG : G ≠ 0)
    (hd : G.natDegree + d ≤ d') : Frac k d' S V (G * D) fun c => G * P c :=
  ⟨mul_ne_zero hG h.ne, natDegree_mul_le.trans (by have := h.degD; omega),
    fun c => deg_mul_lt le_rfl (h.degP c) (by omega), fun c x hx => by
      rw [ev_mul, ev_mul, mul_assoc, h.eq c x hx]⟩

/-- a least solution divides every other one, also at infinity -/
lemma Frac.dvd' {m d : ℕ} {D₀ D : E[X]} {P₀ P : M → E[X]} (h₀ : Frac k m S V D₀ P₀)
    (hmin : ∀ m' < m, ¬ ∃ D P, Frac k m' S V D P) (h : Frac k d S V D P) (hS : k + m + d ≤ #S) :
    D₀ ∣ D ∧ D.natDegree + m ≤ d + D₀.natDegree := by
  refine ⟨h₀.dvd hmin h hS, by_contra fun hc => ?_⟩
  have h1 := h.degD
  refine hmin (m - 1) (by omega) ⟨D₀, P₀, h₀.ne, by omega, fun c => ?_, h₀.eq⟩
  refine (deg_lt_iff _ _).2 (or_iff_not_imp_left.2 fun h0 => ?_)
  have e := h₀.cross h hS c
  have hP : P c ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero h.ne h0)
  have h2 := ((deg_lt_iff _ _).1 (h.degP c)).resolve_left hP
  have := congrArg natDegree e
  rw [natDegree_mul h₀.ne hP, natDegree_mul h.ne h0] at this
  omega

theorem three_points_fin [IsAlgClosed E] [Fintype K] {r : ℕ} (hK : r + 1 < Fintype.card K)
    (hS : k + 3 * r ≤ #S) (L : Submodule K (M → Dom → E)) (h : ∀ V ∈ L, ∃ D, Denom k r S V D) :
    ∃ D, ∀ V ∈ L, Denom k r S V D := by
  have hex : ∀ V : L, ∃ m, ∃ D P, Frac k m S V.1 D P := fun V => ⟨r, h V V.2⟩
  let wt : L → ℕ := fun V => Nat.find (hex V)
  have hwr : ∀ V, wt V ≤ r := fun V => Nat.find_min' (hex V) (h V V.2)
  choose Dm Pm hs using fun V : L => Nat.find_spec (hex V)
  obtain ⟨a, ha⟩ : ∃ a : L, ∀ V, wt V ≤ wt a := by
    have hb : ∃ n, ∃ a : L, r - wt a = n := ⟨_, 0, rfl⟩
    obtain ⟨a, ha⟩ := Nat.find_spec hb
    refine ⟨a, fun V => ?_⟩
    have := Nat.find_min' hb ⟨V, rfl⟩
    have := hwr V; have := hwr a
    omega
  have hw := hwr a
  have h0 : Frac k (wt a) S a.1 (Dm a) (Pm a) := hs a
  refine ⟨Dm a, fun V hV => by_contra fun hn => ?_⟩
  let D : K → E[X] := fun t => Dm (a + t • ⟨V, hV⟩)
  have ht : ∀ t : K, Frac k (wt a) S (a.1 + algebraMap K E t • V) (D t) (Pm (a + t • ⟨V, hV⟩)) :=
    fun t => by simpa [D] using (hs (a + t • ⟨V, hV⟩)).mono (ha _)
  have line : ∀ t t', t ≠ t' → ∀ {G G' : E[X]} {d : ℕ}, G ≠ 0 → G * D t = G' * D t' →
      G.natDegree ≤ d → G'.natDegree ≤ d → d ≤ r →
      Dm a ∣ G * D t ∧ G.natDegree + (D t).natDegree ≤ d + (Dm a).natDegree := by
    intro t t' hne G G' d hG e h1 h2 h3
    have hd : algebraMap K E t - algebraMap K E t' ≠ 0 := sub_ne_zero.2 ((algebraMap K E).injective.ne hne)
    have f1 := (ht t).mul (d' := d + wt a) hG (by omega)
    have f2 := (ht t').mul (d' := d + wt a) (left_ne_zero_of_mul (e ▸ f1.ne)) (by omega)
    have f := f1.comb (e ▸ f2) (-algebraMap K E t' / (algebraMap K E t - algebraMap K E t'))
      (algebraMap K E t / (algebraMap K E t - algebraMap K E t'))
    rw [show _ • (a.1 + _) + _ • (a.1 + _) = a.1 by
      funext c x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring] at f
    have := h0.dvd' (fun _ => Nat.find_min (hex a)) f (by omega)
    rw [natDegree_mul hG (ht t).ne] at this
    exact ⟨this.1, by omega⟩
  let big : Finset K := {t | (Dm a).natDegree < (D t).natDegree}
  have hbig : #big + (Dm a).natDegree ≤ wt a := by
    rcases big.eq_empty_or_nonempty with e | ⟨t, h1⟩
    · simpa [e] using h0.degD
    have : #big ≤ 1 := card_le_one.2 fun t h1 t' h2 => by_contra fun hne => by
      have a1 := (mem_filter.1 h1).2; have a2 := (mem_filter.1 h2).2
      have a3 := (ht t).degD; have a4 := (ht t').degD
      have := (line t t' hne (ht t').ne (mul_comm _ _) (le_max_left _ _) (le_max_right _ _)
        (by omega)).2
      omega
    have := (mem_filter.1 h1).2; have := (ht t).degD
    omega
  have key : ∀ t ∈ univ.erase 0 \ big, ∃ θ, (D t).rootMultiplicity θ < (Dm a).rootMultiplicity θ := by
    intro t h1
    by_contra hc
    push Not at hc
    obtain ⟨q, e⟩ := (IsAlgClosed.splits (Dm a)).dvd_of_roots_le_roots (g := D t) h0.ne
      (Multiset.le_iff_count.2 fun θ => by simpa only [count_roots] using hc θ)
    simp only [big, mem_sdiff, mem_erase, mem_filter, mem_univ, true_and, and_true] at h1
    have hq : q ≠ 0 := right_ne_zero_of_mul (e ▸ (ht t).ne)
    rw [e, natDegree_mul h0.ne hq] at h1
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (show q.natDegree = 0 by omega)
    have hc0 : c ≠ 0 := C_ne_zero.1 hq
    have f := (ht t).smul (inv_ne_zero hc0)
    rw [e, mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one] at f
    have h2 : algebraMap K E t ≠ 0 := by simpa using h1.1
    have g := f.comb h0 (1 / algebraMap K E t) (-1 / algebraMap K E t)
    rw [show _ • (a.1 + _) + _ • a.1 = V by
      funext c x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring] at g
    exact hn ⟨_, g.mono hw⟩
  choose! θ hθ using key
  have aux : ∀ t t' x, t ≠ t' → (D t).rootMultiplicity x ≤ (D t').rootMultiplicity x →
      (Dm a).rootMultiplicity x ≤ (D t').rootMultiplicity x := by
    intro t t' x hne hle
    obtain ⟨F, e, hF⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (D t) (ht t).ne x
    obtain ⟨G, e'⟩ := (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd (D t') x)
    have hF0 : F ≠ 0 := fun h => hF (h ▸ dvd_zero _)
    have a1 := natDegree_le_of_dvd (Dvd.intro_left _ e.symm) (ht t).ne
    have a2 := natDegree_le_of_dvd (Dvd.intro_left _ e'.symm) (ht t').ne
    have a3 := (ht t).degD; have a4 := (ht t').degD
    have := (line t' t hne.symm (G := F) (G' := G) (d := r) hF0 (by
      linear_combination F * e' - G * e) (by omega) (by omega) le_rfl).1
    have := rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero hF0 (ht t').ne) this x
    rwa [rootMultiplicity_mul (mul_ne_zero hF0 (ht t').ne),
      rootMultiplicity_eq_zero (mt dvd_iff_isRoot.2 hF), zero_add] at this
  have h1 := card_le_card_of_injOn (s := univ.erase 0 \ big) (t := (Dm a).roots.toFinset) θ
    (fun t h1 => by
      simpa [h0.ne] using (rootMultiplicity_pos h0.ne).1 ((Nat.zero_le _).trans_lt (hθ t h1)))
    fun t h1 t' h2 e => by_contra fun hne => by
      have a1 := hθ t h1; have a2 := hθ t' h2
      have a3 := aux t t' (θ t') hne; have a4 := aux t' t (θ t') (Ne.symm hne)
      rw [e] at a1
      omega
  have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (Dm a))
  have h3 := le_card_sdiff big (univ.erase 0)
  rw [card_erase_of_mem (mem_univ _), card_univ] at h3
  omega
end PolyMultLevels
