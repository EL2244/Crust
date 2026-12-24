-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldStepWeights
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]
namespace CountingWeights
open Scheme

variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} (s : Fin pa.S) (c : Fin pa.np)

lemma camo_BB (n : ℕ) (ω : (Om X Y M R0 R pa)) :
    Camo sc s c (sc.St pa n) ω ∪ BB sc s c n ω = Pt sc (sc.St pa n) ω (s, c) := by
  ext U
  simp only [Camo, BB, ClT, mem_union, mem_ClA, isTest_iff, Pt, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro (⟨⟨c', i⟩, ⟨rfl, -⟩, h⟩ | ⟨⟨c', i⟩, ⟨rfl, -⟩, h⟩) <;> exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    by_cases e : (ω.pool s (c, i)).2.1 = 1
    · exact Or.inr ⟨(c, i), ⟨rfl, e⟩, h⟩
    · exact Or.inl ⟨(c, i), ⟨rfl, e⟩, h⟩

def psi (sc : Scheme X Y M R0 R SK PK S) (st : State X (Om X Y M R0 R pa)) (ρ : M × R) (U U' : Finset X) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.good ω ρ ∧ U ∈ st.pi ω (sc.W ω ρ) ∧ U' ∈ st.pi ω (sc.W ω ρ)
def AA (sc : Scheme X Y M R0 R SK PK S) (st : State X (Om X Y M R0 R pa)) (n : Fin pa.S) (ρ : M × R) (U U' : Finset X)
    (ω : (Om X Y M R0 R pa)) (F : Fam X) : Prop :=
  pa.dl ≤ sc.lk st n (sc.view st n (F ∪ st.pi ω (sc.W ω ρ)) ω) U U'

lemma palm_pt (h : sc.Hyp pa) (n : Fin pa.S) (hn : (n : ℕ) < s) (i : Fin pa.mp) (ω : (Om X Y M R0 R pa))
    (h0 : (ω.cell (.inr (s, .inl (c, i)))).2.1 = 0) (ρ : M × R) (l : X → Option (Fin pa.k))
    (H : sc.fg s (c, i) (ω.set (.inr (s, .inl (c, i))) (ρ, 1, l)) ∧
      Unl sc s c n i (ω.set (.inr (s, .inl (c, i))) (ρ, 1, l))) :
    ∃ p : Finset X × Finset X, psi sc (sc.St pa n) ρ p.1 p.2 ω ∧
      AA sc (sc.St pa n) n ρ p.1 p.2 ω (sc.Cl (sc.St pa n) n ω) ∧ ∀ c',
      ¬ AA sc (sc.St pa n) n ρ p.1 p.2 ω
        (sc.ClA (sc.St pa n) n (fun j => j.1 ≠ c') ω ∪ Pt sc (sc.St pa n) ω (s, c)) := by
  have hi := sc.inv h n n.2.le
  set ω' := ω.set (.inr (s, .inl (c, i))) (ρ, 1, l) with hω
  have hc : ∀ a, pa.early n a → ω'.cell a = ω.cell a := fun a ha => ω.set_cell_ne (by
    rintro rfl; have : (s : ℕ) < n := ha
    omega) _
  obtain ⟨-, l1, -, l2, -⟩ := hi.loc' (ω := ω) (ω' := ω') rfl rfl hc
  have l3 := (hi.loc ω ω' rfl rfl hc).2.2
  obtain ⟨-, -, l4, l5, -⟩ := sc.h0_congr (ω := ω) (ω' := ω') rfl rfl fun j => hc _ trivial
  have l6 : ω'.pool s (c, i) = (ρ, 1, l) := ω.set_cell _ _
  have l7 : ∀ j, ω'.pool n j = ω.pool n j := fun j => ω.set_cell_ne (a := .inr (s, .inl (c, i)))
    (b := .inr (n, .inl j)) (by
      intro e
      have : n = s := congrArg Prod.fst (Sum.inr.inj e)
      rw [this] at hn; omega) _
  have l8 : ∀ A, sc.ClA (sc.St pa n) n A ω' = sc.ClA (sc.St pa n) n A ω := fun A => by
    simp only [ClA, l1, l7]
  obtain ⟨hf, U, hU, U', hU', h1, h2⟩ := H
  have l9 : Pt sc (sc.St pa n) ω' (s, c)
      = Pt sc (sc.St pa n) ω (s, c) ∪ (sc.St pa n).pi ω (sc.W ω ρ) := by
    have e1 := leak_fg sc (sc.St pa n) hf
    rw [l3, l4, l1] at e1
    have e2 : sc.leak (sc.St pa n) ω (ω.pool s (c, i)) = ∅ := by
      simp [leak, Om.pool_eq, h0, Fin.ext_iff]
    have e3 : ∀ j, j ≠ i → ω'.pool s (c, j) = ω.pool s (c, j) := fun j hj =>
      ω.set_cell_ne (a := .inr (s, .inl (c, i))) (b := .inr (s, .inl (c, j))) (by simpa using hj) _
    ext Z
    simp only [Pt, l1, mem_union, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      by_cases e : j = i
      · rw [e, e1, l6] at hj; exact Or.inr hj
      · exact Or.inl ⟨j, e3 j e ▸ hj⟩
    · rintro (⟨j, hj⟩ | hj)
      · have e : j ≠ i := by rintro rfl; simp [e2] at hj
        exact ⟨j, (e3 j e).symm ▸ hj⟩
      · exact ⟨i, by rw [e1, l6]; exact hj⟩
  have hg := hf.2
  simp only [Wi, linkP, hl, HF, union_assoc, camo_BB, l9, l2, l3, l4, l5, l6, l8, Cl] at hU hU' h1 h2 hg
  exact ⟨(U, U'), ⟨hg, hU, hU'⟩, h1, fun c' => by simpa only [AA, union_assoc] using h2 c'⟩

lemma E_unl (h : sc.Hyp pa) (n : Fin pa.S) (i : Fin pa.mp) :
    ((sc.PO pa).E fun ω => ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl sc s c n i ω))
      ≤ pa.k ^ 2 / (pa.np + 1) := by
  by_cases hn : (n : ℕ) < s
  swap
  · exact Law.E_le _ fun ω => by rw [ind_neg fun H => hn H.2.1]; positivity
  have hi := sc.inv h n n.2.le
  calc _ ≤ (sc.PO pa).E fun ω => ind ((ω.cell (.inr (s, .inl (c, i)))).2.1 = 1) *
          ind (sc.fg s (c, i) ω ∧ Unl sc s c n i ω) := Law.E_mono _ fun ω => by
        rw [← ind_and']; exact ind_mono fun H => ⟨H.1.1, H.1, H.2.2⟩
    _ ≤ (sc.PO pa).E fun ω => sc.rho.E fun ρ => ∑ p : Finset X × Finset X,
          ind (psi sc (sc.St pa n) ρ p.1 p.2 ω ∧
          AA sc (sc.St pa n) n ρ p.1 p.2 ω (sc.Cl (sc.St pa n) n ω) ∧ ∀ c',
          ¬ AA sc (sc.St pa n) n ρ p.1 p.2 ω
            (sc.ClA (sc.St pa n) n (fun j => j.1 ≠ c') ω ∪ Pt sc (sc.St pa n) ω (s, c))) := by
        rw [PO_palm]
        refine Law.E_mono _ fun ω => ?_
        by_cases h0 : (ω.cell (.inr (s, .inl (c, i)))).2.1 = 0
        · rw [ind_pos h0, one_mul]
          refine Law.E_mono _ fun ρ => Law.E_le _ fun l => le_trans (ind_mono fun H => ?_)
            (ind_exists_le univ _)
          obtain ⟨p, hp⟩ := palm_pt s c h n hn i ω h0 ρ l H
          exact ⟨p, mem_univ _, hp⟩
        · rw [ind_neg h0, zero_mul]
          exact Law.E_nonneg _ fun _ => sum_nonneg fun _ _ => ind_nonneg _
    _ ≤ _ := by
        rw [Law.E_comm]
        refine Law.E_le _ fun ρ => ?_
        rw [Law.E_sum]
        refine le_trans (sum_le_sum fun p _ => exch sc hi hn c _ _ fun ω ω' h1 h2 h3 => ?_) ?_
        · obtain ⟨-, -, -, l2, -⟩ := hi.loc' h1 h2 h3
          have l3 := (hi.loc ω ω' h1 h2 h3).2.2
          obtain ⟨-, -, l4, l5, -⟩ := sc.h0_congr h1 h2 fun j => h3 _ trivial
          exact ⟨by simp only [psi, l3, l4, l5], by funext F; simp only [AA, l2, l3, l4]⟩
        · rw [← mul_sum, ← Law.E_sum, one_div, ← div_eq_inv_mul]
          refine div_le_div_of_nonneg_right (Law.E_le _ fun ω => ?_) (by positivity)
          by_cases hg : sc.good ω ρ
          · refine le_trans (sum_le_sum fun p _ => ind_mono fun H => mem_product.2 H.2) ?_
            rw [sum_ind, card_product]
            have := (hi.part ω (sc.W ω ρ)).card_le.trans hg.2
            exact_mod_cast (Nat.mul_le_mul this this).trans_eq (sq _).symm
          · rw [sum_eq_zero fun p _ => ind_neg fun H => hg H.1]; positivity

lemma stp_nonneg (h : sc.Hyp pa) (ω n) : 0 ≤ stp sc s c ω n := by
  obtain ⟨-, -, -, g0, g1, g2, -⟩ := nums c h
  exact add_nonneg (by positivity) (sum_nonneg fun _ _ => add_nonneg
    (mul_nonneg (by linarith) (ind_nonneg _)) (mul_nonneg g2 (ind_nonneg _)))

lemma path (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ω : (Om X Y M R0 R pa)) : ∀ n ≤ (s : ℕ),
    0 < cd sc s c a ω n (BB sc s c n ω) ∧ -Real.log (cd sc s c a ω n (BB sc s c n ω))
      ≤ a * pa.d + pa.k * (TS sc s c ω).card * Real.log (1 / a)
        + ∑ z ∈ univ.filter (fun z : Fin pa.S => (z : ℕ) < n), stp sc s c ω z
  | 0, _ => by simpa using stepInitial s c h ha ha1 ω
  | n + 1, hn => by
      have hS : n < pa.S := by have := s.2; omega
      obtain ⟨i1, i2⟩ := path h ha ha1 ω n (by omega)
      obtain ⟨t0, t1, t2⟩ := step s c h ⟨n, hS⟩ hn ω
      have e : univ.filter (fun z : Fin pa.S => (z : ℕ) < n + 1)
          = insert ⟨n, hS⟩ (univ.filter fun z : Fin pa.S => (z : ℕ) < n) := by
        ext z; simp [Fin.ext_iff]; omega
      have hle := single_le_sum (f := fun B => cd sc s c a ω n B *
        (ind (Ref B (BB sc s c (n + 1) ω)) * tog (odds sc s c n ω B) B (BB sc s c (n + 1) ω)))
        (fun B _ => mul_nonneg (cd_nonneg s c h ha ω n B)
          (mul_nonneg (ind_nonneg _) (tog_nonneg (odds_nonneg s c h n ω B) _ _)))
        (mem_univ (BB sc s c n ω))
      simp only at t0 t1 t2
      simp only [ind_pos t0, one_mul] at hle
      have hp := mul_pos i1 t1
      have hl := Real.log_le_log hp hle
      rw [Real.log_mul i1.ne' t1.ne'] at hl
      rw [e, sum_insert (by simp), cd]
      exact ⟨hp.trans_le hle, by linarith⟩

lemma point (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ω : (Om X Y M R0 R pa)) :
    -Real.log (cd sc s c a ω s (BB sc s c s ω)) ≤ (a * pa.d + 1)
      + pa.k * (Real.log (1 / a) + 2 + 2 * Real.log pa.S + l1 pa) * ∑ i, ind (sc.fg s (c, i) ω)
      + l2 pa * ∑ n : Fin pa.S, ∑ i, ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl sc s c n i ω) := by
  obtain ⟨a1, -, -, g0, g1, g2, -⟩ := nums c h
  have p1 := (path s c h ha ha1 ω s le_rfl).2
  have p2 := sum_le_sum_of_subset_of_nonneg (f := stp sc s c ω)
    (subset_univ (univ.filter fun z : Fin pa.S => (z : ℕ) < s)) fun z _ _ => stp_nonneg s c h ω z
  have e0 : ∑ i, ind (sc.fg s (c, i) ω) = (TS sc s c ω).card := by
    rw [← sum_ind]; simp [TS]
  have e1 : ∑ n : Fin pa.S, ∑ i ∈ TS sc s c ω, ind (sc.Link (sc.St pa n) n ω (Wi sc s c ω i))
      ≤ (TS sc s c ω).card * pa.k := by
    rw [sum_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i hi =>
      (sc.links_le h ω _).trans (by exact_mod_cast Wi_card s c hi)
  have e2 : ∑ n : Fin pa.S, ∑ i ∈ TS sc s c ω, ind ((n : ℕ) < s ∧ Unl sc s c n i ω)
      ≤ ∑ n : Fin pa.S, ∑ i, ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl sc s c n i ω) :=
    sum_le_sum fun n _ => le_trans (sum_le_sum fun i hi => ind_mono fun H => ⟨(mem_filter.1 hi).2, H⟩)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ind_nonneg _)
  have e3 : ∑ n, stp sc s c ω n = 2 * (pa.k * (TS sc s c ω).card) + 1
      + ((2 * Real.log pa.S + l1 pa) *
        ∑ n : Fin pa.S, ∑ i ∈ TS sc s c ω, ind (sc.Link (sc.St pa n) n ω (Wi sc s c ω i))
      + l2 pa * ∑ n : Fin pa.S, ∑ i ∈ TS sc s c ω, ind ((n : ℕ) < s ∧ Unl sc s c n i ω)) := by
    simp only [stp, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by linarith)]
  have e4 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2 * Real.log pa.S + l1 pa by linarith)
  have e5 := mul_le_mul_of_nonneg_left e2 g2
  rw [e0]; linarith
end CountingWeights

open CountingWeights in
theorem Scheme.lCodeScaled {sc : Scheme X Y M R0 R SK PK S} {pa : Par} (h : sc.Hyp pa) (s : Fin pa.S)
    (c : Fin pa.np) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (cd : (Om X Y M R0 R pa) → Fam X → ℝ) (xx : (Om X Y M R0 R pa) → ℝ), (∀ ω τ, 0 ≤ cd ω τ) ∧ (∀ ω, ∑ τ, cd ω τ ≤ 1) ∧
      (∀ τ ω ω', sc.Same0 (sc.St pa s) s c τ ω ω' → cd ω' τ = cd ω τ) ∧
      (∀ ω, 0 < cd ω (sc.ClT (sc.St pa s) s c ω)) ∧ (∀ ω, 0 ≤ xx ω) ∧
      (sc.PO pa).E xx ≤
        pa.mp * pa.S * pa.k ^ 2 / (pa.np + 1) * Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2) ∧
      ∀ ω, -Real.log (cd ω (sc.ClT (sc.St pa s) s c ω)) ≤ a * pa.d + 1
        + (∑ i, ind (sc.fg s (c, i) ω)) * pa.k * (Real.log (1 / a) + 2 + 2 * Real.log pa.S
          + Real.log (pa.S * pa.np * pa.k / pa.dl)) + xx ω := by
  have g2 := (nums c h).2.2.2.2.2.1
  refine ⟨fun ω τ => cd sc s c a ω s τ, fun ω => CountingWeights.l2 pa *
    ∑ n : Fin pa.S, ∑ i, ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl sc s c n i ω),
    fun ω τ => cd_nonneg s c h ha ω s τ, fun ω => cd_sum s c h ha ω s,
    fun τ ω ω' H => cd_meas s c h a H s le_rfl τ fun U hU => ⟨U, hU, Subset.refl _⟩,
    fun ω => (path s c h ha ha1 ω s le_rfl).1,
    fun ω => mul_nonneg g2 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _), ?_,
    fun ω => (point s c h ha ha1 ω).trans (le_of_eq ?_)⟩
  · simp only [Law.E_mul, Law.E_sum]
    have e := sum_le_sum (s := univ) fun (n : Fin pa.S) _ =>
      sum_le_sum (s := univ) fun i _ => E_unl s c h n i
    have e' := mul_le_mul_of_nonneg_left e g2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e'
    refine e'.trans (le_of_eq ?_)
    simp only [CountingWeights.l2]; ring
  · simp only [CountingWeights.l1]; ring
end PlainSigFloors
