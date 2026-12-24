-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.OddTermSums
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable {tok : Finset ℕ}
namespace CountingWeights
open Scheme

variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} (s : Fin pa.S) (c : Fin pa.np)

lemma camo_BB (n : ℕ) (ω : (Om X Y M R0 R pa)) :
    Camo sc s c (sc.St pa tok n) ω ∪ BB tok sc s c n ω = Pt sc (sc.St pa tok n) ω (s, c) := by
  ext U
  simp only [Camo, BB, ClT, mem_union, mem_ClA, isTest_iff, Pt, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro (⟨⟨c', i⟩, ⟨rfl, -⟩, h⟩ | ⟨⟨c', i⟩, ⟨rfl, -⟩, h⟩) <;> exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    by_cases e : (ω.pool s (c, i)).2.1 = 1
    · exact Or.inr ⟨(c, i), ⟨rfl, e⟩, h⟩
    · exact Or.inl ⟨(c, i), ⟨rfl, e⟩, h⟩

def psi (sc : Scheme X Y M R0 R SK PK S) (st : State X (Om X Y M R0 R pa)) (ρ : M × R)
    (p : Option X × Finset X × Finset X) (ω : (Om X Y M R0 R pa)) : Prop :=
  p ∈ insertNone (sc.W ω ρ) ×ˢ st.pi ω (sc.W ω ρ) ×ˢ st.pi ω (sc.W ω ρ)
def AA (sc : Scheme X Y M R0 R SK PK S) (st : State X (Om X Y M R0 R pa)) (n : Fin pa.S) (ρ : M × R)
    (p : Option X × Finset X × Finset X) (ω : (Om X Y M R0 R pa)) (F : Fam X) : Prop :=
  LP sc st n (sc.view st n (F ∪ st.pi ω (sc.W ω ρ)) ω) p.1 p.2.1 p.2.2

lemma palm_pt (h : sc.Hyp pa) (n : Fin pa.S) (hn : (n : ℕ) < s) (i : Fin pa.mp) (ω : (Om X Y M R0 R pa))
    (h0 : (ω.cell (.inr (s, .inl (c, i)))).2.1 = 0) (ρ : M × R) (l : X → Option (Fin pa.k))
    (H : sc.fg s (c, i) (ω.set (.inr (s, .inl (c, i))) (ρ, 1, l)) ∧
      Unl tok sc s c n i (ω.set (.inr (s, .inl (c, i))) (ρ, 1, l))) :
    ∃ p : Option X × Finset X × Finset X, psi sc (sc.St pa tok n) ρ p ω ∧
      AA sc (sc.St pa tok n) n ρ p ω (sc.Cl (sc.St pa tok n) n ω) ∧ ∀ c',
      ¬ AA sc (sc.St pa tok n) n ρ p ω
        (sc.ClA (sc.St pa tok n) n (fun j => j.1 ≠ c') ω ∪ Pt sc (sc.St pa tok n) ω (s, c)) := by
  have hi := sc.inv h tok n n.2.le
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
  have l8 : ∀ A, sc.ClA (sc.St pa tok n) n A ω' = sc.ClA (sc.St pa tok n) n A ω := fun A => by
    simp only [ClA, l1, l7]
  obtain ⟨hf, o, ho, U, hU, U', hU', h1, h2⟩ := H
  have l9 : Pt sc (sc.St pa tok n) ω' (s, c)
      = Pt sc (sc.St pa tok n) ω (s, c) ∪ (sc.St pa tok n).pi ω (sc.W ω ρ) := by
    have e1 := leak_fg sc (sc.St pa tok n) hf
    rw [l3, l4, l1] at e1
    have e2 : sc.leak (sc.St pa tok n) ω (ω.pool s (c, i)) = ∅ := by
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
  simp only [Wi, hw, HF, union_assoc, camo_BB, l9, l2, l3, l4, l6, l8, Cl] at ho hU hU' h1 h2
  exact ⟨(o, U, U'), mem_product.2 ⟨ho, mem_product.2 ⟨hU, hU'⟩⟩, h1,
    fun c' => by simpa only [AA, union_assoc] using h2 c'⟩

lemma E_unl (h : sc.Hyp pa) (n : Fin pa.S) (i : Fin pa.mp) :
    ((sc.PO pa).E fun ω => ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl tok sc s c n i ω))
      ≤ pa.k ^ 2 * (pa.v + 1) / (pa.np + 1) := by
  by_cases hn : (n : ℕ) < s
  swap
  · exact Law.E_le _ fun ω => by rw [ind_neg fun H => hn H.2.1]; positivity
  have hi := sc.inv h tok n n.2.le
  calc _ ≤ (sc.PO pa).E fun ω => ind ((ω.cell (.inr (s, .inl (c, i)))).2.1 = 1) *
          ind (sc.fg s (c, i) ω ∧ Unl tok sc s c n i ω) := Law.E_mono _ fun ω => by
        rw [← ind_and']; exact ind_mono fun H => ⟨H.1.1, H.1, H.2.2⟩
    _ ≤ (sc.PO pa).E fun ω => sc.rho.E fun ρ => ∑ p : Option X × Finset X × Finset X,
          ind (psi sc (sc.St pa tok n) ρ p ω ∧
          AA sc (sc.St pa tok n) n ρ p ω (sc.Cl (sc.St pa tok n) n ω) ∧ ∀ c',
          ¬ AA sc (sc.St pa tok n) n ρ p ω
            (sc.ClA (sc.St pa tok n) n (fun j => j.1 ≠ c') ω ∪ Pt sc (sc.St pa tok n) ω (s, c))) := by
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
          exact ⟨by simp only [psi, l3, l4], by funext F; simp only [AA, l2, l3, l4]⟩
        · rw [← mul_sum, ← Law.E_sum, one_div, ← div_eq_inv_mul]
          refine div_le_div_of_nonneg_right (Law.E_le _ fun ω => ?_) (by positivity)
          simp only [psi]
          rw [sum_ind, card_product, card_product, card_insertNone, mul_comm]
          have := (hi.part ω (sc.W ω ρ)).1.1.card_le.trans (hi.part ω (sc.W ω ρ)).1.2
          exact_mod_cast Nat.mul_le_mul ((Nat.mul_le_mul this this).trans_eq (sq _).symm)
            (Nat.succ_le_succ (sc.W_card h ω ρ))

lemma path (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ω : (Om X Y M R0 R pa)) : ∀ n ≤ (s : ℕ),
    0 < cd tok sc s c a ω n (BB tok sc s c n ω) ∧ -Real.log (cd tok sc s c a ω n (BB tok sc s c n ω))
      ≤ n * ((2 * (pa.k * (TS sc s c ω).card) + 1 + 3 * a * pa.d) / pa.S)
        + ∑ i ∈ TS sc s c ω, Phi pa a ((sc.St pa tok n).pi ω (Wi sc s c ω i))
        + l2 pa * ∑ z ∈ univ.filter (fun z : Fin pa.S => (z : ℕ) < n),
          ∑ i ∈ TS sc s c ω, ind (Unl tok sc s c z i ω)
  | 0, _ => by
      have : BB tok sc s c 0 ω = ∅ := eq_empty_of_forall_notMem fun U hU => by
        obtain ⟨i, -, h2⟩ := (mem_BB s c).1 hU
        simp [St] at h2
      simp [this, cd, ind, Phi, St]
  | n + 1, hn => by
      have hS : n < pa.S := by have := s.2; omega
      obtain ⟨i1, i2⟩ := path h ha ha1 ω n (by omega)
      obtain ⟨t0, t1, t2⟩ := step (tok := tok) s c h ha ha1 ⟨n, hS⟩ ω
      have e : univ.filter (fun z : Fin pa.S => (z : ℕ) < n + 1)
          = insert ⟨n, hS⟩ (univ.filter fun z : Fin pa.S => (z : ℕ) < n) := by
        ext z; simp [Fin.ext_iff]; omega
      have hle := single_le_sum (f := fun B => cd tok sc s c a ω n B *
        (ind (Ref B (BB tok sc s c (n + 1) ω)) * tog (odds tok sc s c a n ω B) B (BB tok sc s c (n + 1) ω)))
        (fun B _ => mul_nonneg (cd_nonneg s c h ha ω n B)
          (mul_nonneg (ind_nonneg _) (tog_nonneg (odds_nonneg (tok := tok) s c h ha n ω B) _ _)))
        (mem_univ (BB tok sc s c n ω))
      simp only at t0 t1 t2
      simp only [ind_pos t0, one_mul] at hle
      have hp := mul_pos i1 t1
      have hl := Real.log_le_log hp hle
      rw [Real.log_mul i1.ne' t1.ne'] at hl
      rw [e, sum_insert (by simp), cd]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at t2
      exact ⟨hp.trans_le hle, by push_cast; linarith⟩

lemma point (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ω : (Om X Y M R0 R pa)) :
    -Real.log (cd tok sc s c a ω s (BB tok sc s c s ω)) ≤ (3 * a * pa.d + 1)
      + (∑ i, ind (sc.fg s (c, i) ω)) * kap pa a
      + l2 pa * ∑ n : Fin pa.S, ∑ i, ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl tok sc s c n i ω) := by
  obtain ⟨a1, -, -, g0, g1, g2, -⟩ := nums c h
  obtain ⟨-, -, g3, -⟩ := numsStart c h ha ha1
  have p1 := (path (tok := tok) s c h ha ha1 ω s le_rfl).2
  have e0 : ∑ i, ind (sc.fg s (c, i) ω) = (TS sc s c ω).card := by
    rw [← sum_ind]; simp [TS]
  have e1 : ∑ i ∈ TS sc s c ω, Phi pa a ((sc.St pa tok s).pi ω (Wi sc s c ω i))
      ≤ (TS sc s c ω).card * ((2 * Real.log pa.S + l1 pa + l3 pa a) * pa.k) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i _ => ?_
    have b1 : ((((sc.St pa tok s).pi ω (Wi sc s c ω i)).biUnion id).card : ℝ) ≤ pa.k := by
      exact_mod_cast ((sc.inv h tok s s.2.le).part ω _).1.2
    have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 2 * Real.log pa.S + l1 pa + l3 pa a by linarith)
    have b3 := mul_nonneg (show 0 ≤ 2 * Real.log pa.S + l1 pa by linarith)
      (Nat.cast_nonneg (α := ℝ) ((sc.St pa tok s).pi ω (Wi sc s c ω i)).card)
    unfold Phi; linarith
  have e2 : ∑ z ∈ univ.filter (fun z : Fin pa.S => (z : ℕ) < s), ∑ i ∈ TS sc s c ω, ind (Unl tok sc s c z i ω)
      ≤ ∑ n : Fin pa.S, ∑ i, ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl tok sc s c n i ω) :=
    le_trans (sum_le_sum fun n hn => le_trans (sum_le_sum fun i hi => ind_mono fun H =>
        ⟨(mem_filter.1 hi).2, (mem_filter.1 hn).2, H⟩)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ind_nonneg _))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => ind_nonneg _)
  have e3 : ((s : ℕ) : ℝ) * ((2 * (pa.k * (TS sc s c ω).card) + 1 + 3 * a * pa.d) / pa.S)
      ≤ 2 * (pa.k * (TS sc s c ω).card) + 1 + 3 * a * pa.d := by
    have : ((s : ℕ) : ℝ) ≤ pa.S := by exact_mod_cast s.2.le
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by linarith)]
  have e5 := mul_le_mul_of_nonneg_left e2 g2
  have e6 : kap pa a = pa.k * (2 + 2 * Real.log pa.S + l1 pa + l3 pa a) := rfl
  rw [e0, e6]; linarith
end CountingWeights

open CountingWeights in
theorem Scheme.lCodeScaledK {sc : Scheme X Y M R0 R SK PK S} {pa : Par} (h : sc.Hyp pa) : sc.LCodeScaledK pa tok := by
  intro s c a ha ha1
  have g2 := (nums c h).2.2.2.2.2.1
  refine ⟨fun ω τ => cd tok sc s c a ω s τ, fun ω => CountingWeights.l2 pa *
    ∑ n : Fin pa.S, ∑ i, ind (sc.fg s (c, i) ω ∧ (n : ℕ) < s ∧ Unl tok sc s c n i ω),
    fun ω τ => cd_nonneg s c h ha ω s τ, fun ω => cd_sum s c h ha ω s,
    fun τ ω ω' H => cd_meas s c h a H s le_rfl τ fun U hU => ⟨U, hU, Subset.refl _⟩,
    fun ω => (path s c h ha ha1 ω s le_rfl).1,
    fun ω => mul_nonneg g2 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _), ?_,
    fun ω => point s c h ha ha1 ω⟩
  simp only [Law.E_mul, Law.E_sum]
  have e := sum_le_sum (s := univ) fun (n : Fin pa.S) _ =>
    sum_le_sum (s := univ) fun i _ => E_unl (tok := tok) s c h n i
  have e' := mul_le_mul_of_nonneg_left e g2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e'
  refine e'.trans (le_of_eq ?_)
  simp only [CountingWeights.l2, Scheme.bx]; ring

theorem Scheme.cond_density_bound {sc : Scheme X Y M R0 R SK PK S} {pa : Par} (h : sc.Hyp pa) : sc.LCodeScaled pa tok := by
  intro s c a ha ha1
  obtain ⟨cd, xx, H⟩ := Scheme.lCodeScaledK (tok := tok) h s c a ha ha1
  refine ⟨cd, H.nonneg, H.sum_le, H.meas, H.pos, (Law.E_mono _ H.len).trans ?_⟩
  simp only [Law.E_add, Law.E_const, Law.E_mul', Law.E_sum, CountingWeights.E_fg, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Scheme.cost]
  have := H.xxE
  linarith
end PlainSigFloors
