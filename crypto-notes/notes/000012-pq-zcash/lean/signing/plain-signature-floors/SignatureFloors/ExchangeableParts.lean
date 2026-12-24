-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.InvariantBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable {tok : Finset ℕ}
namespace CountingWeights
open Scheme

section tog
variable {β : Type} [Fintype β]
def tog (u : β → ℝ) (B B' : Finset β) : ℝ := (∏ Z ∈ symmDiff B B', u Z) / ∏ Z, (1 + u Z)

lemma den_pos {u : β → ℝ} (hu : ∀ Z, 0 ≤ u Z) : 0 < ∏ Z, (1 + u Z) :=
  prod_pos fun Z _ => by linarith [hu Z]
lemma tog_nonneg {u : β → ℝ} (hu : ∀ Z, 0 ≤ u Z) (B B') : 0 ≤ tog u B B' :=
  div_nonneg (prod_nonneg fun Z _ => hu Z) (den_pos hu).le
lemma tog_sum {u : β → ℝ} (hu : ∀ Z, 0 ≤ u Z) (B) : ∑ B', tog u B B' = 1 := by
  simp only [tog, ← sum_div]
  rw [div_eq_one_iff_eq (den_pos hu).ne', prod_one_add, powerset_univ]
  exact Fintype.sum_bijective (fun B' => symmDiff B B') (symmDiff_right_involutive B).bijective _ _
    fun _ => rfl
lemma tog_log {u : β → ℝ} (hu : ∀ Z, 0 ≤ u Z) {B B'} (hp : ∀ Z ∈ symmDiff B B', 0 < u Z) :
    0 < tog u B B' ∧ -Real.log (tog u B B') ≤ ∑ Z ∈ symmDiff B B', -Real.log (u Z) + ∑ Z, u Z := by
  have h1 := prod_pos hp
  refine ⟨div_pos h1 (den_pos hu), ?_⟩
  rw [tog, Real.log_div h1.ne' (den_pos hu).ne', Real.log_prod fun Z hZ => (hp Z hZ).ne',
    Real.log_prod fun Z _ => by linarith [hu Z], sum_neg_distrib]
  have : ∑ Z, Real.log (1 + u Z) ≤ ∑ Z, u Z := sum_le_sum fun Z _ => by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + u Z by linarith [hu Z]); linarith
  linarith

lemma sum_ind (A : Finset β) : ∑ x, ind (x ∈ A) = A.card := by
  have : ∀ x, ind (x ∈ A) = if x ∈ A then 1 else 0 := fun x => by
    by_cases h : x ∈ A <;> simp [ind, h]
  simp [this]
omit [Fintype β] in
lemma sum_cover {ι : Type} (T : Finset ι) (t : ι → Finset β) (D : Finset β) (g : β → ℝ)
    (hg : ∀ Z, 0 ≤ g Z) (h : ∀ Z ∈ D, ∃ i ∈ T, Z ∈ t i) : ∑ Z ∈ D, g Z ≤ ∑ i ∈ T, ∑ Z ∈ t i, g Z := by
  calc _ ≤ ∑ Z ∈ D, ∑ i ∈ T, if Z ∈ t i then g Z else 0 := sum_le_sum fun Z hZ => by
        obtain ⟨i, hi, hz⟩ := h Z hZ
        have := single_le_sum (f := fun i => if Z ∈ t i then g Z else 0)
          (fun i _ => by split_ifs; exacts [hg Z, le_rfl]) hi
        simpa [hz] using this
    _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [sum_ite_mem]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun Z _ _ => hg Z
end tog

variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

def perm (ω : (Om X Y M R0 R pa)) (σ : pa.Idx → pa.Idx) : (Om X Y M R0 R pa) := (ω.1, ω.2.1, fun a => ω.2.2 (σ a))

lemma PO_perm (σ : pa.Idx → pa.Idx) (hσ : Function.Involutive σ) (F : (Om X Y M R0 R pa) → ℝ) :
    ((sc.PO pa).E fun ω => F (perm ω σ)) = (sc.PO pa).E F := by
  simp only [PO_E]
  congr 1; funext r; congr 1; funext f
  refine Fintype.sum_bijective (fun c : pa.Idx → Cell X M R pa.k => fun a => c (σ a))
    (Function.Involutive.bijective fun c => by funext a; simp only [hσ a]) _ _ fun c => ?_
  simp only [Law.pi, perm]
  rw [hσ.bijective.prod_comp fun a => (sc.cellLaw pa.k pa.v).p (c a)]

def sw (k1 k2 : Fin pa.S × Fin pa.np) : pa.Idx → pa.Idx
  | .inr (z, .inl (p, i)) => .inr ((Equiv.swap k1 k2 (z, p)).1, .inl ((Equiv.swap k1 k2 (z, p)).2, i))
  | a => a

lemma sw_inv (k1 k2 : Fin pa.S × Fin pa.np) : Function.Involutive (sw k1 k2) := by
  rintro (i | ⟨z, ⟨p, i⟩ | i⟩) <;> simp [sw]
lemma sw_early {n : ℕ} {k1 k2 : Fin pa.S × Fin pa.np} (h1 : n ≤ k1.1) (h2 : n ≤ k2.1) (a : pa.Idx)
    (ha : pa.early n a) : sw k1 k2 a = a := by
  rcases a with i | ⟨z, ⟨p, i⟩ | i⟩
  · rfl
  · have ha : (z : ℕ) < n := ha
    simp only [sw]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl; simp at h1; omega
    · rintro rfl; simp at h2; omega
  · rfl

def Pt (st : State X (Om X Y M R0 R pa)) (ω : (Om X Y M R0 R pa)) (w : Fin pa.S × Fin pa.np) : Fam X :=
  univ.biUnion fun i => sc.leak st ω (ω.pool w.1 (w.2, i))

/-- np + 1 exchangeable parts. -/
lemma exch {st : State X (Om X Y M R0 R pa)} {n s : Fin pa.S} (hi : sc.Inv st n) (hns : (n : ℕ) < s) (c : Fin pa.np)
    (ψ : (Om X Y M R0 R pa) → Prop) (A : (Om X Y M R0 R pa) → Fam X → Prop)
    (hl : ∀ ω ω' : (Om X Y M R0 R pa), ω'.1 = ω.1 → ω'.f = ω.f → (∀ a, pa.early n a → ω'.cell a = ω.cell a) →
      ψ ω' = ψ ω ∧ A ω' = A ω) :
    ((sc.PO pa).E fun ω => ind (ψ ω ∧ A ω (sc.Cl st n ω) ∧
      ∀ c', ¬ A ω (sc.ClA st n (fun j => j.1 ≠ c') ω ∪ Pt sc st ω (s, c))))
      ≤ 1 / (pa.np + 1) * (sc.PO pa).E fun ω => ind (ψ ω) := by
  let key : Option (Fin pa.np) → Fin pa.S × Fin pa.np := fun o => match o with
    | none => (s, c)
    | some c' => (n, c')
  have hne : n ≠ s := fun e => by rw [e] at hns; omega
  have kinj : Function.Injective key := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd (congrArg Prod.fst h) hne.symm
    · exact absurd (congrArg Prod.fst h) hne
    · exact congrArg some (congrArg Prod.snd h)
  have kn : ∀ o, (n : ℕ) ≤ (key o).1 := by rintro (_ | a) <;> simp only [key] <;> omega
  let but : (Om X Y M R0 R pa) → Option (Fin pa.np) → Fam X := fun ω o =>
    (univ.erase o).biUnion fun o' => Pt sc st ω (key o')
  let Ev : Option (Fin pa.np) → (Om X Y M R0 R pa) → Prop := fun o ω =>
    ψ ω ∧ A ω (but ω o) ∧ ∀ o', o' ≠ o → ¬ A ω (but ω o')
  have b0 : ∀ ω, but ω none = sc.Cl st n ω := by
    intro ω; ext U
    simp only [but, Pt, Cl, ClA, mem_biUnion, mem_erase, mem_univ, and_true, true_and, mem_filter]
    constructor
    · rintro ⟨_ | a, h, i, hi⟩
      · exact absurd rfl h
      · exact ⟨_, hi⟩
    · rintro ⟨j, hj⟩; exact ⟨some j.1, by simp, j.2, hj⟩
  have b1 : ∀ ω c', but ω (some c') = sc.ClA st n (fun j => j.1 ≠ c') ω ∪ Pt sc st ω (s, c) := by
    intro ω c'; ext U
    simp only [but, ClA, mem_biUnion, mem_erase, mem_univ, and_true, true_and, mem_filter, mem_union]
    constructor
    · rintro ⟨_ | a, h, hi⟩
      · exact Or.inr hi
      · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hi
        exact Or.inl ⟨(a, i), by simpa using h, hi⟩
    · rintro (⟨j, h, hj⟩ | h)
      · exact ⟨some j.1, by simpa using h, mem_biUnion.2 ⟨j.2, mem_univ _, hj⟩⟩
      · exact ⟨none, by simp, h⟩
  have e0 : ∀ o, ((sc.PO pa).E fun ω => ind (Ev none ω)) = (sc.PO pa).E fun ω => ind (Ev o ω) := by
    intro o
    rw [← PO_perm sc _ (sw_inv (key none) (key o))]
    congr 1; funext ω
    have hc : ∀ a, pa.early n a → (perm ω (sw (key none) (key o))).cell a = ω.cell a := fun a ha => by
      simp only [perm, Om.cell, sw_early (kn none) (kn o) a ha]
    obtain ⟨l1, l2⟩ := hl ω (perm ω (sw (key none) (key o))) rfl rfl hc
    have l3 := (hi.loc' (ω := ω) (ω' := perm ω (sw (key none) (key o))) rfl rfl hc).2.1
    have l4 : ∀ o', Pt sc st (perm ω (sw (key none) (key o))) (key o')
        = Pt sc st ω (key (Equiv.swap none o o')) := by
      intro o'
      rw [← kinj.swap_apply]
      simp only [Pt, l3]; rfl
    have l5 : ∀ o', but (perm ω (sw (key none) (key o))) o' = but ω (Equiv.swap none o o') := by
      intro o'; ext U
      simp only [but, l4, mem_biUnion, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨z, h, hz⟩; exact ⟨_, (Equiv.injective _).ne h, hz⟩
      · rintro ⟨z, h, hz⟩
        exact ⟨Equiv.swap none o z, fun e => h (by rw [← e]; simp), by simpa using hz⟩
    congr 1
    simp only [Ev, l1, l2, l5, Equiv.swap_apply_left]
    refine propext (and_congr_right fun _ => and_congr_right fun _ => ⟨fun H z hz => ?_, fun H z hz => ?_⟩)
    · have := H (Equiv.swap none o z) fun e => hz (by
        rw [Equiv.swap_apply_eq_iff] at e; simpa using e)
      simpa using this
    · exact H _ fun e => hz (by rw [Equiv.swap_apply_eq_iff] at e; simpa using e)
  have e1 : ∑ o, ((sc.PO pa).E fun ω => ind (Ev o ω)) ≤ (sc.PO pa).E fun ω => ind (ψ ω) := by
    rw [← Law.E_sum]
    refine Law.E_mono _ fun ω => ?_
    by_cases h : ∃ o, Ev o ω
    · obtain ⟨o, ho⟩ := h
      rw [sum_eq_single o (fun z _ hz => ind_neg fun H => ho.2.2 z hz H.2.1) (by simp)]
      exact ind_mono fun H => H.1
    · rw [sum_eq_zero fun o _ => ind_neg fun H => h ⟨o, H⟩]; exact ind_nonneg _
  simp only [← e0, sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at e1
  refine le_trans (b := (sc.PO pa).E fun ω => ind (Ev none ω))
    (Law.E_mono _ fun ω => ind_mono fun H => ⟨H.1, b0 ω ▸ H.2.1, ?_⟩) ?_
  · rintro (_ | a) h
    · exact absurd rfl h
    · rw [b1]; exact H.2.2 a
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    push_cast at e1; linarith

lemma leak_fg (st : State X (Om X Y M R0 R pa)) {s : Fin pa.S} {j} {ω : (Om X Y M R0 R pa)} (h : sc.fg s j ω) :
    sc.leak st ω (ω.pool s j) = st.pi ω (sc.W ω (ω.pool s j).1) := by
  simp only [leak, if_pos h.2, if_pos h.1]

lemma lk_nonneg (st : State X (Om X Y M R0 R pa)) (n b U U') : 0 ≤ sc.lk st n b U U' :=
  Law.rat_nonneg _ _ _ (fun _ => sum_nonneg fun _ _ => ind_nonneg _) fun _ => zero_le_one

lemma lk_sum {st : State X (Om X Y M R0 R pa)} {m : ℕ} (hi : sc.Inv st m) (n b U) : ∑ U', sc.lk st n b U U' ≤ pa.k := by
  simp only [lk, Law.post]
  rw [← Law.rat_sum]
  refine Law.rat_le _ _ _ (by positivity) (fun _ => zero_le_one) fun ω _ => ?_
  rw [mul_one, sum_comm]
  by_cases h : ∃ j, sc.ok st n j ω ∧ U ∈ st.pi ω (sc.W ω (ω.pool n j).1)
  · obtain ⟨j, h1, h2⟩ := h
    rw [sum_eq_single j (fun z _ hz => sum_eq_zero fun U' _ => ind_neg fun H => ?_) (by simp)]
    · refine le_trans (sum_le_sum fun U' _ => ind_mono fun H => H.2.2) ?_
      rw [sum_ind]
      exact_mod_cast (hi.part _ _).1.1.card_le.trans (hi.part _ _).1.2
    · refine disjoint_left.1 h1.2.1 h2 (mem_biUnion.2 ⟨z, by simpa using hz, ?_⟩)
      rw [leak_fg sc st H.1.1]; exact H.2.1
  · rw [sum_eq_zero fun j _ => sum_eq_zero fun U' _ => ind_neg fun H => h ⟨j, H.1, H.2.1⟩]
    positivity

lemma lky_nonneg (st : State X (Om X Y M R0 R pa)) (n b y U U') : 0 ≤ sc.lky st n b y U U' :=
  Law.rat_nonneg _ _ _ (fun _ => sum_nonneg fun _ _ => ind_nonneg _)
    fun _ => sum_nonneg fun _ _ => ind_nonneg _

lemma lky_sum {st : State X (Om X Y M R0 R pa)} {m : ℕ} (hi : sc.Inv st m) (n b y) :
    ∑ p : Finset X × Finset X, sc.lky st n b y p.1 p.2 ≤ pa.k ^ 2 := by
  simp only [lky]
  rw [← Law.rat_sum]
  refine Law.rat_le _ _ _ (by positivity) (fun _ => sum_nonneg fun _ _ => ind_nonneg _) fun ω _ => ?_
  rw [sum_comm, nY, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [← and_assoc (a := sc.okTypical st n j ω), ← mem_product, ind_and' (_ ∧ _)]
  rw [← mul_sum, sum_ind, card_product, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (ind_nonneg _)
  have := hi.leak_card ω (ω.pool n j)
  exact_mod_cast (Nat.mul_le_mul this this).trans_eq (sq _).symm

lemma E_fg (s : Fin pa.S) (j) : ((sc.PO pa).E fun ω => ind (sc.fg s j ω)) = sc.gam pa / 3 := by
  rw [sc.PO_set (.inr (s, .inl j)), gam, Ef, div_eq_mul_inv, ← Law.E_mul']
  congr 1; funext ω
  have : ∀ c, sc.good (ω.set (.inr (s, .inl j)) c) = sc.good ω := fun c =>
    (sc.h0_congr (ω := ω) (ω' := ω.set (.inr (s, .inl j)) c) rfl rfl fun i => ω.set_cell_ne (by simp) c).2.2.2.1
  simp only [fg, Om.pool_eq, Om.set_cell, this, cell_E, Law.E_const, ind_and', Law.E_mul']
  rw [Law.E_mul, mul_comm]
  congr 1
  simp [Law.E, Law.unif, ind]
end CountingWeights
end PlainSigFloors
