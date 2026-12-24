-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LeakCamouflage
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable {tok : Finset ℕ}
namespace CountingWeights
open Scheme

variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} (s : Fin pa.S) (c : Fin pa.np)

def TS (ω : (Om X Y M R0 R pa)) : Finset (Fin pa.mp) := univ.filter fun i => sc.fg s (c, i) ω
def Wi (ω : (Om X Y M R0 R pa)) (i : Fin pa.mp) : Finset X := sc.W ω (ω.pool s (c, i)).1
variable (tok)
def BB (n : ℕ) (ω : (Om X Y M R0 R pa)) : Fam X := sc.ClT (sc.St pa tok n) s c ω
def LP (st : State X (Om X Y M R0 R pa)) (n : Fin pa.S) (b : View X Y M R0 R pa) : Option X → Finset X → Finset X → Prop
  | none, U, U' => pa.dl ≤ sc.lk st n b U U'
  | some y, U, U' => 1 / (4 * pa.k ^ 2) ≤ sc.lky st n b y U U'
def Unl (n : Fin pa.S) (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∃ o ∈ insertNone (Wi sc s c ω i),
  ∃ U ∈ (sc.St pa tok n).pi ω (Wi sc s c ω i), ∃ U' ∈ (sc.St pa tok n).pi ω (Wi sc s c ω i),
    LP sc (sc.St pa tok n) n (sc.view (sc.St pa tok n) n
      (sc.Cl (sc.St pa tok n) n ω ∪ (sc.St pa tok n).pi ω (Wi sc s c ω i)) ω) o U U' ∧
      ∀ c', ¬ LP sc (sc.St pa tok n) n (hw tok sc s c n ω (BB tok sc s c n ω) c') o U U'
def l3 (pa : Par) (a : ℝ) : ℝ := Real.log (4 * pa.S * pa.np * pa.k ^ 4 / a)
def l1 (pa : Par) : ℝ := Real.log (pa.S * pa.np * pa.k / pa.dl)
def l2 (pa : Par) : ℝ := Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2)

def Phi (pa : Par) (a : ℝ) (τ : Fam X) : ℝ :=
  (2 * Real.log pa.S + l1 pa + l3 pa a) * (τ.biUnion id).card - (2 * Real.log pa.S + l1 pa) * τ.card

variable {sc tok}
lemma mem_BB {n ω U} : U ∈ BB tok sc s c n ω ↔ ∃ i ∈ TS sc s c ω, U ∈ (sc.St pa tok n).pi ω (Wi sc s c ω i) := by
  simp only [BB, ClT, mem_ClA, isTest_iff, TS, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨c', i⟩, ⟨rfl, h1⟩, h2⟩
    have hg : sc.good ω (ω.pool s (c', i)).1 := by
      by_contra hg; simp [leak, hg] at h2
    exact ⟨i, ⟨h1, hg⟩, by rwa [leak_fg sc _ ⟨h1, hg⟩] at h2⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨(c, i), ⟨rfl, h1.1⟩, by rwa [leak_fg sc _ h1]⟩
lemma BB_card (h : sc.Hyp pa) {n} (hn : n ≤ pa.S) (ω) :
    (BB tok sc s c n ω).card ≤ pa.k * (TS sc s c ω).card := by
  have : BB tok sc s c n ω = (TS sc s c ω).biUnion fun i => (sc.St pa tok n).pi ω (Wi sc s c ω i) := by
    ext U; rw [mem_BB, mem_biUnion]
  rw [this, mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun i hi =>
    ((sc.inv h tok n hn).part _ _).1.1.card_le.trans ((sc.inv h tok n hn).part _ _).1.2

include c in
lemma nums (h : sc.Hyp pa) : (1 : ℝ) ≤ pa.S ∧ (1 : ℝ) ≤ pa.np ∧ (1 : ℝ) ≤ pa.k ∧
    0 ≤ Real.log pa.S ∧ Real.log pa.S ≤ l1 pa ∧ 0 ≤ l2 pa ∧ 0 < u1 pa ∧ 0 < u2 pa ∧
    -Real.log (1 / pa.S) = Real.log pa.S ∧ -Real.log (u1 pa) = l1 pa ∧ -Real.log (u2 pa) = l2 pa := by
  have a1 : (1 : ℝ) ≤ pa.S := by exact_mod_cast h.hS
  have a2 : (1 : ℝ) ≤ pa.np := by exact_mod_cast c.pos
  have a3 : (1 : ℝ) ≤ pa.k := by exact_mod_cast h.hk
  have := h.dl
  refine ⟨a1, a2, a3, Real.log_nonneg a1, Real.log_le_log (by linarith) ?_, Real.log_nonneg ?_,
    by unfold u1; positivity, by unfold u2; positivity, by simp, ?_, ?_⟩
  · rw [le_div_iff₀ this, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.dl1.trans (one_le_mul_of_one_le_of_one_le a2 a3)) (by linarith)
  · refine one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ ?_)
    have : (0 : ℝ) ≤ pa.k * pa.mp := by positivity
    linarith
  · rw [← Real.log_inv, u1, inv_div, l1]
  · rw [← Real.log_inv, u2, one_div, inv_inv, l2]

include c in
lemma odd_sum (h : sc.Hyp pa) (l : Fin pa.np → Finset X → Finset X → ℝ) (l0 : ∀ a U U', 0 ≤ l a U U')
    (ls : ∀ a U, ∑ U', l a U U' ≤ pa.k) (B : Fam X) (hB : B.card ≤ pa.k * pa.mp) :
    ∑ Z, odd pa l B Z ≤ (2 * B.card + 1) / pa.S := by
  obtain ⟨a1, a2, a3, -, -, -, p1, p2, -⟩ := nums c h
  have hd := h.dl
  set LP := (B ×ˢ B).filter fun p => ∃ c', pa.dl ≤ l c' p.1 p.2 with hLP
  have e1 : ∑ Z, odd pa l B Z ≤ ∑ Z, (1 / pa.S * ind (Z ∈ B)
      + u1 pa * ind (Z ∈ LP.image fun p => p.1 ∪ p.2)
      + u2 pa * ind (Z ∈ (B ×ˢ B).image fun p => p.1 ∪ p.2)) := by
    refine sum_le_sum fun Z _ => ?_
    have q0 := mul_nonneg (show (0 : ℝ) ≤ 1 / pa.S by positivity) (ind_nonneg (Z ∈ B))
    have q1 := mul_nonneg p1.le (ind_nonneg (Z ∈ LP.image fun p => p.1 ∪ p.2))
    have q2 := mul_nonneg p2.le (ind_nonneg (Z ∈ (B ×ˢ B).image fun p => p.1 ∪ p.2))
    unfold odd
    split_ifs with h1 h2 h3
    · rw [ind_pos h1]; linarith
    · rw [ind_pos h2]; linarith
    · rw [ind_pos h3]; linarith
    · linarith
  simp only [sum_add_distrib, ← mul_sum, sum_ind] at e1
  have e2 : (LP.card : ℝ) * pa.dl ≤ B.card * (pa.np * pa.k) := by
    calc _ = ∑ _p ∈ LP, pa.dl := by simp
      _ ≤ ∑ p ∈ LP, ∑ a, l a p.1 p.2 := sum_le_sum fun p hp => by
          obtain ⟨a, ha⟩ := (mem_filter.1 hp).2
          exact ha.trans (single_le_sum (f := fun a => l a p.1 p.2) (fun _ _ => l0 _ _ _) (mem_univ a))
      _ ≤ ∑ p ∈ B ×ˢ univ, ∑ a, l a p.1 p.2 := sum_le_sum_of_subset_of_nonneg
          (fun p hp => mem_product.2 ⟨(mem_product.1 (mem_filter.1 hp).1).1, mem_univ _⟩)
          fun _ _ _ => sum_nonneg fun _ _ => l0 _ _ _
      _ ≤ ∑ _U ∈ B, ∑ _a : Fin pa.np, (pa.k : ℝ) := by
          rw [sum_product]
          refine sum_le_sum fun U _ => ?_
          rw [sum_comm]; exact sum_le_sum fun a _ => ls a U
      _ = _ := by simp
  have e3 : ((LP.image fun p => p.1 ∪ p.2).card : ℝ) ≤ LP.card := by exact_mod_cast card_image_le
  have e4 : (((B ×ˢ B).image fun p => p.1 ∪ p.2).card : ℝ) ≤ (pa.k * pa.mp + 1) ^ 2 := by
    have := card_image_le (s := B ×ˢ B) (f := fun p => p.1 ∪ p.2)
    rw [card_product] at this
    have h2 : B.card * B.card ≤ (pa.k * pa.mp + 1) ^ 2 := by nlinarith
    exact_mod_cast this.trans h2
  have e5 : u1 pa * LP.card ≤ B.card / pa.S := by
    rw [u1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e6 : u2 pa * (pa.k * pa.mp + 1) ^ 2 = 1 / pa.S := by rw [u2]; field_simp
  have e7 := mul_le_mul_of_nonneg_left e3 p1.le
  have e8 := mul_le_mul_of_nonneg_left e4 p2.le
  have : (2 * (B.card : ℝ) + 1) / pa.S = 1 / pa.S * B.card + B.card / pa.S + 1 / pa.S := by ring
  linarith

include c in
lemma numsStart (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    0 < u3 pa a ∧ u3 pa a ≤ a / pa.S ∧ Real.log pa.S ≤ l3 pa a ∧ -Real.log (u3 pa a) = l3 pa a := by
  obtain ⟨a1, a2, a3, -⟩ := nums c h
  have k4 : (1 : ℝ) ≤ pa.np * pa.k ^ 4 := one_le_mul_of_one_le_of_one_le a2 (one_le_pow₀ a3)
  have e : (pa.S : ℝ) ≤ 4 * pa.S * pa.np * pa.k ^ 4 := by nlinarith
  refine ⟨by unfold u3; positivity, div_le_div_of_nonneg_left ha.le (by linarith) e,
    Real.log_le_log (by linarith) ?_, by rw [← Real.log_inv, u3, inv_div, l3]⟩
  rw [le_div_iff₀ ha]; nlinarith

include c in
lemma oddT_sum (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (l : Fin pa.np → X → Finset X → Finset X → ℝ) (l0 : ∀ c' y U U', 0 ≤ l c' y U U')
    (ls : ∀ c' y, ∑ p : Finset X × Finset X, l c' y p.1 p.2 ≤ pa.k ^ 2) (U0 : Finset X)
    (hU : U0.card ≤ pa.d) (B : Fam X) (hB : B.card ≤ pa.k * pa.mp) :
    ∑ Z, oddT pa a l U0 B Z ≤ (B.card + 3 * a * pa.d) / pa.S := by
  obtain ⟨a1, a2, a3, -, -, -, -, p2, -⟩ := nums c h
  obtain ⟨p3, p4, -⟩ := numsStart c h ha ha1
  have hU' : (U0.card : ℝ) ≤ pa.d := by exact_mod_cast hU
  set LQ := (U0 ×ˢ B ×ˢ B).filter fun p => ∃ c', 1 / (4 * pa.k ^ 2) ≤ l c' p.1 p.2.1 p.2.2 with hLQ
  have e1 : ∑ Z, oddT pa a l U0 B Z ≤ ∑ Z, (1 / pa.S * ind (Z ∈ B)
      + u3 pa a * ind (Z ∈ U0.image fun x => ({x} : Finset X))
      + u3 pa a * ind (Z ∈ LQ.image fun p => insert p.1 (p.2.1 ∪ p.2.2))
      + u3 pa a * u2 pa * ind (Z ∈ (U0 ×ˢ B ×ˢ B).image fun p => insert p.1 (p.2.1 ∪ p.2.2))) := by
    refine sum_le_sum fun Z _ => ?_
    have q0 := mul_nonneg (show (0 : ℝ) ≤ 1 / pa.S by positivity) (ind_nonneg (Z ∈ B))
    have q1 := mul_nonneg p3.le (ind_nonneg (Z ∈ U0.image fun x => ({x} : Finset X)))
    have q2 := mul_nonneg p3.le (ind_nonneg (Z ∈ LQ.image fun p => insert p.1 (p.2.1 ∪ p.2.2)))
    have q3 := mul_nonneg (mul_pos p3 p2).le
      (ind_nonneg (Z ∈ (U0 ×ˢ B ×ˢ B).image fun p => insert p.1 (p.2.1 ∪ p.2.2)))
    unfold oddT
    split_ifs with h1 h2 h3 h4
    · rw [ind_pos h1]; linarith
    · rw [ind_pos h2]; linarith
    · rw [ind_pos h3]; linarith
    · rw [ind_pos h4]; linarith
    · linarith
  simp only [sum_add_distrib, ← mul_sum, sum_ind] at e1
  have e2 : (LQ.card : ℝ) * (1 / (4 * pa.k ^ 2)) ≤ U0.card * (pa.np * pa.k ^ 2) := by
    calc _ = ∑ _p ∈ LQ, (1 / (4 * pa.k ^ 2) : ℝ) := by simp
      _ ≤ ∑ p ∈ LQ, ∑ c', l c' p.1 p.2.1 p.2.2 := sum_le_sum fun p hp => by
          obtain ⟨c', hc⟩ := (mem_filter.1 hp).2
          exact hc.trans (single_le_sum (f := fun c' => l c' p.1 p.2.1 p.2.2)
            (fun _ _ => l0 _ _ _ _) (mem_univ c'))
      _ ≤ ∑ p ∈ U0 ×ˢ (univ : Finset (Finset X × Finset X)), ∑ c', l c' p.1 p.2.1 p.2.2 :=
          sum_le_sum_of_subset_of_nonneg
          (fun p hp => mem_product.2 ⟨(mem_product.1 (mem_filter.1 hp).1).1, mem_univ _⟩)
          fun _ _ _ => sum_nonneg fun _ _ => l0 _ _ _ _
      _ ≤ ∑ _y ∈ U0, ∑ _a : Fin pa.np, (pa.k : ℝ) ^ 2 := by
          rw [sum_product]
          refine sum_le_sum fun y _ => ?_
          rw [sum_comm]; exact sum_le_sum fun c' _ => ls c' y
      _ = _ := by simp
  have e0 : ((U0.image fun x => ({x} : Finset X)).card : ℝ) ≤ pa.d := by
    exact_mod_cast card_image_le.trans hU
  have e3 : ((LQ.image fun p => insert p.1 (p.2.1 ∪ p.2.2)).card : ℝ) ≤ pa.d * (4 * pa.np * pa.k ^ 4) := by
    refine le_trans (b := (LQ.card : ℝ)) (by exact_mod_cast card_image_le) ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)] at e2
    refine e2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hU' (le_of_eq (by ring)) (by positivity) (by positivity)
  have e4 : (((U0 ×ˢ B ×ˢ B).image fun p => insert p.1 (p.2.1 ∪ p.2.2)).card : ℝ)
      ≤ pa.d * (pa.k * pa.mp + 1) ^ 2 := by
    have := card_image_le (s := U0 ×ˢ B ×ˢ B) (f := fun p => insert p.1 (p.2.1 ∪ p.2.2))
    rw [card_product, card_product] at this
    have h2 : B.card * B.card ≤ (pa.k * pa.mp + 1) ^ 2 := by nlinarith
    exact_mod_cast this.trans (Nat.mul_le_mul hU h2)
  have e5 := mul_le_mul p4 e0 (by positivity) (by positivity)
  have e6 := mul_le_mul_of_nonneg_left e3 p3.le
  have e7 : u3 pa a * (pa.d * (4 * pa.np * pa.k ^ 4)) = a / pa.S * pa.d := by rw [u3]; field_simp
  have e8 := mul_le_mul_of_nonneg_left e4 (mul_pos p3 p2).le
  have e9 : u3 pa a * u2 pa * (pa.d * (pa.k * pa.mp + 1) ^ 2) = u3 pa a * (pa.d / pa.S) := by
    rw [u2]; field_simp
  have e10 : u3 pa a * (pa.d / pa.S) ≤ a / pa.S * pa.d :=
    mul_le_mul p4 (div_le_self (by positivity) a1) (by positivity) (by positivity)
  have : ((B.card : ℝ) + 3 * a * pa.d) / pa.S = 1 / pa.S * B.card + 3 * (a / pa.S * pa.d) := by ring
  linarith

omit [Fintype X] in
lemma three {t : Fam X} {g : Finset X → ℝ} (hg : ∀ Z, 0 ≤ g Z) {A B C : Finset X}
    (sub : ∀ Z ∈ t, Z = A ∨ Z = B ∨ Z = C) : ∑ Z ∈ t, g Z ≤ g A + g B + g C := by
  have := sum_cover (range 3) (fun j => {if j = 0 then A else if j = 1 then B else C})
    t _ hg fun Z hZ => by
      rcases sub Z hZ with rfl | rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
  simpa [sum_range_succ] using this

lemma oneL (h : sc.Hyp pa) (a : ℝ) (n : Fin pa.S) (ht : (n : ℕ) ∉ tok) (ω : (Om X Y M R0 R pa)) :
    let B := BB tok sc s c n ω
    let u := odd pa (hl tok sc s c n ω B) B
    (∀ Z, 0 ≤ -Real.log (u Z)) ∧ ∀ i ∈ TS sc s c ω,
    let τ := (sc.St pa tok n).pi ω (Wi sc s c ω i)
    let τ' := (sc.St pa tok (n + 1)).pi ω (Wi sc s c ω i)
    (∀ Z ∈ symmDiff τ τ', 0 < u Z) ∧ ∑ Z ∈ symmDiff τ τ', -Real.log (u Z) ≤
      Phi pa a τ' - Phi pa a τ + l2 pa * ind (Unl tok sc s c n i ω) := by
  intro B u
  obtain ⟨a1, a2, a3, g0, g1, g2, p1, p2, r0, r1, r2⟩ := nums c h
  have hi := sc.inv h tok n n.2.le
  have hp := fun W => hi.next_pi (s := n) (x := sc.pick (sc.St pa tok n) n) ω W
  have e0 : sc.next (sc.St pa tok n) n (sc.pick (sc.St pa tok n) n) = sc.St pa tok (n + 1) := by
    simp only [St_succ, ht, nextB_false]
  rw [e0] at hp
  have ug : ∀ Z, 0 ≤ -Real.log (u Z) := fun Z => by
    simp only [u]; unfold odd; split_ifs
    · linarith
    · linarith
    · linarith
    · simp
  have uB : ∀ Z ∈ B, u Z = 1 / pa.S := fun Z hZ => if_pos hZ
  have uP : ∀ U ∈ B, ∀ U' ∈ B, 0 < u (U ∪ U') ∧
      -Real.log (u (U ∪ U')) ≤ l1 pa + l2 pa * ind (∀ c', ¬ pa.dl ≤ hl tok sc s c n ω B c' U U') := by
    intro U hU U' hU'
    have q := mul_nonneg g2 (ind_nonneg (∀ c', ¬ pa.dl ≤ hl tok sc s c n ω B c' U U'))
    simp only [u]; unfold odd; split_ifs with h1 h2 h3
    · exact ⟨by positivity, by linarith⟩
    · exact ⟨p1, by linarith⟩
    · refine ⟨p2, ?_⟩
      rw [ind_pos fun c' hc => h2 (mem_image.2 ⟨(U, U'),
        mem_filter.2 ⟨mem_product.2 ⟨hU, hU'⟩, c', hc⟩, rfl⟩)]
      linarith
    · exact absurd (mem_image.2 ⟨(U, U'), mem_product.2 ⟨hU, hU'⟩, rfl⟩) h3
  refine ⟨ug, fun i hT => ?_⟩
  intro τ τ'
  by_cases hL : sc.Link (sc.St pa tok n) n ω (Wi sc s c ω i)
  · obtain ⟨hc, U, hU, U', hU', hne, hlk, e⟩ := (hp _).2.1 hL
    have b1 : U ∈ B := (mem_BB s c).2 ⟨i, hT, hU⟩
    have b2 : U' ∈ B := (mem_BB s c).2 ⟨i, hT, hU'⟩
    have sub : ∀ Z ∈ symmDiff τ τ', Z = U ∨ Z = U' ∨ Z = U ∪ U' := by
      intro Z hZ
      simp only [τ, τ', e, mem_symmDiff, mem_insert, mem_erase] at hZ
      tauto
    refine ⟨fun Z hZ => ?_, ?_⟩
    · rcases sub Z hZ with rfl | rfl | rfl
      · rw [uB _ b1]; positivity
      · rw [uB _ b2]; positivity
      · exact (uP U b1 U' b2).1
    · have t3 := three ug sub
      simp only [uB _ b1, uB _ b2, r0] at t3
      have q := mul_le_mul_of_nonneg_left (ind_mono (q := Unl tok sc s c n i ω)
        (p := ∀ c', ¬ pa.dl ≤ hl tok sc s c n ω B c' U U')
        fun H => ⟨none, by simp, U, hU, U', hU', hlk, H⟩) g2
      have := (uP U b1 U' b2).2
      have hu : τ'.biUnion id = τ.biUnion id := by
        simp only [τ', e]; exact ((hi.part ω _).1.1.merge hU hU' hne).1.union
      have hc' : (τ.card : ℝ) = τ'.card + 1 := by exact_mod_cast hc.symm
      simp only [Phi, hu, hc']; linarith
  · have : τ' = τ := (hp _).1 hL
    rw [this, symmDiff_self, bot_eq_empty]
    exact ⟨by simp, by simpa using mul_nonneg g2 (ind_nonneg _)⟩

lemma oneT (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (n : Fin pa.S) (ht : (n : ℕ) ∈ tok)
    (ω : (Om X Y M R0 R pa)) :
    let B := BB tok sc s c n ω
    let u := oddT pa a (hy tok sc s c n ω B) (sc.U0 ω) B
    (∀ Z, 0 ≤ -Real.log (u Z)) ∧ ∀ i ∈ TS sc s c ω,
    let τ := (sc.St pa tok n).pi ω (Wi sc s c ω i)
    let τ' := (sc.St pa tok (n + 1)).pi ω (Wi sc s c ω i)
    (∀ Z ∈ symmDiff τ τ', 0 < u Z) ∧ ∑ Z ∈ symmDiff τ τ', -Real.log (u Z) ≤
      Phi pa a τ' - Phi pa a τ + l2 pa * ind (Unl tok sc s c n i ω) := by
  intro B u
  obtain ⟨a1, a2, a3, g0, g1, g2, p1, p2, r0, r1, r2⟩ := nums c h
  obtain ⟨p3, -, g3, r3⟩ := numsStart c h ha ha1
  have r4 : -Real.log (u3 pa a * u2 pa) = l3 pa a + l2 pa := by
    rw [Real.log_mul p3.ne' p2.ne']; linarith
  have hi := sc.inv h tok n n.2.le
  have ug : ∀ Z, 0 ≤ -Real.log (u Z) := fun Z => by
    simp only [u]; unfold oddT; split_ifs
    · linarith
    · linarith
    · linarith
    · linarith
    · simp
  have uB : ∀ Z ∈ B, u Z = 1 / pa.S := fun Z hZ => if_pos hZ
  have uS : ∀ y ∈ sc.U0 ω, 0 < u {y} ∧ -Real.log (u {y}) ≤ l3 pa a := by
    intro y hy
    simp only [u]; unfold oddT
    rw [if_pos (mem_image_of_mem (fun x => ({x} : Finset X)) hy)]
    split_ifs
    · exact ⟨by positivity, by linarith⟩
    · exact ⟨p3, by linarith⟩
  have uP : ∀ y ∈ sc.U0 ω, ∀ U ∈ B, ∀ U' ∈ B, 0 < u (insert y (U ∪ U')) ∧
      -Real.log (u (insert y (U ∪ U'))) ≤ l3 pa a
        + l2 pa * ind (∀ c', ¬ 1 / (4 * pa.k ^ 2) ≤ hy tok sc s c n ω B c' y U U') := by
    intro y hy0 U hU U' hU'
    have q := mul_nonneg g2 (ind_nonneg (∀ c', ¬ 1 / (4 * pa.k ^ 2) ≤ hy tok sc s c n ω B c' y U U'))
    have m : (y, U, U') ∈ sc.U0 ω ×ˢ B ×ˢ B := mem_product.2 ⟨hy0, mem_product.2 ⟨hU, hU'⟩⟩
    simp only [u]; unfold oddT; split_ifs with h1 h2 h3 h4
    · exact ⟨by positivity, by linarith⟩
    · exact ⟨p3, by linarith⟩
    · exact ⟨p3, by linarith⟩
    · refine ⟨mul_pos p3 p2, ?_⟩
      rw [ind_pos fun c' hc => h3 (mem_image.2 ⟨(y, U, U'), mem_filter.2 ⟨m, c', hc⟩, rfl⟩)]
      linarith
    · exact absurd (mem_image.2 ⟨(y, U, U'), m, rfl⟩) h4
  refine ⟨ug, fun i hT => ?_⟩
  intro τ τ'
  have q0 := mul_nonneg g2 (ind_nonneg (Unl tok sc s c n i ω))
  have e0 : τ' = tokRule pa.k τ (firstOf (sc.chain ω (Wi sc s c ω i)) (Wi sc s c ω i \ (sc.next (sc.St pa tok n) n
      (sc.pick (sc.St pa tok n) n)).O ω τ)) (sc.tripP (sc.St pa tok n) n ω (Wi sc s c ω i)) := by
    simp only [τ', τ, St_succ, nextB, if_pos ht]
  have hc := tokRule_cases pa.k τ (firstOf (sc.chain ω (Wi sc s c ω i)) (Wi sc s c ω i \ (sc.next (sc.St pa tok n) n
      (sc.pick (sc.St pa tok n) n)).O ω τ)) (sc.tripP (sc.St pa tok n) n ω (Wi sc s c ω i))
  rw [← e0] at hc
  have pp : IsPart (τ.biUnion id) τ := (hi.part ω _).1.1
  rcases hc with ⟨-, e⟩ | ⟨-, y, hy0, H⟩
  · rw [e, symmDiff_self, bot_eq_empty]
    exact ⟨by simp, by simpa using q0⟩
  replace hy0 := firstOf_sub _ _ hy0
  have hy1 : y ∉ τ.biUnion id := fun h => (mem_sdiff.1 hy0).2 (hi.union_O ω _ h)
  have hyW := (mem_sdiff.1 hy0).1
  have hyU : y ∈ sc.U0 ω := (mem_inter.1 hyW).2
  have hci : ((insert y (τ.biUnion id)).card : ℝ) = (τ.biUnion id).card + 1 := by
    exact_mod_cast card_insert_of_notMem hy1
  rcases H with ⟨U, hU, U', hU', hne, hlk, e⟩ | ⟨-, e⟩
  · have b1 : U ∈ B := (mem_BB s c).2 ⟨i, hT, hU⟩
    have b2 : U' ∈ B := (mem_BB s c).2 ⟨i, hT, hU'⟩
    have sub : ∀ Z ∈ symmDiff τ τ', Z = U ∨ Z = U' ∨ Z = insert y (U ∪ U') := by
      intro Z hZ
      simp only [e, mem_symmDiff, mem_insert, mem_erase] at hZ
      tauto
    refine ⟨fun Z hZ => ?_, ?_⟩
    · rcases sub Z hZ with rfl | rfl | rfl
      · rw [uB _ b1]; positivity
      · rw [uB _ b2]; positivity
      · exact (uP y hyU U b1 U' b2).1
    · have t3 := three ug sub
      simp only [uB _ b1, uB _ b2, r0] at t3
      have q := mul_le_mul_of_nonneg_left (ind_mono (q := Unl tok sc s c n i ω)
        (p := ∀ c', ¬ 1 / (4 * pa.k ^ 2) ≤ hy tok sc s c n ω B c' y U U')
        fun H => ⟨some y, by simpa using hyW, U, hU, U', hU', hlk, H⟩) g2
      have := (uP y hyU U b1 U' b2).2
      obtain ⟨c1, c2⟩ := pp.triple hy1 hU hU' hne
      rw [← e] at c1 c2
      have hc' : (τ.card : ℝ) = τ'.card + 1 := by exact_mod_cast c2.symm
      simp only [Phi, c1.union, hci, hc']; linarith
  · obtain ⟨c1, c2⟩ := pp.single hy1
    have hc' : (τ'.card : ℝ) = τ.card + 1 := by rw [e]; exact_mod_cast card_insert_of_notMem c2
    rw [← e] at c1
    have sub : symmDiff τ τ' ⊆ {{y}} := by
      intro Z hZ
      simp only [e, mem_symmDiff, mem_insert, mem_singleton] at hZ ⊢
      tauto
    refine ⟨fun Z hZ => by rw [mem_singleton.1 (sub hZ)]; exact (uS y hyU).1, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg (f := fun Z => -Real.log (u Z)) sub fun Z _ _ => ug Z
    rw [sum_singleton] at this
    have := (uS y hyU).2
    simp only [Phi, c1.union, hci, hc']; linarith

lemma step (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (n : Fin pa.S) (ω : (Om X Y M R0 R pa)) :
    Ref (BB tok sc s c n ω) (BB tok sc s c (n + 1) ω) ∧
    0 < tog (odds tok sc s c a n ω (BB tok sc s c n ω)) (BB tok sc s c n ω) (BB tok sc s c (n + 1) ω) ∧
    -Real.log (tog (odds tok sc s c a n ω (BB tok sc s c n ω)) (BB tok sc s c n ω) (BB tok sc s c (n + 1) ω))
      ≤ (2 * (pa.k * (TS sc s c ω).card) + 1 + 3 * a * pa.d) / pa.S + ∑ i ∈ TS sc s c ω,
        (Phi pa a ((sc.St pa tok (n + 1)).pi ω (Wi sc s c ω i))
          - Phi pa a ((sc.St pa tok n).pi ω (Wi sc s c ω i)) + l2 pa * ind (Unl tok sc s c n i ω)) := by
  have hi := sc.inv h tok n n.2.le
  refine ⟨fun U hU => ?_, ?_⟩
  · obtain ⟨i, h1, h2⟩ := (mem_BB s c).1 hU
    obtain ⟨U', h3, h4⟩ := (sc.pi_le h (Nat.le_succ n) n.2 ω _).1 U h2
    exact ⟨U', (mem_BB s c).2 ⟨i, h1, h3⟩, h4⟩
  set B := BB tok sc s c n ω with hB
  let t : Fin pa.mp → Fam X := fun i =>
    symmDiff ((sc.St pa tok n).pi ω (Wi sc s c ω i)) ((sc.St pa tok (n + 1)).pi ω (Wi sc s c ω i))
  have cov : ∀ Z ∈ symmDiff B (BB tok sc s c (n + 1) ω), ∃ i ∈ TS sc s c ω, Z ∈ t i := by
    intro Z hZ
    rcases mem_symmDiff.1 hZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨i, h3, h4⟩ := (mem_BB s c).1 h1
      exact ⟨i, h3, mem_symmDiff.2 (Or.inl ⟨h4, fun e => h2 ((mem_BB s c).2 ⟨i, h3, e⟩)⟩)⟩
    · obtain ⟨i, h3, h4⟩ := (mem_BB s c).1 h1
      exact ⟨i, h3, mem_symmDiff.2 (Or.inr ⟨h4, fun e => h2 ((mem_BB s c).2 ⟨i, h3, e⟩)⟩)⟩
  have hc := BB_card (tok := tok) s c h n.2.le ω
  have hc1 : B.card ≤ pa.k * pa.mp :=
    hc.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (TS sc s c ω)))
  have hc2 : (B.card : ℝ) ≤ pa.k * (TS sc s c ω).card := by exact_mod_cast hc
  have hc3 : (0 : ℝ) ≤ B.card := by positivity
  have had : 0 ≤ 3 * a * pa.d := by positivity
  have key : ((∀ Z, 0 ≤ -Real.log (odds tok sc s c a n ω B Z)) ∧ ∀ i ∈ TS sc s c ω,
      (∀ Z ∈ t i, 0 < odds tok sc s c a n ω B Z) ∧ ∑ Z ∈ t i, -Real.log (odds tok sc s c a n ω B Z) ≤
        Phi pa a ((sc.St pa tok (n + 1)).pi ω (Wi sc s c ω i))
          - Phi pa a ((sc.St pa tok n).pi ω (Wi sc s c ω i)) + l2 pa * ind (Unl tok sc s c n i ω)) ∧
      ∑ Z, odds tok sc s c a n ω B Z ≤ (2 * (pa.k * (TS sc s c ω).card) + 1 + 3 * a * pa.d) / pa.S := by
    by_cases ht : (n : ℕ) ∈ tok
    · simp only [odds, dif_pos n.2, Fin.eta, if_pos ht]
      refine ⟨oneT s c h ha ha1 n ht ω, (oddT_sum c h ha ha1 (hy tok sc s c n ω B)
        (fun c' => lky_nonneg sc _ n (hw tok sc s c n ω B c'))
        (fun c' => lky_sum sc hi n (hw tok sc s c n ω B c')) _ ((card_le_card sdiff_subset).trans (sc.dom_card h ω _)) B
        hc1).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
    · simp only [odds, dif_pos n.2, Fin.eta, if_neg ht]
      refine ⟨oneL s c h a n ht ω, (odd_sum c h (hl tok sc s c n ω B)
        (fun c' => lk_nonneg sc _ n (hw tok sc s c n ω B c'))
        (fun c' => lk_sum sc hi n (hw tok sc s c n ω B c')) B hc1).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  obtain ⟨⟨ug, one⟩, s2⟩ := key
  obtain ⟨t1, t2⟩ := tog_log (odds_nonneg (tok := tok) s c h ha n ω B) fun Z hZ => by
    obtain ⟨i, h1, h2⟩ := cov Z hZ
    exact (one i h1).1 Z h2
  refine ⟨t1, t2.trans ?_⟩
  have s1 := (sum_cover _ t _ _ ug cov).trans (sum_le_sum fun i hT => (one i hT).2)
  linarith
end CountingWeights
end PlainSigFloors
