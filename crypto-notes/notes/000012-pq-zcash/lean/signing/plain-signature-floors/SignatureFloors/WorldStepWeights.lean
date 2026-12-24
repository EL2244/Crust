-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldCamouflageLeak
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]
namespace CountingWeights
open Scheme

variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} (s : Fin pa.S) (c : Fin pa.np)

def TS (ω : (Om X Y M R0 R pa)) : Finset (Fin pa.mp) := univ.filter fun i => sc.fg s (c, i) ω
def Wi (ω : (Om X Y M R0 R pa)) (i : Fin pa.mp) : Finset X := sc.W ω (ω.pool s (c, i)).1
def BB (n : ℕ) (ω : (Om X Y M R0 R pa)) : Fam X := sc.ClT (sc.St pa n) s c ω
def Unl (n : Fin pa.S) (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∃ U ∈ (sc.St pa n).pi ω (Wi sc s c ω i), ∃ U' ∈ (sc.St pa n).pi ω (Wi sc s c ω i),
    sc.linkP (sc.St pa n) n ω (Wi sc s c ω i) U U' ∧
      ∀ c', ¬ pa.dl ≤ hl sc s c n ω (BB sc s c n ω) c' U U'
def l1 (pa : Par) : ℝ := Real.log (pa.S * pa.np * pa.k / pa.dl)
def l2 (pa : Par) : ℝ := Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2)

variable {sc}
lemma mem_BB {n ω U} : U ∈ BB sc s c n ω ↔ ∃ i ∈ TS sc s c ω, U ∈ (sc.St pa n).pi ω (Wi sc s c ω i) := by
  simp only [BB, ClT, mem_ClA, isTest_iff, TS, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨c', i⟩, ⟨rfl, h1⟩, h2⟩
    have hg : sc.good ω (ω.pool s (c', i)).1 := by
      by_contra hg; simp [leak, hg] at h2
    exact ⟨i, ⟨h1, hg⟩, by rwa [leak_fg sc _ ⟨h1, hg⟩] at h2⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨(c, i), ⟨rfl, h1.1⟩, by rwa [leak_fg sc _ h1]⟩
lemma Wi_card {ω i} (h : i ∈ TS sc s c ω) : (Wi sc s c ω i).card ≤ pa.k := (mem_filter.1 h).2.2.2
lemma BB_card (h : sc.Hyp pa) {n} (hn : n ≤ pa.S) (ω) :
    (BB sc s c n ω).card ≤ pa.k * (TS sc s c ω).card := by
  have : BB sc s c n ω = (TS sc s c ω).biUnion fun i => (sc.St pa n).pi ω (Wi sc s c ω i) := by
    ext U; rw [mem_BB, mem_biUnion]
  rw [this, mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun i hi =>
    ((sc.inv h n hn).part _ _).card_le.trans (Wi_card s c hi)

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

def stp (sc : Scheme X Y M R0 R SK PK S) (s : Fin pa.S) (c : Fin pa.np) (ω : (Om X Y M R0 R pa)) (n : Fin pa.S) : ℝ :=
  (2 * (pa.k * (TS sc s c ω).card) + 1) / pa.S + ∑ i ∈ TS sc s c ω,
    ((2 * Real.log pa.S + l1 pa) * ind (sc.Link (sc.St pa n) n ω (Wi sc s c ω i))
      + l2 pa * ind ((n : ℕ) < s ∧ Unl sc s c n i ω))

lemma step (h : sc.Hyp pa) (n : Fin pa.S) (hn : (n : ℕ) < s) (ω : (Om X Y M R0 R pa)) :
    Ref (BB sc s c n ω) (BB sc s c (n + 1) ω) ∧
    0 < tog (odds sc s c n ω (BB sc s c n ω)) (BB sc s c n ω) (BB sc s c (n + 1) ω) ∧
    -Real.log (tog (odds sc s c n ω (BB sc s c n ω)) (BB sc s c n ω) (BB sc s c (n + 1) ω))
      ≤ stp sc s c ω n := by
  obtain ⟨a1, a2, a3, g0, g1, g2, p1, p2, r0, r1, r2⟩ := nums c h
  have hi := sc.inv h n n.2.le
  have hp := fun W => hi.next_pi (s := n) (x := sc.pick (sc.St pa n) n) ω W
  rw [← St_succ] at hp
  refine ⟨fun U hU => ?_, ?_⟩
  · obtain ⟨i, h1, h2⟩ := (mem_BB s c).1 hU
    obtain ⟨U', h3, h4⟩ := (hp _).2.2 U h2
    exact ⟨U', (mem_BB s c).2 ⟨i, h1, h3⟩, h4⟩
  simp only [odds, dif_pos n.2, Fin.eta]
  set B := BB sc s c n ω with hB
  set u := odd pa (hl sc s c n ω B) B with hu
  have ug : ∀ Z, 0 ≤ -Real.log (u Z) := fun Z => by
    rw [hu]; unfold odd; split_ifs
    · linarith
    · linarith
    · linarith
    · simp
  have uB : ∀ Z ∈ B, u Z = 1 / pa.S := fun Z hZ => if_pos hZ
  have uP : ∀ U ∈ B, ∀ U' ∈ B, 0 < u (U ∪ U') ∧
      -Real.log (u (U ∪ U')) ≤ l1 pa + l2 pa * ind (∀ c', ¬ pa.dl ≤ hl sc s c n ω B c' U U') := by
    intro U hU U' hU'
    have q := mul_nonneg g2 (ind_nonneg (∀ c', ¬ pa.dl ≤ hl sc s c n ω B c' U U'))
    rw [hu]; unfold odd; split_ifs with h1 h2 h3
    · exact ⟨by positivity, by linarith⟩
    · exact ⟨p1, by linarith⟩
    · refine ⟨p2, ?_⟩
      rw [ind_pos fun c' hc => h2 (mem_image.2 ⟨(U, U'),
        mem_filter.2 ⟨mem_product.2 ⟨hU, hU'⟩, c', hc⟩, rfl⟩)]
      linarith
    · exact absurd (mem_image.2 ⟨(U, U'), mem_product.2 ⟨hU, hU'⟩, rfl⟩) h3
  let t : Fin pa.mp → Fam X := fun i =>
    symmDiff ((sc.St pa n).pi ω (Wi sc s c ω i)) ((sc.St pa (n + 1)).pi ω (Wi sc s c ω i))
  have cov : ∀ Z ∈ symmDiff B (BB sc s c (n + 1) ω), ∃ i ∈ TS sc s c ω, Z ∈ t i := by
    intro Z hZ
    rcases mem_symmDiff.1 hZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨i, h3, h4⟩ := (mem_BB s c).1 h1
      exact ⟨i, h3, mem_symmDiff.2 (Or.inl ⟨h4, fun e => h2 ((mem_BB s c).2 ⟨i, h3, e⟩)⟩)⟩
    · obtain ⟨i, h3, h4⟩ := (mem_BB s c).1 h1
      exact ⟨i, h3, mem_symmDiff.2 (Or.inr ⟨h4, fun e => h2 ((mem_BB s c).2 ⟨i, h3, e⟩)⟩)⟩
  have one : ∀ i ∈ TS sc s c ω, (∀ Z ∈ t i, 0 < u Z) ∧ ∑ Z ∈ t i, -Real.log (u Z) ≤
      (2 * Real.log pa.S + l1 pa) * ind (sc.Link (sc.St pa n) n ω (Wi sc s c ω i))
      + l2 pa * ind ((n : ℕ) < s ∧ Unl sc s c n i ω) := by
    intro i hT
    by_cases hL : sc.Link (sc.St pa n) n ω (Wi sc s c ω i)
    · obtain ⟨-, U, hU, U', hU', -, hlk, e⟩ := (hp _).2.1 hL
      have b1 : U ∈ B := (mem_BB s c).2 ⟨i, hT, hU⟩
      have b2 : U' ∈ B := (mem_BB s c).2 ⟨i, hT, hU'⟩
      have sub : ∀ Z ∈ t i, Z = U ∨ Z = U' ∨ Z = U ∪ U' := by
        intro Z hZ
        simp only [t, e, mem_symmDiff, mem_insert, mem_erase] at hZ
        tauto
      refine ⟨fun Z hZ => ?_, ?_⟩
      · rcases sub Z hZ with rfl | rfl | rfl
        · rw [uB _ b1]; positivity
        · rw [uB _ b2]; positivity
        · exact (uP U b1 U' b2).1
      · have := sum_cover (range 3) (fun j => {if j = 0 then U else if j = 1 then U' else U ∪ U'})
          (t i) _ ug fun Z hZ => by
            rcases sub Z hZ with rfl | rfl | rfl
            · exact ⟨0, by simp, by simp⟩
            · exact ⟨1, by simp, by simp⟩
            · exact ⟨2, by simp, by simp⟩
        simp only [sum_singleton, sum_range_succ, sum_range_zero] at this
        simp only [if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          uB _ b1, uB _ b2, r0] at this
        have q := mul_le_mul_of_nonneg_left (ind_mono (q := (n : ℕ) < s ∧ Unl sc s c n i ω)
          fun H => ⟨hn, U, hU, U', hU', hlk, H⟩) g2
        have := (uP U b1 U' b2).2
        rw [ind_pos hL]; linarith
    · have : t i = ∅ := by simp only [t, (hp _).1 hL, symmDiff_self, bot_eq_empty]
      rw [this, ind_neg hL]
      exact ⟨by simp, by simpa using mul_nonneg g2 (ind_nonneg _)⟩
  obtain ⟨t1, t2⟩ := tog_log (u := u) (odd_nonneg h _ _) fun Z hZ => by
    obtain ⟨i, h1, h2⟩ := cov Z hZ
    exact (one i h1).1 Z h2
  refine ⟨t1, t2.trans ?_⟩
  have hc := BB_card s c h n.2.le ω
  have s1 := (sum_cover _ t _ _ ug cov).trans (sum_le_sum fun i hT => (one i hT).2)
  have s2 := odd_sum c h (hl sc s c n ω B) (fun _ _ _ => lk_nonneg ..) (fun _ _ => lk_sum sc hi ..) B
    (hc.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (TS sc s c ω))))
  have s3 : (2 * (B.card : ℝ) + 1) / pa.S ≤ (2 * (pa.k * (TS sc s c ω).card) + 1) / pa.S := by
    have : (B.card : ℝ) ≤ pa.k * (TS sc s c ω).card := by exact_mod_cast hc
    gcongr
  unfold stp; linarith

lemma stepInitial (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ω : (Om X Y M R0 R pa)) :
    0 < cd sc s c a ω 0 (BB sc s c 0 ω) ∧ -Real.log (cd sc s c a ω 0 (BB sc s c 0 ω))
      ≤ a * pa.d + pa.k * (TS sc s c ω).card * Real.log (1 / a) := by
  have e : symmDiff ∅ (BB sc s c 0 ω) = BB sc s c 0 ω := bot_symmDiff _
  have hu : ∀ Z ∈ BB sc s c 0 ω, odd0 a (sc.U0 ω) Z = a := fun Z hZ => by
    obtain ⟨i, -, h2⟩ := (mem_BB s c).1 hZ
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h2
    exact if_pos (mem_image_of_mem _ (mem_inter.1 hx).2)
  obtain ⟨t1, t2⟩ := tog_log (odd0_nonneg ha (sc.U0 ω)) (B := ∅) (B' := BB sc s c 0 ω)
    fun Z hZ => by rw [hu Z (e ▸ hZ)]; exact ha
  refine ⟨t1, t2.trans ?_⟩
  rw [e, sum_congr rfl fun Z hZ => by rw [hu Z hZ]]
  have hc : ((BB sc s c 0 ω).card : ℝ) ≤ pa.k * (TS sc s c ω).card := by
    exact_mod_cast BB_card s c h (Nat.zero_le _) ω
  have hd : (((sc.U0 ω).image fun x => ({x} : Finset X)).card : ℝ) ≤ pa.d := by
    exact_mod_cast card_image_le.trans ((card_le_card sdiff_subset).trans (sc.dom_card h ω _))
  have hl : 0 ≤ -Real.log a := neg_nonneg.2 (Real.log_nonpos ha.le ha1)
  simp only [odd0, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, one_div, Real.log_inv]
  nlinarith
end CountingWeights
end PlainSigFloors
