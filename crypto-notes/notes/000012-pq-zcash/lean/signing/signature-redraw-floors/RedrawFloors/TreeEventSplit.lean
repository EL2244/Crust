import RedrawFloors.TreeForgeryCases
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma Law.tc_split {Ω β : Type} [Fintype Ω] (P : Law Ω) (F : Ω → β) (W H : Ω → ℝ) (G : β → Ω → ℝ)
    (h : ∀ b, (P.E fun ω => W ω * ind (F ω = b) * G b ω) ≤ P.E fun ω => W ω * ind (F ω = b) * H ω) :
    (P.E fun ω => W ω * G (F ω) ω) ≤ P.E fun ω => W ω * H ω := by
  have key : ∀ G : β → Ω → ℝ, (P.E fun ω => W ω * G (F ω) ω)
      = ∑ b ∈ univ.image F, P.E fun ω => W ω * ind (F ω = b) * G b ω := fun G => by
    rw [← Law.E_sum]; congr 1; funext ω
    rw [sum_eq_single (F ω)]
    · simp [ind]
    · intro b _ hb; simp [ind_neg (Ne.symm hb)]
    · simp
  rw [key G, key fun _ => H]
  exact sum_le_sum fun b _ => h b

namespace Tree
variable {L : ℕ} {B K Y M : Type} [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M]
variable (rI : Y → Fin L → B) (rD : Y → K → B) (r : ℕ)

abbrev PW (L : ℕ) (B K Y M : Type) [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M] :=
  U (Ix L B K Y M) Y
def Phi (ms : List M) (sn : Finset (Addr L B K Y M)) (smp : List (Addr L B K Y M × Y)) (N : ℕ)
    (ω : Wd L B K Y M) : ℝ :=
  ∑ x ∈ sn, psi rI rD r ω ms x (ω (.g x)) + (smp.map fun p => psi rI rD r ω ms p.1 p.2).sum
    + Ov rI r ω ms N
structure WI (ms : List M) (sn : Finset (Addr L B K Y M)) (W : Wd L B K Y M → ℝ) : Prop where
  nn : ∀ ω, 0 ≤ W ω
  inv : ∀ ω ω', Sm rI rD ms sn ω ω' → W ω' = W ω
def Safe (ω : Wd L B K Y M) (ms : List M) (sn : Finset (Addr L B K Y M))
    (smp : List (Addr L B K Y M × Y)) (x : Addr L B K Y M) (y : Y) : Prop :=
  Hon ω ms x ∨ (x ∈ sn ∧ y = ω (.g x)) ∨ (x, y) ∈ smp
def cc (B K Y : Type) [Fintype B] [Fintype K] [Fintype Y] (r : ℕ) : ℝ :=
  2 / Fintype.card Y + (r / Fintype.card B : ℝ) ^ Fintype.card K
def dl (ms : List M) (sn : Finset (Addr L B K Y M)) (x : Addr L B K Y M) (ω : Wd L B K Y M) : ℝ :=
  ind (badA rI rD ω ms x) + ind (x ∉ sn) * psi rI rD r ω ms x (ω (.g x))

variable {rI rD r} {ms : List M} {sn : Finset (Addr L B K Y M)} {smp : List (Addr L B K Y M × Y)}
  {W : Wd L B K Y M → ℝ}

lemma ovl_nonneg {β : ℝ} (h : 0 ≤ β) (N c) : 0 ≤ ovl r β N c := by unfold ovl; positivity
lemma Ov_nonneg (ω : Wd L B K Y M) (N) : 0 ≤ Ov rI r ω ms N :=
  sum_nonneg fun _ _ => ovl_nonneg (by positivity) _ _
lemma s1_nonneg (ω : Wd L B K Y M) : 0 ≤ ∑ x ∈ sn, psi rI rD r ω ms x (ω (.g x)) :=
  sum_nonneg fun _ _ => psi_nonneg ..
lemma s2_nonneg (ω : Wd L B K Y M) : 0 ≤ (smp.map fun p => psi rI rD r ω ms p.1 p.2).sum :=
  List.sum_nonneg fun _ h => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact psi_nonneg ..
lemma Phi_nonneg (ω : Wd L B K Y M) (N) : 0 ≤ Phi rI rD r ms sn smp N ω :=
  add_nonneg (add_nonneg (s1_nonneg ω) (s2_nonneg ω)) (Ov_nonneg ω N)
lemma Safe.le {ω : Wd L B K Y M} {x y} (h : Safe ω ms sn smp x y) (N) :
    psi rI rD r ω ms x y ≤ Phi rI rD r ms sn smp N ω := by
  have a := s1_nonneg (rI := rI) (rD := rD) (r := r) (ms := ms) (sn := sn) ω
  have b := s2_nonneg (rI := rI) (rD := rD) (r := r) (ms := ms) (smp := smp) ω
  have c := Ov_nonneg (rI := rI) (r := r) (ms := ms) ω N
  unfold Phi
  rcases h with h | ⟨h, rfl⟩ | h
  · rw [h.psi]; linarith
  · have := single_le_sum (f := fun x => psi rI rD r ω ms x (ω (.g x))) (fun _ _ => psi_nonneg ..) h
    linarith
  · have : psi rI rD r ω ms x y ≤ (smp.map fun p => psi rI rD r ω ms p.1 p.2).sum :=
      List.single_le_sum (fun _ h => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact psi_nonneg ..)
        _ (List.mem_map.2 ⟨(x, y), h, rfl⟩)
    linarith
lemma Phi_insert (x N) (ω : Wd L B K Y M) : Phi rI rD r ms (insert x sn) smp N ω
    = Phi rI rD r ms sn smp N ω + ind (x ∉ sn) * psi rI rD r ω ms x (ω (.g x)) := by
  by_cases h : x ∈ sn
  · rw [insert_eq_of_mem h, ind_neg (not_not.2 h)]; ring
  · simp only [Phi, sum_insert h, ind_pos h]; ring
lemma dl_nonneg (x) (ω : Wd L B K Y M) : 0 ≤ dl rI rD r ms sn x ω :=
  add_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (psi_nonneg ..))

lemma WI.mul {ms' sn'} {β : Type} (h : WI rI rD ms sn W)
    (hs : ∀ ω ω', Sm rI rD ms' sn' ω ω' → Sm rI rD ms sn ω ω') (F : Wd L B K Y M → β)
    (hF : ∀ ω ω', Sm rI rD ms' sn' ω ω' → F ω' = F ω) (b : β) :
    WI rI rD ms' sn' fun ω => W ω * ind (F ω = b) :=
  ⟨fun ω => mul_nonneg (h.nn ω) (ind_nonneg _), fun ω ω' H => by
    simp only [h.inv _ _ (hs _ _ H), hF _ _ H]⟩

lemma resamp (i : Ix L B K Y M) (hW : ∀ ω y, W (Function.update ω i y) = W ω) (G : Wd L B K Y M → ℝ) :
    ((PW L B K Y M).E fun ω => W ω * G ω)
      = (PW L B K Y M).E fun ω => W ω * (Law.unif Y).E fun y => G (Function.update ω i y) := by
  rw [pi_update _ i, Law.E_comm]
  simp only [hW, Law.E_mul]

lemma guess (i : Ix L B K Y M) (hW : ∀ ω y, W (Function.update ω i y) = W ω) (y0 : Y) :
    ((PW L B K Y M).E fun ω => W ω * ind (ω i = y0))
      = (PW L B K Y M).E fun ω => W ω * (1 / Fintype.card Y) := by
  rw [resamp i hW]; simp only [Function.update_self, unif_eq]

lemma badE (h : WI rI rD ms sn W) (x) : ((PW L B K Y M).E fun ω => W ω * ind (badA rI rD ω ms x))
    ≤ (PW L B K Y M).E fun ω => W ω * (1 / Fintype.card Y) := by
  have z := fun y0 => (guess .z (fun ω y => h.inv _ _ (Sm.update ω (i := .z) id y)) y0).le
  have n : ∀ p : Wd L B K Y M → Prop, (∀ ω, ¬ p ω) → ((PW L B K Y M).E fun ω => W ω * ind (p ω))
      ≤ (PW L B K Y M).E fun ω => W ω * (1 / Fintype.card Y) := fun p hp =>
    Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (by rw [ind_neg (hp ω)]; positivity) (h.nn ω)
  cases x with
  | c0 => exact z _
  | c3 => exact z _
  | c5 => exact z _
  | c2 => exact n _ fun _ => id
  | c4 R idx m =>
    by_cases hm : m ∈ ms
    · exact n _ fun _ H => H.2 hm
    · exact (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (ind_mono And.left) (h.nn ω)).trans
        (guess (.R m) (fun ω y => h.inv _ _ (Sm.update ω (i := .R m) hm y)) _).le
  | c1 u p x =>
    have := guess (W := fun ω => W ω * ind (¬ opened rI rD ω ms u p)) (.sec u p) (fun ω y => by
      by_cases o : opened rI rD ω ms u p
      · have o' : opened rI rD (Function.update ω (.sec u p) y) ms u p := by
          by_contra o'
          have := Sm.update (sn := sn) _ (i := .sec u p) o' (ω (.sec u p))
          rw [Function.update_idem, Function.update_eq_self] at this
          exact o' ((this.opened u p).1 o)
        simp only [ind_neg (not_not.2 o), ind_neg (not_not.2 o'), mul_zero]
      · have := Sm.update (sn := sn) ω (i := .sec u p) o y
        simp only [h.inv _ _ this, this.opened]) x
    refine le_trans (le_of_eq ?_) (this.le.trans (Law.E_mono _ fun ω => ?_))
    · congr 1; funext ω
      by_cases a : ω (.sec u p) = x <;> by_cases o : opened rI rD ω ms u p <;> simp [badA, ind, a, o]
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.nn ω) (ind_le_one _)) (by positivity)

lemma psi_congr {ω ω' : Wd L B K Y M} {ms ms' : List M} (h0 : ∀ u p, ω' (.sec u p) = ω (.sec u p))
    (h1 : ∀ u p, ω' (.img u p) = ω (.img u p)) (h2 : ∀ u, ω' (.dig u) = ω (.dig u)) (x y)
    (h4 : ∀ R idx m, x = .c4 R idx m → psi rI rD r ω' ms' x y = psi rI rD r ω ms x y) :
    psi rI rD r ω' ms' x y = psi rI rD r ω ms x y := by
  have : pkH ω' = pkH ω := by funext u p; exact h1 u p
  cases x with
  | c4 => exact h4 _ _ _ rfl
  | _ => simp only [psi, h0, h1, h2, this]

lemma dlE (hD : Balanced rD) (hr : 1 ≤ r) (h : WI rI rD ms sn W) (x) :
    ((PW L B K Y M).E fun ω => W ω * dl rI rD r ms sn x ω)
      ≤ (PW L B K Y M).E fun ω => W ω * cc B K Y r := by
  have b : ((PW L B K Y M).E fun ω => W ω * (ind (x ∉ sn) * psi rI rD r ω ms x (ω (.g x))))
      ≤ (PW L B K Y M).E fun ω => W ω *
        (1 / Fintype.card Y + (r / Fintype.card B : ℝ) ^ Fintype.card K) := by
    by_cases hx : x ∈ sn
    · exact Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
        (by rw [ind_neg (not_not.2 hx), zero_mul]; positivity) (h.nn ω)
    · rw [resamp (.g x) fun ω y => h.inv _ _ (Sm.update ω (i := .g x) hx y)]
      refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
        (le_trans (le_of_eq ?_) (psi_avg (rI := rI) hD hr ω ms x)) (h.nn ω)
      congr 1; funext y
      rw [ind_pos hx, one_mul, Function.update_self]
      refine psi_congr (by simp) (by simp) (by simp) _ _ ?_
      rintro R idx m rfl
      simp only [psi]
      rw [Dl_congr idx ms (ω := ω) (by simp)]
  have a := badE h x
  simp only [dl, mul_add, Law.E_add, cc, Law.E_mul'] at a b ⊢
  have e : (2 : ℝ) / Fintype.card Y = 1 / Fintype.card Y + 1 / Fintype.card Y := by ring
  rw [e]; linarith

lemma ovl_step {β : ℝ} (h0 : 0 ≤ β) (N c : ℕ) :
    β * ovl r β N (c + 1) + (1 - β) * ovl r β N c ≤ ovl r β (N + 1) c := by
  unfold ovl
  rcases h : r + 1 - c with _ | j
  · rw [show r + 1 - (c + 1) = 0 by omega]; simp
  · rw [show r + 1 - (c + 1) = j by omega, Nat.choose_succ_succ]
    have : 0 ≤ β * ((N.choose (j + 1) : ℝ) * β ^ (j + 1)) := by positivity
    push_cast; rw [pow_succ] at this ⊢; nlinarith

lemma signE (hI : Balanced rI) (h : WI rI rD ms sn W) (m : M) (N : ℕ) :
    ((PW L B K Y M).E fun ω => W ω * Phi rI rD r (m :: ms) sn [] N ω)
      ≤ (PW L B K Y M).E fun ω => W ω * Phi rI rD r ms sn [] (N + 1) ω := by
  by_cases hm : m ∈ ms
  · refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (le_of_eq (sum_congr rfl fun x _ => psi_congr (by simp) (by simp) (by simp) _ _ ?_)) le_rfl)
      (sum_le_sum fun idx _ => ?_)) (h.nn ω)
    · rintro R idx m' rfl
      have : m' ∈ m :: ms ↔ m' ∈ ms := by
        rw [List.mem_cons]; exact ⟨fun H => H.elim (· ▸ hm) id, Or.inr⟩
      simp only [psi, this, Dl, hm, not_true, false_and, if_false]
    · simp only [Dl, hm, not_true, false_and, if_false, ovl]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_succ _ _) (by positivity)
  have hne : ∀ m' ∈ ms, m' ≠ m := fun m' h e => hm (e ▸ h)
  simp only [Phi, List.map_nil, List.sum_nil, add_zero, mul_add, Law.E_add]
  refine add_le_add ?_ ?_
  · rw [resamp (.dm m) fun ω y => h.inv _ _ (Sm.update ω (i := .dm m) hm y)]
    refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (h.nn ω)
    rw [Law.E_sum]
    refine sum_le_sum fun x _ => ?_
    have hD : ∀ y idx, Dl rI (Function.update ω (.dm m) y) idx ms = Dl rI ω idx ms := fun y idx =>
      Dl_congr idx ms fun m' h' => by simp [hne m' h']
    have hg : ∀ y, Function.update ω (.dm m) y (.g x) = ω (.g x) := by simp
    simp only [hg]
    by_cases h4 : ∃ R idx m', x = .c4 R idx m'
    · obtain ⟨R, idx, m', rfl⟩ := h4
      have hI' : ∀ y, IH rI (Function.update ω (.dm m) y) m = IH rI ω m := by simp [IH]
      by_cases h5 : m' ∈ m :: ms
      · simp only [psi, if_pos h5, Law.E_const]
        split_ifs; exacts [le_rfl, cov_nonneg _ _]
      · have h6 : m' ∉ ms := fun H => h5 (List.mem_cons_of_mem _ H)
        simp only [psi, if_neg h5, if_neg h6, Dl, hD, hI', Function.update_self]
        split_ifs
        · exact cov_step _ _
        · simp
    · exact Law.E_le _ fun y => le_of_eq (psi_congr (by simp) (by simp) (by simp) _ _
        fun R idx m' e => absurd ⟨R, idx, m', e⟩ h4)
  · rw [resamp (.ix m) fun ω y => h.inv _ _ (Sm.update ω (i := .ix m) hm y)]
    refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (h.nn ω)
    simp only [Ov]
    rw [Law.E_sum]
    refine sum_le_sum fun idx _ => le_trans (le_of_eq ?_) (ovl_step (by positivity) N _)
    have hD : ∀ y, Dl rI (Function.update ω (.ix m) y) idx ms = Dl rI ω idx ms := fun y =>
      Dl_congr idx ms fun m' h' => by simp [hne m' h']
    have : ∀ y, ovl r (1 / Fintype.card (Fin L → B)) N
        (Dl rI (Function.update ω (.ix m) y) idx (m :: ms)).length
        = ind (rI y = idx) * ovl r (1 / Fintype.card (Fin L → B)) N ((Dl rI ω idx ms).length + 1)
          + (1 - ind (rI y = idx)) * ovl r (1 / Fintype.card (Fin L → B)) N (Dl rI ω idx ms).length := by
      intro y
      by_cases e : rI y = idx <;> simp [Dl, hD, IH, hm, e, ind]
    simp only [this, Law.E_add, Law.E_mul', Law.E_sub, Law.E_const, hI idx]
end Tree
end PlainSigFloors
