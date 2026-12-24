import RedrawFloors.HashGraphFrame
/-! The cost of one query and of one signature in the potential. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Graph
open Tree (U unif_eq Balanced cov cov_nonneg cov_one cov_step cov_avg ovl ovl_nonneg ovl_step)
variable {P X V Y M I K B SK PK S : Type} [Fintype P] [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y]
  [Fintype M] [Fintype I] [Fintype K] [Fintype B]

abbrev PW (P X Y : Type) [Fintype P] [Fintype X] [Fintype Y] [Nonempty Y] := U (Ix P X) Y
/-- the cost of a value, and of a query -/
def cv (V B K : Type) [Fintype V] [Fintype B] [Fintype K] (r : ℕ) : ℝ :=
  max (1 / Fintype.card V) ((r / Fintype.card B : ℝ) ^ Fintype.card K)
def cc (V B K : Type) [Fintype V] [Fintype B] [Fintype K] (r : ℕ) : ℝ := 1 / Fintype.card V + cv V B K r
lemma cv_nonneg {r} : 0 ≤ cv V B K r := le_max_of_le_left (by positivity)
lemma cc_nonneg {r} : 0 ≤ cc V B K r := add_nonneg (by positivity) cv_nonneg

lemma resamp {W : Wd P X Y → ℝ} (i : Ix P X) (hW : ∀ ω y, W (Function.update ω i y) = W ω)
    (G : Wd P X Y → ℝ) : ((PW P X Y).E fun ω => W ω * G ω)
      = (PW P X Y).E fun ω => W ω * (Law.unif Y).E fun y => G (Function.update ω i y) := by
  rw [pi_update _ i, Law.E_comm]
  simp only [hW, Law.E_mul]

namespace Frame
variable (F : Frame P X V Y M I K B SK PK S) (r : ℕ)
def Phi (ms : List M) (sn : Finset X) (smp : List (X × Y)) (N : ℕ) (ω : Wd P X Y) : ℝ :=
  ∑ x ∈ sn, F.psi r (ω .z) (hv ω) ms x (ω (.g x))
    + (smp.map fun p => F.psi r (ω .z) (hv ω) ms p.1 p.2).sum + F.Ov r (hv ω) ms N
structure WI (ms : List M) (sn : Finset X) (W : Wd P X Y → ℝ) : Prop where
  nn : ∀ ω, 0 ≤ W ω
  inv : ∀ ω ω', F.Sm ms sn ω ω' → W ω' = W ω
def Safe (ω : Wd P X Y) (ms : List M) (sn : Finset X) (smp : List (X × Y)) (x : X) (y : Y) : Prop :=
  F.Good ω ms x ∨ (x ∈ sn ∧ y = ω (.g x)) ∨ (x, y) ∈ smp
def dl (ms : List M) (sn : Finset X) (x : X) (ω : Wd P X Y) : ℝ :=
  ind (F.bad ω ms x) + ind (x ∉ sn) * F.psi r (ω .z) (hv ω) ms x (ω (.g x))

variable {F r} {ms : List M} {sn : Finset X} {smp : List (X × Y)} {W : Wd P X Y → ℝ}

lemma Ov_nonneg (a : P → Y) (N) : 0 ≤ F.Ov r a ms N :=
  sum_nonneg fun _ _ => ovl_nonneg (by positivity) _ _
lemma s1_nonneg (ω : Wd P X Y) : 0 ≤ ∑ x ∈ sn, F.psi r (ω .z) (hv ω) ms x (ω (.g x)) :=
  sum_nonneg fun _ _ => psi_nonneg ..
lemma s2_nonneg (ω : Wd P X Y) : 0 ≤ (smp.map fun p => F.psi r (ω .z) (hv ω) ms p.1 p.2).sum :=
  List.sum_nonneg fun _ h => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact psi_nonneg ..
lemma Phi_nonneg (ω : Wd P X Y) (N) : 0 ≤ F.Phi r ms sn smp N ω :=
  add_nonneg (add_nonneg (s1_nonneg ω) (s2_nonneg ω)) (Ov_nonneg _ N)
lemma Ov_le (ω : Wd P X Y) (N) : F.Ov r (hv ω) ms N ≤ F.Phi r ms sn smp N ω :=
  le_add_of_nonneg_left (add_nonneg (s1_nonneg ω) (s2_nonneg ω))
lemma Safe.le {ω : Wd P X Y} {x y} (h : F.Safe ω ms sn smp x y) (N) :
    F.psi r (ω .z) (hv ω) ms x y ≤ F.Phi r ms sn smp N ω := by
  have a := s1_nonneg (F := F) (r := r) (ms := ms) (sn := sn) ω
  have b := s2_nonneg (F := F) (r := r) (ms := ms) (smp := smp) ω
  have c := Ov_nonneg (F := F) (r := r) (ms := ms) (hv ω) N
  unfold Phi
  rcases h with h | ⟨h, rfl⟩ | h
  · rw [h.psi]; linarith
  · have := single_le_sum (f := fun x => F.psi r (ω .z) (hv ω) ms x (ω (.g x)))
      (fun _ _ => psi_nonneg ..) h
    linarith
  · have : F.psi r (ω .z) (hv ω) ms x y ≤ (smp.map fun p => F.psi r (ω .z) (hv ω) ms p.1 p.2).sum :=
      List.single_le_sum (fun _ h => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact psi_nonneg ..)
        _ (List.mem_map.2 ⟨(x, y), h, rfl⟩)
    linarith
lemma Safe.mono {ω : Wd P X Y} {sn' smp' x y} (h : F.Safe ω ms sn smp x y) (h1 : sn ⊆ sn')
    (h2 : smp ⊆ smp') : F.Safe ω ms sn' smp' x y :=
  h.imp id (Or.imp (fun H => ⟨h1 H.1, H.2⟩) fun H => h2 H)
lemma Phi_insert (x N) (ω : Wd P X Y) : F.Phi r ms (insert x sn) smp N ω
    = F.Phi r ms sn smp N ω + ind (x ∉ sn) * F.psi r (ω .z) (hv ω) ms x (ω (.g x)) := by
  by_cases h : x ∈ sn
  · rw [insert_eq_of_mem h, ind_neg (not_not.2 h)]; ring
  · simp only [Phi, sum_insert h, ind_pos h]; ring

lemma WI.mul {ms' sn'} {β : Type} (h : F.WI ms sn W)
    (hs : ∀ ω ω', F.Sm ms' sn' ω ω' → F.Sm ms sn ω ω') (G : Wd P X Y → β)
    (hG : ∀ ω ω', F.Sm ms' sn' ω ω' → G ω' = G ω) (b : β) :
    F.WI ms' sn' fun ω => W ω * ind (G ω = b) :=
  ⟨fun ω => mul_nonneg (h.nn ω) (ind_nonneg _), fun ω ω' H => by
    simp only [h.inv _ _ (hs _ _ H), hG _ _ H]⟩

lemma psi_avg (hV : Balanced F.rV) (hD : Balanced F.rD) (z) (a : P → Y) (ms x) :
    ((Law.unif Y).E fun y => F.psi r z a ms x y) ≤ cv V B K r := by
  unfold psi; split
  · exact ((Law.E_mono _ fun y => ind_mono And.left).trans_eq (hV _)).trans (le_max_left _ _)
  · split_ifs
    · simp only [Law.E_const]; exact cv_nonneg
    · exact (cov_avg hD _).trans (le_max_right _ _)

lemma guess (hV : Balanced F.rV) (i : Ix P X) (hW : ∀ ω y, W (Function.update ω i y) = W ω) (v : V) :
    ((PW P X Y).E fun ω => W ω * ind (F.rV (ω i) = v))
      = (PW P X Y).E fun ω => W ω * (1 / Fintype.card V) := by
  rw [resamp i hW]; simp only [Function.update_self, hV v]

lemma badE (hV : Balanced F.rV) (h : F.WI ms sn W) (x) :
    ((PW P X Y).E fun ω => W ω * ind (F.bad ω ms x))
      ≤ (PW P X Y).E fun ω => W ω * (1 / Fintype.card V) := by
  have kv : ∀ ω : Wd P X Y, F.bad ω ms x →
      F.rV ((F.kid (F.pos x)).elim (ω .z) (hv ω)) = F.kv x := fun ω H => by
    rw [← F.kv_cell _ _ ms _ H.2]; exact congrArg _ H.1.symm
  cases e : F.kid (F.pos x) with
  | none =>
    rw [e] at kv
    exact (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (ind_mono fun H => kv ω H) (h.nn ω)).trans
      (guess hV .z (fun ω y => h.inv _ _ (Sm.update ω (i := .z) id y)) _).le
  | some q =>
    rw [e] at kv
    have := guess (W := fun ω => W ω * ind (¬ F.Kn (hv ω) ms q)) hV (.h q) (fun ω y => by
      by_cases o : F.Kn (hv ω) ms q
      · have o' : F.Kn (hv (Function.update ω (.h q) y)) ms q := by
          by_contra o'
          have := Sm.update (F := F) (sn := sn) _ (i := .h q) o' (ω (.h q))
          rw [Function.update_idem, Function.update_eq_self] at this
          exact o' ((this.kn q).1 o)
        simp only [ind_neg (not_not.2 o), ind_neg (not_not.2 o'), mul_zero]
      · have := Sm.update (F := F) (sn := sn) ω (i := .h q) o y
        simp only [h.inv _ _ this, this.kn]) (F.kv x)
    refine le_trans (Law.E_mono _ fun ω => ?_) (this.le.trans (Law.E_mono _ fun ω => ?_))
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (h.nn ω)
      by_cases hb : F.bad ω ms x
      · rw [ind_pos hb, ind_pos fun o => hb.2 ⟨q, e, o⟩, ind_pos (show F.rV (ω (.h q)) = _ from kv ω hb),
          one_mul]
      · rw [ind_neg hb]; exact mul_nonneg (ind_nonneg _) (ind_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.nn ω) (ind_le_one _)) (by positivity)

lemma dlE (hV : Balanced F.rV) (hD : Balanced F.rD) (h : F.WI ms sn W) (x) :
    ((PW P X Y).E fun ω => W ω * F.dl r ms sn x ω) ≤ (PW P X Y).E fun ω => W ω * cc V B K r := by
  have b : ((PW P X Y).E fun ω => W ω * (ind (x ∉ sn) * F.psi r (ω .z) (hv ω) ms x (ω (.g x))))
      ≤ (PW P X Y).E fun ω => W ω * cv V B K r := by
    by_cases hx : x ∈ sn
    · exact Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
        (by rw [ind_neg (not_not.2 hx), zero_mul]; exact cv_nonneg) (h.nn ω)
    · rw [resamp (.g x) fun ω y => h.inv _ _ (Sm.update ω (i := .g x) hx y)]
      refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
        (le_trans (le_of_eq ?_) (psi_avg hV hD (ω .z) (hv ω) ms x)) (h.nn ω)
      congr 1; funext y
      rw [ind_pos hx, one_mul, Function.update_self, hv_g, Function.update_of_ne (by simp)]
  have a := badE hV h x
  simp only [dl, mul_add, Law.E_add, cc] at a b ⊢
  linarith

lemma psi_again {m : M} (hm : m ∈ ms) (z) (a : P → Y) (x y) :
    F.psi r z a (m :: ms) x y = F.psi r z a ms x y := by
  unfold psi; split
  · rfl
  · rename_i i m' _
    have : m' ∈ m :: ms ↔ m' ∈ ms := by
      rw [List.mem_cons]; exact ⟨fun H => H.elim (· ▸ hm) id, Or.inr⟩
    simp only [this, Dl, hm, not_true, false_and, if_false]

lemma psi_sign {m : M} (hm : m ∉ ms) (z) (a : P → Y) (x y') :
    ((Law.unif Y).E fun y => F.psi r z (Function.update a (F.dmp m) y) (m :: ms) x y') ≤ F.psi r z a ms x y' := by
  have n1 : ∀ m' ∈ ms, F.dmp m' ≠ F.dmp m := fun m' h e =>
    hm ((F.dm_kn a ms m).1 (e ▸ (F.dm_kn a ms m').2 h))
  have hD : ∀ y i, F.Dl (Function.update a (F.dmp m) y) i ms = F.Dl a i ms := fun y i =>
    Dl_congr i ms fun m' h' => ⟨Function.update_of_ne (F.ix_dm _ _) _ _, Function.update_of_ne (n1 m' h') _ _⟩
  unfold psi; split
  · rename_i e
    simp only [Hon, F.cell_dm, Function.update_of_ne (F.dg_none x m e), Law.E_const, le_refl]
  · rename_i i m' _
    by_cases h5 : m' ∈ m :: ms
    · simp only [if_pos h5, Law.E_const]
      split_ifs; exacts [le_rfl, cov_nonneg _ _]
    · have h6 : m' ∉ ms := fun H => h5 (List.mem_cons_of_mem _ H)
      simp only [if_neg h5, if_neg h6, Dl, hD, Function.update_of_ne (F.ix_dm m m), Function.update_self]
      split_ifs
      · exact cov_step _ _
      · simp

lemma signE (hI : Balanced F.rI) (h : F.WI ms sn W) (m : M) (N : ℕ) :
    ((PW P X Y).E fun ω => W ω * F.Phi r (m :: ms) sn smp N ω)
      ≤ (PW P X Y).E fun ω => W ω * F.Phi r ms sn smp (N + 1) ω := by
  by_cases hm : m ∈ ms
  · refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (add_le_add
      (le_of_eq (by simp only [psi_again hm])) (sum_le_sum fun idx _ => ?_)) (h.nn ω)
    simp only [Dl, hm, not_true, false_and, if_false, ovl]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_succ _ _) (by positivity)
  have n2 : ∀ (a : P → Y), ∀ m' ∈ ms, F.ixp m' ≠ F.ixp m := fun a m' h e =>
    hm ((F.ix_kn a ms m).1 (e ▸ (F.ix_kn a ms m').2 h))
  simp only [Phi, mul_add _ _ (F.Ov ..), Law.E_add]
  refine add_le_add ?_ ?_
  · rw [resamp (.h (F.dmp m)) fun ω y => h.inv _ _
      (Sm.update ω (i := .h (F.dmp m)) (fun H => hm ((F.dm_kn ..).1 H)) y)]
    refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (h.nn ω)
    have hg : ∀ y x, Function.update ω (.h (F.dmp m)) y (.g x) = ω (.g x) := by simp
    have hz : ∀ y, Function.update ω (.h (F.dmp m)) y .z = ω .z := by simp
    simp only [hg, hz, hv_h]
    rw [Law.E_add, Law.E_sum]
    refine add_le_add (sum_le_sum fun x _ => psi_sign hm ..) ?_
    induction smp with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, Law.E_add]
      exact add_le_add (psi_sign hm ..) ih
  · rw [resamp (.h (F.ixp m)) fun ω y => h.inv _ _
      (Sm.update ω (i := .h (F.ixp m)) (fun H => hm ((F.ix_kn ..).1 H)) y)]
    refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (h.nn ω)
    simp only [Ov, hv_h]
    rw [Law.E_sum]
    refine sum_le_sum fun idx _ => le_trans (le_of_eq ?_) (ovl_step (by positivity) N _)
    have hD : ∀ y, F.Dl (Function.update (hv ω) (F.ixp m) y) idx ms = F.Dl (hv ω) idx ms := fun y =>
      Dl_congr idx ms fun m' h' =>
        ⟨Function.update_of_ne (n2 (hv ω) m' h') _ _, Function.update_of_ne (F.ix_dm _ _).symm _ _⟩
    have : ∀ y, ovl r (1 / Fintype.card I) N
        (F.Dl (Function.update (hv ω) (F.ixp m) y) idx (m :: ms)).length
        = ind (F.rI y = idx) * ovl r (1 / Fintype.card I) N ((F.Dl (hv ω) idx ms).length + 1)
          + (1 - ind (F.rI y = idx)) * ovl r (1 / Fintype.card I) N (F.Dl (hv ω) idx ms).length := by
      intro y
      by_cases e : F.rI y = idx <;> simp [Dl, hD, hm, e, ind]
    simp only [this, Law.E_add, Law.E_mul', Law.E_sub, Law.E_const, hI idx]
end Frame
end Graph
end PlainSigFloors
