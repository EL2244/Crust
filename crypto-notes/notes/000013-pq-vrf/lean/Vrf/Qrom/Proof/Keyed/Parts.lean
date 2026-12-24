import Vrf.Qrom.Proof.Keyed.Layer
/-! # A batch of keyed calls: the stops and their chances -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed
open Classical Common Matrix
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
variable {ν : PMF Sec} {n : ℕ} (c : Fin n → Req M Sec)

abbrev Blocks := ∀ i, M (c i).key
abbrev lst (y : Blocks c) : Log M Sec := List.ofFn fun i => ⟨c i, y i⟩
variable {c}
theorem mem_lst {y : Blocks c} {r} : r ∈ lst c y ↔ ∃ i, ⟨c i, y i⟩ = r := List.mem_ofFn
/-- A coordinate that the rest of the function does not read may be drawn apart. -/
theorem mean_coord (i : Fin n) (F : Blocks c → M (c i).key → ℝ≥0∞) (h : ∀ y v, F (y + Pi.single i v) = F y) :
    mean (unif (Blocks c)) (fun y => F y (y i)) = mean (unif (Blocks c)) fun y => mean (unif (M (c i).key)) (F y) := by
  rw [← mean_const (unif (M (c i).key)) (mean _ fun y => F y (y i))]
  conv_lhs => enter [2, v]; rw [← mean_unif_equiv (Equiv.addRight (Pi.single i v))]
  rw [mean_comm]
  refine congrArg _ (funext fun y => ?_)
  simp only [Equiv.coe_addRight, h, Pi.add_apply, Pi.single_eq_same]
  exact mean_unif_equiv (Equiv.addLeft (y i)) (F y)
theorem mean_meets (k : K) (a : M k) (τ : Equiv.Perm (M k)) (p : Sigma M) :
    mean (unif (M k)) (fun v => ind (p = ⟨k, τ.symm (v - a)⟩)) ≤ ind (p.1 = k) / Fintype.card (M k) := by
  obtain ⟨j, p⟩ := p
  by_cases e : j = k
  · subst e
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Equiv.eq_symm_apply, eq_sub_iff_add_eq, eq_comm (a := τ p + a), mean_ind_eq]
    simp
  · simp [ind, e]
/-- The number of calls under the key `k`. -/
def cnt (l : Log M Sec) (k : K) : ℝ≥0∞ := (l.map fun r => ind (r.1.key = k)).sum
theorem cnt_eq (l : Log M Sec) (k : K) : ∑ a, load ν zin l ⟨k, a⟩ = cnt l k := by
  induction l with
  | nil => simp [load, cnt]
  | cons r l ih =>
    simp only [load, cnt, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [ih, ← mean_sum, ← mean_const ν (ind _)]
    congr 2; funext s
    obtain ⟨⟨j, z, _, _⟩, _⟩ := r
    by_cases e : j = k
    · subst e; simp [zin, ind]
    · simp [zin, ind, e]
theorem cnt_le {l : Log M Sec} {e : ℝ≥0∞} (h : ∀ a, load ν zin l a ≤ e) (k : K) : cnt l k / Fintype.card (M k) ≤ e := by
  refine ENNReal.div_le_of_le_mul ((cnt_eq (ν := ν) l k).ge.trans ((Finset.sum_le_sum fun a _ => h _).trans (le_of_eq ?_)))
  simp [mul_comm]

variable (c) (l : Log M Sec) (C : Pairs M) (s : Sec)
def zs (i : Fin n) : Sigma M := ⟨(c i).key, (c i).z s⟩
variable {c}
def ys (y : Blocks c) (i : Fin n) : Sigma M := ⟨(c i).key, ((c i).turn s).symm (y i - (c i).lam s)⟩
/-- A new output meets another output, or the image of another input. -/
def Clash (P : Fam M) (y : Blocks c) : Prop := ∃ i, (∃ r ∈ l, yout s r = ys s y i ∨ pt P (zin s r) = ys s y i) ∨
  ∃ j ∈ Finset.univ.erase i, ys s y j = ys s y i ∨ pt P (zs c s j) = ys s y i
theorem clash_le {e : ℝ≥0∞} (h : ∀ a, load ν zin (l ++ lst c 0) a ≤ e) (P : Fam M) :
    mean (unif (Blocks c)) (fun y => ind (Clash l s P y)) ≤ n * (2 * e) := by
  have one (i) (f : Blocks c → Sigma M) (k) (hk : ∀ y, (f y).1 = k) (hf : ∀ y v, f (y + Pi.single i v) = f y) :
      mean (unif (Blocks c)) (fun y => ind (f y = ys s y i)) ≤ ind (k = (c i).key) / Fintype.card (M (c i).key) :=
    (mean_coord i (fun y v => ind (f y = ⟨_, ((c i).turn s).symm (v - (c i).lam s)⟩)) fun y v => by rw [hf]).trans_le
      (mean_le _ fun y _ => hk y ▸ mean_meets ..)
  refine (mean_ind_mono (E' := fun y => ∃ i ∈ Finset.univ, _) _ fun y _ ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h⟩).trans
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2 * e) fun i _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; simp)))
  refine (mean_ind_or_le ..).trans ((add_le_add
    ((mean_mono _ fun y _ => ind_list l _).trans ((mean_list ..).trans_le (List.sum_le_sum fun r _ => (mean_ind_or_le ..).trans
      (add_le_add (one i _ r.1.key (fun _ => rfl) fun _ _ => rfl) (one i _ r.1.key (fun _ => rfl) fun _ _ => rfl)))))
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_sum fun j m => (mean_ind_or_le ..).trans
      (add_le_add (one i (ys s · j) (c j).key (fun _ => rfl) fun _ _ => by
        simp [ys, Pi.single_eq_of_ne (Finset.ne_of_mem_erase m)]) (one i _ (c j).key (fun _ => rfl) fun _ _ => rfl))).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset ..))))).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (cnt_le h (c i).key) 2)
  simp only [cnt, ← two_mul, div_eq_mul_inv, List.sum_map_mul_left, List.sum_map_mul_right, List.map_append, List.sum_append,
    List.map_ofFn, List.sum_ofFn, Function.comp, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

variable (c) in
/-- The points that a batch touches are new and apart; `τ` gives the second points. -/
def Clear (τ : Fin n → Sigma M) : Prop := (∀ i j, i ≠ j → zs c s i ≠ zs c s j ∧ τ i ≠ zs c s j ∧ τ i ≠ τ j) ∧
  (∀ i, Free C (zs c s i) ∧ Free C (τ i)) ∧ ∀ i, ∀ r ∈ l, zin s r ≠ zs c s i ∧ zin s r ≠ τ i
variable {l C s}
theorem Clear.move {τ : Fin n → Sigma M} (h : Clear c l C s τ) {ρ : Fam M} (h1 : ∀ r ∈ l, pt ρ (zin s r) = zin s r)
    (h2 : ∀ i, pt ρ (zs c s i) = zs c s i) (h3 : ∀ x ∈ C, pt ρ x.1 = x.1) : Clear c l C s fun i => pt ρ (τ i) :=
  ⟨fun i j e => ⟨(h.1 i j e).1, fun z => (h.1 i j e).2.1 (pt_inj ρ (z.trans (h2 j).symm)), fun z => (h.1 i j e).2.2 (pt_inj ρ z)⟩,
    fun i => ⟨(h.2.1 i).1, fun x m z => (h.2.1 i).2 x m (pt_inj ρ ((h3 x m).trans z))⟩,
    fun i r m => ⟨(h.2.2 i r m).1, fun z => (h.2.2 i r m).2 (pt_inj ρ ((h1 r m).trans z))⟩⟩
theorem Clear.apart {t : Blocks c} (h : Clear c l C s fun i => ⟨_, t i⟩) : Apart s (lst c t) :=
  List.pairwise_ofFn.2 fun _ _ e => ⟨⟨(h.1 _ _ e.ne').1, (h.1 _ _ e.ne').2.1⟩, (h.1 _ _ e.ne).2.1.symm, (h.1 _ _ e.ne').2.2⟩
theorem Clear.same {t : Blocks c} (h : Clear c l C s fun i => ⟨_, t i⟩) {Go : Sec → Fam M → Prop} (hG : Inv l C Go) (P) :
    Go s (P * swaps s (lst c t)) ↔ Go s P :=
  hG s P _ (fun r m => swaps_fix _ _ _ fun x mx => by
      obtain ⟨i, rfl⟩ := mem_lst.1 mx; exact ⟨(h.2.2 i r m).1.symm, (h.2.2 i r m).2.symm⟩)
    fun r m => swaps_fix _ _ _ fun x mx => by
      obtain ⟨i, rfl⟩ := mem_lst.1 mx; exact ⟨((h.2.1 i).1 r m).symm, ((h.2.1 i).2 r m).symm⟩
/-- Where the games stop: equal inputs, a classical query, or a clash. -/
theorem stops {P : Fam M} {y : Blocks c} (hP : ∀ x ∈ C, pt P x.1 = x.2) (hz : ((l ++ lst c y).map (zin s)).Nodup)
    (h1 : ¬ ∃ x ∈ C, (∃ r ∈ lst c y, zin s r = x.1) ∨ ∃ r ∈ lst c y, yout s r = x.2) (h2 : ¬ Clash l s P y) :
    Clear c l C s (fun i => pt P⁻¹ (ys s y i)) ∧ ∀ i, ∀ r ∈ l, yout s r ≠ ys s y i := by
  rw [List.map_append, List.nodup_append, List.map_ofFn, List.nodup_ofFn] at hz
  have back {a b} (e : pt P⁻¹ b = a) : pt P a = b := by rw [← e, pt_inv]
  refine ⟨⟨fun i j e => ⟨fun z => e (hz.2.1 z), fun z => h2 ⟨i, .inr ⟨j, by simp [e.symm], .inr (back z)⟩⟩,
    fun z => h2 ⟨i, .inr ⟨j, by simp [e.symm], .inl (pt_inj _ z).symm⟩⟩⟩,
    fun i => ⟨fun x m z => h1 ⟨x, m, .inl ⟨_, mem_lst.2 ⟨i, rfl⟩, z.symm⟩⟩,
      fun x m z => h1 ⟨x, m, .inr ⟨_, mem_lst.2 ⟨i, rfl⟩, (back z.symm).symm.trans (hP x m)⟩⟩⟩,
    fun i r m => ⟨hz.2.2 _ (List.mem_map_of_mem m) _ (List.mem_ofFn.2 ⟨i, rfl⟩), fun z => h2 ⟨i, .inl ⟨r, m, .inr (back z.symm)⟩⟩⟩⟩,
    fun i r m z => h2 ⟨i, .inl ⟨r, m, .inl z⟩⟩⟩
/-- The swaps of a batch cost what the potential gives up. -/
theorem cost_le (R : Fam M → S.Basis → ℂ) : mean ν (fun s => mean (unif (Blocks c)) fun t =>
    ind (Clear c l C s fun i => ⟨_, t i⟩) * infl R (swaps s (lst c t))) ≤ ∑ a, load ν zin (lst c 0) a * spread C R a := by
  calc _ ≤ mean ν fun s => ∑ i, spread C R (zs c s i) := mean_mono _ fun s _ => by
        refine (mean_mono (g' := fun t => ∑ i, ind (Free C (zs c s i) ∧ Free C ⟨_, t i⟩) * infl R (sw _ ((c i).z s) (t i))) _
          fun t _ => ?_).trans (le_of_eq ?_)
        · by_cases e : Clear c l C s fun i => ⟨_, t i⟩
          · simp only [ind_pos e, ind_pos (e.2.1 _), one_mul]
            simpa only [List.map_ofFn, List.sum_ofFn, Function.comp] using infl_swaps R s _ e.apart
          · simp [ind_neg e]
        · rw [mean_sum]
          exact Finset.sum_congr rfl fun i _ => (mean_coord i (fun _ v => ind (Free C (zs c s i) ∧ Free C ⟨_, v⟩) *
            infl R (sw _ ((c i).z s) v)) fun _ _ => rfl).trans (mean_const ..)
    _ = _ := by
        simp only [load, List.map_ofFn, List.sum_ofFn, Function.comp, Finset.sum_mul, ← mean_mul_const, ← mean_sum]
        congr 1; funext s
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single (zs c s i) (fun a _ e => by erw [ind_neg (Ne.symm e), zero_mul]) (by simp)]
          erw [ind_pos rfl, one_mul]
end Vrf.Qrom.Keyed
