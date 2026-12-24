import Vrf.Transparency.Proof.Batch
/-! # Loads

The load of a class is the number of listed points in it. What exceeds `L` is bounded by the number of sets of `L + 1` free points in
one class, and by the number of pairs with a marked point. -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal

/-- The mean of `C(y + z, j)`, where `z` counts `n` further events of chance `ρ`. -/
def tuples (ρ : ℝ≥0∞) (y : ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, j => y.choose j
  | _ + 1, 0 => 1
  | n + 1, j + 1 => tuples ρ y n (j + 1) + ρ * tuples ρ y n j
variable {ρ : ℝ≥0∞}
@[simp] theorem tuples_zero (y n) : tuples ρ y n 0 = 1 := by cases n <;> simp [tuples]
theorem tuples_succ (y n j) : tuples ρ (y + 1) n (j + 1) = tuples ρ y n (j + 1) + tuples ρ y n j := by
  induction n generalizing j with
  | zero => simp [tuples, Nat.choose_succ_succ', add_comm]
  | succ n ih => cases j <;> simp only [tuples, ih, tuples_zero] <;> ring
theorem tuples_start (n j) : tuples ρ 0 n j = n.choose j * ρ ^ j := by
  induction n generalizing j with
  | zero => cases j <;> simp [tuples]
  | succ n ih => cases j <;> simp only [tuples, ih, Nat.choose_succ_succ', Nat.choose_zero_right] <;> push_cast <;> ring
theorem tuples_mono {y y' n n'} (hy : y ≤ y') (hn : n ≤ n') (j) : tuples ρ y n j ≤ tuples ρ y' n' j := by
  induction hy with
  | refl =>
    induction hn with
    | refl => rfl
    | step _ ih => cases j; exacts [by simp, ih.trans le_self_add]
  | step _ ih => cases j; exacts [by simp, ih.trans (by rw [tuples_succ]; exact le_self_add)]
theorem tuples_step {X : Type} (p : PMF X) (b : X → Prop) (hb : mean p (fun x => ind (b x)) ≤ ρ) (y n j) :
    mean p (fun x => tuples ρ (y + if b x then 1 else 0) n j) ≤ tuples ρ y (n + 1) j := by
  cases j
  · simp
  rename_i j
  rw [mean_congr (g' := fun x => tuples ρ y n (j + 1) + ind (b x) * tuples ρ y n j) _ fun x _ => by
    by_cases h : b x <;> simp [h, tuples_succ], mean_add, mean_const, mean_mul_const, tuples]
  gcongr

variable {B X : Type} [AddCommGroup B] (H : AddSubgroup B)
/-- The load of the class of `c`, and the most by which a load exceeds `L`. -/
def load (c : B) (l : List B) : ℕ := l.countP fun w => decide (c - w ∈ H)
def excess (L : ℕ) (l : List B) : ℝ≥0∞ := ⨆ c, (load H c l - L : ℕ)
@[simp] theorem load_nil (c : B) : load H c [] = 0 := rfl
theorem load_cons (c w : B) (l) : load H c (w :: l) = load H c l + if c - w ∈ H then 1 else 0 := by simp [load, List.countP_cons]
theorem load_append (c : B) (l l') : load H c (l ++ l') = load H c l + load H c l' := by simp [load]
theorem near_eq (c : B) (l) : near H c l = load H c l := by
  induction l with
  | nil => simp
  | cons w l ih => rw [near_cons, load_cons, ih, add_comm]; by_cases h : c - w ∈ H <;> simp [h]
theorem near_le_excess (L : ℕ) (c : B) (l) : near H c l ≤ L + excess H L l := by
  rw [near_eq]
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun c => ((load H c l - L : ℕ) : ℝ≥0∞)) c))
  norm_cast; omega
@[simp] theorem excess_nil (L : ℕ) : excess H L [] = 0 := by simp [excess]
/-- Pairs in one class with a first point in `g` and a second in `f`, and pairs with a marked point. -/
def cross (g f : List B) : ℝ≥0∞ := (g.map (near H · f)).sum
def mixed (g f : List B) : ℝ≥0∞ := pairs H g + cross H g f
theorem load_mixed (c : B) (g f : List B) : load H c g = 0 ∨ near H c g + near H c f ≤ 1 + mixed H g f := by
  induction g with
  | nil => simp
  | cons w g ih =>
    simp only [mixed, cross, pairs, List.map_cons, List.sum_cons, load_cons, near_cons] at ih ⊢
    by_cases h : c - w ∈ H
    · refine .inr ?_
      rw [ind_pos h, near_congr H h, near_congr H h f, add_assoc]; gcongr <;> exact le_self_add
    · rw [ind_neg h, if_neg h, zero_add]; exact ih.imp id fun i => i.trans (by gcongr <;> exact le_add_self)
theorem sub_le_choose (t L : ℕ) : t - L ≤ t.choose (L + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.choose_succ_succ']
    rcases le_or_gt L t with h | h
    · have := Nat.choose_pos h; omega
    · omega

variable [Fintype B]
/-- The share of a class. -/
abbrev share : ℝ≥0∞ := (Nat.card H : ℕ) / card B
theorem share_ne : share H ≠ 0 ∧ share H ≠ ⊤ :=
  ⟨by simp, by simp [ENNReal.div_eq_top]⟩
theorem mean_class_eq (c : B) : mean (unif B) (fun a => ind (c - a ∈ H)) = share H := by
  rw [← mean_unif_equiv (Equiv.subLeft c), mean_unif]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, share]
  congr 1
  simp [ind, Nat.card_eq_fintype_card, Fintype.card_subtype]
/-- The potential of the free points `f`, with `n` more to come. -/
def crowded (L : ℕ) (f : List B) (n : ℕ) : ℝ≥0∞ :=
  mean (unif B) (fun x => tuples (share H) (load H x f) n (L + 1)) * (share H)⁻¹
theorem crowded_nil (L n : ℕ) : crowded H L [] n = n.choose (L + 1) * share H ^ L := by
  rw [crowded]; simp only [load_nil, tuples_start, mean_const]
  rw [pow_succ, mul_assoc, mul_assoc, ENNReal.mul_inv_cancel (share_ne H).1 (share_ne H).2, mul_one]
theorem choose_le_crowded (L : ℕ) (c : B) (f : List B) : (load H c f).choose (L + 1) ≤ crowded H L f 0 := by
  rw [crowded, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (share_ne H).1) (.inl (share_ne H).2), ← mean_class_eq H c, ← mean_mul]
  refine mean_mono _ fun x _ => ?_
  by_cases h : c - x ∈ H
  · have := near_congr H h f
    rw [near_eq, near_eq, Nat.cast_inj] at this
    simp [h, tuples, this]
  · simp [h]
theorem excess_le {L : ℕ} (hL : 1 ≤ L) {l g f : List B} (e : l.Perm (g ++ f)) : excess H L l ≤ crowded H L f 0 + mixed H g f := by
  refine iSup_le fun c => ?_
  have : load H c l = load H c g + load H c f := by rw [← load_append]; exact e.countP_eq _
  rcases load_mixed H c g f with h | h
  · refine le_add_right (le_trans ?_ (choose_le_crowded H L c f))
    rw [this, h, zero_add]; exact_mod_cast sub_le_choose ..
  · refine le_add_left ?_
    rw [near_eq, near_eq, ← Nat.cast_add, ← this] at h
    rw [ENNReal.natCast_sub, tsub_le_iff_left]
    exact h.trans (by gcongr; exact_mod_cast hL)

/-- Points that fall into each class one after the other with at most its share. -/
def Free (p : PMF X) (fs : List (X → B)) : Prop := ∀ x y n j,
  mean p (fun ω => tuples (share H) (y + load H x (fs.map (· ω))) n j) ≤ tuples (share H) y (n + fs.length) j
theorem free_table {J : Type} [Fintype J] [DecidableEq J] (l : List J) (hl : l.Nodup) :
    Free H (unif (J → B)) (l.map fun i v => v i) := by
  intro x y n j
  induction l generalizing n with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [Vrf.Ideal.mean_table_update i, mean_comm]
    simp only [List.map_cons, List.map_map, Function.comp_def, load_cons, Function.update_self, List.length_cons, List.length_map] at ih ⊢
    refine (mean_mono _ fun v _ => ?_).trans ((ih hl.2 (n + 1)).trans_eq (by congr 1; ring))
    have (a : B) : l.map (Function.update v i a) = l.map v :=
      List.map_congr_left fun k hk => Function.update_of_ne (by rintro rfl; exact hl.1 hk) ..
    simp only [this, ← add_assoc]
    exact tuples_step _ _ (mean_class_eq H x).le ..
theorem crowded_step (p : PMF X) {fs : List (X → B)} (h : Free H p fs) (L f n) :
    mean p (fun ω => crowded H L (fs.map (· ω) ++ f) n) ≤ crowded H L f (n + fs.length) := by
  simp only [crowded, mean_mul_const]; gcongr
  rw [mean_comm]; refine mean_mono _ fun x _ => ?_
  simp only [load_append, add_comm (load H x (fs.map _))]; exact h ..
theorem crowded_mono (L) {f f' : List B} (h : ∀ x, load H x f ≤ load H x f') {n n'} (hn : n ≤ n') :
    crowded H L f n ≤ crowded H L f' n' := by
  simp only [crowded]; gcongr; exact mean_mono _ fun x _ => tuples_mono (h x) hn _

omit [Fintype B] in
theorem cross_le (p : PMF X) (gs fs : List (X → B)) (h : ∀ g ∈ gs, ∀ f ∈ fs, mean p (fun x => ind (g x - f x ∈ H)) ≤ ρ) :
    mean p (fun x => cross H (gs.map (· x)) (fs.map (· x))) ≤ (gs.length * fs.length : ℕ) * ρ := by
  induction gs with
  | nil => simp [cross]
  | cons g gs ih =>
    have : mean p (fun x => near H (g x) (fs.map (· x))) ≤ fs.length * ρ := by
      replace h := h g (.head _); clear ih
      induction fs with
      | nil => simp
      | cons w t ih =>
        simp only [List.map_cons, near_cons, mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul]
        rw [add_comm]; exact add_le_add (ih fun g e => h g (.tail _ e)) (h w (.head _))
    simp only [cross, List.map_cons, List.sum_cons, mean_add, List.length_cons] at ih ⊢
    exact (add_le_add this (ih fun g e => h g (.tail _ e))).trans_eq (by push_cast; ring)
omit [Fintype B] in
/-- New points that are spread out, and spread out against each other, add few pairs with a marked point. -/
theorem mixed_step (p : PMF X) (g f : List B) (gs fs : List (X → B)) (h₁ : ∀ a ∈ gs ++ fs, ∀ c, mean p (fun x => ind (a x - c ∈ H)) ≤ ρ)
    (h₂ : (gs ++ fs).Pairwise fun a a' => mean p (fun x => ind (a x - a' x ∈ H)) ≤ ρ) :
    mean p (fun x => mixed H (gs.map (· x) ++ g) (fs.map (· x) ++ f)) ≤ mixed H g f +
      (gs.length * (g.length + f.length) + gs.length * (gs.length + fs.length) + g.length * fs.length : ℕ) * ρ := by
  rw [List.pairwise_append] at h₂
  have e (x) : cross H (gs.map (· x) ++ g) (fs.map (· x) ++ f) = cross H (gs.map (· x)) (fs.map (· x)) +
      cross H (gs.map (· x)) ((f.map fun w _ => w).map (· x)) + cross H ((g.map fun w _ => w).map (· x)) (fs.map (· x)) + cross H g f := by
    simp [cross, near_append, List.sum_map_add, Function.comp_def, add_assoc]
  have a := pairs_step H p g gs (fun a ha => h₁ a (List.mem_append_left _ ha)) h₂.1
  have b := cross_le H p gs fs h₂.2.2
  have c := cross_le H p gs (f.map fun w _ => w) (by
    simp only [List.forall_mem_map]; exact fun a ha w _ => h₁ a (List.mem_append_left _ ha) w)
  have d := cross_le H p (g.map fun w _ => w) fs (by
    simp only [List.forall_mem_map]
    exact fun w _ a ha => by simpa only [← neg_sub w, neg_mem_iff] using h₁ a (List.mem_append_right _ ha) w)
  simp only [mixed, e, mean_add, mean_const]
  refine (add_le_add a (add_le_add (add_le_add (add_le_add b c) d) le_rfl)).trans ?_
  simp only [List.length_map]
  have : gs.length.choose 2 ≤ gs.length * gs.length := by simpa [sq] using Nat.choose_le_pow gs.length 2
  calc _ = pairs H g + cross H g f + (gs.length * g.length + gs.length.choose 2 + gs.length * fs.length + gs.length * f.length +
        g.length * fs.length : ℕ) * ρ := by push_cast; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (by nlinarith)) _)
end Vrf.Transparency.Ideal
