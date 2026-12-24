import Mathlib
import PinLoadLemmas
import MultiPointLeaves.LinkSoundness
/-! One store and one load with ideal challenges: the bound, its value at profile P1, and three
changes of the scheme under which a cheater always wins. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace StoredVectorPages.Pages
variable {M ι A F : Type} [Fintype M] [Fintype ι] [Field F] [Fintype F]

/-- The position distribution: group e cuts the positions into g e intervals of l e positions. -/
structure Groups (ι : Type) where
  u : ℕ
  g : Fin u → ℕ
  l : Fin u → ℕ
  cut : ∀ e, Fin (g e) × Fin (l e) ≃ ι

/-- One position in each interval of each group. -/
abbrev Groups.Draw (P : Groups ι) := ∀ e, Fin (P.g e) → Fin (P.l e)
/-- The number of opened leaves. -/
def Groups.t (P : Groups ι) : ℕ := ∑ e, P.g e
/-- Every drawn position lies in S. -/
def Groups.In (P : Groups ι) (x : P.Draw) (S : Finset ι) : Prop := ∀ e j, P.cut e (j, x e j) ∈ S

/-- Uniform probability on a finite type. -/
noncomputable def pr {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card α

lemma pr_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (p : α × β → Prop)
    (bad : α → Prop) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ a, ¬ bad a → pr (fun b => p (a, b)) ≤ ε) :
    pr p ≤ pr bad + ε := by
  have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have e : ((univ.filter p).card : ℝ) = ∑ a, ((univ.filter fun b => p (a, b)).card : ℝ) := by
    simp only [card_filter]; push_cast; rw [Fintype.sum_prod_type]
  have b : ∀ a, ((univ.filter fun b => p (a, b)).card : ℝ)
      ≤ ((if bad a then 1 else 0) + ε) * Fintype.card β := fun a => by
    split_ifs with hb'
    · have : ((univ.filter fun b => p (a, b)).card : ℝ) ≤ Fintype.card β := by
        exact_mod_cast card_le_univ _
      nlinarith
    · have := h a hb'; rw [pr, div_le_iff₀ hb] at this; linarith
  rw [pr, e, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun a _ => b a).trans (le_of_eq ?_)
  rw [← sum_mul, sum_add_distrib, sum_boole, pr]
  simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp

lemma Groups.size (P : Groups ι) (e) : Fintype.card ι = P.g e * P.l e := by
  rw [← Fintype.card_congr (P.cut e)]; simp

instance [Nonempty ι] (P : Groups ι) : Nonempty P.Draw :=
  ⟨fun e _ => ((P.cut e).symm (Classical.arbitrary ι)).2⟩

/-- **Lemma 4(a), any grouping.** -/
theorem load_groups [Nonempty ι] (P : Groups ι) (S : Finset ι) (a : ℕ) (ha : 1 < a)
    (h : S.card < a) : pr (fun x : P.Draw => P.In x S) ≤ (((a : ℝ) - 1) / Fintype.card ι) ^ P.t := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : (1 : ℝ) < a := by exact_mod_cast ha
  have hα : 0 < ((a : ℝ) - 1) / Fintype.card ι := div_pos (by linarith) hn
  have e : (univ.filter fun x : P.Draw => P.In x S) = Fintype.piFinset fun e =>
      univ.filter fun y : Fin (P.g e) → Fin (P.l e) =>
        ∀ j, (j, y j) ∈ univ.filter fun p => P.cut e p ∈ S := by
    ext x; rw [mem_filter]; simp [Groups.In]
  rw [pr, e, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), Fintype.card_piFinset,
    Fintype.card_pi, Groups.t, ← prod_pow_eq_pow_sum]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun e _ => ?_
  have hl : 0 < P.l e := ((P.cut e).symm (Classical.arbitrary ι)).2.pos
  have hc : (univ.filter fun p => P.cut e p ∈ S).card = S.card :=
    card_bijective _ (P.cut e).bijective (by simp)
  have := MultiPointLeafLink.strata (P.g e) (P.l e) (univ.filter fun p => P.cut e p ∈ S) _ hα hl (by
    rw [hc, ← Nat.cast_mul, ← P.size e, div_mul_cancel₀ _ hn.ne']
    have : (S.card : ℝ) + 1 ≤ a := by exact_mod_cast h
    linarith)
  simpa using this

/-- The loader's copy w' differs from the stored w, fits its pins at z and matches the tree's
word f at the drawn positions. -/
def Wins (enc : M → ι → A) (φ : M → F[X]) (P : Groups ι) (f : ι → Option A) (w : M) {s : ℕ}
    (z : Fin s → F) (w' : M) (x : P.Draw) : Prop :=
  w' ≠ w ∧ (∀ j, (φ w').eval (z j) = (φ w).eval (z j)) ∧
    ∀ e j, f (P.cut e (j, x e j)) = some (enc w' (P.cut e (j, x e j)))

/-- **One store and one load.** The word f and the vector w are fixed, the pins z are drawn, the
cheater picks its copy by any rule, and the positions are drawn. -/
theorem store_load [Nonempty ι] (enc : M → ι → A) (k a d s : ℕ) (hk : k ≤ a) (ha : 1 < a)
    (h : MDS enc k) (φ : M → F[X]) (hinj : Function.Injective φ) (hdeg : ∀ w, (φ w).natDegree ≤ d)
    (P : Groups ι) (f : ι → Option A) (w : M) (copy : (Fin s → F) → M) :
    pr (fun c : (Fin s → F) × P.Draw => Wins enc φ P f w c.1 (copy c.1) c.2) ≤
      ((Fintype.card ι).choose k : ℝ) / a.choose k * ((d : ℝ) / Fintype.card F) ^ s
        + (((a : ℝ) - 1) / Fintype.card ι) ^ P.t := by
  have h1 : (1 : ℝ) < a := by exact_mod_cast ha
  refine (pr_prod _ (fun z => z ∈ badPins enc φ f a s w) _
    (pow_nonneg (div_nonneg (by linarith) (by positivity)) _) fun z hz => ?_).trans
    (add_le_add ?_ le_rfl)
  · by_cases hw : a ≤ (agree enc f (copy z)).card
    · refine le_trans (le_of_eq ?_) (pow_nonneg (div_nonneg (by linarith) (by positivity)) _)
      rw [pr, filter_eq_empty_iff.2 fun x _ hx =>
        hx.1 (link_consistent enc φ f a s w _ z hz hw hx.2.1)]
      simp
    · refine le_trans ?_ (load_groups P (agree enc f (copy z)) a ha (by omega))
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun x hx => ?_)) (by positivity)
      simpa [Groups.In, agree] using (mem_filter.1 hx).2.2.2
  · have := (Rat.cast_le (K := ℝ)).2 (pin_prob enc k a d s hk h φ hinj hdeg f w)
    simpa [pr] using this

/-- The positions of profile P1: 34 = 32 + 2 among 16,384. -/
def groupsP1 : Groups (Fin 16384) where
  u := 2
  g := ![32, 2]
  l := ![512, 8192]
  cut e := finProdFinEquiv.trans (finCongr (by fin_cases e <;> rfl))

lemma choose_P1 : Nat.choose 16384 1024 ≤ 2 ^ 5520 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

set_option exponentiation.threshold 7000 in
/-- **Profile P1**: 8,192 elements of a field of size 2^256, 24 pins and 34 leaves. -/
theorem store_load_P1 (hF : Fintype.card F = 2 ^ 256) (ξ : Fin 16384 → F)
    (hξ : Function.Injective ξ) (f : Fin 16384 → Option (Fin 8 → F)) (w : Fin 8 → Fin 1024 → F)
    (copy : (Fin 24 → F) → Fin 8 → Fin 1024 → F) :
    pr (fun c : (Fin 24 → F) × groupsP1.Draw =>
      Wins (rsEnc ξ) flat groupsP1 f w c.1 (copy c.1) c.2) ≤ 1 / 2 ^ 136 := by
  refine (store_load _ 1024 1024 (1024 * 8 - 1) 24 le_rfl (by norm_num) (rs_mds ξ hξ) flat flat_inj
    (fun _ => ofVec_deg _) groupsP1 f w copy).trans ?_
  have c : ((Nat.choose 16384 1024 : ℕ) : ℝ) ≤ 2 ^ 5520 := by exact_mod_cast choose_P1
  have t : groupsP1.t = 34 := by decide
  rw [t, hF, Fintype.card_fin, Nat.choose_self]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right c (by positivity)) (by positivity)) le_rfl).trans ?_
  norm_num

/-- The field and the points of store_load_P1 exist. -/
example : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (ξ : Fin 16384 → F),
    Fintype.card F = 2 ^ 256 ∧ Function.Injective ξ := by
  letI : Fintype (GaloisField 2 256) := Fintype.ofFinite _
  have h : Fintype.card (GaloisField 2 256) = 2 ^ 256 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 256 (by norm_num)]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 16384) (β := GaloisField 2 256)
    (by rw [h, Fintype.card_fin]; norm_num)
  exact ⟨_, inferInstance, inferInstance, e, h, e.2⟩

/-! Changes of the scheme that lose: cases 2, 3 and 6 of Proposition 1. -/

lemma ofVec_shift {n : ℕ} (u v w : Fin n → F) (x : F) (h : (ofVec v).eval x = (ofVec w).eval x) :
    (ofVec fun i => u i + v i - w i).eval x = (ofVec u).eval x := by
  have : (ofVec fun i => u i + v i - w i) = ofVec u + ofVec v - ofVec w := by
    simp [ofVec, sum_sub_distrib, sum_add_distrib]
  rw [this, eval_sub, eval_add, h, add_sub_cancel_right]

/-- Fewer than K linear conditions leave a second vector. -/
lemma second {m k s : ℕ} {T : Type} [Fintype T] (ξ : ι → F) (z : Fin s → F) (I : T → ι)
    (h : s + Fintype.card T * m < k * m) (w : Fin m → Fin k → F) :
    ∃ w' ≠ w, (∀ j, (flat w').eval (z j) = (flat w).eval (z j)) ∧
      ∀ i, rsEnc ξ w' (I i) = rsEnc ξ w (I i) := by
  obtain ⟨a, b, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : Fin m → Fin k → F => ((fun j => (flat v).eval (z j)), fun i => rsEnc ξ v (I i))) (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right Fintype.one_lt_card (by rw [mul_comm m]; exact h))
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  refine ⟨fun c r => w c r + a c r - b c r, fun e => hne (funext fun c => funext fun r => ?_),
    fun j => ofVec_shift _ _ _ _ (congrFun e1 j),
    fun i => funext fun c => ofVec_shift _ _ _ _ (congrFun (congrFun e2 i) c)⟩
  have := congrFun (congrFun e c) r
  linear_combination this

/-- Case 3: a copy chosen after the positions always wins, against an honest tree. -/
theorem late_copy_wins {m k s : ℕ} (ξ : ι → F) (P : Groups ι) (h : s + P.t * m < k * m)
    (w : Fin m → Fin k → F) (z : Fin s → F) (x : P.Draw) :
    ∃ w', Wins (rsEnc ξ) flat P (fun i => some (rsEnc ξ w i)) w z w' x := by
  obtain ⟨w', h1, h2, h3⟩ := second ξ z (fun p : Σ e, Fin (P.g e) => P.cut p.1 (p.2, x p.1 p.2))
    (by simpa [Groups.t] using h) w
  exact ⟨w', h1, h2, fun e j => congrArg some (h3 ⟨e, j⟩).symm⟩

/-- Case 2: a tree chosen after the pins always wins. -/
theorem late_tree_wins {m k s : ℕ} (ξ : ι → F) (P : Groups ι) (h : s < k * m)
    (w : Fin m → Fin k → F) (z : Fin s → F) :
    ∃ w', ∀ x, Wins (rsEnc ξ) flat P (fun i => some (rsEnc ξ w' i)) w z w' x := by
  obtain ⟨w', h1, h2, -⟩ := second ξ z (Empty.elim : Empty → ι) (by simpa using h) w
  exact ⟨w', fun _ => ⟨h1, h2, fun _ _ => rfl⟩⟩

/-- Case 6: with no pins, the tree of any other vector always wins. -/
theorem no_pins_wins (enc : M → ι → A) (φ : M → F[X]) (P : Groups ι) (w w' : M) (h : w' ≠ w)
    (z : Fin 0 → F) (x : P.Draw) : Wins enc φ P (fun i => some (enc w' i)) w z w' x :=
  ⟨h, fun j => j.elim0, fun _ _ => rfl⟩

/-- The condition of case 3 holds at P1. -/
example : 24 + groupsP1.t * 8 < 1024 * 8 := by decide

#print axioms load_groups
#print axioms store_load
#print axioms store_load_P1
#print axioms late_copy_wins
#print axioms late_tree_wins
end StoredVectorPages.Pages
