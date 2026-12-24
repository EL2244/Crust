import Reproof.TreeSaltLocality
/-! tree_replace_bound: the second and third steps. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
namespace Forest
variable {Nd : ℕ → Type} {B L V Z : Type} [AddCommGroup L] (G : Forest Nd B L V Z)
  [Fintype B] [∀ i, Fintype (Nd i)] (J : Finset (Nd 0))
set_option linter.unusedSectionVars false
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

def act (i : ℕ) : Finset (Nd i) := univ.filter fun n => G.Path J i n ∨ G.Side J i n
def np (i : ℕ) : ℕ := (univ.filter (G.Path J i)).card
def ns (i : ℕ) : ℕ := (univ.filter (G.Side J i)).card
theorem act_card (i) : (G.act J i).card = G.np J i + G.ns J i := by
  rw [np, ns, ← card_union_of_disjoint (disjoint_filter.mpr fun n _ p s => s.1 p)]
  congr 1; ext n; simp [act]
theorem act_le {i} (h : i < G.i₀) : (G.act J i).card ≤ G.np J (i + 1) * (Fintype.card B + 1) := by
  rw [np, ← Fintype.card_option, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (G.par i) (fun n hn => ?_) (G.kidE h).symm.injective.injOn
  have := (mem_filter.mp hn).2
  simpa using this.elim (G.path_par J h) (G.side_par J h)
theorem np_le : ∀ i, i ≤ G.i₀ → G.np J i ≤ J.card
  | 0, _ => card_le_card fun n hn => (mem_filter.mp hn).2
  | i + 1, h => by
    refine le_trans (card_le_card_of_surjOn (fun n => (G.par i n).1) fun n hn => ?_)
      (np_le i (by omega))
    obtain ⟨b, hb⟩ := (mem_filter.mp hn).2
    exact ⟨G.kid i (n, b), by simpa using hb, by simp only [G.par_kid i h]⟩
theorem card_leaves : ∀ i, i ≤ G.i₀ →
    Fintype.card (Nd i) * (Fintype.card B + 1) ^ i = Fintype.card (Nd 0)
  | 0, _ => by simp
  | i + 1, h => by
    rw [← card_leaves i (by omega), ← Fintype.card_congr (G.kidE h)]
    simp [pow_succ]; ring

variable [Finite V] [Nonempty V] [Finite L] [Finite Z] [Nonempty B]
def putS (h : ℕ) (y : (Nd 0 → Option V) × ∀ i, Nd i → Option Z) (m : Nd h → Option Z) :=
  (y.1, Function.update y.2 h m)

theorem ideal_step (h) (hh : h ≤ G.i₀) : (unif (Nd 0 → V)).map (fun s => G.sh J s (h + 1))
    = ((unif (Nd 0 → V)).map fun s => G.sh J s h).bind fun y =>
      (pi fun n => (G.Pstar h n).map (G.mask J h n)).map (putS h y) := by
  refine ext_E fun f => ?_
  simp only [pi_map, ← G.dg_law h hh, E_map, E_bind]
  rw [← pi_unif (A := fun _ => V), resample _ fun l => G.Path J h (G.anc h l)]
  refine E_congr _ fun x => E_congr _ fun y => congrArg f ?_
  simp only [sh, putS]
  rw [G.sh_loc J (s' := x) h hh fun l p => by simp [p]]
  congr 2
  funext n
  simp only [mask]; split_ifs with c
  · rw [G.dg_loc (s' := y) h hh n fun l hl => by simp [hl, c.1]]
  · rfl

theorem real_step (h) (hh : h ≤ G.i₀) {q} (hw : Wise q (G.pool h)) (hq : (G.act J h).card ≤ q)
    (off : Nd h → L) : ((G.pool h).bind fun pl => (G.seed h).map fun σ =>
      G.sh J (fun l => G.cut (G.expand h σ (off + pl) l)) (h + 1))
    = ((unif (Nd h → L)).bind fun x => (G.seed h).map fun σ => (x, σ)).bind fun p =>
      (pi fun n => (G.Pn h p.2 n).map (G.mask J h n)).map
        (putS h (G.sh J (fun l => G.cut (G.expand h p.2 p.1 l)) h)) := by
  have loc : ∀ σ (lab x y : Nd h → L), (∀ n, G.Path J h n → lab n = x n) →
      (∀ n, G.Side J h n → lab n = y n) → G.sh J (fun l => G.cut (G.expand h σ lab l)) (h + 1)
        = putS h (G.sh J (fun l => G.cut (G.expand h σ x l)) h)
          fun n => G.mask J h n (G.dig h σ n (y n)) := by
    intro σ lab x y a b
    simp only [sh, putS, G.dg_expand h hh]
    rw [G.sh_real J h hh σ lab x a]
    congr 2
    funext n
    simp only [mask]; split_ifs with c
    · rw [b n c]
    · rfl
  refine ext_E fun f => ?_
  simp only [Pn, pi_map, E_map, E_bind]
  rw [hw.E (G.act J h) hq, E_unif_add off fun lab => (G.seed h).E fun σ =>
    f (G.sh J (fun l => G.cut (G.expand h σ lab l)) (h + 1)), ← pi_unif (A := fun _ => L),
    resample _ (G.Path J h)]
  · refine E_congr _ fun x => ?_
    rw [E_comm]
    exact E_congr _ fun σ => E_congr _ fun y => congrArg f
      (loc σ _ x y (fun n p => by simp [p]) fun n p => by simp [p.1])
  · intro x y e
    refine E_congr _ fun σ => congrArg f ?_
    rw [loc σ (off + y) (off + y) (off + y) (fun _ _ => rfl) fun _ _ => rfl]
    exact loc σ _ _ _ (fun n p => by simp [e n (by simp [act, p])])
      fun n p => by simp [e n (by simp [act, p])]

theorem step2 (hcut : (unif L).map G.cut = unif V) (hkey : ∀ i < G.i₀, Universal (G.key i)) {t : ℕ}
    (hw : ∀ i ≤ G.i₀, Wise ((Fintype.card B + 1) * t) (G.pool i)) (hJ : J.card ≤ t)
    (htop : Fintype.card (Nd G.i₀) ≤ (Fintype.card B + 1) * t) (h : ℕ) (hh : h ≤ G.i₀) : ∀ off,
    DV ((G.pool h).bind fun pl => (G.seed h).map fun σ =>
        G.sh J (fun l => G.cut (G.expand h σ (off + pl) l)) (h + 1))
      ((unif (Nd 0 → V)).map fun s => G.sh J s (h + 1))
      ((G.act J h).card * (Fintype.card B + 1) ^ h * (Nat.card Z * (Nat.card L : ℝ)⁻¹)) := by
  have d0 : (0 : ℝ) ≤ Nat.card Z * (Nat.card L : ℝ)⁻¹ := by positivity
  have AB : ∀ h, h ≤ G.i₀ → DV ((unif (Nd h → L)).bind fun x => (G.seed h).map fun σ =>
        G.sh J (fun l => G.cut (G.expand h σ x l)) h) ((unif (Nd 0 → V)).map fun s => G.sh J s h)
        (G.np J h * (Fintype.card B + 1) ^ h * (Nat.card Z * (Nat.card L : ℝ)⁻¹)) → ∀ off,
      DV ((G.pool h).bind fun pl => (G.seed h).map fun σ =>
        G.sh J (fun l => G.cut (G.expand h σ (off + pl) l)) (h + 1))
      ((unif (Nd 0 → V)).map fun s => G.sh J s (h + 1))
      ((G.act J h).card * (Fintype.card B + 1) ^ h * (Nat.card Z * (Nat.card L : ℝ)⁻¹)) := by
    intro h hh A off
    have hq : (G.act J h).card ≤ (Fintype.card B + 1) * t := by
      rcases hh.eq_or_lt with e | e
      · subst e; exact (card_le_univ _).trans htop
      · rw [mul_comm]
        exact (G.act_le J e).trans (Nat.mul_le_mul_right _ ((G.np_le J _ e).trans hJ))
    rw [G.real_step J h hh (hw h hh) hq, G.ideal_step J h hh]
    have s1 := G.step1 hcut hkey h hh
    have A' : DV (((unif (Nd h → L)).bind fun x => (G.seed h).map fun σ => (x, σ)).map
        fun p => G.sh J (fun l => G.cut (G.expand h p.2 p.1 l)) h) ((unif (Nd 0 → V)).map fun s => G.sh J s h)
        (G.np J h * (Fintype.card B + 1) ^ h * (Nat.card Z * (Nat.card L : ℝ)⁻¹)) := by
      convert A using 1; exact ext_E fun f => by simp only [E_map, E_bind]
    refine DV.mono (A'.chain
      (e := fun p => ∑ n, if G.Side J h n then KLv (G.Pn h p.2 n) (G.Pstar h n) else 0)
      fun p _ => DV.map (DV.pi fun n => ?_) _) ?_
    · by_cases c : G.Side J h n
      · simp only [c, ite_true]; exact ((s1 n).1 _).map _
      · have : ∀ μ : Law Z, μ.map (G.mask J h n) = ret none := fun μ =>
          ext_E fun f => by simp [mask, c]
        simp only [c, ite_false, this]; exact DV.refl _
    · simp only [E_bind, E_map, E_const, ← sum_filter, E_sum]
      refine (add_le_add le_rfl (sum_le_card_nsmul _ _ _ fun n _ => (s1 n).2)).trans ?_
      rw [act_card, ns, nsmul_eq_mul, Nat.cast_add]
      have : (0 : ℝ) ≤ (univ.filter (G.Side J h)).card := Nat.cast_nonneg _
      nlinarith [mul_nonneg this d0]
  induction h with
  | zero =>
    refine AB 0 hh (DV.mono (a := 0) ?_ (by positivity))
    convert DV.refl _ using 1
    refine ext_E fun f => ?_
    rw [← pi_unif (A := fun _ => V), ← hcut, pi_map, pi_unif]
    simp only [E_map, E_bind, expand, E_const]
  | succ h ih =>
    refine AB _ hh ?_
    have := DV.mix (unif (Nd (h + 1) → L)) fun x _ => DV.mix (G.key h) fun T _ =>
      DV.mix (unif (B → L)) fun k _ => ih (by omega) fun n => split T k (x (G.par h n).1) (G.par h n).2
    simp only [E_const] at this
    convert this.mono _ using 1
    · exact ext_E fun f => by simp only [E_map, E_bind, E_seed]; rfl
    · have : ((G.act J h).card : ℝ) ≤ G.np J (h + 1) * (Fintype.card B + 1) := by
        exact_mod_cast G.act_le J hh
      rw [pow_succ', ← mul_assoc (G.np J (h + 1) : ℝ)]
      gcongr

theorem forest_bound (hcut : (unif L).map G.cut = unif V) (hkey : ∀ i < G.i₀, Universal (G.key i)) {t : ℕ}
    (hw : ∀ i ≤ G.i₀, Wise ((Fintype.card B + 1) * t) (G.pool i))
    (htop : Fintype.card (Nd G.i₀) ≤ (Fintype.card B + 1) * t)
    (Jf : Z → Finset (Nd 0)) (hJ : ∀ d, (Jf d).card ≤ t) :
    DV (G.gen.map (G.seen Jf)) ((unif (Nd 0 → V)).map (G.seen Jf))
      (Fintype.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) := by
  refine (glue G.gen (unif _) (fun s => G.root (G.dg s G.i₀)) (fun d => G.shown (Jf d))
    (ε := Fintype.card (Nd 0) * (Nat.card Z * (Nat.card L : ℝ)⁻¹))
    (fun d s s' e => by rw [G.shown_root _ e]) fun d => ?_).mono (le_of_eq (by ring))
  have := G.step2 (Jf d) hcut hkey hw (hJ d) htop G.i₀ le_rfl 0
  simp only [sh_top, zero_add] at this
  convert this.mono _ using 1
  · exact ext_E fun f => by simp only [gen, bind_eq, pure_eq, E_map, E_bind, E_ret]
  · rw [← G.card_leaves _ le_rfl]; push_cast
    gcongr; exact card_le_univ _
end Forest
end Reproofs
