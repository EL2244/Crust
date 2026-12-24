import Vrf.Select.Proof.GrindLaw
import Vrf.Select.Proof.ExpandTop
/-! # Valid counters, cells of two points, and the bound with grinding -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Finset Vrf.Qrom
open scoped ENNReal

theorem unif_eval {K A : Type} [Fintype K] [Fintype A] [Nonempty A] (k : K) (φ : A → ℝ≥0∞) :
    mean (unif (K → A)) (fun t => φ (t k)) = mean (unif A) φ := by
  rw [Ideal.mean_table_update k]; simp
theorem dense_le {C H R B : Type} [Fintype C] [Fintype H] [Fintype R] [Fintype B] [Nonempty B] (i : Fintype (H → Equiv.Perm B))
    (key : C → H) (x : C → R → B) (hx : ∀ c, Injective (x c)) (T : C → Set B) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hT : ∀ c, Core.mass (unif B) (T c) ≤ ρ) : Core.mass (@unif _ i _)
      {π | ∃ c, (1 + δ) * ρ * Fintype.card R < (univ.filter fun f => π (key c) (x c f) ∈ T c).card} ≤
      Fintype.card C * tail δ ρ (Fintype.card R) := by
  obtain rfl : Pi.instFintype = i := Subsingleton.elim _ i
  refine union_le _ _ (tail_pos ..).le fun c => ?_
  refine (unif_eval (key c) fun P : Equiv.Perm B => ind ((1 + δ) * ρ * Fintype.card R <
    (univ.filter fun f => P (x c f) ∈ T c).card)).trans_le ?_
  convert chernoff (unif (Equiv.Perm B)) (fun f P => P (x c f) ∈ T c) hρ hδ fun s => ?_
  have := perm_into (x := fun f : s => x c f.1) (fun _ _ e => Subtype.ext (hx c e)) _ (hT c)
  rw [Fintype.card_coe] at this
  refine le_trans (mean_ind_mono _ fun P _ u => ?_) this
  exact fun f => u f.1 f.2
theorem grindShare : GrindShare := by
  intro H I R _ _ _ _ _ T ρ δ hδ hρ hT
  refine ⟨?_, fun r π F u h i => ?_⟩
  · have := fun i => dense_le (C := H × I) (H := H) (R := R) i Prod.fst (fun c f => (c.2, f))
      (fun _ _ _ e => congrArg Prod.snd e) (fun c => T c.1 c.2) hρ hδ fun c => hT c.1 c.2
    rw [Fintype.card_prod, Nat.cast_mul] at this
    refine le_trans (mass_mono _ ?_) (this _)
    rintro π ⟨h, i, u⟩
    exact ⟨(h, i), u⟩
  · have := share_le (fun f => π h (i, f) ∈ T h i) fun v => u ⟨h, i, by convert v⟩
    simpa [shifted] using this
theorem grindAtAny : GrindAtAny := by
  intro H I R _ _ _ _ _ T ρ hH hI hR this hT
  refine ((grindShare H I R T _ (1 / 2 ^ 20) (by positivity) (le_trans (by positivity) this) hT).1).trans ?_
  have t : tail (1 / 2 ^ 20) ρ (Fintype.card R) ≤ Real.exp (-(2 ^ 22 + 288)) := tail_le (by positivity) (by
    rw [hR]; push_cast
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)))
  have n : Real.logb 2 (Fintype.card H * Fintype.card I) ≤ 288 := by
    rw [hH, hI, ← Nat.cast_mul, ← pow_add, Nat.cast_pow, Real.logb_pow]; simp
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans ((contexts_le (by positivity) n (by norm_num)).trans_eq ?_)
  congr 1; ring
theorem density_ge {g : ℕ} (h : g ≤ 32) : (1 : ℝ) / 2 ^ 32 ≤ 1 / 2 ^ g :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
theorem grindAt : GrindAt := fun H I R _ _ _ _ _ T _ hH hI hR hg => grindAtAny H I R T _ hH hI hR (density_ge hg)

section Tables
variable {X : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x))
theorem tables_eq (g) : tables ν g = ∏ x, ν x (g x) := rfl
/-- One answer of a table may be drawn again. -/
theorem tables_fresh (x : X) (φ : Table V → ℝ≥0∞) :
    mean (tables ν) φ = mean (tables ν) fun g => mean (ν x) fun v => φ (update g x v) := by
  let e : Table V × V x ≃ Table V × V x := Involutive.toPerm (fun c => (update c.1 x c.2, c.1 x)) fun c => by simp
  have w (g : Table V) (v) : tables ν (update g x v) * ν x (g x) = tables ν g * ν x v := by
    rw [tables_eq, tables_eq, ← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ (fun y => ν y (g y)) (mem_univ x),
      update_self, prod_congr rfl fun y hy => by rw [update_of_ne (ne_of_mem_erase hy)]]
    ring
  have l : mean (tables ν) φ = ∑' c : Table V × V x, tables ν c.1 * ν x c.2 * φ c.1 := by
    rw [ENNReal.tsum_prod', Common.mean]
    refine tsum_congr fun g => ?_
    simp only [mul_right_comm _ _ (φ g), ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  rw [l, ← e.tsum_eq, ENNReal.tsum_prod', Common.mean]
  refine tsum_congr fun g => ?_
  rw [Common.mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun v => (congrArg (· * _) (w g v)).trans (mul_assoc ..)
end Tables
theorem expandPoints : ExpandPoints := by
  intro C D X Y V _ _ _ _ ν pt read L ε δ hδ hε inj h
  refine union_le _ _ (tail_pos ..).le fun c => ?_
  convert chernoff (tables ν) (fun s g => read s (g (pt s)) ∈ L c s) hε hδ fun t => ?_
  induction t using Finset.induction with
  | empty => simp [ind]
  | insert a t ha ih =>
    rw [tables_fresh ν (pt a), card_insert_of_notMem ha, pow_succ]
    refine (mean_mono _ (g' := fun g => ind (∀ s ∈ t, read s (g (pt s)) ∈ L c s) * .ofReal ε) fun g _ => ?_).trans
      ((mean_mul_const ..).trans_le (mul_le_mul_left ih _))
    refine le_trans (mean_mono _ fun v _ => ?_) ((Common.mean_mul ..).trans_le (mul_le_mul_right (h c a) _))
    rw [← ind_and]
    refine ind_mono fun u => ⟨fun s hs => ?_, by simpa only [update_self] using u a (mem_insert_self ..)⟩
    have := u s (mem_insert_of_mem hs)
    rwa [update_of_ne fun e : pt s = pt a => ha (by rw [← inj e]; exact hs)] at this
theorem pairShare : PairShare := by
  intro X V _ _ ν u w A B r ε ne hr hA hB
  rw [tables_fresh ν w, ENNReal.ofReal_mul hr]
  refine (mean_mono _ (g' := fun g => ind (g u ∈ A) * .ofReal ε) fun g _ => ?_).trans ?_
  · simp only [update_self, update_of_ne ne, ind_and, Common.mean_mul]
    exact mul_le_mul_right (hB _) _
  · rw [mean_mul_const, tables_fresh ν u]
    exact mul_le_mul_left (mean_le _ fun g _ => by simpa only [update_self] using hA) _

theorem via_map {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (f : α → β) (p : Prog Q R α) (k : (x : Q) → Prog Q' R' (R x)) :
    (f <$> p).via k = f <$> p.via k := by
  induction p with
  | ret a => rfl
  | draw p c ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x c ih => exact (congrArg (k x).bind (funext ih)).trans (Law.bind_assoc ..).symm
theorem grindChains {apart bound} (pos : ∀ q d h ε M J, 0 < M → 0 ≤ bound (Core.work q d h) ε M J)
    (digests : ∀ q d h : ℕ, OnChains apart (fun a o p => Player a o q d h p) (bound (Core.work q d (h + 1)))) :
    GrindChains apart bound := by
  intro Z G H I R K α V RG _ _ _ _ _ J D _ _ C _ ν E a o o' p test script Bad F bad q d h ε M β β' h0 hM hβ' hD hE hβ hp good
  have b0 := add_nonneg (pos q d (h + 1) ε M J hM) hβ'
  have β0 : 0 ≤ β := ENNReal.toReal_nonneg.trans hβ
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg b0 β0) ?_
  rw [(grindLaw Z G H I R Prop V RG).2, ← mean_ind_true, Common.mean_bind, ENNReal.ofReal_add b0 β0]
  refine (mean_le_add_bad _ (g' := fun _ => .ofReal (bound (Core.work q d (h + 1)) ε M J + β')) (B := (· ∈ Bad))
    (fun _ => mean_le_one _ ind_le_one) fun π _ hπ => ?_).trans (add_le_add (Common.mean_const ..).le (le_of_mass hβ))
  obtain ⟨m, ok, ap, few, imp⟩ := good π hπ
  rw [mean_ind_true, via_map]
  exact digests q d h _ G K α _ RG J D (C π) (lawF ν) E a o' _ test (script π) F (bad π) ε M β' h0 hM hβ' few hD ok ap hE
    (m ▸ grindCounts Z G H I R α V RG a o q d h π p hp) imp
theorem grindDigests (digests : Digests) : GrindDigests :=
  grindChains (fun _ _ _ _ _ _ _ => by unfold chainBound Core.work; positivity) digests
theorem grindShared (shared : DigestsShared) : GrindShared :=
  grindChains (fun _ _ _ _ _ _ _ => by unfold sharedBound Core.work; positivity) shared
end Vrf.Select
