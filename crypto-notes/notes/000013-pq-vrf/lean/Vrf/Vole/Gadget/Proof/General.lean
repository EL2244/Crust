import Vrf.Vole.Gadget.Proof.Residue
/-! # The tables are exact for all moduli that fit -/
noncomputable section
namespace Vrf.Vole.Crt
open Classical Polynomial Vrf.Math Finset
variable {τ m b : ℕ} {n : Fin τ → ℕ} {lead : Fin τ → Prop} {p : Fin τ → F2[X]} {P : Fin m → Place}

theorem atTrees_apply (q : F2[X]) (x : Σ i, Fin (n i + 1)) : atTrees n p q x = residue (p x.1) (n x.1 + 1) q x.2 := rfl
theorem monic_prod {ι : Type} {s : Finset ι} {f : ι → F2[X]} {d : ι → ℕ} (h : ∀ i ∈ s, (f i).IsMonicOfDegree (d i)) :
    (∏ i ∈ s, f i).IsMonicOfDegree (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n ih =>
    rw [prod_insert n, sum_insert n]; exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
theorem degree_mul_lt {q r : F2[X]} {a c : ℕ} (hq : q.degree < (a + 1 : ℕ)) (hr : r.degree < c) : (q * r).degree < (a + c : ℕ) := by
  by_cases z : q * r = 0
  · rw [z, degree_zero]; exact WithBot.bot_lt_coe _
  rw [← natDegree_lt_iff_degree_lt (left_ne_zero_of_mul z)] at hq; rw [← natDegree_lt_iff_degree_lt (right_ne_zero_of_mul z)] at hr
  rw [← natDegree_lt_iff_degree_lt z, natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]; omega
namespace Fit
variable (h : Fit b n lead p P)
include h
theorem isMonic_lead : (∏ i with lead i, p i).IsMonicOfDegree b := by
  have := monic_prod (s := univ.filter lead) fun i _ => h.monic i
  rwa [h.bits] at this
theorem card_lead : Fintype.card {x : Σ i, Fin (n i + 1) // lead x.1} = b := by
  rw [← h.bits, Fintype.card_subtype, card_filter, Fintype.sum_sigma, sum_filter]
  exact sum_congr rfl fun i _ => by split <;> simp
theorem inj_lead (q : F2[X]) (l : q.degree < b)
    (e : (LinearMap.funLeft F2 F2 (Subtype.val : {x : Σ i, Fin (n i + 1) // lead x.1} → _) ∘ₗ atTrees n p) q = 0) : q = 0 := by
  refine eq_zero_of_dvd_of_degree_lt (prod_dvd_of_coprime (t := univ.filter lead) (fun i _ j _ d => h.trees d) fun i hi => ?_)
    (degree_eq h.isMonic_lead ▸ l)
  exact (residue_eq_zero (h.monic i)).1 (funext fun t => congrFun e ⟨⟨i, t⟩, (mem_filter.1 hi).2⟩)
theorem atTrees_delta (c) (x : {x : Σ i, Fin (n i + 1) // lead x.1}) : atTrees n p (delta b n lead p c) x = c x :=
  congrFun (apply_solve h.inj_lead (by rw [Module.finrank_fintype_fun_eq_card, h.card_lead]) c) x
theorem degree_delta (c) : (delta b n lead p c).degree < (128 : ℕ) := (degree_solve c).trans_le (by exact_mod_cast h.large)
/-- All residues together fix a polynomial with 127 + b coefficients. -/
theorem inj_all (q : F2[X]) (l : q.degree < (127 + b : ℕ)) (e : (atTrees n p).prod (atPlaces P (127 + b)) q = 0) : q = 0 := by
  have e1 : atTrees n p q = 0 := congrArg Prod.fst e
  have e2 : ∀ k, (P k).residue (127 + b) q = 0 := congrFun (congrArg Prod.snd e)
  have m1 := monic_prod (s := univ) fun i _ => h.monic i
  have m2 := monic_prod (s := univ.filter fun k => ¬ (P k).inf) fun k _ => (h.good k).isMonic
  have d1 : ∏ i, p i ∣ q := prod_dvd_of_coprime (fun i _ j _ d => h.trees d) fun i _ =>
    (residue_eq_zero (h.monic i)).1 (funext fun t => congrFun e1 ⟨i, t⟩)
  have d2 : ∏ k with ¬ (P k).inf, poly (P k).modulus ∣ q :=
    prod_dvd_of_coprime (fun k hk l hl d => h.places d (mem_filter.1 hk).2 (mem_filter.1 hl).2) fun k hk =>
      (residue_eq_zero (h.good k).isMonic).1 (by have := e2 k; rwa [Place.residue, if_neg (mem_filter.1 hk).2] at this)
  have d := (IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun k hk => h.mixed i k (mem_filter.1 hk).2).mul_dvd d1 d2
  refine eq_zero_of_dvd_of_degree_lt d ?_
  rw [degree_eq (m1.mul m2), degree_lt_iff_coeff_zero]
  intro N hN
  by_cases c : 127 + b ≤ N
  · exact (degree_lt_iff_coeff_zero _ _).1 l N c
  have en := h.enough
  rw [← sum_filter_add_sum_filter_not univ (fun k => (P k).inf = true)] at en
  obtain ⟨k, hk⟩ : ∃ k, (P k).inf := by
    by_contra z
    rw [filter_false_of_mem fun k _ i => z ⟨k, i⟩, sum_empty] at en; omega
  rw [show univ.filter (fun k => (P k).inf = true) = {k} from
    eq_singleton_iff_unique_mem.2 ⟨by simpa, fun l hl => h.inf l k (mem_filter.1 hl).2 hk⟩, sum_singleton] at en
  have := congrFun (e2 k) ⟨127 + b - 1 - N, by omega⟩
  rw [Place.residue, if_pos hk] at this
  rwa [show N = 127 + b - 1 - (127 + b - 1 - N) by omega]
theorem recombine_apply {q : F2[X]} (l : q.degree < (127 + b : ℕ)) :
    recombine b n p P (atTrees n p q, atPlaces P (127 + b) q) = Gf.ev q :=
  congrArg Gf.ev (solve_apply h.inj_all l)
theorem rep_lift (c) : Gf.rep ((tables b n lead p P).lift c) = delta b n lead p c := Gf.rep_ev_of_lt (h.degree_delta c)
theorem rep_mask (ρ x) : Gf.rep (Gadget.mask (S := tables b n lead p P) ρ x) =
    delta b n lead p ρ + (∏ i with lead i, p i) * ofBits _ x := by
  refine (map_add Gf.rep _ _).trans (congrArg₂ _ (h.rep_lift ρ) (Gf.rep_ev_of_lt ?_))
  have := degree_mul_lt (a := b) (by rw [degree_eq h.isMonic_lead]; exact_mod_cast b.lt_succ_self) (degree_ofBits x)
  rwa [Nat.add_sub_cancel' h.large] at this
theorem atTrees_mask (ρ x) (y : {x : Σ i, Fin (n i + 1) // lead x.1}) :
    atTrees n p (Gf.rep (Gadget.mask (S := tables b n lead p P) ρ x)) y = ρ y := by
  rw [h.rep_mask, map_add, Pi.add_apply, h.atTrees_delta, atTrees_apply, (residue_eq_zero (h.monic _)).2
    ((dvd_prod_of_mem p (mem_filter.2 ⟨mem_univ _, y.2⟩)).mul_right _), Pi.zero_apply, add_zero]
theorem spot_eq (c) : Gadget.spot (S := tables b n lead p P) c = atTrees n p (delta b n lead p c) := by
  funext x; unfold Gadget.spot Gadget.join; split
  · next l => exact (h.atTrees_delta c ⟨x, l⟩).symm
  · exact congrArg (atTrees n p · x) (h.rep_lift c)
omit h in
theorem form_eq (e) (c) : Gadget.form (S := tables b n lead p P) e c =
    (P e.1).form e.2 ((P e.1).residue b (delta b n lead p c)) := by
  conv_rhs => rw [← univ_sum_single c, map_sum, map_sum, map_sum]
  refine sum_congr (by congr) fun x _ => ?_
  rw [← mul_one (c x), ← smul_eq_mul (c x), Pi.single_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
theorem mul (ρ c : (tables b n lead p P).Chal) (x) :
    ∑ y, Gadget.spot c y • (tables b n lead p P).treeWeight y
      (Gadget.cutAt (Gadget.join ρ ((tables b n lead p P).res (Gadget.mask ρ x))) y.1) +
    ∑ e, ((tables b n lead p P).f e (Gadget.mask ρ x) * Gadget.form e c) • (tables b n lead p P).weight e =
      Gadget.mask ρ x * (tables b n lead p P).lift c := by
  have e1 : Gadget.join ρ ((tables b n lead p P).res (Gadget.mask ρ x)) = atTrees n p (Gf.rep (Gadget.mask ρ x)) := by
    funext y; unfold Gadget.join; split
    · next l => exact (h.atTrees_mask ρ x ⟨y, l⟩).symm
    · rfl
  rw [e1, h.spot_eq]
  simp only [form_eq]
  generalize Gadget.mask ρ x = u
  change Gf 128 at u
  have hu := Gf.degree_rep u
  have hd : (delta b n lead p c).degree < b := degree_solve c
  change _ = u * Gf.ev (delta b n lead p c)
  generalize delta b n lead p c = d at hd
  have l : (Gf.rep u * d).degree < (127 + b : ℕ) := degree_mul_lt hu hd
  conv_rhs => rw [← Gf.ev_rep u, ← map_mul, ← h.recombine_apply l, ← Prod.fst_add_snd (_, _), map_add]
  congr 1
  · change ∑ y : Σ i, Fin (n i + 1), _ • Fintype.linearCombination F2 _ _ = _
    simp only [Fintype.linearCombination_apply, smul_sum, ← map_smul, ← map_sum]
    congr 1
    refine Prod.ext (funext fun z => ?_) (by simp [Prod.snd_sum])
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, Fintype.sum_sigma, smul_ite, smul_zero]
    rw [sum_eq_single z.1 (fun i _ d => by simp [d.symm]) (by simp), atTrees_apply, residue_mul (h.monic _)]
    simp only [if_true, Finset.sum_apply, Pi.smul_apply, smul_smul]; rfl
  · change ∑ e : Σ k, (P k).Form, _ • recombine b n p P _ = _
    simp only [← map_smul, ← map_sum]
    congr 1
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun k => ?_)
    simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, Fintype.sum_sigma]
    rw [sum_eq_single k (fun i _ d => by simp [Pi.single_eq_of_ne d.symm]) (by simp)]
    simp only [Pi.single_eq_same]
    exact ((h.good k).mul (h.small k) h.large hu hd).symm
theorem exact : (tables b n lead p P).Exact where
  mul := h.mul
  inj c c' e := funext fun x => by rw [← h.atTrees_delta c, ← h.rep_lift, e, h.rep_lift, h.atTrees_delta]
  onto := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun y y' e => ?_, ?_⟩
    · dsimp only at e
      have e1 : y.1 = y'.1 := funext fun x => by rw [← h.atTrees_mask y.1 y.2, e, h.atTrees_mask]
      have e2 := congrArg Gf.rep e
      rw [h.rep_mask, h.rep_mask, e1, add_right_inj, mul_right_inj' h.isMonic_lead.monic.ne_zero] at e2
      exact Prod.ext e1 (funext fun t => by rw [← coeff_ofBits y.2, e2, coeff_ofBits])
    · refine Eq.trans ?_ (Gf.card (n := 128)).symm
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_add]
      congr 1
      have := h.large
      exact (congrArg₂ (· + ·) (by convert h.card_lead) (Fintype.card_fin _)).trans (by omega)
  used e z := (h.good e.1).used e.2 <| LinearMap.ext fun a => by
    obtain ⟨q, l, rfl⟩ := (h.good e.1).onto (h.small e.1) a
    rw [← solve_apply h.inj_lead l]
    exact (form_eq e _).symm.trans (by rw [Gadget.form, z]; simp)
end Fit
theorem general : General := fun _ _ _ _ _ _ _ h => h.exact
end Vrf.Vole.Crt
