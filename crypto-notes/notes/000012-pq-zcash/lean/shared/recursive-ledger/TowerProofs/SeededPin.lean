import TowerProofs.UniqueDecodingLevels
import TowerProofs.AccumulatedMatrixClaims
import SeededPolynomialPin.RigidSetCount
/-! The seeded pin, sharp form, in any monic basis, the algebra of the gadget with Y = X^16 + X, and radix rounds with pads. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP SeededPinCounts
section Mon
variable {K : Type} [Field K]
/-- monic, degree = index -/
def Mon (B : ℕ → K[X]) : Prop := ∀ j, (B j).Monic ∧ (B j).natDegree = j
noncomputable def cmb (B : ℕ → K[X]) (n : ℕ) (t : ℕ → K) : K[X] := ∑ c ∈ range n, C (t c) * B c
variable {B : ℕ → K[X]} (h : Mon B)
include h
theorem Mon.map {E : Type} [Field E] (φ : K →+* E) : Mon fun j => (B j).map φ := fun j => ⟨(h j).1.map φ, ((h j).1.natDegree_map φ).trans (h j).2⟩
theorem cmb_deg (n t) : (cmb B n t).degree < (n : ℕ) := (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun c m =>
  lt_of_le_of_lt (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans (h c).2.le)) (by exact_mod_cast mem_range.mp m))
theorem cmb_inj : ∀ n t, cmb B n t = 0 → ∀ c < n, t c = 0
  | n + 1, t, e, c, l => by
    have k := congrArg (coeff · n) e
    have lc := (h n).1.coeff_natDegree; rw [(h n).2] at lc
    rw [cmb, sum_range_succ] at e k
    simp only [coeff_add, coeff_C_mul, lc, mul_one, coeff_zero] at k
    rw [← cmb, coeff_eq_zero_of_degree_lt (cmb_deg h n t), zero_add] at k
    rw [k, C_0, zero_mul, add_zero] at e
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | rfl
    exacts [cmb_inj n t e c l, k]
theorem cmb_ex : ∀ (n : ℕ) (p : K[X]), p.degree < n → ∃ t, p = cmb B n t
  | 0, p, d => ⟨0, by simpa [cmb] using d⟩
  | n + 1, p, d => by
    have lc := (h n).1.coeff_natDegree; rw [(h n).2] at lc
    obtain ⟨t, e⟩ := cmb_ex n (p - C (p.coeff n) * B n) ((degree_lt_iff_coeff_zero _ _).mpr fun m l => by
      rw [coeff_sub, coeff_C_mul]
      rcases l.eq_or_lt with rfl | l
      · rw [lc, mul_one, sub_self]
      · rw [(degree_lt_iff_coeff_zero _ _).mp d m l, coeff_eq_zero_of_natDegree_lt (p := B n) ((h n).2.trans_lt l), mul_zero, sub_self])
    refine ⟨fun c => if c = n then p.coeff n else t c, ?_⟩
    rw [cmb, sum_range_succ, if_pos rfl, sum_congr rfl fun c m => by rw [if_neg (mem_range.mp m).ne], ← cmb, ← e, sub_add_cancel]
end Mon
section Seed
variable {F K ι Sd : Type} [Field F] [Field K] [Algebra F K] [Fintype ι] [Fintype Sd] {w : ℕ}
/-- z_i at a point -/
noncomputable def zv (B : ℕ → F[X]) (e : Sd → K) {ρ} (s : Fin ρ → Sd × Sd) (i : ℕ) (x : F) : K := ∑ j, e (s j).1 * e (s j).2 ^ i * algebraMap F K ((B j).eval x)
theorem pin_basis (E : Type) [Field E] [Infinite E] [Algebra F E] [Algebra K E] [IsScalarTower F K E] {B : ℕ → F[X]} (hB : Mon B) {pt : ι → F} (hpt : Function.Injective pt) (U : Fin w → ι → F) (U0 : ι → K) (k r As : ℕ) (h1 : k + 2 * r + 1 ≤ As)
    (h2 : k + 3 * r ≤ As) {e : Sd → K} (he : Function.Injective e) :
    #{s : Fin (r + 1) → Sd × Sd | ∃ g : K[X], g.degree < (k + r : ℕ) ∧ ∃ S : Finset ι, As ≤ #S ∧
      (∀ x ∈ S, g.eval (algebraMap F K (pt x)) = U0 x + ∑ i : Fin w, zv B e s i (pt x) * algebraMap F K (U i x)) ∧ ¬ ∃ D : F[X], ∀ i, ∃ P, Sol pt k r S (U i) D P}
      * (As - (r + 1)).choose (k + r) ≤ (Fintype.card Sd + (w - 1) * Fintype.card Sd) ^ (r + 1) * (Fintype.card ι).choose (k + 2 * r + 1) := by
  let φ : K →+* E := algebraMap K E
  let pE : ι → E := fun x => algebraMap F E (pt x)
  let UE : Fin w → ι → E := fun i x => algebraMap F E (U i x)
  have hφ : ∀ b : F, φ (algebraMap F K b) = algebraMap F E b := fun b => (IsScalarTower.algebraMap_apply F K E b).symm
  have hpE : Function.Injective pE := (algebraMap F E).injective.comp hpt
  let mV : (ι → E) → (Fin (r + 1) → E) →ₗ[E] (ι → E) := fun V => Fintype.linearCombination E fun j x => algebraMap F E ((B j).eval (pt x)) * V x
  let Rig : Finset (Finset ι) := {T ∈ powersetCard (k + 2 * r + 1) (univ : Finset ι) | ∃ a : Fin w → E, (RS pE (k + r) T).comap (mV fun x => ∑ i, a i * UE i x) = ⊥}
  let v : Fin (r + 1) → Fin w → ι → E := fun j i x => algebraMap F E ((B j).eval (pt x)) * UE i x
  let Pass : (Fin (r + 1) → Sd × Sd) → Finset ι → Prop := fun s T => (fun x => φ (U0 x)) + ∑ j, φ (e (s j).1) • momG (fun a => φ (e a)) (v j) (s j).2 ∈ RS pE (k + r) T
  have step1 : ∀ T ∈ Rig, #{s | Pass s T} ≤ (Fintype.card Sd + (w - 1) * Fintype.card Sd) ^ (r + 1) := by
    intro T hT
    obtain ⟨a, ha⟩ := (mem_filter.1 hT).2
    refine le_of_eq_of_le (by congr) (seed_countG (φ := fun y => φ (e y)) (φ.injective.comp he) (ψ := fun a => φ (e a)) (φ.injective.comp he) (r + 1) v (fun _ => a)
      (RS pE (k + r) T) (fun x => φ (U0 x)) fun d hd => ?_)
    rw [← Submodule.mem_bot E, ← ha, Submodule.mem_comap]
    convert hd using 1
    funext x
    simp only [mV, Fintype.linearCombination_apply, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [← smul_eq_mul]
  refine (card_nsmul_le_sum _ (fun s => #{T ∈ Rig | Pass s T}) _ fun s hs => ?_).trans ((sum_le_sum_of_subset (filter_subset _ _)).trans
    ((dbl _ _ _).le.trans ((sum_le_card_nsmul _ _ _ step1).trans ?_)))
  · obtain ⟨g, hg, S, hA, hS, hno⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ : ∃ a : Fin w → E, ¬ ∃ D P, Sol pE k r S (fun x => ∑ i, a i * UE i x) D P := by
      by_contra hc
      push Not at hc
      obtain ⟨D, hD⟩ := three_points hpE (h2.trans hA) _ hc
      exact hno (descend hD)
    have rig : (RS pE (k + r) S).comap (mV fun x => ∑ i, a i * UE i x) = ⊥ := by
      rw [eq_bot_iff]
      rintro d ⟨P, hP, hf⟩
      by_contra hd
      have m := hB.map (algebraMap F E)
      have hD : cmb (fun j => (B j).map (algebraMap F E)) (r + 1) (fun j => d (Fin.ofNat _ j)) ≠ 0 := fun z => hd (funext fun j => by simpa using cmb_inj m _ _ z j j.2)
      refine ha ⟨_, P, hD, Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hD).mpr (cmb_deg m _ _)), hP, fun x hx => ?_⟩
      rw [← hf x hx, cmb, sum_range]
      simp [mV, pE, Fintype.linearCombination_apply, eval_finsetSum, sum_mul, mul_assoc, aeval_algebraMap_apply]
    have hpass : Pass s S := by
      refine ⟨g.map φ, by rwa [degree_map], fun x hx => ?_⟩
      simp only [pE]
      rw [← hφ, eval_map, eval₂_hom, hS x hx]
      simp only [zv, momG, v, UE, map_add, map_sum, map_mul, map_pow, hφ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, sum_mul]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have := count_rigid (K := k + r) (ρ := r + 1) (fun T => (RS pE (k + r) T).comap (mV fun x => ∑ i, a i * UE i x) = ⊥)
      (fun T T' h h' => le_bot_iff.1 (h' ▸ Submodule.comap_mono (RS_anti pE _ h)))
      (fun S hS hc R hR hK => extend hpE _ hS hc hR hK) (#S - (k + r + (r + 1))) (k + r) S ∅ rig (by omega) (empty_subset _) (by simp)
    refine (Nat.choose_le_choose _ (by omega)).trans (this.trans (card_le_card fun T hT => ?_))
    obtain ⟨t1, -, t3⟩ := mem_filter.1 hT
    obtain ⟨t2, t4⟩ := mem_powersetCard.1 t1
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by omega⟩, a, t3⟩, RS_anti _ _ t2 hpass⟩
  · rw [smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ ((card_filter_le _ _).trans ?_)
    rw [card_powersetCard, card_univ]
theorem conorm {D : F[X]} (hD : D ≠ 0) (Y : F[X]) : ∃ N D' : F[X], N ≠ 0 ∧ N.natDegree ≤ D.natDegree ∧ D * D' = N.comp Y := by
  have := (AdjoinRoot.powerBasis hD).finite
  obtain ⟨D', e⟩ := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk D ((minpoly F (AdjoinRoot.mk D Y)).comp Y) = 0 by
    rw [← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq, minpoly.aeval])
  exact ⟨_, D', minpoly.ne_zero_of_finite _ _, (minpoly.natDegree_le _).trans (AdjoinRoot.powerBasis hD).finrank.le, e.symm⟩
/-- the coordinate of X_15 at Y = z -/
noncomputable def lam (z : K) : K[X] →ₗ[K] K := (lcoeff K 15).comp (modByMonicHom (X ^ 16 + X - C z))
theorem lam_mod (z : K) {p q : K[X]} (h : X ^ 16 + X - C z ∣ p - q) : lam z p = lam z q :=
  congrArg (coeff · 15) (modByMonic_eq_of_dvd_sub (by monicity!) h)
theorem lam_comp (z : K) (N p : K[X]) : lam z (N.comp (X ^ 16 + X) * p) = N.eval z * lam z p := by
  rw [← smul_eq_mul (N.eval z), ← map_smul, smul_eq_C_mul]
  refine lam_mod z ?_
  rw [← sub_mul]
  have := sub_dvd_eval_sub (X ^ 16 + X) (C z) (N.map C)
  rw [eval_map, eval_map, eval₂_hom] at this
  exact this.mul_right _
theorem lam_low (z : K) {p : K[X]} (h : p.natDegree < 16) : lam z p = p.coeff 15 :=
  congrArg (coeff · 15) ((modByMonic_eq_self_iff (by monicity!)).mpr (degree_lt_degree (by rwa [show (X ^ 16 + X - C z : K[X]).natDegree = 16 by compute_degree!])))
end Seed
section Rad
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2]
/-- points, constants a m d of sum 1, Lagrange values L m x d of radix m -/
structure Rad (K : Type) where
  om : ℕ → K
  a : ℕ → ℕ → K
  L : ℕ → K → ℕ → K
def Rad.OK (R : Rad K) (m : ℕ) : Prop := ∑ d ∈ range m, R.a m d = 1 ∧ ∀ d < m, R.a m d ≠ 0 ∧ Deg (m - 1) (R.L m · d) ∧ ∀ e < m, R.L m (R.om e) d = if d = e then 1 else 0
/-- weight of entry i after the rounds (radix, coin), first round on the lowest digit -/
def wt (L : ℕ → K → ℕ → K) : List (ℕ × K) → ℕ → K
  | [], _ => 1
  | p :: l, i => L p.1 p.2 (i % p.1) * wt L l (i / p.1)
def Rad.P (R : Rad K) (m : ℕ) (x : K) (d : ℕ) : K := R.L m x d / R.a m d
def dot (n : ℕ) (a b : ℕ → K) : K := ∑ i ∈ range n, a i * b i
def pdot (l : List K) (p : ℕ → K) : K := dot l.length (l.getD · 0) p
theorem pdot_app (l : List K) (n) (c p : ℕ → K) : pdot (l ++ (List.range n).map c) p = pdot l p + ∑ i ∈ range n, c i * p (l.length + i) := by
  simp only [pdot, dot, List.length_append, List.length_map, List.length_range, sum_range_add]
  congr 1 <;> refine sum_congr rfl fun i m => ?_
  · rw [List.getD_append _ _ _ _ (mem_range.mp m)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, mem_range.mp m]
variable (dK : Msg → ℕ → K) (ch : ℕ → Cell → Option K) (R : Rad K)
/-- rounds R(m, d); state: value and the weights of the pads used so far; ch a = a coin for error a -/
def rr (d : ℕ) : List ℕ → K → List K → IP Msg Cell (List (ℕ × K) × K × List K)
  | [], v, l => .ret ([], v, l)
  | m :: ms, v, l => send (2 * d * (m - 1)) fun h => chal (ch (d * (m - 1))) fun x => let c := fun i => x ^ (i + 1) + ∑ e ∈ range m, R.a m e * R.om e ^ (i + 1)
      (rr d ms (v + dot (d * (m - 1)) c (dK h)) (l ++ (List.range (d * (m - 1))).map c)).bind fun o => .ret ((m, x) :: o.1, o.2)
theorem dot_wt (L : ℕ → K → ℕ → K) (m x l N f) : dot (m * N) (wt L ((m, x) :: l)) f = dot N (wt L l) fun j => ∑ e ∈ range m, L m x e * f (e + m * j) := by
  simp only [dot, sum_split, mul_sum, wt]
  refine sum_congr rfl fun j _ => sum_congr rfl fun e he => ?_
  have := mem_range.mp he
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, zero_add]; ring
variable [Fintype Cell] {ε : ℝ} {ch R}
theorem rr_safe {ι κ : Type} (s : Finset ι) {d} (G : ι → (κ → K) → K) (hG : ∀ n k (f : κ → K → K), (∀ j, Deg n (f j)) → Deg (d * n) fun x => G k fun j => f j x) (p : ℕ → K) (c : K) :
    ∀ (ms : List ℕ) (_ : ∀ m ∈ ms, R.OK m ∧ Draw ε (((d + 1) * (m - 1) : ℕ) / Fintype.card K) (ch ((d + 1) * (m - 1)))) (u : ι → ℕ → K) (t : κ → ℕ → K) (v l),
    v ≠ pdot l p + c + ∑ i ∈ range ms.prod, ∑ k ∈ s, u k i * G k (t · i) →
    Safe ε (fun o => o.2.1 ≠ pdot o.2.2 p + c + ∑ k ∈ s, dot ms.prod (wt R.P o.1) (u k) * G k fun j => dot ms.prod (wt R.L o.1) (t j)) (rr dK ch R (d + 1) ms v l)
  | [], _, u, t, v, l, h => by simpa [rr, Safe, dot, wt] using h
  | m :: ms, o, u, t, v, l, h => fun y => by
    obtain ⟨⟨a1, a2⟩, dr⟩ := o m (by simp)
    refine safe_chal dr _ ?_ fun x n => (rr_safe s G hG p c ms (fun m h => o m (by simp [h])) (fun k j => ∑ e ∈ range m, R.P m x e * u k (e + m * j))
      (fun k j => ∑ e ∈ range m, R.L m x e * t k (e + m * j)) _ _ n).bind fun b z => by simpa only [Safe, List.prod_cons, dot_wt] using z
    simp only [pdot_app, dot]
    have dc : ∀ f : ℕ → K, Deg ((d + 1) * (m - 1)) fun x => ∑ i ∈ range ((d + 1) * (m - 1)), (x ^ (i + 1) + ∑ e ∈ range m, R.a m e * R.om e ^ (i + 1)) * f i :=
      fun f => Deg.sum _ fun i hi => (((Deg.pow _).le (mem_range.mp hi)).add (Deg.const _)).mulc _
    refine Deg.pr ((Deg.const _).add (dc _)) ((((Deg.const _).add (dc _)).add (Deg.const _)).add (Deg.sum _ fun j _ => Deg.sum _ fun k _ => ?_)) fun e => h ?_
    · exact ((Deg.sum _ fun e he => by simpa only [Rad.P, div_eq_mul_inv] using ((a2 e (mem_range.mp he)).2.1.mulc _).mulc _).mul
        (hG _ k _ fun j => Deg.sum _ fun e he => (a2 e (mem_range.mp he)).2.1.mulc _)).le (by rw [add_mul, one_mul, add_comm])
    have z : ∀ f : ℕ → K, ∑ e ∈ range m, R.a m e * ∑ i ∈ range ((d + 1) * (m - 1)), (R.om e ^ (i + 1) + ∑ e ∈ range m, R.a m e * R.om e ^ (i + 1)) * f i = 0 := fun f => by
      simp only [mul_sum (range (_ * _))]; rw [sum_comm]
      exact sum_eq_zero fun i _ => by simp only [← mul_assoc, ← sum_mul, mul_add, sum_add_distrib, a1, one_mul, CharTwo.add_self_eq_zero, zero_mul]
    have := sum_congr (rfl : range m = _) fun i _ => congrArg (R.a m i * ·) (congrFun e (R.om i))
    simp only [mul_add, sum_add_distrib, z, ← sum_mul, a1, one_mul, add_zero] at this
    rw [this, List.prod_cons, sum_split, sum_comm]; congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have q : ∀ f : ℕ → K, ∑ e ∈ range m, R.L m (R.om i) e * f e = f i := fun f => by
      rw [sum_congr rfl fun e he => by rw [(a2 e (mem_range.mp he)).2.2 i hi]]; simp [hi]
    simp only [mul_sum, Rad.P, div_mul_eq_mul_div, mul_div_assoc, q]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by have := (a2 i hi).1; field_simp
/-- a nonzero table keeps a nonzero fold -/
theorem rr_nz {d} : ∀ (ms : List ℕ) (_ : ∀ m ∈ ms, R.OK m ∧ Draw ε (((d + 1) * (m - 1) : ℕ) / Fintype.card K) (ch ((d + 1) * (m - 1)))) (t : ℕ → K) (v l),
    (∃ i < ms.prod, t i ≠ 0) → Safe ε (fun o => dot ms.prod (wt R.L o.1) t ≠ 0) (rr dK ch R (d + 1) ms v l)
  | [], _, t, v, l, h => by simpa [rr, Safe, dot, wt] using h
  | m :: ms, o, t, v, l, ⟨i, hi, h⟩ => fun y => by
    obtain ⟨⟨a1, a2⟩, dr⟩ := o m (by simp)
    have m0 : 0 < m := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    refine safe_chal dr _ ?_ fun x n => (rr_nz ms (fun m h => o m (by simp [h])) (fun j => ∑ e ∈ range m, R.L m x e * t (e + m * j)) _ _
      ⟨i / m, Nat.div_lt_of_lt_mul hi, n⟩).bind fun b z => by simpa only [Safe, List.prod_cons, dot_wt] using z
    refine Deg.pr ((Deg.sum _ fun e he => (a2 e (mem_range.mp he)).2.1.mulc _).le (Nat.le_mul_of_pos_left _ (by omega))) (Deg.const 0) fun e => h ?_
    have := congrFun e (R.om (i % m))
    rw [sum_congr rfl fun e he => by rw [(a2 e (mem_range.mp he)).2.2 _ (Nat.mod_lt _ m0)]] at this
    simpa [Nat.mod_lt _ m0, Nat.mod_add_div] using this
end Rad
#print axioms pin_basis
#print axioms rr_safe
end TowerProofs
