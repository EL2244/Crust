import Seal.Round
/-! The mixing, depth, site and layer steps. A unit is a batched group (n bits) or one thin record (no bit). -/
open Finset Module AffineMap
open scoped Classical NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Seal
open PolyMultLevels
variable {F : Type} [Field F] [Fintype F]
theorem zippel {σ : Type} [Fintype σ] {p : MvPolynomial σ F} (p0 : p ≠ 0) {d : ℕ} (h : p.totalDegree ≤ d) {i : Fintype (σ → F)} :
    Pr (fun c : σ → F => MvPolynomial.eval c p = 0) ≤ d / Fintype.card F := by
  obtain rfl := Subsingleton.elim Pi.instFintype i
  let φ := Fintype.equivFin σ
  have := MvPolynomial.schwartz_zippel_totalDegree (p := MvPolynomial.rename φ p)
    (fun z => p0 (MvPolynomial.rename_injective φ φ.injective (by simpa using z))) univ
  rw [← Pr_equiv (φ.symm.arrowCongr (Equiv.refl F))]
  have := this.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ((MvPolynomial.totalDegree_rename_le _ _).trans h)) (by positivity))
  simp only [Fintype.piFinset_univ, card_univ, MvPolynomial.eval_rename] at this
  rw [Pr, Fintype.card_fun, Fintype.card_fin]
  convert (NNRat.cast_le (K := ℝ)).2 this using 1 <;> simp [Equiv.arrowCongr]
/-- The mixing step. Row e (a pair of group and number) has the monomial mon e in et, th, and n e bits of records, read on the first coins of r. -/
structure Mix (E σ : Type) (L D : ℕ) where
  mon : E → σ →₀ ℕ
  inj : Function.Injective mon
  n : E → ℕ
  le : ∀ e, n e ≤ L
  deg : ∀ e, (mon e).sum (fun _ k => k) + n e ≤ D
section
variable {E σ : Type} [Fintype E] [Fintype σ] {L D : ℕ} (m : Mix E σ L D) (row : ∀ e, Cube (m.n e) → F)
noncomputable def Mix.val (c : σ ⊕ Fin L → F) : F :=
  ∑ e, ((m.mon e).prod fun i k => c (.inl i) ^ k) * mle (row e) fun b => c (.inr (b.castLE (m.le e)))
def ext {R : Type} [CommRing R] {n : ℕ} (t : Cube n → R) (r : Fin n → R) : R := ∑ i, (∏ b, if i b then r b else 1 - r b) * t i
theorem map_ext {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n} (t : Cube n → R) (r) :
    f (ext t r) = ext (fun i => f (t i)) fun b => f (r b) := by
  simp only [ext, map_sum, map_mul, map_prod, apply_ite f, map_sub, map_one]
theorem ext_at {n} (t : Cube n → F) (i : Cube n) : ext t (fun b => if i b then 1 else 0) = t i := by
  rw [ext, sum_eq_single i (fun j _ n => ?_) (by simp), prod_eq_one fun b _ => by cases h : i b <;> simp, one_mul]
  obtain ⟨b, n⟩ := Function.ne_iff.1 n
  rw [prod_eq_zero (mem_univ b) (by cases h : i b <;> simp_all), zero_mul]
open MvPolynomial
noncomputable def Mix.pol : MvPolynomial (σ ⊕ Fin L) F :=
  ∑ e, rename .inl (monomial (m.mon e) 1) * ext (fun i => C (row e i)) fun b => X (.inr (b.castLE (m.le e)))
theorem Mix.pol_deg : (m.pol row).totalDegree ≤ D := by
  refine totalDegree_finsetSum_le fun e _ => (totalDegree_mul _ _).trans ((add_le_add ?_ ?_).trans (m.deg e))
  · exact (totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _)
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  refine (totalDegree_finset_prod _ _).trans ((sum_le_card_nsmul _ _ 1 fun b _ => ?_).trans (by simp))
  split_ifs
  exacts [by simp, (totalDegree_sub _ _).trans (by simp)]
theorem Mix.pol_ne (h : ∃ e i, row e i ≠ 0) : m.pol row ≠ 0 := fun z => by
  obtain ⟨e, i, h⟩ := h
  let r : Fin L → F := fun b => if l : b < m.n e then if i ⟨b, l⟩ then 1 else 0 else 0
  have := congrArg (fun q => (eval₂Hom C (Sum.elim X fun b => C (r b) : _ → MvPolynomial σ F) q).coeff (m.mon e)) z
  simp only [pol, map_sum, map_mul, map_ext, eval₂Hom_C, eval₂Hom_X', Sum.elim_inr, eval₂Hom_rename, Sum.elim_comp_inl] at this
  simp only [← map_ext (C : F →+* MvPolynomial σ F), coe_eval₂Hom, eval₂_eta, coeff_sum, mul_comm _ (C _), coeff_C_mul,
    coeff_monomial, m.inj.eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
  exact h ((ext_at _ i).symm.trans (by simpa [r] using this))
theorem Mix.small (h : ∃ e i, row e i ≠ 0) : Pr (fun c => m.val row c = 0) ≤ D / Fintype.card F := by
  refine (Pr_congr fun c => ?_).trans_le (zippel (m.pol_ne row h) (m.pol_deg row))
  simp only [pol, map_sum, map_mul, map_ext, eval_C, eval_X, eval_rename, eval_monomial, one_mul]
  rfl
end

variable {U M : Type} [Fintype U] (W : U → Type) [∀ u, AddCommGroup (W u)] [∀ u, Module F (W u)] [AddCommGroup M] [Module F M]
variable (F) in
/-- One depth: a form on the new wires expands to a constant, a form, and cover wires times forms; places in ONE vector;
the number of cross rounds. -/
structure Depth where
  Cv : U → Type
  [fC : ∀ u, Fintype (Cv u)]
  gate : ∀ u, W u → W u
  k : ∀ u, Dual F (W u) → F
  lin : ∀ u, Dual F (W u) → Dual F (W u)
  cov : ∀ u, Cv u → Dual F (W u)
  B : ∀ u, Dual F (W u) → Cv u → Dual F (W u)
  spec : ∀ u φ x, φ (gate u x) = k u φ + (lin u φ x + ∑ c, cov u c x * B u φ c x)
  (len kc : ℕ)
  pos : (Σ u, Cv u) ↪ Fin len
attribute [instance] Depth.fC
variable {W} {n : U → ℕ} (live : ∀ u, Cube (n u) → Prop) (us : List U)
abbrev Pts (F : Type) (n : U → ℕ) := ∀ u, Fin (n u) → F
abbrev Tb (W : U → Type) (n : U → ℕ) := ∀ u, Cube (n u) → W u
/-- The invariant between depths. -/
noncomputable def claim (x : Tb W n) (s : Pts F n × ∀ u, Dual F (W u)) : F := ∑ u, s.2 u (mle (x u) (s.1 u))
noncomputable def eqAll (has : U → Prop) : List U → Pts F n → F → Proto (Pts F n × F)
  | [], r => ret r _root_.id
  | u :: l, r => seq (if has u then rounds (n u) fun i => eq1 (r u i) else ret (r u) _root_.id) fun y =>
      seq (eqAll has l r) fun r' => ret (Function.update r' u y) _root_.id
theorem red_eqAll {has : U → Prop} {Q : ∀ u, W u → F} (hQ : ∀ u, Quad (Q u)) (x : Tb W n)
    (no : ∀ u, ¬ has u → ∀ r : Fin _ → F, mle (fun i => Q u (x u i)) r = Q u (mle (x u) r)) (r : Pts F n) :
    ∀ l : List U, l.Nodup → ∀ C, Red (eqAll has l r) (C + ∑ u ∈ l.toFinset, mle (fun i => Q u (x u i)) (r u))
      fun r' => C + ∑ u ∈ l.toFinset, Q u (mle (x u) (r' u))
  | [], _, _ => red_ret Function.injective_id rfl
  | u :: l, h, C => by
    obtain ⟨a, b⟩ := List.nodup_cons.1 h
    simp only [List.toFinset_cons, sum_insert (mt List.mem_toFinset.1 a)]
    refine Red.seq (t' := fun y => C + Q u (mle (x u) y) + ∑ u ∈ l.toFinset, mle (fun i => Q u (x u i)) (r u)) ?_ fun y =>
      (red_eqAll hQ x no r l b _).seq fun r' => red_ret Function.injective_id ?_
    · generalize ∑ u ∈ l.toFinset, mle (fun i => Q u (x u i)) (r u) = R
      split_ifs with c
      · exact (red_eq ((hQ u).add (quad_aff (const F _ (C + R)))) (x u) (r u)).congr
          (Eq.trans (by simp; ring) (map_mle (AffineMap.id F F + const F F (C + R)) (fun i => Q u (x u i)) (r u))) fun y => by simp; ring
      · exact red_ret Function.injective_id (by simp [no u c, add_assoc])
    · rw [Function.update_self, ← add_assoc]
      exact congrArg (_ + ·) (sum_congr rfl fun v m => by rw [Function.update_of_ne fun (e : v = u) => a (List.mem_toFinset.1 (e ▸ m))])
namespace Depth
variable (D : Depth F W)
/-- Wires one depth up; records past N are 0. -/
noncomputable def up (x : Tb W n) : Tb W n := fun u i => if live u i then D.gate u (x u i) else 0
noncomputable def at' (z : Σ u, D.Cv u) : ℕ → F := Pi.single (D.pos z : ℕ) 1
noncomputable def step (s : Pts F n × ∀ u, Dual F (W u)) : F → Proto ((Pts F n × ∀ u, Dual F (W u)) × F) :=
  seq (ret () (· - ∑ u, D.k u (s.2 u) * mle (fun i => if live u i then 1 else 0) (s.1 u))) fun _ =>
  seq (eqAll (fun u => Nonempty (D.Cv u)) us s.1) fun r =>
  seq (if Nonempty (Σ u, D.Cv u) then cross D.kc D.len 1 else ret 0 _root_.id) fun w =>
  ret (r, fun u => D.lin u (s.2 u) + ∑ c, (w.1 (D.at' ⟨u, c⟩) • D.cov u c + w.2 (D.at' ⟨u, c⟩) • D.B u (s.2 u) c)) _root_.id
theorem inner (a b : (Σ u, D.Cv u) → F) :
    ∑ i ∈ range D.len, (∑ z, a z • D.at' z) i * (∑ z, b z • D.at' z) i = ∑ z, a z * b z := by
  rw [sum_range, ← Fintype.sum_of_injective D.pos D.pos.injective _ _ (fun i h => ?_) fun z => ?_]
  · have : ∀ z, (i : ℕ) ≠ D.pos z := fun z e => h ⟨z, (Fin.ext e).symm⟩
    simp [at', Finset.sum_apply, this]
  · simp [at', Finset.sum_apply, Pi.single_apply, Fin.val_inj]
variable {live us}
theorem red (hu : us.Nodup ∧ ∀ u, u ∈ us) (x : Tb W n) (dead : ∀ u i, ¬ live u i → x u i = 0) (s) :
    Red (D.step live us s) (claim (D.up live x) s) (claim x) := by
  have e : us.toFinset = univ := eq_univ_of_forall fun u => List.mem_toFinset.2 (hu.2 u)
  have := red_eqAll (has := fun u => Nonempty (D.Cv u))
    (Q := fun u y => D.lin u (s.2 u) y + ∑ c, D.cov u c y * D.B u (s.2 u) c y)
    (fun u => (quad_aff (D.lin u (s.2 u)).toAffineMap).add (quad_sum _ fun c =>
      quad_mul (D.cov u c).toAffineMap (D.B u (s.2 u) c).toAffineMap)) x (fun u h r => by
      have := not_nonempty_iff.1 h
      simp [mle]) s.1 us hu.1 0
  simp only [e, zero_add] at this
  refine (red_ret (t' := fun _ => _) sub_left_injective ?_).seq fun _ => this.seq fun r => Red.seq
    (t' := fun w => w.1 (∑ z, D.cov z.1 z.2 (mle (x z.1) (r z.1)) • D.at' z) +
      w.2 (∑ z, D.B z.1 (s.2 z.1) z.2 (mle (x z.1) (r z.1)) • D.at' z) + ∑ u, D.lin u (s.2 u) (mle (x u) (r u))) ?_
    fun w => red_ret Function.injective_id ?_
  · simp only [claim, mle, map_sum, map_smul, smul_eq_mul, mul_sum, ← sum_sub_distrib, up]
    refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
    split_ifs with h
    exacts [by rw [D.spec]; ring, by simp [dead u i h]]
  · split_ifs with h
    · exact (red_cross _ _ _ 1 _ _ one_ne_zero).congr (by rw [inner, sum_add_distrib, Fintype.sum_sigma, one_mul, add_comm])
        fun _ => rfl
    · have : ∀ u, IsEmpty (D.Cv u) := fun u => ⟨fun c => h ⟨⟨u, c⟩⟩⟩
      exact red_ret Function.injective_id (by simp)
  · simp only [claim, map_sum, map_smul, smul_eq_mul, Fintype.sum_sigma, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, sum_add_distrib, _root_.id, mul_comm (w.1 _), mul_comm (w.2 _)]
    ring
end Depth
/-- The depth step, deepest first. -/
noncomputable def depths : List (Depth F W) → (Pts F n × ∀ u, Dual F (W u)) → F → Proto ((Pts F n × ∀ u, Dual F (W u)) × F)
  | [], s => ret s _root_.id
  | D :: l, s => seq (D.step live us s) (depths l)
noncomputable def wires (l : List (Depth F W)) (x : Tb W n) : Tb W n := l.foldr (fun D => D.up live) x
variable {live us} in
theorem red_depths (hu : us.Nodup ∧ ∀ u, u ∈ us) (x : Tb W n) (dead : ∀ u i, ¬ live u i → x u i = 0) :
    ∀ l s, Red (depths (F := F) live us l s) (claim (wires live l x) s) (claim x)
  | [], _ => red_ret Function.injective_id rfl
  | D :: l, s => (D.red hu (wires live l x) (by cases l; exacts [dead, fun _ _ h => if_neg h]) s).seq (red_depths hu x dead l)
section
variable {l : ℕ} (view : ∀ u, Cube (n u) → (Cube l → M) →ₗ[F] W u) (pub : Tb W n)
/-- Wires of depth 0: views of the table, public words and constants. -/
noncomputable def base (io : Cube l → M) : Tb W n := fun u i => if live u i then view u i io + pub u i else 0
noncomputable def site (s : Pts F n × ∀ u, Dual F (W u)) (c : Cube l) : Dual F M :=
  (∑ u, ∑ i, if live u i then eqw (s.1 u) i • s.2 u ∘ₗ view u i else 0) ∘ₗ LinearMap.single F (fun _ => M) c
/-- The site step. -/
noncomputable def sites (s : Pts F n × ∀ u, Dual F (W u)) : F → Proto (((Fin l → F) × Dual F M) × F) :=
  seq (ret () (· - claim (base live view pub 0) s)) fun _ => seq (rounds l fun _ => sum1) fun ρ =>
    ret (ρ, mle (site live view s) ρ) _root_.id
theorem red_sites (io s) : Red (sites live view pub s) (claim (base live view pub io) s) fun o => o.2 (mle io o.1) := by
  have q : Quad fun p : Dual F M × M => p.1 p.2 := fun x y => ⟨(x.1 x.2, x.1 (y.2 - x.2) + (y.1 - x.1) x.2, (y.1 - x.1) (y.2 - x.2)),
    fun z => by simp [lineMap_apply_module', ev]; ring⟩
  refine (red_ret (t' := fun _ => _) sub_left_injective ?_).seq fun _ => (red_sum q fun c => (site live view s c, io c)).seq
    fun ρ => red_ret Function.injective_id (by simp only [mle, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, _root_.id])
  simp only [site, LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, univ_sum_single]
  simp only [claim, mle, map_sum, LinearMap.sum_apply, ← sum_sub_distrib, base]
  exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by split_ifs <;> simp
end

/-- A stage of the layer step: a form on the outputs is a constant plus ⟨A, B⟩ of length 2^j e, A fixed, A and B affine. -/
structure Layer (F M' M : Type) [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M'] (j e : ℕ) where
  gate : M' → M
  k : Dual F M → F
  a : Cube j → Fin e → M' →ᵃ[F] F
  b : Dual F M → Cube j → Fin e → M' →ᵃ[F] F
  spec : ∀ φ x, φ (gate x) = k φ + ∑ i, ∑ t, a i t x * b φ i t x
variable {M' : Type} [AddCommGroup M'] [Module F M'] {j e l : ℕ}
noncomputable def Layer.stage (L : Layer F M' M j e) (s : (Fin l → F) × Dual F M) : F → Proto (((Fin l → F) × Dual F M') × F) :=
  seq (ret () (· - L.k s.2)) fun _ => seq (rounds l fun i => eq1 (s.1 i)) fun ρ => seq (rounds j fun _ => sum1) fun ξ =>
  seq (closing e) fun o => let ψ := ∑ t, (o.1 t • mle (L.b s.2 · t) ξ + o.2 t • mle (L.a · t) ξ); ret (ρ, ψ.linear) (· - ψ 0)
theorem aff_sum {ι : Type} (s : Finset ι) (f : ι → M →ᵃ[F] F) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s n ih => simp [sum_insert n, ih]
theorem Layer.red (L : Layer F M' M j e) (S : Cube l → M') (s) :
    Red (L.stage s) (s.2 (mle (fun c => L.gate (S c)) s.1)) fun o => o.2 (mle S o.1) := by
  refine (red_ret (t' := fun _ => _) sub_left_injective ?_).seq fun _ => (red_eq (quad_sum univ fun i => quad_sum univ fun t =>
    quad_mul (L.a i t) (L.b s.2 i t)) S s.1).seq fun ρ => (red_sum (M := (Fin e → F) × (Fin e → F)) (quad_sum univ fun t => quad_mul
      (LinearMap.proj t ∘ₗ LinearMap.fst F _ _).toAffineMap (LinearMap.proj t ∘ₗ LinearMap.snd F _ _).toAffineMap)
      fun i => ((L.a i · (mle S ρ)), (L.b s.2 i · (mle S ρ)))).seq fun ξ =>
    ((red_closing _ _ 0).congr (add_zero _).symm fun _ => rfl).seq fun o => red_ret sub_left_injective ?_
  · refine (map_mle (s.2.toAffineMap - const F M (L.k s.2)) _ _).trans ?_
    simp [L.spec]
  · have f : ∀ (ψ : M' →ᵃ[F] F) x t, t = ψ x → t - ψ 0 = ψ.linear x := fun ψ x t e => by
      simpa [e] using (ψ.linearMap_vsub x 0).symm
    refine f _ (mle S ρ) _ ?_
    generalize mle S ρ = y
    simp [aff_sum, mle]
variable (LA : ℕ → Layer F M' M j e) (LB : ℕ → Layer F M M' j e)
def st : ℕ → M → M
  | 0, w => w
  | d+1, w => (LA d).gate ((LB d).gate (st d w))
noncomputable def tower : ℕ → (Fin l → F) × Dual F M → F → Proto (((Fin l → F) × Dual F M) × F)
  | 0, s => ret s _root_.id
  | d+1, s => seq ((LA d).stage s) fun s => seq ((LB d).stage s) (tower d)
theorem red_tower (w : Cube l → M) : ∀ d s, Red (tower LA LB d s) (s.2 (mle (fun c => st LA LB d (w c)) s.1)) fun o => o.2 (mle w o.1)
  | 0, _ => red_ret Function.injective_id rfl
  | d + 1, s => ((LA d).red (fun c => (LB d).gate (st LA LB d (w c))) s).seq fun s =>
      ((LB d).red (fun c => st LA LB d (w c)) s).seq (red_tower w d)
end Seal
