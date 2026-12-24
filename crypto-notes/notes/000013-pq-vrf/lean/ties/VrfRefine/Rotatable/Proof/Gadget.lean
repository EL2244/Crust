import VrfRefine.Rotatable.Proof.Tables
/-! # The constant tables are those of the model -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust (nextOf Span index_loop)
open Aeneas.Std.WP ControlFlow
open Vrf.Vole.Gadget Vrf.Vole.Crt vole.gadget.tables

theorem depth_eq (i : G.Pos) : i.2.val < 11 := i.2.2.trans_eq (by simp [depth])
theorem sum_places {ι M : Type} [Fintype ι] [AddCommMonoid M] {pos : ι → ℕ} {n : ℕ} (h : pos.Injective) (into : ∀ k, pos k < n)
    (onto : ∀ i < n, ∃ k, pos k = i) (f : ℕ → M) : ∑ k, f (pos k) = ∑ i ∈ Finset.range n, f i :=
  Finset.sum_bij (fun k _ => pos k) (fun k _ => Finset.mem_range.2 (into k)) (fun _ _ _ _ e => h e)
    (fun i m => (onto i (Finset.mem_range.1 m)).imp' id fun _ e => ⟨Finset.mem_univ _, e⟩) fun _ _ => rfl
theorem spotNo_injective : Function.Injective spotNo := by
  rintro ⟨⟨i, s⟩, _⟩ ⟨⟨j, t⟩, _⟩ e
  have := depth_eq ⟨i, s⟩; have := depth_eq ⟨j, t⟩
  simp only [spotNo] at *
  obtain rfl : i = j := Fin.ext (by omega)
  obtain rfl : s = t := Fin.ext (by omega)
  rfl
theorem spotNo_lt (p) : spotNo p < 121 := by
  have := depth_eq p.1; have : p.1.1.val < 11 := p.1.1.2
  rw [spotNo]; omega
theorem spotNo_onto (i : ℕ) (h : i < 121) : ∃ p, spotNo p = i :=
  ⟨⟨⟨⟨i / 11, show _ < 11 by omega⟩, ⟨i % 11, (Nat.mod_lt _ (by omega)).trans_eq (by simp [depth])⟩⟩, trivial⟩, Nat.div_add_mod i 11⟩
theorem sum_spot {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ p, f (spotNo p) = ∑ i ∈ Finset.range 121, f i :=
  sum_places spotNo_injective spotNo_lt spotNo_onto f
theorem products_eq : ∑ k, (places k).forms.length = 312 := by decide +kernel
theorem prodNo_lt (e) : prodNo e < 312 := (finSigmaFinEquiv e).2.trans_eq products_eq
theorem prodNo_injective : Function.Injective prodNo := fun _ _ e => finSigmaFinEquiv.injective (Fin.ext e)
theorem prodNo_onto (i : ℕ) (h : i < 312) : ∃ e, prodNo e = i :=
  ⟨finSigmaFinEquiv.symm ⟨i, h.trans_eq products_eq.symm⟩, congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply _)⟩
theorem sum_prod {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ e, f (prodNo e) = ∑ i ∈ Finset.range 312, f i :=
  sum_places prodNo_injective prodNo_lt prodNo_onto f
theorem byProduct_eq {β : Type} (f : ℕ → β) : byProduct (fun e => f (prodNo e)) = (List.range 312).map f := by
  refine List.ext_getElem (by rw [byProduct, List.length_ofFn, products_eq]; simp) fun i _ _ => ?_
  simp only [byProduct, List.getElem_ofFn, prodNo, Equiv.apply_symm_apply, List.getElem_map, List.getElem_range]
/-- The entries of the tables, by number. -/
def liftAt (i : ℕ) : K := fe vole.gadget.tables.LIFT.val[i]!
def weightAt (e : ℕ) : K := fe vole.gadget.tables.PRODUCT_WEIGHTS.val[e]!
def residueAt (i k : ℕ) : K := fe vole.gadget.tables.RESIDUE_WEIGHTS.val[i]!.val[k]!
def maskForm (e : ℕ) : ℕ := vole.gadget.tables.MASK_FORMS.val[e]!.val
def deltaForm (e : ℕ) : ℕ := vole.gadget.tables.DELTA_FORMS.val[e]!.val
theorem pos_spot (p : {p : G.Pos // G.lead p.1}) : pos p.1 = spotNo p :=
  congrArg (· + p.1.2.val) ((by decide : ∀ i : Fin 11, start (fun i => deep i - 1 + 1) i = 11 * i.val) p.1.1)
theorem lift_eq (c : G.Chal) : G.lift c = ∑ p, c p • liftAt (spotNo p) := by
  refine (tables_hold.lift c).trans (Finset.sum_congr (by congr) fun p _ => ?_)
  rw [pos_spot, liftAt, fe_eq, ← nats_getD]; rfl
theorem g_eq (e p) : G.g e p = bit (deltaForm (prodNo e)) (spotNo p) := by
  refine (tables_hold.g e p).trans ?_
  rw [pos_spot, deltaForm, ← nats_getD, index_eq]; rfl
theorem deltaForm_lt (e : ℕ) : deltaForm e < 2 ^ 121 := by
  rw [deltaForm, ← nats_getD, List.getD_eq_getElem?_getD]
  cases h : (nats DELTA_FORMS.val)[e]?
  exacts [Nat.two_pow_pos _, check_small _ (List.mem_of_getElem? h)]
theorem f_eq (e) (u : K) : G.f e u = ∑ i ∈ Finset.range 128, bit (maskForm (prodNo e)) i * bit u.word i := by
  refine (tables_hold.f e u).trans ?_
  rw [← Fin.sum_univ_eq_sum_range fun i => bit (maskForm (prodNo e)) i * bit u.word i, maskForm, ← nats_getD, index_eq]; rfl
theorem weight_eq (e) : G.weight e = weightAt (prodNo e) := by
  refine (tables_hold.weight e).trans ?_
  rw [weightAt, fe_eq, ← nats_getD, index_eq]; rfl
theorem treeWeight_eq (p : G.Pos) (ρ : Idx (G.n p.1)) : G.treeWeight p ρ = ∑ s, ρ s • residueAt p.1.val (p.2.val + s.val) := by
  refine (Crt.treeWeight_eq p ρ).trans (Finset.sum_congr rfl fun s _ => ?_)
  have e : tables.tree.getD p.1.val [] = nats RESIDUE_WEIGHTS.val[p.1.val]!.val := by
    simp [tables, List.getD_eq_getElem?_getD]
  have := depth_eq p; have := depth_eq ⟨p.1, s⟩
  rw [tables_hold.tree p.1 _ (by rw [e]; simp at *; omega), e, nats_getD, residueAt, fe_eq, Nat.add_comm]
@[step] theorem lift_column_spec (i : Usize) (h : i.val < 121) : vole.gadget.lift_column i ⦃ r => fe r = liftAt i.val ⦄ := by
  unfold vole.gadget.lift_column
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hy, hx, ← getElem!_pos]; rfl
@[step] theorem product_weight_spec (e : Usize) (h : e.val < 312) : vole.gadget.product_weight e ⦃ r => fe r = weightAt e.val ⦄ := by
  unfold vole.gadget.product_weight
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hy, hx, ← getElem!_pos]; rfl
@[step] theorem residue_weight_spec (i j : Usize) (h : i.val < 121) (hj : j.val < 11) :
    vole.gadget.residue_weight i j ⦃ r => fe r = residueAt (i.val / 11) (i.val % 11 + j.val) ⦄ := by
  unfold vole.gadget.residue_weight vole.params.GROUP_BITS
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hy, hx, ← getElem!_pos, hr, ← getElem!_pos, hc, hb, ha]; rfl
@[step] theorem lift_spec (c : U128) : vole.gadget.lift c ⦃ r => fe r = G.lift (bits spotNo c.val) ⦄ := by
  unfold vole.gadget.lift vole.gadget.lift_loop vole.params.DELTA_BITS
  step as ⟨z, hz⟩
  rw [lift_eq]
  refine spec_mono (each_loop _ (fun k s => fe s = ∑ i ∈ Finset.range k, bit c.val i • liftAt i) _ _ _ (by simp) hz ?_
    fun _ _ _ e => by simp [vole.gadget.lift_loop.body, e]) fun r hr => hr.trans (sum_spot fun i => bit c.val i • liftAt i).symm
  intro i it it' s hi e h
  simp only [vole.gadget.lift_loop.body, e, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨b, hb⟩
  step as ⟨y, hy⟩
  step as ⟨t, ht⟩
  exact ⟨_, rfl, by rw [ht, hy, hx, h, Finset.sum_range_succ]⟩
theorem free_eq (c : ℕ) : G.free (bits (121 + ·.val) c) = ∑ i ∈ Finset.range 7, bit c (121 + i) • fe SPARE.val[i]! := by
  have n : 128 - ∑ i, deep i = 7 := by decide
  refine (tables_hold.free _).trans ?_
  rw [Finset.mul_sum, ← congrArg Finset.range n, ← Fin.sum_univ_eq_sum_range fun i => bit c (121 + i) • fe SPARE.val[i]!]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, fe_eq, (check_spare s (s.2.trans_eq n)).1, ← Nat.shiftLeft_eq, ← Gf.ev_poly, ← Gf.ev_poly, ← Gf.ev_poly,
    poly_shiftLeft, poly_two_pow, map_mul]; rfl
@[step] theorem spare_spec (c : U128) : vole.gadget.spare c ⦃ r => fe r = G.free (bits (121 + ·.val) c.val) ⦄ := by
  unfold vole.gadget.spare vole.gadget.spare_loop vole.gadget.SPARE_BITS
  rw [free_eq]
  step as ⟨z, hz⟩
  refine each_loop _ (fun k s => fe s = ∑ i ∈ Finset.range k, bit c.val (121 + i) • fe SPARE.val[i]!) _ _ _ (by simp) hz ?_
    fun _ _ _ e => by simp [vole.gadget.spare_loop.body, e]
  intro i it it' s hi e h
  simp only [vole.gadget.spare_loop.body, e, bind_tc_ok, vole.params.DELTA_BITS]
  step as ⟨j, hj⟩
  step as ⟨b, hb⟩
  step as ⟨w, hw⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨t, ht⟩
  exact ⟨_, rfl, by rw [ht, hy, hx, hw, ← getElem!_pos, h, hj, Finset.sum_range_succ]⟩
end VrfRefine.Rotatable
