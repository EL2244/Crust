import VrfRefine.AsconRing.Proof.Field
import VrfRefine.AsconRing.Proof.TablesCheck
/-! # The crate's tables are those of the gadget -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.gadget voleith.gadget.tables
/-- The place of a bit of the challenge. -/
def row (p : G.Pos) : ℕ := 11 * p.1.val + p.2.val
/-- What the check gives, for any writing of the number 121. -/
structure Holds (b : ℕ) : Prop where
  lift : ∀ c, (Crt.tables b (fun _ : Fin 11 => 10) (fun _ => True) (fun i => poly (moduli i)) Crt.places).lift c =
    ∑ x, c x • Gf.ofWord (lists.lift.getD (Crt.pos x.1) 0)
  free : ∀ y, (Crt.tables b (fun _ : Fin 11 => 10) (fun _ => True) (fun i => poly (moduli i)) Crt.places).free y =
    Gf.ofWord lists.modulus * ∑ s, y s • Gf.ofWord (2 ^ s.val)
  g : ∀ e x, (Crt.tables b (fun _ : Fin 11 => 10) (fun _ => True) (fun i => poly (moduli i)) Crt.places).g e x =
    bit (lists.g.getD (Crt.index e) 0) (Crt.pos x.1)
  weight : ∀ e, (Crt.tables b (fun _ : Fin 11 => 10) (fun _ => True) (fun i => poly (moduli i)) Crt.places).weight e =
    Gf.ofWord (lists.weight.getD (Crt.index e) 0)
  rows : ∀ x ρ, (Crt.tables b (fun _ : Fin 11 => 10) (fun _ => True) (fun i => poly (moduli i)) Crt.places).treeWeight x ρ =
    ∑ s, ρ s • Crt.unit (fun _ => 11) moduli x.1 (s.val + x.2.val)
theorem holds : Holds 121 := by
  have : Holds (∑ _ : Fin 11, 11) := ⟨hold.lift, hold.free, hold.g, hold.weight, hold.rows⟩
  rwa [show ∑ _ : Fin 11, 11 = 121 by simp] at this
theorem nats_getD {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l).getD i 0 = l[i]!.val := by
  rw [nats, ← default_val (ty := ty), List.getD_map, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
theorem pos_eq (p : G.Pos) : Crt.pos (n := fun _ : Fin 11 => 10) p = row p := by
  simp [Crt.pos, Crt.start, row, Nat.mul_comm]
theorem exact : G.Exact := Code.exact
theorem lift_eq (c : G.Chal) : G.lift c = ∑ p, c p • el LIFT.val[row p.1]! :=
  (holds.lift c).trans (sum_congr rfl fun p _ => by rw [pos_eq, el_eq, ← nats_getD]; rfl)
theorem free_eq (y) : G.free y = el MODULUS * ∑ s, y s • Gf.ofWord (2 ^ s.val) := by rw [el_eq]; exact holds.free y
theorem f_eq (e u) : G.f e u = ∑ j ∈ range 128, bit MASK_FORMS.val[Crt.index e]!.val j * bit u.word j := by
  rw [sum_range, ← nats_getD]; exact hold.f e u
theorem g_eq (e p) : G.g e p = bit CHALLENGE_FORMS.val[Crt.index e]!.val (row p.1) := by
  rw [← nats_getD, ← pos_eq]; exact holds.g e p
theorem g_lt (e : ℕ) : CHALLENGE_FORMS.val[e]!.val < 2 ^ 121 := by
  by_cases h : e < CHALLENGE_FORMS.val.length
  · rw [getElem!_pos CHALLENGE_FORMS.val e h]; exact forms_lt _ (List.mem_map_of_mem (List.getElem_mem h))
  · rw [getElem!_neg CHALLENGE_FORMS.val e h, default_val]; positivity
theorem weight_eq (e) : G.weight e = el PRODUCT_WEIGHTS.val[Crt.index e]! := by
  rw [el_eq, ← nats_getD]; exact holds.weight e
theorem moduli_eq (i : Fin 11) : MODULI.val[i.val]!.val = moduli i := by rw [← nats_getD, moduli_list]
theorem unit_at (i : Fin 11) {t : ℕ} (h : t < 11) :
    Crt.unit (fun _ => 11) moduli i t = el RESIDUE_WEIGHTS.val[11 * i.val + t]! := by
  have e : lists.tree.getD i [] = ((nats RESIDUE_WEIGHTS.val).drop (11 * i)).take 11 := by simp [lists]
  rw [hold.tree i t (h.trans_le (hold.long i)), e, el_eq, ← nats_getD]
  simp [List.getD_eq_getElem?_getD, h]
theorem bit_pmod_shift {m r : ℕ} (hm : m ≠ 0) (h : r < 2 ^ 11) (t b : ℕ) :
    bit (Faest.pmod (r <<< t) m) b = ∑ s : Fin 11, bit r s * bit (Faest.pmod (2 ^ (s.val + t)) m) b := by
  have : poly r = Crt.ofBits 11 fun s => bit r s :=
    Crt.eq_of_coeff (degree_poly_lt h) (Crt.degree_ofBits _) fun s => by rw [Crt.coeff_ofBits, coeff_poly]
  rw [← coeff_poly, poly_pmod hm, poly_shiftLeft, this, Crt.ofBits_apply, sum_mul, ← Polynomial.modByMonicHom_apply, map_sum,
    Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, map_smul, Polynomial.coeff_smul, ← coeff_poly (Faest.pmod _ _), poly_pmod hm, poly_two_pow, pow_add]; rfl
/-- The share of a residue r in row t of group i. -/
theorem treeWeight_eq (p : G.Pos) (r : ℕ) (h : r < 2 ^ 11) : G.treeWeight p (idx r) =
    ∑ b ∈ range 11, bit (Faest.pmod (r <<< p.2.val) (moduli p.1)) b • el RESIDUE_WEIGHTS.val[11 * p.1.val + b]! := by
  refine (holds.rows p (idx r)).trans ?_
  simp only [bit_pmod_shift (fits.1 p.1).1 h, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Crt.unit_eq fits, smul_sum, sum_range]
  exact sum_congr rfl fun t _ => by rw [unit_at _ t.2, mul_smul]; rfl
theorem forms_sum : ∑ k, (Crt.places k).forms.length = 312 := by decide +kernel
theorem index_lt (e : G.E) : Crt.index e < 312 := by rw [Crt.index_eq, ← forms_sum]; exact Fin.isLt _
theorem sum_index {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ e : G.E, f (Crt.index e) = ∑ n ∈ range 312, f n := by
  rw [← forms_sum, sum_range]
  exact Fintype.sum_equiv finSigmaFinEquiv _ _ fun e => by rw [Crt.index_eq]
theorem index_onto {n : ℕ} (h : n < 312) : ∃ e : G.E, Crt.index e = n :=
  ⟨finSigmaFinEquiv.symm ⟨n, forms_sum ▸ h⟩, by rw [Crt.index_eq, Equiv.apply_symm_apply]⟩
theorem sum_row {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ p : G.Pos, f (row p) = ∑ n ∈ range 121, f n := by
  rw [← show ∑ _ : Fin 11, (10 + 1) = 121 by simp, sum_range]
  exact Fintype.sum_equiv finSigmaFinEquiv _ _ fun e => by rw [← pos_eq, Crt.pos_eq]
theorem sum_row' {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ p : {p : G.Pos // G.lead p.1}, f (row p.1) = ∑ n ∈ range 121, f n := by
  rw [← sum_row]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => trivial) _ _ fun _ => rfl
end VrfRefine.AsconRing
