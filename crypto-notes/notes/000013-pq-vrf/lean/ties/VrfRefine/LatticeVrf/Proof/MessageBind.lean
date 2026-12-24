import VrfRefine.LatticeVrf.Proof.MessageLoop
import VrfRefine.LatticeVrf.Proof.Fan
/-! # The binding cells -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
theorem take_set {α : Type} (l : List α) {k : ℕ} (h : k < l.length) (v : α) : (l.set k v).take (k + 1) = l.take k ++ [v] := by
  rw [List.take_add_one, List.take_set_of_le le_rfl]; simp [h]
theorem flatMap_flatten {α β : Type} (L : List (List α)) (f : α → List β) : L.flatten.flatMap f = (L.map (·.flatMap f)).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatten_cons, List.flatMap_append, List.map_cons, ih]
theorem byte_cast (x : U32) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := Fin.ext (UScalar.cast_val_eq ..)
theorem encode_cells_spec (a : Poly) (ha : In 0 8388588 a) (s : Array U8 768#usize) :
    expand.message.binding_cells_loop0_loop0 ⟨0#usize, ring.DEGREE⟩ a s ⦃ r =>
      bytes r.val = (List.ofFn fun u => toLE 3 (poly a u).toNat).flatten ⦄ := by
  have := degree_val
  refine index_loop _ (fun k (x : Array U8 768#usize) => bytes (x.val.take (3 * k)) =
    ((List.ofFn fun u => toLE 3 (poly a u).toNat).take k).flatten) _ _ _ _ (by simp) rfl ?_ ?_
  · intro n it it' x hn e h
    simp only [expand.message.binding_cells_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have lx : x.val.length = 768 := x.property
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    step as ⟨i, hi⟩
    step as ⟨b0, h0⟩
    step as ⟨x0, hx0⟩
    step as ⟨c1, hc1, _⟩
    step as ⟨i', hi'⟩
    step as ⟨j, hj⟩
    step as ⟨b1, h1⟩
    step as ⟨x1, hx1⟩
    step as ⟨c2, hc2, _⟩
    step as ⟨i'', hi''⟩
    step as ⟨k, hk⟩
    step as ⟨b2, h2⟩
    step as ⟨x2, hx2⟩
    have := ha n.val (by omega)
    rw [← get_bang hv] at this
    replace hc : c.val = v.val.toNat := by rw [hc, IScalar.hcast_val_eq, Int.emod_eq_of_lt this.1 (by simp; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [hx2, hx1, hx0, Array.set_val_eq, Array.set_val_eq, Array.set_val_eq, show 3 * (n.val + 1) = k.val + 1 by omega,
      take_set _ (by simp; omega), show k.val = j.val + 1 by omega, take_set _ (by simp; omega), show j.val = i.val + 1 by omega,
      take_set _ (by omega), hi, bytes_append, bytes_append, bytes_append, h, List.take_add_one,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn, List.flatten_append, poly, Digest.Poly.of_apply,
      ← get_bang hv, ← hc, toLE_succ, toLE_succ, toLE_succ, Nat.div_div_eq_div_mul, h0, h1, h2]
    generalize (List.take n.val (List.ofFn _)).flatten = L
    simp [byte_cast, hc1, hc2, Nat.shiftRight_eq_div_pow, toLE]
  · intro it it' x e h
    simp only [expand.message.binding_cells_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    have lx : x.val.length = 768 := x.property
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega), List.take_of_length_le (by rw [List.length_ofFn]; omega)] at h⟩
theorem poly_constant (c : I32) : poly ((Array.repeat 256#usize 0#i32).set 0#usize c) = (c.val : R) := by
  ext u
  rw [← mul_one (c.val : R), intCast_mul_apply, Digest.Poly.one_apply, poly, Digest.Poly.of_apply, Array.set_val_eq,
    get_set _ (by scalar_tac), Array.repeat_val, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; exact u.isLt),
    List.getElem_replicate]
  by_cases e : u = 0
  · simp [e]
  · rw [if_neg e, if_neg (show ¬ u.val = (0#usize).val from fun h => e (Fin.ext h))]; simp
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem binding_cells_spec {k K K7 pk} (hk : IsKey V k K K7 pk) (c : I32) (z : Slice Poly) (hl : z.val.length = 36)
    (o : alloc.vec.Vec U8) (ho : o.val.length + 6144 < 2 ^ 32) (r) :
    expand.message.binding_cells o k c z r ⦃ s => bytes s.1.val = bytes o.val ++
      ((bindPhase K7 c.val (vec _ z.val)).list.flatMap fun φ : ℤ => toLE cat1.cell (φ / cat1.Δ).toNat) ∧
      (Fine s.2 ↔ Fine r ∧ ∀ i u, Keeps (bindPhase K7 c.val (vec _ z.val) i u % cat1.Δ) (c.val % 2) cat1.Δ) ⦄ := by
  unfold expand.message.binding_cells expand.message.binding_cells_loop0
  have := usize_big
  step as ⟨a, ha⟩
  refine WP.spec_bind (hk.l7 a z hl) ?_
  rintro φ ⟨l8, hφ, eφ⟩
  replace l8 : φ.val.length = 8 := l8
  have eΔ : (cat1.Δ : ℤ) = 2 ^ 25 := Nat.cast_pow 2 25
  have eq : (cat1.q : ℤ) = qq := by decide +kernel
  rw [Vec.list, flatMap_flatten, List.map_ofFn]
  refine cells_loop (n := cat1.bind) (fun s : alloc.vec.Vec U8 × ct.RangeChecks => bytes s.1.val) (fun s => Fine s.2) _ _ (w := 768)
    (fun _ => ?_) _ _ (by simp [params.BINDING_ROWS]; rfl) (o, r) ?_ ?_
  · exact (flatMap_length (w := 3) (fun _ => toLE_length ..) _).trans (congrArg (3 * ·) (List.length_ofFn (n := 256)))
  · rintro i j it it' ⟨y, t⟩ hj e hy
    have j8 : j.val < 8 := j.isLt
    replace hy : y.val.length + 768 ≤ o.val.length + 6144 := by rwa [bytes_length, bytes_length] at hy
    simp only [expand.message.binding_cells_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨m, hm, _⟩
    rw [parity] at hm
    have ep : poly p = bindPhase K7 c.val (vec _ z.val) j := by
      have := congrFun (congrFun eφ 0) j
      rw [ha, poly_constant] at this
      rw [bindPhase, eq, ← this, get_bang hp, hj, blocks]; simp
    refine WP.spec_bind (round_spec p (by rw [get_bang hp]; exact hφ _ (by omega)) m (by omega) t) ?_
    rintro ⟨a', t'⟩ ⟨h1, h2, h3⟩
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (encode_cells_spec a' h2 _) fun x hx => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, ?_, by rw [h3, ep, hm, eΔ]⟩
    rw [hy', bytes_append, Array.val_to_slice, hx, h1, ep, eΔ]
    exact congrArg _ (flatMap_ofFn _ fun φ : ℤ => toLE 3 (φ / 2 ^ 25).toNat).symm
  · rintro it it' ⟨y, t⟩ e
    simp only [expand.message.binding_cells_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
end VrfRefine.LatticeVrf
