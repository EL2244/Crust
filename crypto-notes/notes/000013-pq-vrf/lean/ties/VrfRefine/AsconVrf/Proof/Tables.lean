import VrfRefine.AsconVrf.Proof.Sizes
import VrfRefine.AsconVrf.Proof.WordsRecommended
import VrfRefine.AsconVrf.Proof.WordsFast
import VrfRefine.AsconVrf.Proof.WordsSlow
/-! # The crate's tables are the model's -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.params lean.proof
variable {s : Size} {p : Params}

theorem hold (p : Params) :
    (tableWords p).Hold (depths (size p)) fun i => (Crt.moduli (List.ofFn (depths (size p)))).getD i 0 := by
  rw [moduli_eq]; cases p
  exacts [Recommended.hold, Fast.hold, Slow.hold]
theorem getD_nats (l : List U128) (i : ℕ) : (nats l).getD i 0 = l[i]!.val := by
  simp only [nats, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> rfl
theorem to_vec128 (a : Slice U128) : alloc.slice.Slice.to_vec core.clone.CloneU128 a ⦃ r => r.val = a.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU128 a fun _ _ => rfl)
  simp [e]
@[step] theorem lifts_spec (h : size p = s) :
    crt.lifts p ⦃ v => v.val.length = s.b ∧ ∀ c, s.G.lift c = ∑ q, c q • el v.val[chalAt s q]! ⦄ := by
  subst h
  have : crt.lifts p ⦃ v => v.val = liftsOf p ⦄ := by
    cases p <;> simp only [crt.lifts, Std.lift, bind_tc_ok] <;> exact spec_mono (to_vec128 _) fun _ e => e.trans (to_slice_val _)
  refine spec_mono this fun v e => ⟨?_, fun c => ((hold p).lift c).trans (Finset.sum_congr rfl fun q _ => ?_)⟩
  · rw [e]; cases p <;> simp [liftsOf, size, Size.b]
  · rw [e, ← ofWord_val, ← getD_nats]; rfl
@[step] theorem modulus_spec (h : size p = s) :
    crt.modulus p ⦃ m => ∀ y, s.G.free y = el m * ∑ t, y t • Gf.ofWord (2 ^ t.val) ⦄ := by
  subst h
  have : crt.modulus p = ok (modulusOf p) := by cases p <;> rfl
  rw [this, spec_ok, ← ofWord_val]
  exact (hold p).free
@[step] theorem tree_weights_spec (h : size p = s) : crt.tree_weights p ⦃ v => v.val.length + s.τ = 2 * s.b ∧
    ∀ (i : Fin s.τ) t x, s.G.treeWeight ⟨i, t⟩ x = ∑ u, x u • el v.val[2 * Size.start s i - i + (u + t)]! ⦄ := by
  subst h
  have : crt.tree_weights p ⦃ v => v.val = treesOf p ⦄ := by
    cases p <;> simp only [crt.tree_weights, Std.lift, bind_tc_ok] <;> exact spec_mono (to_vec128 _) fun _ e => e.trans (to_slice_val _)
  have l : (treesOf p).length + (size p).τ = 2 * (size p).b := by cases p <;> simp [treesOf, size, Size.τ, Size.b]
  have m : ∀ i : Fin (size p).τ, 2 * Size.start _ i - i + (2 * depths (size p) i - 1) + (size p).τ ≤ 2 * (size p).b := by
    simp only [start_eq]; cases p <;> decide +kernel
  refine spec_mono this fun v e => ⟨e ▸ l, fun i t x =>
    (Crt.treeWeight_eq ⟨i, t⟩ x).trans (Finset.sum_congr rfl fun u _ => ?_)⟩
  have a : u.val < depths (size p) i - 1 + 1 := u.2
  have b : t.val < depths (size p) i - 1 + 1 := t.2
  have c : 7 ≤ depths (size p) i - 1 := (((size p).bounds Unit).2.2.2.2.2.2.2 i).1
  have d : (tableWords p).tree.getD i [] = ((nats (treesOf p)).drop (2 * Size.start _ i - i)).take (2 * depths (size p) i - 1) := by
    rw [tableWords, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
  have := m i
  refine congrArg _ (((hold p).tree i (u + t) (by rw [d]; simp; omega)).trans ?_)
  rw [d, e, ← ofWord_val, ← getD_nats]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (show u.val + t < 2 * depths (size p) i - 1 by omega)]
@[step] theorem challenge_forms_spec (h : size p = s) : crt.challenge_forms p ⦃ v =>
    (∀ e < 312, v.val[e]!.val < 2 ^ s.b) ∧ ∀ e q, s.G.g e q = bit v.val[Crt.index e]!.val (chalAt s q) ⦄ := by
  subst h
  have : crt.challenge_forms p = ok (formsOf p) := by cases p <;> rfl
  rw [this, spec_ok]
  refine ⟨fun e l => forms_lt p (by cases p <;> simp) _ (List.mem_map_of_mem ?_), fun e q => ?_⟩
  · rw [getElem!_pos _ e (by simpa using l)]; exact List.getElem_mem _
  · rw [← getD_nats]; exact (hold p).g e q
@[step] theorem product_weights_spec (h : size p = s) : crt.product_weights p ⦃ v => ∀ e, s.G.weight e = el v.val[Crt.index e]! ⦄ := by
  subst h
  have : crt.product_weights p = ok (weightsOf p) := by cases p <;> rfl
  rw [this, spec_ok]
  intro e; rw [← ofWord_val, ← getD_nats]; exact (hold p).weight e
theorem mask_forms (e u) : s.G.f e u =
    ∑ j ∈ Finset.range 128, bit crt.tables.MASK_FORMS.val[Crt.index e]!.val j * bit u.word j := by
  rw [Finset.sum_range, ← getD_nats]; exact (hold .Fast).f e u
end VrfRefine.AsconVrf
