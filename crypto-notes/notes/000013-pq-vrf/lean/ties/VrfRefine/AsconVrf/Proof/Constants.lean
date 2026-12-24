import VrfRefine.AsconVrf.Statement.Constants
import Rust.Std.SpecFuns
/-! The values of the constants, the comparisons and the copies. -/
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Result Rust ascon_vrf
open lean.params (Params)
theorem values : Values := by
  refine ⟨by simp [global_simps], rfl, ?_, ?_⟩
  · unfold vrf.SecretKey.BYTES ascon.commitment.KeyCommitment.SEED_BYTES ascon.function.Key.BYTES; step*
  · unfold vrf.PublicKey.BYTES ascon.commitment.KeyCommitment.BYTES ascon.state.STATE_BYTES
      ascon.commitment.KeyCommitment.SEED_BYTES ascon.state.STATE_BITS
    step*
theorem compares_of {T : Type} {I : core.cmp.PartialEq T T} (h : ∀ a b, I.eq a b = ok (decide (a = b)))
    (n : ∀ a b, I.ne a b = (I.eq a b >>= fun c => ok (!c)) := by exact fun _ _ => rfl) : Compares I := fun a b => by
  rw [n, h]; simp
theorem all_same (f : U8 → U8 → Result Bool) (h : ∀ a b, f a b = ok (decide (a = b))) (l m : List U8) (e : l.length = m.length) :
    List.allM (fun (x, y) => f x y) (l.zip m) = ok (decide (l = m)) := by
  induction l generalizing m with
  | nil => cases m; exacts [by simp; rfl, by simp at e]
  | cons a l ih =>
    cases m with
    | nil => simp at e
    | cons b m =>
      rw [List.zip_cons_cons, List.allM, ih m (by simpa using e)]
      by_cases c : a = b
      · simp [h, c]
      · simp [h, c]; rfl
theorem array_same {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have := all_same (fun x y => do let b ← core.cmp.PartialEqU8.ne x y; ok (¬ b)) (fun x y => by simp [UScalar.eq_equiv]) a.val b.val (by simp)
  rw [core.array.equality.PartialEqArray.eq, if_pos (by simp), this]
  exact congrArg ok (decide_eq_decide.2 ⟨Aeneas.Std.Array.ext _ _, fun e => by rw [e]⟩)
theorem vec_same (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  rw [alloc.vec.partial_eq.PartialEqVec.eq]
  split
  · rename_i e
    exact (all_same _ (fun x y => by simp) a.val b.val e).trans
      (congrArg ok (decide_eq_decide.2 ⟨alloc.vec.Vec.ext _ _, fun e => by rw [e]⟩))
  · rename_i e
    exact congrArg ok (decide_eq_false fun u => e (by rw [u])).symm
theorem params_same (a b) : Params.Insts.CoreCmpPartialEqParams.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [Params.Insts.CoreCmpPartialEqParams.eq, read_discriminant, Params.read_discriminant]
theorem equalities : Equalities := by
  refine ⟨compares_of params_same, compares_of fun a b => ?_, compares_of fun a b => ?_, compares_of fun a b => ?_,
    compares_of fun a b => ?_⟩
  · exact (array_same a b).trans (by congr)
  · exact (array_same a b).trans (by congr)
  · show lean.proof.Proof.Insts.CoreCmpPartialEqProof.eq a b = _
    cases a; cases b
    simp only [lean.proof.Proof.Insts.CoreCmpPartialEqProof.eq, params_same, vec_same, bind_tc_ok]
    split <;> simp_all
  · show error.Error.Insts.CoreCmpPartialEqError.eq a b = _
    cases a <;> cases b <;>
      simp [error.Error.Insts.CoreCmpPartialEqError.eq, read_discriminant, error.Error.read_discriminant, lift,
        core.cmp.impls.PartialEqUsize.eq]
    split <;> simp_all
theorem clones : Clones := by
  refine ⟨fun _ => rfl, fun a => ?_, fun _ => rfl, fun _ => rfl, fun a => ?_, fun _ => rfl⟩
  · simp [vrf.SecretKey.Insts.CoreCloneClone.clone, ascon.function.Key.Insts.CoreCloneClone.clone,
      vrf.PublicKey.Insts.CoreCloneClone.clone]
  · simp [lean.proof.Proof.Insts.CoreCloneClone.clone, Params.Insts.CoreCloneClone.clone, vec_clone]
theorem constants : Constants := ⟨values, equalities, clones⟩
end VrfRefine.AsconVrf
