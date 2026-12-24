import VrfRefine.Rotatable.Proof.Shard
import VrfRefine.Rotatable.Proof.Vole
/-! # The auditor -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {long : Bool}
/-- The length of a proof for 2^(15 + e) rows. -/
def span (long : Bool) (e : ℕ) : ℕ := 2 * stringBits long / 8 * 11 + 55 * (24 * (2 * (15 + e) + 21)) + 2744
theorem shard_length (h : Builds long) {e : ℕ} (he : e ≤ 5) (g : Table cap) : (shard (cap := cap) h e).length = span long e := by
  rw [length_eq (shard_numbered h g he), pads_sz]; rfl
theorem verify_short {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L) (s b)
    (h : b.length ≠ F.length) : val g (F.verify s b) = false := by
  simp [Form.verify, Form.decode, h]
/-- Runs the operator ? on a known result. -/
macro "question_mark" : tactic => `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from])
theorem search_spec (b : Slice U8) : rotation.RotationProof.from_bytes_loop (size long) b 15#usize
    ⦃ n => ∃ e ≤ 5, n.val = 15 + e ∧ ∀ e' ≤ 5, b.val.length = span long e' → e' = e ⦄ := by
  have := keyBits_le long
  have sb : stringBits long = keyBits long + 64 + 320 := rfl
  refine loop.spec_decr_nat (fun c => 20 - c.val) (fun c => ∃ e ≤ 5, c.val = 15 + e ∧ ∀ e' < e, b.val.length ≠ span long e')
    _ _ _ ?_ ⟨0, by omega, rfl, by simp⟩
  rintro c ⟨e, h1, h2, h3⟩
  simp only [rotation.RotationProof.from_bytes_loop.body, global_simps]
  split_ifs with k
  · step with shape_spec as ⟨s, s1, s2⟩; step as ⟨i, hi⟩
    have hi : i.val = span long e := by rw [hi, s1, s2, h2]; rfl
    split_ifs with k'
    · step as ⟨j, hj⟩
      refine ⟨⟨e + 1, by scalar_tac, by omega, fun m a e' => ?_⟩, by scalar_tac⟩
      by_cases c' : m = e
      · subst c'; simp [UScalar.eq_equiv, hi, e'] at k'
      · exact h3 m (by omega) e'
    · refine (spec_ok _).2 ⟨e, h1, h2, fun m _ e' => ?_⟩
      simp [UScalar.eq_equiv, hi, e', span] at k'; omega
  · refine (spec_ok _).2 ⟨e, h1, h2, fun m a e' => ?_⟩
    by_contra n; exact h3 m (by scalar_tac) e'
theorem audits_hold : ForAll Audits := fun cap g X long hc hX => by
  refine ⟨fun h old new p p' y y' π hp hp' => ?_, fun old new p p' y y' π hp hp' => ?_⟩
  swap
  · simp only [audit, checked, rotation.Rotation.new, keys.PublicKey.key_size, hp.size, hp'.size, bind_tc_ok]
    cases long <;> simp [size, ascon.KeySize.bits, opt]
  unfold audit checked
  refine spec_bind (rotation_new_spec hX hp hp') fun r hr => ?_
  cases r with
  | Err _ => exact (spec_ok _).2 (by simp [verifyRotation, sized, show p.odd = p'.odd from hr])
  | Ok r =>
  obtain ⟨ne, par, rot⟩ := hr
  simp only [opt, Option.elim_some, map_eq_pure_bind, bind_assoc, rotation.RotationProof.from_bytes, global_simps, hp.size]
  refine spec_bind (search_spec π) fun n ⟨e, he, hn, one⟩ => spec_bind (shape_spec n (by omega)) fun sh hsh =>
    spec_bind (from_bytes_spec (shard_numbered h g he) sh ⟨hsh.1, by rw [hsh.2, hn, pads_sz]⟩ π) fun q hq => ?_
  have no (e' : ℕ) (he' : e' ≤ 5) (s) (c : e' = e → π.val.length ≠ span long e) : val g ((shard h e').verify s (bytes π.val)) = false :=
    verify_short _ _ _ fun k => by
      rw [shard_length h he' g, bytes_length] at k
      exact c (one _ he' k) (one _ he' k ▸ k)
  cases q with
  | Err _ =>
    question_mark
    refine (spec_ok _).2 ?_
    unfold verifyRotation sized
    dsimp only
    split_ifs with c
    · exact (no _ c.2.1 _ fun _ => shard_length h he g ▸ hq).symm
    · rfl
  | Ok q =>
  obtain ⟨lq, sq⟩ := hq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, rotation.Rotation.verify, bind_assoc]
  refine spec_bind (shard_new_spec hX par rot y y') fun x hx => ?_
  cases x with
  | Err _ => question_mark; exact (spec_ok _).2 (by unfold verifyRotation sized; dsimp only; split_ifs with c; exacts [absurd c.2 hx, rfl])
  | Ok x =>
  obtain ⟨fit, -, hx⟩ := hx
  obtain ⟨t, hx⟩ := hx _ rfl
  question_mark
  rw [verifyRotation, sized, if_pos ⟨ne, fit⟩]
  have he' := fit.1
  generalize (y.val.map lab).length.log2 - 15 = e' at hx he' ⊢
  have hI := shard_implements hX hc h graded_field hx
  by_cases c : e' = e
  · subst c
    exact spec_bind (verify_spec hX hc (shard_numbered h g he) hI (by simpa using lq) sq) fun r hr => (spec_ok _).2 hr
  · obtain ⟨s, es, -, hs⟩ := spec_imp_exists hI.shape
    refine spec_bind (verify_shape _ x q es fun k => c ?_) fun r hr => (spec_ok _).2 ?_
    · have := sq.shape.2
      rw [k, hs, pads_sz, pads_sz] at this; omega
    · exact (congrArg Option.isSome hr).trans (no _ he' _ fun k => absurd k c).symm
end VrfRefine.Rotatable
