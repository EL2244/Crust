import VrfRefine.AsconVrf.Proof.Model
import VrfRefine.AsconVrf.Proof.Vole
import VrfRefine.AsconVrf.Proof.Masks
/-! # The verifier -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean
variable {s : Size} {H : Tables s}
attribute [local irreducible] val

theorem Gives.eq_iff {r : U128} {x y} {c : U128} (h : Gives (s := s) (some r) x) (hc : ChalIs s c y) : r = c ↔ x = some y := by
  cases x with
  | none => exact h.elim
  | some x => exact (ChalIs.eq_iff h hc).trans Option.some_inj.symm
theorem tagsIs {l : List U128} {a} {r z} (h1 : PointIs l fun k => s.G.lift fun q => (r q.1).1 k) (h2 : MasksIs s a (maskTag r z)) :
    TagsIs s l a (tags r z) := ⟨h1, fun m => h2 (.inl m)⟩
theorem wf_of_parsed {p b π} (e : proof.Proof.from_bytes p b = ok (.Ok π)) : Wf (size p) π ∧ π.bytes.val = b.val ∧
    decode (size p) _ (text b) = some (held (size p) π) ∧ ∃ d ∈ decode (size p) (Slice U8) (bytes π.bytes.val), d.2.later.c ≠ 0 := by
  have := parses p b
  rw [e, spec_ok] at this
  obtain ⟨h1, h2, ⟨d, h3, h4⟩, -⟩ := this
  have h5 := h3
  rw [Option.mem_def, decode] at h5
  split at h5
  · rename_i c
    exact ⟨⟨h1 ▸ rfl, by simpa [h2, text] using c.1⟩, h2, by rw [h3, ← h5, held, h2]; rfl, d, h2 ▸ h3, h4⟩
  · cases h5
variable [Ext] [C : Computes s H]
theorem lean_verify_spec (t : ascon.statement.Statement) (π : proof.Proof) (h : Wf s π) (hy : value t.value = (held s π).1)
    (hc : ∃ d ∈ decode s (Slice U8) (bytes π.bytes.val), d.2.later.c ≠ 0) : verifier.verify t π ⦃ r =>
      r = if val (tab H) ((OO s).verify (stmtOf H t) (held s π).2) then .Ok () else .Err .InvalidProof ⦄ := by
  unfold verifier.verify
  have hp := h.1
  step as ⟨o, ho⟩
  cases o with
  | none => obtain ⟨d, e, n⟩ := hc; exact absurd (ho d e) n
  | some c =>
    obtain ⟨c1, c2, -⟩ := ho
    obtain ⟨-, -, -, b2, -⟩ := s.bounds Unit
    step as ⟨σ, hσ⟩
    step as ⟨v, v1, v2⟩
    step as ⟨c', e⟩
    refine spec_bind (combine_spec _ _ (by simp [v1]; omega)) fun w ⟨_, hw⟩ => ?_
    step as ⟨Δ, e'⟩
    have hΔ : el Δ = s.G.lift (held s π).2.later.c := by
      rw [e', hw, e, deref_val, v1, v2, ← sum_chal s fun i => bit c.val i • el v.val[i]!]
      exact Finset.sum_congr rfl fun q _ => by rw [c1.2 q]
    refine spec_bind (reconstruct_spec σ hσ π c h c1) fun vo ⟨r1, r2⟩ => ?_
    refine spec_bind (witness_tags_spec hp vo r1) fun l hl => ?_
    step as ⟨g, hg⟩
    refine spec_bind (masks_evaluate_spec σ hσ hp _ (by rw [deref_val]; exact r1) g c hg c1) fun m hm => ?_
    step as ⟨x, hx⟩
    refine spec_bind (first_message_hash σ hσ _ _ r2 hx) fun h1 e1 => ?_
    step as ⟨a, ha⟩
    have hq : TagsIs s l.deref.val m (seenTags H (stmtOf H t) (held s π).2) := by rw [deref_val]; exact tagsIs hl hm
    have h0 : el Δ ≠ 0 := by rw [hΔ]; exact fun z => c2 ((size_exact s).inj (z.trans (map_zero _).symm))
    refine spec_bind (lines_recover_spec h1 a _ m Δ ha hq h0 (stmtOf H t)) fun li ⟨l1, l2⟩ => ?_
    refine spec_bind (second_message_hash (H := H) h1 li (α := (held s π).2.later.α) (by rw [l1]; exact ha) l2) fun h2 e2 => ?_
    step as ⟨rc, hrc⟩
    step as ⟨a', ha'⟩
    refine spec_bind (degree_recover_spec h2 rc a' _ m Δ hrc ha' hq h0 [((), ())]) fun y ⟨y1, y2⟩ => ?_
    refine spec_bind (third_message_hash (H := H) hp h2 y (a := (held s π).2.later.a) (by rw [y1]; exact ha')) fun z hz => ?_
    step as ⟨i, hi⟩
    rw [y2, e2, e1 (stmtOf H t).name ((y_stmt ..).trans hy), hΔ] at hz
    refine spec_bind (puzzle_challenge_spec z hz i) fun o ho => ?_
    have ei : (⟨i.val, i.hBounds⟩ : Fin (2 ^ 32)) = (held s π).2.later.ctr := Fin.ext hi
    rw [ei] at ho
    simp only [val_verify]
    cases o with
    | none =>
      refine (spec_ok _).2 (if_neg fun e => ?_).symm
      exact (show Gives none (some _) from e ▸ ho)
    | some f =>
      step*
      · exact (if_pos ((ho.eq_iff c1).1 (by simp_all))).symm
      · exact (if_neg fun e => by have := (ho.eq_iff c1).2 e; simp_all).symm
theorem verify_spec (k : vrf.PublicKey) (x) (π : proof.Proof) (h : Wf s π)
    (hc : ∃ d ∈ decode s (Slice U8) (bytes π.bytes.val), d.2.later.c ≠ 0) : k.verify x π ⦃ r =>
      if val (tab H) ((OO s).verify (stmt H k x (held s π).1) (held s π).2) then
        ∃ y, r = .Ok y ∧ bytes y.val = str (shake H .output (claim text (keyAt (bytes k.val)) x (held s π).1))
      else r = .Err .InvalidProof ⦄ := by
  unfold vrf.PublicKey.verify
  step as ⟨a, ha⟩
  refine spec_bind (lean_verify_spec _ π h ha hc) fun r hr => ?_
  simp only [stmtOf, ha] at hr
  subst hr
  split
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨y, hy⟩
    exact ⟨y, rfl, ha ▸ hy⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end VrfRefine.AsconVrf
