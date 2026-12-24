import VrfRefine.AsconVrf.Proof.GamesFits
import VrfRefine.AsconVrf.Proof.Draft
/-! # At each table, a proof that is given is right -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Vrf.Symmetric.AsconVrf
open Common (Bytes Prog Env Two NoDraw)
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

def Right (S : Scheme Q R) : Prop := S.Stateless ∧ ∀ g, ∀ k ∈ (Common.fixed g S.keygen).support, ∀ x a π,
  (val g (S.prove k.1 k.2 x a)).1.1 = some π → val g (S.verify k.1 x π) ≠ none ∧ val g (S.verify k.1 x π) = val g (S.eval k.1 k.2 x)
theorem frame_right {G Z W K P Y : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel} (Γ : Nizk.System rel V P K)
    (H : F.Honest Γ fun _ => True)
    (hA : ∀ t s w π, rel s w → some π ∈ (Common.fixed t (Γ.prove s w)).support → val t (Γ.verify s π) = true) : Right (F.scheme Γ Y) := by
  refine ⟨fun pk k x a => Nizk.leaves_via (Common.Hop.leaves_bind (Common.Hop.leaves_true _) fun _ _ => Common.Hop.leaves_bind (Common.Hop.leaves_true _) fun _ _ =>
    Common.Hop.leaves_bind (Common.Hop.leaves_true _) fun _ _ => Common.Hop.leaves_bind (Common.Hop.leaves_true _) fun _ _ => by exact rfl) _, fun g k m x a π e => ?_⟩
  have r := F.rel_owned Γ H _ (Vrf.Math.fixed_left g F.keygen ▸ m) x
  obtain ⟨π, e', rfl⟩ := Option.map_eq_some_iff.1 ((frame_prove F Γ g ..).symm.trans e)
  simp only [Frame.ownerSt, Core.left, val_bind, val_via, val_call, val_pure, val_map] at r
  rw [frame_verify, if_pos (hA _ _ _ _ r (e' ▸ val_mem_fixed _ _))]
  simp only [outer, Core.left, Core.right, val_map, val_via, val_bind, val_call, val_pure, Option.elim_some, ne_eq, reduceCtorEq,
    not_false_eq_true, and_self]
theorem Right.written {S : Scheme Q R} (h : Right S) (C : Writing S R') (n : ∀ z, NoDraw (C.layer z)) (key : ∀ pk, C.key (C.put pk) = pk)
    (dec : ∀ π, C.decode (C.encode π) = some π) : Right C.scheme := by
  refine ⟨fun pk k x a => Nizk.leaves_map_iff.2 (Nizk.leaves_via (h.1 ..) _), fun g k m x a π e => ?_⟩
  rw [Vole.fixed_map, Vrf.Math.fixed_via g _ _ fun z => fixed_eq_val g (n z), PMF.mem_support_map_iff] at m
  obtain ⟨k, m, rfl⟩ := m
  simp only [val_map, val_via, Prod.map_fst, Prod.map_snd, id, key] at e ⊢
  obtain ⟨π, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a, b⟩ := h.2 _ k m x a π e'
  simp only [dec, Option.elim_some, val_map, val_via, b, ne_eq, Option.map_eq_none_iff, and_true]
  exact b ▸ a
theorem Right.errs {S : Scheme Q R} (h : Right S) (c : Steady S) (g U A) : (S.system U).chance (.fixed g) (Scheme.errs U) A = 0 := by
  refine (chance_keys S h.1 U _ A (fun a pk k _ => S.fails false pk k a.2.1 a.2.2) Prod.fst).trans ?_
  rw [Vrf.Math.fixed_pr, (PMF.apply_eq_zero_iff ..).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨k, hk, m⟩ := (mem_fixed_bind g).1 m
  obtain ⟨r, -, m⟩ := (mem_fixed_bind g).1 m
  rw [c.fails, PMF.mem_support_pure_iff] at m
  replace m := m.mp trivial
  simp only [Scheme.fails, val_bind] at m
  cases e : (val g (S.prove (k r.1.1).1 (k r.1.1).2 r.1.2.1 r.1.2.2)).1.1 <;> rw [e] at m
  · exact nomatch m
  · have := h.2 g _ (mem_each g hk _) _ _ _ e
    exact ((val_map ..).mp m).elim this.1 (· this.2)
theorem crate_right (In : Type) (u : Setting) (hu : u.Crate) (hw : u.Wired) : Right (crate In u) := by
  obtain ⟨-, ex, -⟩ := sets In u hu hw
  obtain ⟨-, gr, -⟩ := constraints In u.G.K
  let P := params In u
  exact frame_right (aesFrame In P) _ ((framed In _ _ _ _ expand _ _ _ _ u.G (Bits (Fin u.c)) _).2.2 _ _ _ _).1
    (fixed_accepts (O := naming (R := P.R) (Cipher.ops P) Stmt.name) Cipher.ops_correct (plain_naming (Cipher.ops_plain (P := P)) Stmt.name)
      ex gr ((), fun _ _ => ()) (Faker.naming (Cipher.faker P) _) True 0).2
theorem model_right (s : Size) : Right (model s) := have f := faithful s text_injective
  (crate_right _ _ (setting_crate s) (setting_wired s)).written (writing s text) f.plain f.key f.decode
attribute [local irreducible] val
theorem accepts_of (h1 : Verifies) (h2 : Generates) (h3 : Evaluates) (h4 : Proves) : Accepts := fun p H _ => by
  have ⟨f1, f2, f3, f4⟩ := fits_of h1 h2 h3 h4 p H
  refine ⟨fun b k x y π e e' => ?_, fun U A => (((Core.Proof.recodeScheme _ _ _ _ _ _ _ _ f1 f2 f3 f4).2 U).2.2.2.1 A).symm.trans
    ((model_right _).errs (model_steady _ text) H U A)⟩
  obtain ⟨f, h, -, l⟩ := h2 p H
  have m : (pub k.public_key _, secret k.key) ∈ (Common.fixed H (model (size p)).keygen).support := by
    have : arr 33#usize (fixed 33 b.val) = b := Std.Array.ext _ _ (bytes_injective ((bytes_arr ..).trans (ofFn_fixed _ _ (by simp))))
    rw [l, PMF.mem_support_map_iff]
    exact ⟨fixed 33 b.val, PMF.mem_support_uniformOfFintype _, by rw [this, Result.ok_injective ((h b).1.symm.trans e)]⟩
  have q := @h4 _ p H _ b _ x e
  have v := (model_right _).2 H _ m x ()
  generalize (val H ((model (size p)).prove (pub k.public_key _) (secret k.key) x ())).1.1 = o at q v
  cases o with
  | none => exact (ok_not_fail (e'.symm.trans q)).elim
  | some π' =>
    replace q : k.prove p x ⦃ _ ⦄ := q
    rw [e', spec_ok] at q
    have u := h3 p H k x
    rw [q.1, spec_ok] at u
    refine ⟨q.1, (h1 p H ..).trans (congrArg ok ?_)⟩
    rw [show text π.bytes.deref = π' by simpa [text] using q.2.2]
    exact (v π' rfl).2.trans u
end VrfRefine.AsconVrf
