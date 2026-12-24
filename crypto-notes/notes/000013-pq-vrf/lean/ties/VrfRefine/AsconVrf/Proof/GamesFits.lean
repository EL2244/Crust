import VrfRefine.AsconVrf.Statement.Games
import VrfRefine.AsconVrf.Proof.GamesModel
import VrfRefine.Vole.Words
import Rust.Std.Spec
import Vrf.Core.Proof.Recode
/-! # At each table the crate's calls have the laws of the model -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf Vrf.Core Vrf.Core.Proof Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog Env unif sample)
open Vrf.Math (bit)
variable {α : Type}

theorem got_ok (a : α) : got (ok a) = some a := by
  have h : ∃ b, (ok a : Result α) = ok b := ⟨a, rfl⟩
  rw [got, dif_pos h]; simp
theorem got_fail (e) : got (fail e : Result α) = none := dif_neg (by simp)
theorem text_injective : Function.Injective text := fun _ _ h => (Slice.eq_iff _ _).2 (bytes_injective h)
theorem inputs : Inputs := ⟨text_injective,
  have := (List.finite_length_le (Fin 256) Usize.max).to_subtype
  .of_injective (fun x : Slice U8 => (⟨text x, by simp [text]⟩ : {l : Bytes | l.length ≤ Usize.max}))
    fun _ _ h => text_injective (congrArg Subtype.val h)⟩
theorem pub_arr (s) (pk : {x : Bytes // x.length = 56}) : pub (arr 56#usize (fix 56 pk)) s = pk :=
  Subtype.ext ((bytes_arr ..).trans (ofFn_fix _ _ pk.2))
theorem secret_owner (pk k) : secret (owner pk k).key = k := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · exact (bit_number ..).trans ((if_pos j.val_lt).trans (congrArg k.1 (ZMod.natCast_zmod_val j)))
  · exact (bit_number ..).trans ((if_pos j.val_lt).trans (congrArg k.2.1 (ZMod.natCast_zmod_val j)))
  · exact (bit_number ..).trans ((if_pos j.2).trans (congrArg k.2.2 (Fin.ofNat_val_eq_self j)))
theorem secret_injective : Function.Injective secret := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ h => by
  have lane {x y : U64} (e : (fun j : ZMod 64 => bit x.val j.val) = fun j => bit y.val j.val) : x = y :=
    Vole.word_ext fun i l => by simpa only [ZMod.val_cast_of_lt (show i < 64 from l)] using congrFun e (i : ZMod 64)
  rw [lane (x := a) (y := a') (congrArg (·.1) h), lane (x := b) (y := b') (congrArg (·.2.1) h),
    show c = c' from Vole.word_ext fun i l => congrFun (congrArg (·.2.2) h) ⟨i, l⟩]
theorem pub_injective {s a b} (h : pub a s = pub b s) : a = b := Std.Array.ext _ _ (bytes_injective (congrArg Subtype.val h))
theorem owner_self (s) (k : vrf.SecretKey) : owner (pub k.public_key s) (secret k.key) = k :=
  congrArg₂ vrf.SecretKey.mk (secret_injective (secret_owner (pub k.public_key s) _)) (pub_injective (pub_arr s (pub k.public_key s)))
theorem made_of (generates : Generates) [Ext] {p} (H) [Computes (size p) H] {b k} (e : vrf.SecretKey.from_bytes b = ok k) : Made k := by
  obtain ⟨f, h, -⟩ := generates p H
  obtain rfl : f b = k := by simpa using (h b).1.symm.trans e
  exact ⟨b, (h b).2.1, e⟩
theorem agree_val {Q R g} {p : Prog Q R α} (h : Sure p) {a} (e : val g p = a) : Agree (.fixed g) p (pure a) :=
  (Core.Proof.agreeFixed _ _ _ g _ _).2 (e ▸ h g)
theorem to_bytes_ok (π : lean.proof.Proof) : π.to_bytes = ok π.bytes := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := π.bytes.slice) fun _ _ => rfl)
  rw [lean.proof.Proof.to_bytes, alloc.vec.CloneVec.clone, e, bind_tc_ok]
theorem Steady.agree {Q R g} {S : Scheme Q R} (h : Steady S) {pk k x a o l} (e : (val g (S.prove pk k x a)).1.1 = o)
    (e' : (val g (S.prove pk k x a)).1.2 = l) : Agree (.fixed g) (S.prove pk k x a) (pure ((o, l), k)) :=
  agree_val (h.2.1 pk k x a).1 (Prod.ext (Prod.ext e e') ((h.2.1 pk k x a).2 g))
attribute [local irreducible] val
section
variable [Ext] {p : lean.params.Params} {H : Tables (size p)} [Computes (size p) H]
theorem fits_keygen (generates : Generates) : Common.fixed H (model (size p)).keygen = Common.fixed H (keygen p) := by
  obtain ⟨f, h, -, e⟩ := generates p H
  rw [e, keygen, Vrf.Math.fixed_seq, Vrf.Math.fixed_sample]
  simp only [(h _).1, (h _).2.2, bind_tc_ok, got_ok, Option.getD_some, Vrf.Math.fixed_pure]
  exact (PMF.bind_pure_comp ..).symm
theorem fits_eval (evaluates : Evaluates) (pk k x) : val H ((model (size p)).eval pk k x) =
    got (do let y ← (owner pk k).evaluate x; let y ← y.to_bytes; ok (bytes y.val)) := by
  obtain ⟨y, e, h⟩ := spec_imp_exists (evaluates p H (owner pk k) x)
  rw [secret_owner, show pub (owner pk k).public_key _ = pk from pub_arr ..] at h
  rw [h, e, bind_tc_ok, vrf.Output.to_bytes, bind_tc_ok, got_ok]
theorem fits_prove (proves : Proves) (pk k x) (m : Made (owner pk k)) : (val H ((model (size p)).prove pk k x ())).1.1 =
    got (do let r ← (owner pk k).prove p x; let π ← r.2.to_bytes; ok (bytes π.val)) := by
  obtain ⟨b, -, e⟩ := m
  have h := @proves _ p H _ b _ x e
  rw [secret_owner, show pub (owner pk k).public_key _ = pk from pub_arr ..] at h
  generalize (val H ((model (size p)).prove pk k x ())).1.1 = o at h
  cases o with
  | some π =>
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists h
    rw [e, bind_tc_ok, to_bytes_ok, bind_tc_ok, got_ok, h]
  | none => rw [show _ = fail _ from h, bind_tc_fail, got_fail]
theorem fits_verify (verifies : Verifies) (pk x π) : val H ((model (size p)).verify pk x π) =
    (got (vec π >>= fun π => check p (arr 56#usize (fix 56 pk)) x π.deref)).join := by
  by_cases l : π.length ≤ Usize.max
  · obtain ⟨v, e, h⟩ := spec_imp_exists (vec_spec π l)
    rw [e, bind_tc_ok, verifies p H, got_ok, pub_arr, show text v.deref = π by simpa [text] using h]; rfl
  · have n : decode (size p) (Slice U8) π = none := if_neg fun c => l <| by
      have : (size p).len ≤ 2 ^ 16 := by cases p <;> decide
      rw [c.1]; scalar_tac
    rw [vec, dif_neg l, bind_tc_fail]
    refine .trans ?_ (congrArg Option.join (got_fail _).symm)
    show val H ((decode (size p) (Slice U8) π).elim _ _) = _
    rw [n]; exact val_pure ..
end
theorem pins : Pins := fun X p => by
  refine ⟨fun f h => ?_, fun k x y e => ?_, fun k x m => ⟨fun y π e => ?_, fun r e => ?_⟩, fun k x π o e => ?_⟩
  · simp only [keygen, h, vrf.SecretKey.impl.public_key, bind_tc_ok, got_ok, Option.getD_some]; rfl
  · simp only [owner_self, e, bind_tc_ok, vrf.Output.to_bytes, got_ok]
  · simp only [owner_self, if_pos m, e, bind_tc_ok, to_bytes_ok, got_ok]
  · simp only [owner_self, if_pos m, e, bind_tc_fail, got_fail]
  · obtain ⟨v, ev, h⟩ := spec_imp_exists (vec_spec (text π) (by simp [text]))
    have a : arr 56#usize (fix 56 (pub k (size p)).1) = k := pub_injective (pub_arr (size p) _)
    have d : v.deref = π := text_injective (by simpa [text] using h)
    simp only [ev, bind_tc_ok, a, d, e, got_ok, Option.join_some]
theorem reaches_of (h : Generates) : Reaches := fun p H _ => ⟨fun _ _ e => ⟨owner_self .., made_of h H e⟩, fun y m => by
  obtain ⟨f, hf, -, l⟩ := h p H
  rw [← fits_keygen h, l, PMF.mem_support_map_iff] at m
  obtain ⟨b, -, rfl⟩ := m
  exact (owner_self (size p) _).symm ▸ made_of h H (hf _).1⟩
theorem fits_of (h1 : Verifies) (h2 : Generates) (h3 : Evaluates) (h4 : Proves) : Fits := fun p H _ => by
  have S := model_steady (size p) text
  refine ⟨(Core.Proof.agreeFixed _ _ _ H _ _).2 (fits_keygen h2), fun pk k x => agree_val (S.1 pk k x) (fits_eval h3 ..), fun pk k x a => ?_,
    fun pk x π => agree_val (S.2.2 pk x π) (fits_verify h1 ..)⟩
  dsimp only
  split
  · exact S.agree (fits_prove h4 pk k x ‹_›) (Subsingleton.elim (α := Unit) _ _)
  · exact Agree.refl _
end VrfRefine.AsconVrf
