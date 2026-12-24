import VrfRefine.AsconVrf.Witness
import VrfRefine.AsconVrf.Proof.GamesFits
import VrfRefine.AsconVrf.Proof.Check
import VrfRefine.AsconVrf.Proof.Prove
import Vrf.Symmetric.AnyKey.Main
/-! # An honest run that is accepted, and a verifier that fails the claim -/
noncomputable section
namespace VrfRefine.AsconVrf.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog Env)
open lean.params (Params)

/-! ## An honest run -/
/-- A correct scheme has tables and a key at which a proof is given and accepted. -/
theorem some_run {Q R} {S : Scheme Q R} {E δ} (hE : Quantum.Tabled E Qrom.all) (c : Correct S E δ) (hδ : δ < 1) (h : Steady S) (x a) :
    ∃ g, ∃ k ∈ (Common.fixed g S.keygen).support, ∃ π, (val g (S.prove k.1 k.2 x a)).1.1 = some π ∧
      val g (S.verify k.1 x π) = val g (S.eval k.1 k.2 x) := by
  by_contra! n
  refine (c.gaps (S.lasting 1) (fun _ _ => True) fun _ => pure (0, x, a)).not_gt (hδ.trans_eq (Math.Steady.pr_one
    (steady_of_tabled hE) fun g P m => ?_).symm)
  rw [Writing.game_run, bind_map_left] at m
  obtain ⟨k, hk, m⟩ := (mem_fixed_bind g).1 m
  replace m : P ∈ (Common.fixed g ((True ∧ ·) <$> S.fails true (k 0).1 ((k 0).2, (k 0).2) x a)).support := m
  rw [(h.fails _ _ _ _ _).map _ g, PMF.mem_support_pure_iff] at m
  simp only [m, Scheme.fails, val_map, val_bind, true_and]
  cases e : (val g (S.prove (k 0).1 (k 0).2 x a)).1.1 with
  | none => exact trivial
  | some π => exact (val_map ..).mpr (.inr (n g _ (mem_each g hk 0) π e))
attribute [local irreducible] val
/-- **At some tables, the crate makes a key, proves, and accepts its proof with the output,** for each set and input. -/
theorem honest_accepted (p : Params) (x : Slice U8) : ∃ (_ : Ext) (H : Tables (size p)) (_ : Computes (size p) H), ∃ b k y π,
    vrf.SecretKey.from_bytes b = ok k ∧ k.prove p x = ok (y, π) ∧ check p k.public_key x π.bytes.deref = ok (some (bytes y.val)) := by
  obtain ⟨H, k, hk, π, e, v⟩ := some_run (tabled_world (size p)) (AnyKey.onBytes (size p) _ text text_injective).2.2.2
    (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by decide))) (model_steady _ text) x ()
  obtain ⟨X, ⟨C⟩⟩ := computes_met _ H
  obtain ⟨f, h, -, l⟩ := generates p H
  rw [l, PMF.mem_support_map_iff] at hk
  obtain ⟨b, -, rfl⟩ := hk
  have q := @proves _ p H _ _ _ x (h (arr 33#usize b)).1
  rw [e] at q
  obtain ⟨⟨y, r⟩, e1, e2, -, e3⟩ := spec_imp_exists q
  have u := evaluates p H (f (arr 33#usize b)) x
  rw [e2, spec_ok] at u
  refine ⟨X, H, C, _, _, y, r, (h _).1, e1, (verifies p H ..).trans (congrArg ok ?_)⟩
  rw [show text r.bytes.deref = π by simpa [text] using e3]
  exact v.trans u

/-! ## A verifier that does not check -/
/-- It decodes the proof, and gives the output of the value in it. -/
def trusting [Ext] (p : Params) (k : vrf.PublicKey) (x π : Slice U8) : Result (Option Bytes) := do
  let r ← lean.proof.Proof.from_bytes p π
  match r with
  | .Err _ => ok none
  | .Ok π =>
    let a ← π.value
    let y ← vrf.Output.of { commitment := k, input := x, value := a }
    ok (some (bytes y.val))
/-- Tables at which no counter passes the proof of work. -/
def barren (s : Size) : Tables s | .inr (.inr _) => fun _ => 1 | _ => Classical.arbitrary _
theorem last_none {P : Cipher.Params} {g} {h : Cipher.Dg} {i : Fin (2 ^ 32)} (l : ¬ Cipher.low (g (.inr (.inr (h, true, Cipher.num i.val)))) < P.thr) :
    val g ((Cipher.chain P).last h i) = none := by
  refine (val_bind ..).trans ?_
  rw [show val g (Cipher.aes256 h i) = _ from val_call .., if_neg l, val_pure]
theorem barren_refuses (s k x π) : val (barren s) ((model s).verify (pub k s) x π) = none := by
  have l : ¬ Cipher.low (fun _ => 1) < 2 ^ (s.b - 64) / 9 := by cases s <;> decide +kernel
  have e (c) : tab (barren s) (.inr (.inr c)) = fun _ => 1 := val_call ..
  refine (val_model_verify k x π).trans (Option.bind_eq_none_iff.2 fun d _ => if_neg fun c => ?_)
  exact nomatch (last_none (P := PP s) (e _ ▸ l)).symm.trans (valid_iff.1 ((val_verify ..).1 c)).1
/-- **The claim Verifies fails for it,** at each set. -/
theorem trusting_fails (p : Params) : ¬ ∀ [Ext] (H : Tables (size p)) [Computes (size p) H] k x π,
    trusting p k x π = ok (val H ((model (size p)).verify (pub k _) x (text π))) := fun n => by
  obtain ⟨X, H, C, -, k, y, π, -, -, e⟩ := honest_accepted p (.new _)
  obtain ⟨X', ⟨C'⟩⟩ := computes_met _ (barren (size p))
  have t := @n X' _ C' k.public_key (.new _) π.bytes.deref
  rw [barren_refuses, trusting] at t
  unfold check at e
  obtain ⟨r, er, -⟩ := spec_imp_exists (parses p π.bytes.deref)
  rw [er, bind_tc_ok] at e t
  cases r with
  | Err => simp at e
  | Ok q =>
    obtain ⟨a, ea, -⟩ := spec_imp_exists (value_spec q (wf_of_parsed er).1)
    obtain ⟨y, ey, -⟩ := spec_imp_exists (@output_spec X' _ _ C' ⟨k.public_key, .new _, a⟩)
    simp only [ea, ey, bind_tc_ok] at t
    simp at t
end VrfRefine.AsconVrf.Witness
