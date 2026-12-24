import VrfRefine.Rotatable.Main
import VrfRefine.Rotatable.Proof.Accepts
import VrfRefine.Rotatable.Proof.Served
import VrfRefine.Rotatable.Proof.Calls
import VrfRefine.Rotatable.Proof.Proves
import VrfRefine.Rotatable.Proof.Rotates
import VrfRefine.Rotatable.Witness.Mutant
/-! # The premises can be met, honest runs are accepted, and a verifier that lacks a check fails its claim -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Aeneas.Std.WP

/-! ## Generators, inputs and keys -/
/-- A generator that reads a tape, and fails at its end. -/
def tape : rng.CryptoRng Bytes where
  fill s buf := if h : buf.val.length ≤ s.length then
      ok (.Ok (), s.drop buf.val.length, .from (Rust.unbytes (s.take buf.val.length)) (by have := buf.property; simp_all))
    else fail .panic
theorem draws (b s : Bytes) : Draws tape (b ++ s) b s := fun buf h => by
  simp only [tape, h, List.length_append, Nat.le_add_right, dif_pos]
  exact (spec_ok _).2 ⟨rfl, List.drop_left, by simp⟩
theorem reads : Reads (T := Slice U8) ⟨ok⟩ fun x => bytes x.val := fun _ => (spec_ok _).2 rfl
section
variable {cap : ℕ} {g : Table cap} [X : Ext] {long : Bool}
/-- Each table has keys of each size and parity. -/
theorem keys_exist (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (long odd : Bool) :
    ∃ sk k, IsSecret g long sk k ∧ IsPub g long sk.public k.2 ∧ k.2.odd = odd := by
  obtain ⟨⟨r, _⟩, -, -, h⟩ := spec_imp_exists ((evaluates cap g X long hc hX).keygen _ tape _ _ [] odd (.replicate _ 0) (.replicate 16 0)
    List.length_replicate List.length_replicate (draws _ _) (List.append_nil _ ▸ draws _ []))
  rcases r with sk | _
  · obtain ⟨_, ⟨⟩, h⟩ := h
    exact ⟨sk, _, h, h.pub, by cases odd <;> simp [keygen, secret, pub]⟩
  · cases h

/-! ## Honest runs -/
variable {G : Type} {I : rng.CryptoRng G} {s s' t : G} {b : Bytes} {sk : keys.SecretKey} {k : Key long × Pub}
/-- A proof of knowledge that the code writes is accepted by the code. -/
theorem honest_key (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (hk : IsSecret g long sk k) (π : Slice U8)
    (hb : b.length = 16 * 14) (d : Draws I s b s') (run : (do
      let (r, t) ← direct.SecretKey.prove_knowledge I sk s; let π ← written direct.KeyProof.to_bytes r; ok (π, t)) =
      ok (some (bytes π.val), t)) :
    checked (direct.KeyProof.from_bytes (size long) π) (direct.PublicKey.verify_knowledge sk.public) = ok (some ()) := by
  have p := (proves cap g X long hc hX).key G I s s' b sk k hk hb d
  rw [run, spec_ok] at p
  obtain ⟨r, e, v⟩ := spec_imp_exists ((verifies cap g X long hc hX).key _ _ π hk.pub)
  rw [key_accepts hk.opens p.1.symm] at v
  rw [e, ← Option.some_get v]
/-- So is a direct proof, and the verifier returns the labels of the inputs. -/
theorem honest_labels (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (hk : IsSecret g long sk k) (π : Slice U8)
    {T : Type} {J f} (xs : Slice T) (hJ : Reads J f) (hb : b.length = 16 * 14) (d : Draws I s b s') (run : (do
      let (r, t) ← direct.SecretKey.prove J I sk xs s; let π ← written direct.DirectProof.to_bytes r; ok (π, t)) =
      ok (some (bytes π.val), t)) :
    checked (direct.DirectProof.from_bytes (size long) π) (direct.PublicKey.verify J sk.public xs)
      ⦃ r => r.map (·.val.map lab) = some (xs.val.map fun x => val g (eval k (f x))) ⦄ := by
  have p := (proves cap g X long hc hX).labels T G J f xs I s s' b sk k hJ hk hb d
  rw [run, spec_ok] at p
  refine spec_mono ((verifies cap g X long hc hX).labels T J f xs _ _ π hJ hk.pub) fun r v => v.trans ?_
  rw [labels_accept hk.opens p.1.symm, Option.map_some]
  exact congrArg some (List.ofFn_getElem_eq_map xs.val fun x => val g (eval k (f x)))
/-- So is a rotation on the labels that the rotator gives. -/
theorem honest_rotation (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (hk : IsSecret g long sk k) (π : Slice U8)
    (h : Builds long) {new k' r₀ r r' y y'} (hk' : IsSecret g long new k')
    (e : rotation.Rotator.impl.new sk new = ok (.Ok r₀)) (keep : Keeps r₀ r) (rel : y'.val.map lab = (y.val.map lab).map (relabel k k'))
    (hb : b.length = 16 * (14 + 24 * (2 * y.val.length.log2 + 21))) (d : Draws I s b s') (run : (do
      let (π, r', t) ← rotation.Rotator.prove I r y y' s; let π ← written rotation.RotationProof.to_bytes π; ok (π, r', t)) =
      ok (some (bytes π.val), r', t)) : audit sk.public new.public y y' π = ok (some ()) := by
  have p := rotates cap g X long hc hX h G I s s' b sk new k k' r₀ r y y' hk hk' e keep rel hb d
  rw [run, spec_ok, rel] at p
  obtain ⟨r, e, v⟩ := spec_imp_exists ((audits cap g X long hc hX).same h _ _ _ _ y y' π hk.pub hk'.pub)
  rw [rel, rotation_accepts hk.opens h hk'.opens (fun ne => relabel_row ne) p.1.symm] at v
  rw [e, ← Option.some_get v]
/-- On the table whose answers are all 1, the code writes a proof. -/
theorem writes (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (hk : IsSecret g long sk k)
    (hg : ∀ z, (g z).val = 1) (hb : b.length = 16 * 14) : ∃ π : Slice U8, (do
    let (r, t) ← direct.SecretKey.prove_knowledge tape sk b; let π ← written direct.KeyProof.to_bytes r; ok (π, t)) =
      ok (some (bytes π.val), []) := by
  obtain ⟨⟨r, t⟩, e, p, rfl⟩ := spec_imp_exists ((proves cap g X long hc hX).key _ tape _ _ b sk k hk hb (List.append_nil b ▸ draws b []))
  obtain ⟨π, eπ⟩ := Option.isSome_iff_exists.1 (returns (lookup long 0 true) hg (coins b) _ _ : (Vrf.Vole.val g (proveKey k (coins b))).isSome)
  have l := (prove_length _ eπ).trans (lookup_length g true (by omega))
  exact ⟨.from (Rust.unbytes π) (by have := stringBits_le long; have := Rust.usize_big; simp; omega), by rw [e, p, show Vrf.Vole.val g (proveKey k _) = _ from eπ]; simp⟩
/-- There it also writes a rotation proof for any two lists of 2^15 labels, true or not. -/
theorem writes_any (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (hk : IsSecret g long sk k) (hg : ∀ z, (g z).val = 1)
    (h : Builds long) {new k' r₀} (hk' : IsSecret g long new k') (e : rotation.Rotator.impl.new sk new = ok (.Ok r₀))
    (y y' : Slice keys.Label) (l : y.val.length = 2 ^ 15) (l' : y'.val.length = 2 ^ 15) (hb : b.length = 16 * 1238)
    (d : Draws I s b s') : (do
      let (π, r', t) ← rotation.Rotator.prove I r₀ y y' s; let π ← written rotation.RotationProof.to_bytes π; ok (π, r', t))
      ⦃ π _ _ => π.isSome ⦄ := by
  have := rotator_plan_spec hX hk hk'
  rw [e, spec_ok] at this
  refine spec_mono ((total cap g X long hc hX).prove h G I s s' b sk new k k' r₀ r₀ y y' hk hk' e rfl
    (by rw [l, Nat.log2_two_pow, hb]) d) fun _ ⟨⟨say, h⟩, _⟩ => ?_
  rw [proveBy, sized_pos (this _ rfl).1 (by simp only [Fit, List.length_map, l, l', Nat.log2_two_pow]; decide)] at h
  exact (congrArg Option.isSome h).trans (returns_by _ hg ..)
end

/-! ## A mutant -/
variable {cap : ℕ}
theorem parts [X : Ext] {T : Type} {I : vole.Relation T arch.poly.Gf128} {x p k r} (h : verifyWith I x p k = ok r) :
    ∃ s o, I.shape x = ok s ∧ front s p = ok o ∧ o.elim (r = .Err .InvalidProof) fun _ =>
      ∃ d l, hash.last d p.counter = ok l ∧ ∀ k', verifyWith I x p k' = k' l := by
  obtain ⟨s, es, h⟩ := of_bind_ok h
  obtain ⟨o, eo, h⟩ := of_bind_ok h
  refine ⟨s, o, es, eo, ?_⟩
  rcases o with _ | y
  · exact (Result.ok_injective h).symm
  · obtain ⟨d, ed, h⟩ := of_bind_ok h
    obtain ⟨l, el, -⟩ := of_bind_ok h
    exact ⟨d, l, el, fun k' => by simp only [verifyWith, es, eo, ed, el, bind_tc_ok, Option.elim_some]⟩
/-- The table whose answers are all v. -/
def flat (hc : 2 ^ 25 ≤ cap) (v : Fin 2) : Table cap := fun _ => ⟨v, v.2.trans_le (Nat.le_self_pow (by omega) 2)⟩
theorem last_flat {hc : 2 ^ 25 ≤ cap} {v d c l} (h : (served_by (flat hc v)).hash_last d c = ok l) :
    (∃ a, l.index_usize 0#usize = ok a ∧ a.val = v) ∧ work l = ok (.Ok ()) := by
  cases Result.ok_injective h
  clear h
  have e : ∀ z, halves (flat hc v) z = .make _ [toLong v, toLong 0] := fun _ => by
    unfold halves; congr 3 <;> (simp only [out, flat]; revert v; decide)
  rw [e]
  refine ⟨⟨toLong v, rfl, by clear e; revert v; decide⟩, ?_⟩
  obtain ⟨_, e, h⟩ := spec_imp_exists (has_work_spec (toLong 0))
  rw [work, show Array.index_usize _ 1#usize = ok (toLong 0) from rfl, bind_tc_ok, e, bind_tc_ok, if_pos (h.2 rfl)]
/-- So honest runs with a proof exist, for both sizes of key. -/
theorem accepted (hc : 2 ^ 25 ≤ cap) (long : Bool) : ∃ (g : Table cap) (X : Ext) (sk : keys.SecretKey) (π : Slice U8), Computes X g ∧
    checked (direct.KeyProof.from_bytes (size long) π) (direct.PublicKey.verify_knowledge sk.public) = ok (some ()) := by
  have hX := served_computes (flat hc 1)
  obtain ⟨sk, k, hk, -⟩ := keys_exist (X := served_by _) hc hX long false
  obtain ⟨π, run⟩ := writes (X := served_by _) hc hX hk (b := .replicate _ 0) (fun _ => rfl) List.length_replicate
  exact ⟨_, _, sk, π, hX, honest_key (X := served_by _) hc hX hk π List.length_replicate (List.append_nil _ ▸ draws _ []) run⟩
/-- Without the comparison of the challenge, the claim Verifies.key fails. -/
theorem mutant_fails : ¬ ForAll fun g _ long => ∀ pk p π, IsPub g long pk p →
    checked (direct.KeyProof.from_bytes (size long) π) (mutant pk) ⦃ r => r.isSome = Vrf.Vole.val g (verifyKey long p (bytes π.val)) ⦄ := fun h => by
  obtain ⟨cap, hc⟩ : ∃ cap, 2 ^ 25 ≤ cap := ⟨_, le_rfl⟩
  have hX := fun v => served_computes (flat hc v)
  obtain ⟨sk, k, hk, -⟩ := keys_exist (X := served_by _) hc (hX 1) false false
  obtain ⟨π, run⟩ := writes (X := served_by _) hc (hX 1) hk (b := .replicate _ 0) (fun _ => rfl) List.length_replicate
  obtain ⟨r, er, one⟩ := of_bind_ok
    (honest_key (X := served_by _) hc (hX 1) hk π List.length_replicate (List.append_nil _ ▸ draws _ []) run)
  obtain ⟨sk', k', hk', -⟩ := keys_exist (X := served_by _) hc (hX 0) false false
  have bad := h _ _ _ false hc (hX 0) _ _ π hk'.pub
  have good := (verifies _ _ _ false hc (hX 0)).key (X := served_by _) _ _ π hk'.pub
  rcases r with p | _
  swap; · cases Result.ok_injective one
  simp only [checked, er, bind_tc_ok, opt, Option.elim_some, map_eq_pure_bind, direct.PublicKey.verify_knowledge, verify_eq] at one bad good
  obtain ⟨r1, e1, one⟩ := of_bind_ok one
  obtain ⟨_, e0, good⟩ := spec_imp_exists good
  obtain ⟨r0, e0, zero⟩ := of_bind_ok e0
  obtain ⟨s1, o1, a1, b1, c1⟩ := parts (X := served_by _) e1
  obtain ⟨s0, o0, a0, b0, c0⟩ := parts (X := served_by _) e0
  simp only [direct.Knowledge.Insts.Rotatable_vrfVoleRelation.shape, keys.PublicKey.key_size, bind_tc_ok, hk.pub.size, hk'.pub.size] at a0 a1
  cases Result.ok_injective (a0.symm.trans a1)
  cases Result.ok_injective (b0.symm.trans b1)
  rcases o1 with _ | y
  · cases c1; cases Result.ok_injective one
  obtain ⟨_, l1, d1, f1⟩ := c1
  obtain ⟨_, l0, d0, f0⟩ := c0
  obtain ⟨⟨x1, i1, v1⟩, -⟩ := last_flat d1
  obtain ⟨⟨x0, i0, v0⟩, w0⟩ := last_flat d0
  rw [f1, checks, i1, bind_tc_ok] at e1
  rw [f0, checks, i0, bind_tc_ok] at e0
  unfold mutant at bad
  rw [f0, w0, bind_tc_ok, ← good] at bad
  split at e1
  · rw [if_neg fun e => by simp_all] at e0
    cases Result.ok_injective e0; cases Result.ok_injective zero; cases (spec_ok _).1 bad
  · cases Result.ok_injective e1; cases Result.ok_injective one
end VrfRefine.Rotatable.Witness
