import VrfRefine.Rotatable.Main.Games
import VrfRefine.Rotatable.Witness
/-! # The games have content -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Play MeasureTheory
variable {cap : ℕ}

instance : IsProbabilityMeasure (uniform cap) := by unfold uniform; infer_instance
/-- A game that is always won has no mean below 1. -/
theorem mean_pin {ε : ℝ} : Mean (cap := cap) (fun _ => 1) ε ↔ 1 ≤ ε := by simp [Mean]
/-- Some tables do not stall. -/
theorem runs (hc : 137 ≤ cap) : ∃ g : Table cap, ¬ Stalls g := by
  by_contra n
  have := (seldom_all cap hc).trans figure
  rw [show {g : Table cap | Stalls g} = .univ from Set.eq_univ_of_forall fun g => not_not.1 fun s => n ⟨g, s⟩, probReal_univ] at this
  norm_num at this
/-- The error of extraction alone. Against 2^64 calls and 2^20 lookups of one name the error is below 2^-62, and against 2^100 calls below 2^-26. -/
theorem sizes : err 1 (2 ^ 64) (2 ^ 20) ≤ 1 / 2 ^ 62 ∧ err (2 ^ 16) (2 ^ 100) (2 ^ 40) ≤ 1 / 2 ^ 26 := by
  simp only [err, spent, most]; norm_num
variable {g : Table cap} [X : Ext] (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (st : ¬ Stalls g) (long : Bool)
include hc hX st
/-- On such tables a lookup is accepted. -/
theorem looks (x : Octets) : ∃ (pk : Octets) (π : Among) (v : F320) (y : keys.Label), lab y = v ∧ π.1 = [] ∧ π.2.1 = [] ∧
    verdict long (.labels pk (.from [x] (by have := Rust.usize_big; simp; omega))) π.2.2 = ok (some [v]) := by
  obtain ⟨sk, k, hk, -⟩ := keys_exist hc hX long false
  obtain ⟨u, -, hu⟩ := spec_imp_exists ((verifies cap g X long hc hX).writePub _ _ hk.pub)
  obtain ⟨y, -, hy⟩ := spec_imp_exists ((evaluates cap g X long hc hX).label _ _ _ x sk k reads hk)
  obtain ⟨r, -, p⟩ := spec_imp_exists ((complete cap g X long hc hX).labels _ tape _ [] (.replicate _ 0) sk k u.to_slice
    (.from [x] (by have := Rust.usize_big; simp; omega)) hk (by simpa using hu) List.length_replicate (List.append_nil _ ▸ draws _ []) (by simp))
  rcases r with _ | b
  · exact (st p).elim
  obtain ⟨π, -, e⟩ := p
  exact ⟨u.to_slice, ([], [], π), _, y, hy, rfl, rfl, by simpa using e⟩
/-- Control: if no key is extracted, the test of Knows is met. -/
theorem needs_keys : ∃ l, val g (fooled X l fun _ => ∅) := by
  obtain ⟨pk, π, v, -, -, -, -, e⟩ := looks hc hX st false (.new _)
  generalize ht : Task.labels _ _ = t at e
  refine ⟨[(false, t, π.2.2)], (val_anyOf ..).2 ⟨_, .head _, ?_⟩⟩
  subst ht
  rw [e, got_ok, Option.elim_some, val_map]
  simp [Task.holds]
/-- Control: without the audit, a server shows a row that holds one label without the other. -/
theorem needs_audit : ∃ o : Move, let S := vrf (cap := cap) long false
    ∃ v v', S.verify o.old o.x o.a = pure (some v) ∧ S.verify o.new o.x o.a' = pure (some v') ∧
      ∃ r ∈ o.y.val.zip o.y'.val, ¬ (v = lab r.1 ↔ v' = lab r.2) := by
  obtain ⟨pk, ⟨_, _, π⟩, v, y, hy, rfl, rfl, e⟩ := looks hc hX st long (.new _)
  obtain ⟨z, hz⟩ : ∃ z : keys.Label, v ≠ lab z := by
    by_contra n
    push Not at n
    have := lab_injective ((n (Array.repeat 40#usize 0#u8)).symm.trans (n (Array.repeat 40#usize 1#u8)))
    exact absurd (congrArg (·.val[0]!.val) this) (by decide)
  have one {α : Type} (a : α) : [a].length ≤ Usize.max := by have := Rust.usize_big; simp; omega
  have : (vrf (cap := cap) long false).verify pk (.new _) ([], [], π) = pure (some v) := by
    simp only [List.nil_append, dif_pos (one _), e, got_ok]; rfl
  exact ⟨⟨pk, pk, .from [y] (one _), .from [z] (one _), π, .new _, ([], [], π), ([], [], π)⟩, v, v, this, this, (y, z), by simp, by simp [hy, hz]⟩
/-- An honest rotation and two honest lookups are accepted together. -/
theorem together : ∃ o : Move, let S := vrf (cap := cap) long false
    got (verdict long (.rotation o.old o.new o.y o.y') o.π) ≠ none ∧ o.y.val ≠ [] ∧
      ∃ v v', S.verify o.old o.x o.a = pure (some v) ∧ S.verify o.new o.x o.a' = pure (some v') := by
  have one {α : Type} (a : α) : [a].length ≤ Usize.max := by have := Rust.usize_big; simp; omega
  have C := complete cap g X long hc hX
  have key odd : ∃ sk k, ∃ (pk π : Octets) (y : keys.Label), IsSecret g long sk k ∧ k.2.odd = odd ∧ bytes pk.val = writePub k.2 ∧
      lab y = Vrf.Vole.val g (eval k []) ∧ (vrf (cap := cap) long false).verify pk (.new _) ([], [], π) = pure (some (lab y)) := by
    obtain ⟨sk, k, hk, -, o⟩ := keys_exist hc hX long odd
    obtain ⟨u, -, hu⟩ := spec_imp_exists ((verifies cap g X long hc hX).writePub _ _ hk.pub)
    obtain ⟨y, -, hy⟩ := spec_imp_exists ((evaluates cap g X long hc hX).label _ _ _ (.new _) sk k reads hk)
    obtain ⟨r, -, p⟩ := spec_imp_exists (C.labels _ tape _ [] (.replicate _ 0) sk k u.to_slice (.from [.new _] (one _)) hk
      (by simpa using hu) List.length_replicate (List.append_nil _ ▸ draws _ []) (by simp))
    rcases r with _ | b
    · exact (st p).elim
    obtain ⟨π, -, e⟩ := p
    exact ⟨sk, k, u.to_slice, π, y, hk, o, by simpa using hu, hy, by simp only [List.nil_append, dif_pos (one _), e, got_ok, hy]; rfl⟩
  obtain ⟨sk, k, pk, π, y, hk, o, hp, hy, v⟩ := key true
  obtain ⟨sk', k', pk', π', y', hk', o', hp', hy', v'⟩ := key false
  obtain ⟨r, er, m⟩ := relabels (evaluates cap g X long hc hX) hk hk'
  rcases r with r | _
  swap; · exact absurd (o.symm.trans (m.trans o')) (by simp)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ (15 + 0) := ⟨_, rfl⟩
  have fit (a : keys.Label) : (List.replicate n a).length ≤ Usize.max := by have := Rust.usize_big; rw [List.length_replicate]; omega
  obtain ⟨t, -, p⟩ := spec_imp_exists (C.rotation _ tape _ [] (.replicate _ 0) sk sk' k k' pk pk' r r (.from _ (fit y)) (.from _ (fit y')) 0
    hk hk' hp hp' er rfl (by simp [hy, hy', eval, relabel_label]) (by omega) (by simp only [Slice.from_val, List.length_replicate]; exact hn) List.length_replicate (List.append_nil _ ▸ draws _ []))
  rcases t with _ | b
  · exact (st p).elim
  obtain ⟨ρ, -, e⟩ := p
  exact ⟨⟨pk, pk', _, _, ρ, .new _, ([], [], π), ([], [], π')⟩, by rw [e, got_ok]; simp, by simp; omega, _, _, v, v'⟩
end VrfRefine.Rotatable.Witness
