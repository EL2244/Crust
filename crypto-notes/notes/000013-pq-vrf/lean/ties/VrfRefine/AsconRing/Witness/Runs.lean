import VrfRefine.AsconRing.Witness
import VrfRefine.AsconRing.Proof.Games
import Vrf.Ring.Proof.Stuck
/-! # An honest run is accepted, and a verifier that only parses fails the claim -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole

theorem allowed_exists : ∃ c, Allowed c := by
  obtain ⟨⟨c, h0, h⟩⟩ := (Nat.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) shortShare.1)).1
  refine ⟨c, h0, le_of_eq_of_le ?_ h⟩
  exact List.length_append.trans (congrArg₂ _ (count_eq _).symm (count_eq _).symm)
/-- Tables on which every counter gives the work w and the challenge c. -/
def steady (w : Fin (2 ^ 16)) (c : G.Chal) : Tables :=
  ⟨fun _ => 0, fun | .grind .. => w | .delta .. => c | _ => Classical.arbitrary _, fun _ _ => 0⟩
theorem search_some {S : Shape} {R : Vrf.Vole.Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (g x w c) (n : 0 < O.C.counters)
    (last : ∀ h i, Vrf.Vole.val g (O.C.last h i) = some c) (h0 : c ≠ 0) (rev : ∀ σ a δ, Vrf.Vole.val g (O.T.reveal σ a δ c) ≠ none) :
    Vrf.Vole.val g (O.prove x w) ≠ none := by
  rw [Ops.prove_eq]
  simp only [val_bind, val_map, ne_eq, Option.map_eq_none_iff]
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil (l := List.finRange O.C.counters) (List.ne_nil_of_length_pos (by simpa))
  rw [e, Ops.search, val_bind, last]
  dsimp only
  rw [if_neg h0, val_bind]
  obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 (rev _ _ _)
  rw [e]; exact Option.some_ne_none _
theorem steady_proves {c} (h : Allowed c) (k R x m i n) : (steady 0 c).prove k R x m i n ≠ none := fun e =>
  search_some (O := seeded n) _ _ _ c (Nat.two_pow_pos 32) (fun h i => (last_val h i).trans (if_pos (show 0 < 128 by decide))) h.1 (fun σ a δ => by
    have e : (heap 2).count (hides c) + (heap 3).count (hides c) = (opened c).length := by
      rw [count_eq, count_eq, ← List.length_append]; rfl
    simp only [Whole.ops, wholeOps, Vrf.Vole.hashed, wholeTree]
    erw [e]
    rw [if_neg (by simpa using h.2), val_bind, val_bind]; exact Option.some_ne_none _) (Option.map_eq_none_iff.1 e)
/-- In each suite some calls and tables let a member prove, and the proof is accepted. -/
theorem honest_run (u : params.Suite) : ∃ (X : Ext) (T : _) (k : _) (s : proof.Statement) (R c b y : _), s.suite = u ∧ Computes X u T ∧
    Loaded X s.ring R ∧ proveBytes k s c = ok (.Ok b) ∧ verifyBytes s b.to_slice = ok (.Ok y) := by
  obtain ⟨c, hc⟩ := allowed_exists
  obtain ⟨X, hX⟩ := computes_met u (steady 0 c)
  let k : keys.SecretKey := ⟨0#u64, 0#u64, 0#u64⟩
  obtain ⟨r, hr⟩ := loaded_met hX fun _ => (steady 0 c).pk (key k)
  let s : proof.Statement := ⟨u, r, .new _, .new _⟩
  obtain ⟨o, e, h⟩ := spec_imp_exists (proves k s _ default (by decide) rfl hX hr)
  rcases o with b | _
  · have := accepts X u _ k s _ default (by decide) rfl hX hr
    rw [e, spec_ok] at this
    obtain ⟨y, -, hy⟩ := spec_imp_exists (this b rfl)
    exact ⟨X, _, k, s, _, _, b, y, rfl, hX, hr, e, hy⟩
  · rcases h with ⟨-, h⟩ | ⟨-, i, -, h⟩
    exacts [(h 0 rfl).elim, (steady_proves hc _ _ _ _ _ _ h).elim]
/-- The verifier with its check left out. -/
def parseOnly [Ext] (s : proof.Statement) (b : Slice U8) : Result (core.result.Result keys.Output error.Error) := do
  let r ← proof.Proof.from_bytes b
  match r with
  | .Ok p => do let y ← oracle.output s.input p.value; ok (.Ok y)
  | .Err e => ok (.Err e)
/-- Control: it accepts a string that the model refuses. -/
theorem check_matters (u : params.Suite) : ∃ (X : Ext) (T : _) (s : proof.Statement) (R b y : _), s.suite = u ∧ Computes X u T ∧
    Loaded X s.ring R ∧ parseOnly s b = ok (.Ok y) ∧ T.verify R (input s.input) (bytes s.message.val) (bytes b.val) = none := by
  obtain ⟨X₀, T₀, k, s₀, R, c, b, y, h1, h2, h3, -, h5⟩ := honest_run u
  have v := verifies (X := X₀) s₀ R b.to_slice h1 h2 h3
  rw [h5, spec_ok] at v
  obtain ⟨X, hX⟩ := computes_met u (steady 128 0)
  obtain ⟨r, hr⟩ := loaded_met hX R
  obtain ⟨o, e, h⟩ := spec_imp_exists (from_bytes_spec b.to_slice)
  rcases o with p | _
  · obtain ⟨x, π, n, d, h⟩ := h
    obtain ⟨y, ey, -⟩ := spec_imp_exists (hX.output s₀.input p.value)
    refine ⟨X, _, ⟨u, r, s₀.input, s₀.message⟩, R, b.to_slice, y, rfl, hX, hr, by
      simp only [parseOnly, e, bind_tc_ok, oracle.output, ey], ?_⟩
    rw [Tables.verify, d, Option.bind_some]
    refine if_neg fun ⟨a, _⟩ => ?_
    rw [Ops.verify, val_bind, val_bind] at a
    split at a
    · rw [Chain.accepts, val_bind, val_bind, val_pure] at a
      exact Option.some_ne_none _ ((@of_decide_eq_true _ (_) a).2.symm.trans ((last_val _ _).trans (if_neg (show ¬ 128 < 128 by decide))))
    · cases a
  · dsimp only at v; rw [Tables.verify, h.1] at v; cases v
end VrfRefine.AsconRing
