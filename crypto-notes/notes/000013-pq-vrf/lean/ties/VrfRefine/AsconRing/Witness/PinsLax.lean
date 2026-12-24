import VrfRefine.AsconRing.Witness.Games
/-! # Controls: verifiers that check too little lose the games -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Common Function Vrf.Ring Vrf.Ring.Code MeasureTheory
open Vrf.Core hiding table
open Vrf.Vole (val fixed_eq_val)
open Vrf.Math hiding val
variable {ω : setup.Outputs lanes In Bytes}
theorem fixed_ret {Q α : Type} {R : Q → Type} (g) (a : α) : fixed g (.ret a : Prog Q R α) = .pure a := rfl
theorem fixed_then {Q α β : Type} {R : Q → Type} (g) (p : Prog Q R α) (k : α → Prog Q R β) :
    fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) := Vrf.Math.fixed_seq ..
/-- A verifier that accepts all strings with the output y gives a wrong output just when y is the true output of no listed key,
hits a set just when y lies in it, and accepts a forgery. The claims cost no call. -/
theorem lax_pins (c : strings.Code) (t : Tabs ω) (y : Out) (d : strings.Claim) :
    let S := ({ c with verify := fun _ _ _ _ => some y } : strings.Code).ring (Calls ω)
    (∀ T, S.wrong (.fixed t) T (fun _ => pure [d]) = if ∃ k ∈ d.1, val t (T.at' k d.2.1) = some y then 0 else 1) ∧
    (∀ T, S.hits (.fixed t) T (fun _ => pure d) = if y ∈ T d.2.1 then 1 else 0) ∧
    (S.system 1 false).chance (.fixed t) S.forges (fun pk => pure (List.replicate 1024 (pk 0), d.2)) = 1 := by
  intro S
  refine ⟨fun T => ?_, fun T => (pr_pure ..).trans (by simp), ?_⟩
  · rw [Vrf.Core.Ring.wrong, fixed_pr, pure_bind, fixed_anyOf t _ (fun d : strings.Claim => ¬ ∃ k ∈ d.1, val t (T.at' k d.2.1) = some y) _ fun d _ => by
      rw [Vrf.Math.fixed_seq, Wire.fixed_code, PMF.pure_bind, Vrf.Math.fixed_seq, fixed_anyOf t _ _ _ fun k _ => by
        rw [fixed_map, fixed_eq_val t (T.plain ..), PMF.pure_map], PMF.pure_bind]
      exact congrArg PMF.pure (propext ((and_iff_right nofun).trans (not_congr (exists_congr fun _ => and_congr_right fun _ => eq_comm))))]
    refine (fixed_pr t (pure _)).symm.trans ((pr_pure ..).trans ?_)
    simp only [List.mem_singleton, exists_eq_left, ite_not]
  · simp only [System.chance, System.game, Quantum.Code.run, fixed_pr, Vrf.Math.fixed_seq, fixed_map, ← mean_ind_true,
      mean_bind, mean_map, serve_pure, fixed_pure, mean_pure, Vrf.Core.Ring.forges, Vrf.Core.Ring.check, S]
    rw [mean_congr _ (g' := fun _ => 1) fun v _ => ind_pos ⟨nofun, fun k m => ⟨⟨0, (List.eq_of_mem_replicate m).symm⟩, fun _ _ => nofun⟩,
      fun _ _ => nofun⟩, mean_const]
    rfl
theorem val_truth {O : Vrf.Ideal.World} {K X M V Y : Type} [Fintype K] (S : Vrf.Ring.Scheme O K X M V) (g : (z : _) → S.Hashes Y z) (plain k x) :
    let F s a := val g (up (up (S.F s a).prog)); let y := val g ((S.truth Y plain).at' k x)
    (y = none ↔ ∀ s, F s none ≠ k) ∧ ∀ v, y = some v → ∃ s, F s none = k ∧ v = g (.inr (x, F s (some x))) := by
  intro F y
  have a (l : List K) : val g (forEach l fun s => (s, ·) <$> up (up (S.F s none).prog)) = l.map fun s => (s, F s none) := by
    induction l with
    | nil => rfl
    | cons s l ih => simp only [Vrf.Ring.forEach_cons, Vrf.Vole.val_bind, Vrf.Vole.val_map, Vrf.Vole.val_pure, ih, List.map_cons, F]
  have b (s) : (s, k) ∈ (Finset.univ.toList : List K).map (fun s => (s, F s none)) ↔ F s none = k := by simp
  simp only [y, Scheme.truth, Vrf.Vole.val_bind, a]
  split <;> rename_i h
  · have := (b _).1 h.choose_spec
    rw [Vrf.Vole.val_bind]
    exact ⟨⟨nofun, fun n => (n _ this).elim⟩, fun v e => ⟨_, this, (Option.some.inj e).symm⟩⟩
  · exact ⟨⟨fun _ s e => h ⟨s, (b s).2 e⟩, fun _ => rfl⟩, nofun⟩
/-- A string has a true output just when it is the public key of some key, and the output is that key's. -/
theorem truth_pins (t : Tabs ω) (k x) : let T := tables fun z => val t (run ω z); let y := val t ((truth ω).at' k x)
    (y = none ↔ ∀ s, T.pk s ≠ strings.pk k) ∧ ∀ v, y = some v → ∃ s, T.pk s = strings.pk k ∧ v = T.eval s (input x) := by
  intro T y
  rw [show y = _ from Vrf.Vole.val_via ..]
  exact val_truth design (under t) (fun _ _ _ => trivial) (strings.pk k) (input x)
/-- Control: a verifier that reads the output from the string frames a member, after one request for its output. -/
theorem echo_frames {X u g} (hX : Computes X u (tables g)) (t : Tabs ω) :
    let S := ({ code X u with verify := fun _ _ _ π => some (Rust.fixed 32 π.val) } : strings.Code).ring (Calls ω)
    let A : strings.Player (Calls ω) 1 (Fin 1 × Slice U8 × strings.Claim) := fun pk =>
      .ask (.inr (.output (0, empty))) fun y : Option Out =>
        .ret (0, empty, List.replicate 1024 (pk 0), empty, empty, (Rust.arr 32#usize (y.getD 0)).to_slice)
    Asks A 0 0 0 1 ∧ (S.system 1 false).chance (.fixed t) S.frames A = 1 := by
  intro S A
  refine ⟨fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, ?_⟩
  simp only [System.chance, System.game, Quantum.Code.run, fixed_pr, Vrf.Math.fixed_seq, fixed_map, ← mean_ind_true, A, Prog.serve, fixed_ret, fixed_then,
    System.host, mean_bind, mean_map, fixed_pure, mean_pure, Vrf.Core.Ring.frames, Vrf.Core.Ring.check, S]
  have e (s) : some (Rust.fixed 32 (Rust.arr 32#usize (((code X u).eval s empty).getD 0)).to_slice.val) = (code X u).eval s empty := by
    obtain ⟨y, e⟩ : ∃ y, (code X u).eval s empty = some y := ⟨_, ((code_fits single hX).eval ..).trans (eval_val ..)⟩
    rw [e, Aeneas.Std.Array.val_to_slice]; exact congrArg some (Rust.fixed_arr 32#usize _)
  rw [mean_congr _ (g' := fun _ => 1) fun v _ => ind_pos ⟨nofun, e _, nofun, fun _ _ => nofun⟩, mean_const]
  rfl
theorem below_sum {f g : Tabs ω → ℝ} {a b : ℝ} (h : ∀ t, 1 ≤ f t + g t) (hf : Below f a) (hg : Below g b) : 1 ≤ a + b := by
  obtain ⟨f', l, i, e⟩ := hf
  obtain ⟨g', l', i', e'⟩ := hg
  exact (below_pins.2 _).1 ⟨f' + g', fun t => (h t).trans (add_le_add (l t) (l' t)), i.add i',
    (integral_add i i').trans_le (add_le_add e e')⟩
/-- Control: the crate with a verifier that ignores the message accepts a forgery, after one request for a proof on another message. -/
theorem deaf_forges {u F} (hF : Family ω u F) :
    let S t := ({ code (F t) u with verify := fun l x _ π => (code (F t) u).verify l x empty π } : strings.Code).ring (Calls ω)
    let A : strings.Player (Calls ω) 1 strings.Claim := fun pk =>
      .ask (.inr (.act (.prove 0 (List.replicate 1024 (pk 0)) empty empty ()))) fun r : Option (Option (Slice U8) × Unit) =>
        .ret (List.replicate 1024 (pk 0), empty, .from [0#u8] (by scalar_tac), (r.bind (·.1)).getD empty)
    Asks A 0 0 0 1 ∧ ∀ b, Below (fun t => ((S t).system 1 false).chance (.fixed t) (S t).forges A) b → 1 - 1 / 2 ^ 744 ≤ b := by
  intro S A
  refine ⟨fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, fun b hb => ?_⟩
  refine sub_le_iff_le_add.2 (below_sum (fun t => ?_) hb ((honest_of single ω u F hF 1 0 0 0 0).2.1
    (fun pk => pure (0, List.replicate 1024 (pk 0), empty, empty, ())) (fun _ => ⟨trivial, trivial, trivial, trivial⟩) fun _ => List.length_replicate))
  have m (k : strings.PK) : k ∈ List.replicate 1024 k := List.mem_replicate.2 ⟨by decide, rfl⟩
  simp only [System.chance, System.game, Quantum.Code.run, fixed_pr, Vrf.Math.fixed_seq, fixed_map, ← mean_ind_true, A, Prog.serve, fixed_ret, fixed_then,
    System.host, mean_bind, mean_map, fixed_pure, mean_pure, Vrf.Core.Ring.forges, Vrf.Core.Ring.gaps, Vrf.Core.Ring.check, S, serve_pure,
    m, if_true, fixed_sample, true_and]
  rw [← ENNReal.toReal_add (mean_ne_top _ fun _ => mean_ind_le_one ..) (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..),
    ← mean_add]
  refine ENNReal.toReal_mono (a := 1) (by
    rw [mean_add]
    exact ENNReal.add_ne_top.2 ⟨mean_ne_top _ fun _ => mean_ind_le_one .., mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..⟩)
    (le_mean _ fun k _ => ?_)
  rw [← mean_add]
  refine le_mean _ fun r _ => ?_
  obtain ⟨r, z⟩ := r
  have gap {v y : Option Out} {p : PMF (Option Out)} (e : p = .pure v) (h : v = none) : 1 ≤ mean p fun v => ind (y = none ∨ v ≠ y) := by
    rw [e, mean_pure, ind_pos ((eq_or_ne _ _).imp_right (h ▸ Ne.symm))]
  rcases r with _ | π
  · exact le_add_left (gap (v := none) (fixed_pure t _) rfl)
  by_cases v : (code (F t) u).verify (List.replicate 1024 (k 0).1) empty empty π = none
  · exact le_add_left (gap rfl v)
  refine le_add_right (ind_pos ⟨v, fun j h => ⟨⟨0, (List.eq_of_mem_replicate h).symm⟩, fun _ _ h => ?_⟩, fun _ _ h => ?_⟩).ge
  · cases List.mem_singleton.1 h
  · injection (Prod.mk.inj (List.mem_singleton.1 h)).1 with _ _ _ e
    have := congrArg (fun s : Slice U8 => s.val.length) e
    simp [empty] at this
end VrfRefine.AsconRing
