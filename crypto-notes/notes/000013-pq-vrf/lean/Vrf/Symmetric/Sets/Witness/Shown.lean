import Vrf.Symmetric.Sets.Proof.Joint
/-! # A prover that shows the offset loses -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Classical Common Vole Vole.Cipher
open Nizk (Asker Ask System)
variable (F : Sets)
/-- The joint system, where the prover adds the offset to its proofs and the simulator adds 0. -/
def showing (t : ℕ) : System (fun s (w : F.Wit) => ∀ a, (F.P a).R.Holds (s, (), fun _ _ => ()) w) F.V (F.Proofs × Blk) Blk :=
  { F.system t with
    prove := fun s w => Option.map (·, w ∘ .inl) <$> (F.system t).prove s w
    verify := fun s π => (F.system t).verify s π.1
    simulate := fun s u => (fun r => (r.1.map (·, 0), r.2)) <$> (F.system t).simulate s u
    extract := fun _ _ _ => none }
/-- The player asks for the proofs of one statement and looks for the offset. -/
def look {G : Type} (RG : G → Type) (s : F.St) (w : F.Wit) : Asker RG F.V F.St F.Wit (F.Proofs × Blk) Prop := do
  let π ← call (Ask.prove s w)
  pure (π.map (·.2) = some (w ∘ .inl))
/-- With one request and no query, the slack is 1 at each offset but 0, for any sets and any number of guesses. The player skips the
checks of Theorem C. The crate's sets have such a statement and witness. -/
def Shown : Prop := (∀ (F : Sets) (t : ℕ) (G : Type) (RG : G → Type) (E : Env G RG) s (w : F.Wit),
  (∀ a, (F.P a).R.Holds (s, (), fun _ _ => ()) w) → w ∘ .inl ≠ 0 →
  (F.look RG s w).Fits 0 1 ∧ (F.showing t).slack (Core.beside E F.ideal) (F.look RG s w) = 1) ∧
  ∃ s, ∃ w : (Coded.sets Unit).Wit, (∀ a, ((Coded.sets Unit).P a).R.Holds (s, (), fun _ _ => ()) w) ∧ w ∘ .inl ≠ 0
open AsconVrf in
theorem shown_loses : Shown := by
  let k : Keys.Key := (1, 0, 0)
  refine ⟨fun F t G RG E s w h n => ?_, ⟨(0, T.one 0 0 k, T.two 0 0 k), (), fn k 0, (0, 0, 0), 0, ()⟩, witness _ k,
    fun _ => holds_witness ⟨⟨rfl, rfl⟩, rfl⟩, fun e => one_ne_zero (α := F2) (congrFun ((head_witness _ k).symm.trans e) 0)⟩
  have ad : (F.showing t).Admits [] s w := ⟨h, fun _ _ m => nomatch m⟩
  refine ⟨⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  rw [System.slack, Nizk.pr_one, Nizk.pr_zero, sub_zero]
  · have e : (F.showing t).forget (F.look RG s w) = (F.showing t).forgetHost (.prove s w) [] >>= fun r =>
        pure (r.1.map (·.2) = some (w ∘ .inl), r.2) := rfl
    rw [System.orGuessed, e, System.forgetHost, if_pos ad]
    refine Nizk.leaves_map_iff.2 (Hop.leaves_bind (P := fun r => r.2.asked = [] ∧ ∀ π ∈ r.1, π.2 = 0)
      (p := (F.showing t).idealHost true (.simulate s) _) (Nizk.leaves_map_iff.2 (Nizk.leaves_own (Nizk.leaves_mono
        (Nizk.leaves_served (A := fun r => ∀ π ∈ r.1, π.2 = 0) (Nizk.leaves_map_iff.2 (Nizk.leaves_mono (Hop.leaves_true _) fun r _ π m => ?_)) _ _)
        fun _ a => ⟨rfl, a⟩))) fun r ⟨a, b⟩ => ?_)
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl
    · show ¬ (r.1.map (·.2) = some (w ∘ .inl) ∨ ∃ x ∈ [(s, w)], (x.1, (F.showing t).secret x.2) ∈ r.2.asked.flatMap ((F.showing t).guess r.2.sim))
      rw [a]
      rintro (m | ⟨_, _, m⟩)
      · obtain ⟨π, m, e⟩ := Option.map_eq_some_iff.1 m; exact n (e.symm.trans (b π m))
      · exact nomatch m
  · have e : (F.showing t).real (F.look RG s w) = Prod.fst <$> ((F.showing t).realHost (.prove s w) [] >>= fun r =>
        pure (r.1.map (·.2) = some (w ∘ .inl), r.2)) := rfl
    rw [e, System.realHost, if_pos ad, bind_map_left]
    exact Nizk.leaves_map_iff.2 (Hop.leaves_bind (P := fun r : Option (F.Proofs × Blk) => r.map (·.2) = some (w ∘ .inl)) (Nizk.leaves_own
      (Nizk.leaves_map_iff.2 (Nizk.leaves_map_iff.2 (Nizk.leaves_mono (Hop.leaves_true _) fun _ _ => rfl)))) fun _ a => a)
end Vrf.Symmetric.Sets
