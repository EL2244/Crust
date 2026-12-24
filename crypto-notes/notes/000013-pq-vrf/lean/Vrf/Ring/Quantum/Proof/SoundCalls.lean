import Vrf.Ring.Quantum.Proof.SoundTrace
import Vrf.Ring.Proof.Called
import Vrf.Vole.Statement.QuantumHide
/-! # The calls of the verifier and of the simulator -/
noncomputable section
namespace Vrf.Ring.Setup
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk.Digests
open scoped ENNReal
variable {S : Setup} {ℓ : S.Lanes} {X M A B : Type}

section Quiet
variable {o : S.Point X M → Bool} (h : ∀ z, z.free → o z = false)
include h
theorem regrow_quiet (σ c x) : ((S.whole X M).ops.T.regrow σ c x).Calls o 0 := by
  have hX : ∀ p s, (at' (X := (S.whole X M).X) (.node σ p s)).Calls o 0 := fun _ _ => .call_zero (h _ rfl) 0
  refine .ite trivial (quiet_then (Tr.silent_regrow hX ..) fun y => ?_)
  rcases y with _ | ⟨_, _⟩
  · trivial
  · refine quiet_then (Tr.silent_regrow hX ..) fun y => ?_
    rcases y with _ | ⟨_, _⟩ <;> trivial
theorem leaf_quiet (σ i j s) : ((S.whole X M).ops.leaf σ i j s).Calls o 0 := .call_zero (h _ rfl) 0
theorem hash_quiet (σ c e l) : ((S.whole X M).ops.hash σ c e l).Calls o 0 := .call_zero (h _ rfl) 0
theorem recover_quiet (σ π) : ((S.whole X M).ops.recover σ π).Calls o 0 := by
  refine quiet_then (regrow_quiet h ..) fun s => ?_
  cases s with
  | none => trivial
  | some s => exact quiet_then (calls_allD (a := 0) fun _ => .ite trivial (leaf_quiet h ..)) fun _ =>
      quiet_then (calls_all (a := 0) fun _ => hash_quiet h ..) fun _ => trivial
end Quiet
/-- The points that take many calls. -/
def big : S.Point X M → Bool | .salt .. | .first .. | .one _ | .chi _ => true | _ => false
theorem big_free (z : S.Point X M) (h : z.free) : big z = false := by cases z <;> first | rfl | cases h
theorem verify_big (s π) : ((S.whole X M).ops.verify s π).Calls big 4 := by
  refine (Prog.Calls.call_one _).bind (b := 3) fun σ => quiet_then (recover_quiet big_free σ π) fun y => ?_
  rcases y with _ | ⟨f, q⟩
  · trivial
  · refine Prog.Calls.bind (b := 0) ((Prog.Calls.call_one _).bind (b := 2) fun _ => (Prog.Calls.call_one _).bind (b := 1) fun _ =>
      quiet_then (.call_zero rfl 0) fun _ => quiet_then trivial fun _ => (Prog.Calls.call_one _).bind (b := 0) fun _ => .call_zero rfl 0)
      fun _ => quiet_then (quiet_then (.call_zero rfl 0) fun _ => .ite (Prog.Calls.map (.call_zero rfl 0)) trivial) fun _ => trivial
theorem keep_big (x) : ((S.whole X M).ops.keep (S.whole X M).faker x).Calls big 4 := by
  refine quiet_then (fun _ => trivial) fun _ => (Prog.Calls.call_one _).bind (b := 3) fun σ => .sample_bind fun plan => ?_
  rcases (S.whole X M).faker.found plan with _ | ⟨i, c⟩
  · trivial
  · iterate 3 refine .sample_bind fun _ => ?_
    refine quiet_then (regrow_quiet big_free ..) fun y => ?_
    rcases y with _ | y
    · trivial
    · refine Prog.Calls.bind (b := 0) ?_ fun _ => trivial
      exact quiet_then (calls_allD (a := 0) fun _ => .ite trivial (leaf_quiet big_free ..)) fun _ =>
        quiet_then (calls_all (a := 0) fun _ => hash_quiet big_free ..) fun _ =>
        (Prog.Calls.call_one _).bind (b := 2) fun _ => (Prog.Calls.call_one _).bind (b := 1) fun _ =>
        quiet_then (.call_zero rfl 0) fun _ => quiet_then trivial fun _ => (Prog.Calls.call_one _).bind (b := 0) fun _ =>
        quiet_then (.call_zero rfl 0) fun _ => trivial
theorem keep_all {Z : Type} {V : Z → Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} (H : O.Small) (F : Faker O) (x) :
    (O.keep F x).Calls (fun _ => true) (Vole.nv S R) := by
  refine (H.nonce.bind_le (b := 1 + (2 * S.width + card S.E + 2 * R.more + 5))
    (fun _ => (H.salt ..).2.bind fun σ => .sample_bind fun plan => ?_) (by have := le_nv S R; omega))
  rcases F.found plan with _ | ⟨i, c⟩
  · trivial
  · iterate 3 refine .sample_bind fun _ => ?_
    refine (H.regrow ..).2.bind_le (b := S.width + card S.E + 2 * R.more + 5) (fun y => ?_) (by omega)
    rcases y with _ | y
    · trivial
    · refine Prog.Calls.bind_le (a := S.width + card S.E + 2 * R.more + 5) (b := 0) ?_ (fun _ => trivial) le_rfl
      exact (And.right ((H.tapes ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ =>
        (H.one _).bind fun _ => (H.second ..).bind fun _ => (H.rounds R.more ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind (b := 0)
        fun _ => .pure _ _) : (O.look x σ c y _).Calls _ (S.width + (card S.E * 1 + (1 + (1 + (1 + (2 * R.more + (1 + (1 + 0))))))))).mono (by omega)
theorem verify_all {Z : Type} {V : Z → Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} (H : O.Small) (s π) :
    Brief (O.verify s π) (Vole.nv S R) := (H.verify s π).mono (by have := le_nv S R; omega)
/-- A routine for the hashes: a calls at most, b more for R and χ, and one for a digest. -/
structure Cost {Q : Type} {R : Q → Type} (run : (y : S.Hash ℓ X M) → Prog Q R ((S.digests ℓ X M).Ans y)) (a b : ℕ) : Prop where
  (plain : ∀ y, NoDraw (run y)) (one : 1 ≤ a) (eight : 8 ≤ b)
  (inner : ∀ x, (run (.inner x)).Calls (fun _ => true) 1) (outer : ∀ x d, (run (.outer x d)).Calls (fun _ => true) 1)
  rest : ∀ y, (run (.rest y)).Calls (fun _ => true) (a + b * (big y.1).toNat)
theorem via_each' {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) {n} (f : Fin n → Prog Q R α) :
    (each n f).via r = each n fun i => (f i).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, via_bind, ih, via_pure]
theorem Cost.via {Q α : Type} {R : Q → Type} {run : (y : S.Hash ℓ X M) → Prog Q R ((S.digests ℓ X M).Ans y)} {a b} (c : Cost run a b) {p : Prog (S.Point X M) Pt.Ans α}
    (h : p.Calls (fun _ => true) (S.nv X M)) (h' : p.Calls big 4) :
    ((p.via (S.digests ℓ X M).run).via run).Calls (fun _ => true) (a * S.nv X M + b * 4) := by
  rw [via_via]
  refine Scheme.calls_sum (fun z => ?_) h h'
  induction z using (S.digests ℓ X M).ι.cases with
  | h τ =>
    have e : big ((S.digests ℓ X M).ι.e τ) = true := by rcases τ with ⟨_ | _, _⟩ <;> rfl
    rw [run_e, e, Common.via_map, twice, via_bind]
    refine Prog.Calls.map (Prog.Calls.bind_le (a := 8) (b := 1) ?_ (fun d => (c.outer ..).bind (b := 0) fun _ => trivial)
      (by have := c.one; have := c.eight; simp; omega))
    rw [via_each']
    exact (Prog.Calls.each (a := 1) fun j => (c.inner ((S.digests ℓ X M).parts τ.1 τ.2 j)).bind (b := 0) (f := Prog.ret) fun _ => trivial).mono
      ((mul_one _).trans_le (S.k_le ℓ X M τ.1))
  | h' y => rw [run_rest]; exact (c.rest y).bind_le (b := 0) (f := Prog.ret) (fun _ => trivial) (by simp)
theorem Cost.check {Q : Type} {R : Q → Type} {run : (y : S.Hash ℓ X M) → Prog Q R ((S.digests ℓ X M).Ans y)} {a b} (c : Cost run a b) (y) :
    Brief ((check y).via run) (a * S.nv X M + b * 4) :=
  have v := verify_all (S.whole X M).small y.1 y.2
  ⟨noDraw_via c.plain (noDraw_via (noDraw_run _) v.1), c.via v.2 (verify_big ..)⟩
end Vrf.Ring.Setup
