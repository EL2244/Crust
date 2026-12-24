import Vrf.Vole.Proof.Quantum.Forms
import Vrf.Vole.Proof.Quantum.LeanPaths
import Vrf.Vole.Proof.Quantum.WholePaths
import Vrf.Vole.Proof.Quantum.LeanMarks
import Vrf.Vole.Proof.Quantum.WholeMarks
import Vrf.Vole.Proof.Quantum.Digest
import Vrf.Vole.Proof.Quantum.Derived
import Vrf.Vole.Proof.Quantum.AnewMain
import Vrf.Vole.Proof.Quantum.DerivedPaths
import Vrf.Vole.Sound.Lawful
import Vrf.Vole.Endings.Complete
import Vrf.Vole.Proof.CompleteFigures
/-! # Zero knowledge against quantum queries holds for each ending -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype
theorem endPlainHides : EndPlainHides :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ μ n => by cases μ <;> first | exact (n rfl).elim | exact .rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
theorem endRunStuck : EndRunStuck := ⟨fun _ μ _ => by cases μ <;> rfl, fun _ μ _ => by cases μ <;> rfl⟩
theorem onceStuck : OnceStuck := fun F μ b d n hb hb' hd hd' hc h1 h2 h3 => by
  have hi : 2 ^ (b - 64) / d ≤ 2 ^ 64 := (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  have e : Nat.card {c : F.G.Chal // μ.takes c ∧ True} = 2 ^ b - 1 := by
    rw [show (fun c => μ.takes c ∧ True) = fun c : F.G.Chal => ¬ c = 0 by cases μ <;> first | exact (n rfl).elim | simp [Ending.takes],
      ← hc, Nat.card_eq_fintype_card, card_subtype_compl, card_subtype_eq]
  have v : portion (μ.Valid fun _ => True) = ((2 ^ (b - 64) / d : ℕ) : ℝ) / 2 ^ 64 * ((2 ^ b - 1) / 2 ^ b) := by
    rw [endValid F.S F.X μ _ (by show F.z.num ≤ F.z.den; rw [h2, h3, pow_add]; exact Nat.mul_le_mul_right _ hi), portion,
      show F.X.num = _ from h2, show F.X.den = _ from h3]
    erw [e, hc]
    generalize 2 ^ (b - 64) / d = k
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rw [pow_add]; field_simp
  rw [endStuck.1, v, h1]
  exact (stallFigures b d hb hb' hd hd').1
theorem wholeEndRuns : WholeEndRuns := by
  rintro F ζ e ⟨hS, hR, fin, und, cov⟩ fine sa
  have := Fintype.ofFinite (Pt (S := F.S) F.R F.X)
  obtain ⟨H, sh, op, ok, af⟩ := wholePaths F
  exact form_direct (S := F.S) fine e ok hS hR (af _ _) (by positivity) und
    (by rw [sh, op]; refine ⟨fun _ _ _ _ => [], ?_⟩; cases ζ <;> (unfold Whole.runFakerAt wholeFaker Whole.size Whole.hid Vole.Fits; congr!))
    (.inl (tag_inj cov)) (by revert sa; cases F.sa <;> simp)
theorem leanEndRuns : LeanEndRuns := by
  rintro F ζ e ⟨hS, hR, fin, und⟩ fine sa
  have := Fintype.ofFinite (Pt (S := F.S) F.R F.X)
  obtain ⟨H, sh, op, ok, lb, af⟩ := leanPaths F hS und
  exact form_direct (S := F.S) fine e ok hS hR (af _ _) (by positivity) und (by rw [sh, op]; cases ζ <;> exact ⟨_, rfl⟩) lb
    (by revert sa; cases F.sa <;> simp)
theorem leanEndSalted : LeanEndSalted := by
  rintro F ζ B ⟨hS, hR, fin, und⟩ fine cov hc
  have := Fintype.ofFinite (Pt (S := F.S) F.R F.X)
  obtain ⟨H, sh, op, ok, -, af⟩ := leanPaths F hS und
  obtain ⟨M⟩ := leanMarks F B hc
  have a : 0 ≤ F.spread B := div_nonneg (by positivity) (by positivity)
  have c : 0 ≤ F.fibre B := div_nonneg (by positivity) (by positivity)
  exact ⟨fun e => form_salted (S := F.S) fine e ok hS hR (af _ _) (by positivity) und (by rw [sh, op]; cases ζ <;> exact ⟨_, rfl⟩) (tag_inj cov) M a c,
    form_digests (S := F.S) fine digestStep ok hS hR (af _ _) (by positivity) und (by rw [sh, op]; cases ζ <;> exact ⟨_, rfl⟩) (tag_inj cov) M a c⟩
theorem wholeEndSalted : WholeEndSalted := by
  rintro F ζ ⟨hS, hR, fin, und, cov⟩ fine
  have := Fintype.ofFinite (Pt (S := F.S) F.R F.X)
  obtain ⟨H, sh, op, ok, af⟩ := wholePaths F
  obtain ⟨M⟩ := wholeMarks F
  have a : (0 : ℝ) ≤ 16 / card F.Seed ^ 2 := by positivity
  have c : 0 ≤ F.classes := by unfold Whole.classes; positivity
  exact ⟨fun e => form_salted (S := F.S) fine e ok hS hR (af _ _) (by positivity) und
      (by rw [sh, op]; refine ⟨fun _ _ _ _ => [], ?_⟩; cases ζ <;> (unfold Whole.runFakerAt wholeFaker Whole.size Whole.hid Vole.Fits; congr!)) (tag_inj cov) M a c,
    form_digests (S := F.S) fine digestStep ok hS hR (af _ _) (by positivity) und
      (by rw [sh, op]; refine ⟨fun _ _ _ _ => [], ?_⟩; cases ζ <;> (unfold Whole.fakerAt wholeFaker Whole.size Whole.hid Vole.Fits; congr!)) (tag_inj cov) M a c⟩
theorem leanEndDerived : LeanEndDerived := leanDerived_of anewStep derivedPaths
theorem Ops.Small.keepAt {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (H : O.Small) (F : Faker O) (x r σ) :
    (O.keepAt F x r σ).Calls Qrom.all (2 * S.width + card S.E + 2 * R.more + 5) := by
  refine .sample_bind fun plan => ?_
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
theorem Ops.Small.keep {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (H : O.Small) (F : Faker O) (x) :
    Law.Calls Qrom.all (O.keep F x) (nv S R) :=
  Prog.Calls.law (H.nonce.bind_le (fun r => (H.salt ..).2.bind fun σ => H.keepAt F x r σ) (by have := le_nv S R; omega))
theorem small_runAt {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {t sa co}
    (μ : Ending X) (e) (h : (hashed T t (μ.chain R) sa co).Small) : (hashed T t (μ.running R e) sa co).Small :=
  ⟨h.grow, h.reveal, h.decides, h.regrow, h.nonce, h.salt, h.coins, h.leaf, h.hash, fun _ _ _ _ => .pure _ _, fun x => h.one (e x),
    fun _ _ _ _ => .pure _ _, fun k x => h.ask k (e x), fun _ _ _ => .pure _ _, fun x => h.chi (e x),
    fun _ _ _ => by cases μ <;> exact .pure _ _, fun x i => h.last (e x) i⟩
theorem endKeepCalls : EndKeepCalls :=
  ⟨fun F μ x => ⟨(F.smallAt μ).keep _ x, fun e => (small_runAt (S := F.S) μ e (F.smallAt μ)).keep _ x⟩,
    fun F μ x => ⟨(F.smallAt μ).keep _ x, fun e => (small_runAt (S := F.S) μ e (F.smallAt μ)).keep _ x⟩⟩
end Vrf.Vole
