import VrfRefine.AsconVrf.Statement.Users
import VrfRefine.AsconVrf.Proof.GamesCarry
import Vrf.Symmetric.Sets.Proof.Crate
/-! # Many users and all sets -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std ascon_vrf Vrf Vrf.Core Vrf.Core.Proof Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded MeasureTheory
open Common (Prog Env)
open Cipher (Blk Dg)
open scoped BigOperators

instance (z) : DiscreteMeasurableSpace (WideHashes z) := ⟨fun _ => trivial⟩
instance : ∀ z, Countable (WideHashes z) | .inl _ | .inr _ => inferInstanceAs (Countable (Bits _))
theorem mean_all (a b) (p : Prog Coded.Raw Wide Prop) : let m := Measure.infinitePi fun z => (WideHashes.law z).toMeasure
    Integrable (fun g => (Env.fixed (shared g a b)).Pr p) m ∧ (Env.random WideHashes.law).Pr
      ((p.via Core.Proof.swap).via (Math.fill (Math.join (fun c => both (a c.1) c.2) fun c => both (b c.1) c.2))) = ∫ g, (Env.fixed (shared g a b)).Pr p ∂m := by
  have f (g) : Common.fixed g ((p.via Core.Proof.swap).via (Math.fill (Math.join (fun c => both (a c.1) c.2) fun c => both (b c.1) c.2))) =
      Common.fixed (shared g a b) p := by
    rw [Common.via_via]
    exact Math.fixed_via g _ _ (fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl) p
  simpa only [Math.fixed_pr, f] using (Core.Proof.means _ _).2 WideHashes.law
    ((p.via Core.Proof.swap).via (Math.fill (Math.join (fun c => both (a c.1) c.2) fun c => both (b c.1) c.2)))
theorem avgAll_pr (p : Prog Coded.Raw Wide Prop) : avgAll (fun H => (Env.fixed H).Pr p) = wideWorld.Pr p :=
  (Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => (mean_all a b p).2.symm).trans (pr_ciphers _ p).symm
theorem meansAll : MeansAll := fun q => ⟨avgAll_pr q, fun a b => (mean_all a b q).1⟩
theorem avgAll_sub (p q : Prog Coded.Raw Wide Prop) :
    avgAll (fun H => (Env.fixed H).Pr p - (Env.fixed H).Pr q) = wideWorld.Pr p - wideWorld.Pr q := by
  rw [← avgAll_pr, ← avgAll_pr, avgAll, avgAll, avgAll, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun b _ => integral_sub (mean_all a b p).1 (mean_all a b q).1
theorem avgAll_of {f : Shared → ℝ} {p q} (h : ∀ H, (Env.fixed H).Pr p - (Env.fixed H).Pr q = f H) :
    avgAll f = wideWorld.Pr p - wideWorld.Pr q := (funext h : _ = f) ▸ avgAll_sub p q
theorem fixed_trim {α s} (H : Shared) (r : Prog Coded.Raw (Ans s) α) : Common.fixed H (r.via (trim s)) = Common.fixed (narrow s H) r :=
  Math.fixed_via H _ _ (fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl) r
theorem agree_trim {α s} {H : Shared} {p p' : Prog Coded.Raw (Ans s) α} (h : Agree (.fixed (narrow s H)) p p') :
    Agree (.fixed H) (p.via (trim s)) (p'.via (trim s)) := by
  rw [Core.Proof.agreeFixed] at h ⊢
  rwa [fixed_trim, fixed_trim]
theorem agree_map {Q R α β g} {p p' : Prog Q R α} (h : Agree (.fixed g) p p') (f : α → β) : Agree (.fixed g) (f <$> p) (f <$> p') := by
  rw [Core.Proof.agreeFixed] at h ⊢
  rw [Vole.fixed_map, Vole.fixed_map, h]
theorem fits_all (h : Fits) (X : Ext) (H : Shared) (c : ∀ s, Nonempty (@Computes X s (narrow s H))) :
    let S := anyScheme text; let C := allCode X
    Agree (.fixed H) S.keygen C.keygen ∧ (∀ pk k x, Agree (.fixed H) (S.eval pk k x) (C.eval pk k x)) ∧
    (∀ pk k x a, Agree (.fixed H) (S.prove pk k x a) (C.prove pk k x a)) ∧ ∀ pk x π, Agree (.fixed H) (S.verify pk x π) (C.verify pk x π) := by
  have a (p) := (c (size p)).elim fun i => @h X p _ i
  refine ⟨agree_trim (a .Fast).1, fun _ _ _ => agree_trim ((a .Fast).2.1 _ _ _), fun pk k x s => agree_map ?_ _, fun pk x ⟨s, π⟩ => ?_⟩
  · cases s
    exacts [agree_trim ((a .Recommended).2.2.1 pk k x ()), agree_trim ((a .Fast).2.2.1 pk k x ()), agree_trim ((a .Slow).2.2.1 pk k x ())]
  · cases s
    exacts [agree_trim ((a .Recommended).2.2.2 pk x π), agree_trim ((a .Fast).2.2.2 pk x π), agree_trim ((a .Slow).2.2.2 pk x π)]
theorem tests_all (S : Scheme Coded.Raw Wide) (g : Shared → _) (e : Shared → S.PK → S.SK → S.In → _)
    (q : Shared → S.PK → S.SK → S.In → S.Aux → _) (v : Shared → S.PK → S.In → S.Proof → _)
    (h : ∀ H, Agree (.fixed H) S.keygen (g H) ∧ (∀ pk k x, Agree (.fixed H) (S.eval pk k x) (e H pk k x)) ∧
      (∀ pk k x a, Agree (.fixed H) (S.prove pk k x a) (q H pk k x a)) ∧ ∀ pk x π, Agree (.fixed H) (S.verify pk x π) (v H pk x π)) (U μ A) :
    avgAll (fun H => ((S.recode (g H) (e H) (q H) (v H)).system U).pseudorandom (.fixed H) μ A) = (S.system U).pseudorandom wideWorld μ A := by
  have W H := Core.Proof.recodeScheme _ _ (.fixed H) S _ _ _ _ (h H).1 (h H).2.1 (h H).2.2.1 (h H).2.2.2
  have Z H := let T' := (S.recode (g H) (e H) (q H) (v H)).system U
    twin_same (.fixed H) (S.system U) T'.start T'.output T'.act T'.done T'.opens T'.peek (by funext a r; cases a <;> rfl) rfl
  exact avgAll_of fun H => (((W H).2 U).2.1.2.2.2.1 μ A).trans ((Z H).2.1 μ A)
/-- The two bounds, for the model's value. -/
theorem bounds_all (m ν : ℕ) (A : (onStrings text m).Tester) (q n) (hq : ∀ k, Common.Law.Calls Sum.isLeft (A k) q)
    (hn : ∀ k, Common.Law.Calls onRequest (A k) n) {wins : ℝ} (w : wins = (onStrings text m).pseudorandom wideWorld (fun _ => uniform) A) :
    let B := allLister text m ν A; let lists := (jointFrame (Slice U8)).keyed.listingAny m (jointWorld _) B
    let nv := nvAll (Slice U8); let N : ℝ := q + m * 1920 + 9 * n * nv
    (0 < ν → wins ≤ setsErr (2 ^ 10) nv (1 / 2 ^ 128) ν (q + m * 1920) (n * 3) + lists + AsconVrf.twinErr m) ∧
    (∀ e : ℝ, (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) → n * 3 ≤ 2 ^ 64 → m ≤ 2 ^ 64 →
      wins ≤ e + N / 2 ^ 131 + (ν * N / 2 ^ 128) ^ 2 + m / 2 ^ 130 + lists) ∧
    ∀ l pk, (∀ k, Common.Law.Calls onChallenge (A k) l) → Common.Law.Calls onValue (B pk) (n + l) ∧ Common.Law.Calls onGuess (B pk) (q + q + m * 640) ∧
      Ends (·.length ≤ 2 * ν * (q + m * 640 + n * (3 * nv))) (B pk) := by
  have b hν := w.trans_le (@allSecret _ inputs.2 text m ν text_injective hν A q n hq hn)
  refine ⟨b, fun e he h₁ h₂ => (b (by rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)).trans
    ((add_right_comm ..).trans_le (add_le_add (allFigure _ m ν q n e he h₁ h₂) le_rfl)), fun l pk hl => ?_⟩
  have := inputs.2
  have s := strung text_injective m A
  have r := Many.reductionCounts _ _ _ _ _ _ _ _ (jointFrame (Slice U8)) _ _ (jointSystem _) ((Coded.sets _).system (2 * ν)) (jointSubjects _)
    (dressAll _) m (Coded.sets _).wary True 0 _ (Common.unif Dg) _ q n l q 640 pk
    (AsconVrf.isRight_eq ▸ AsconVrf.read_calls (common_calls _ _ 1 fun _ => le_rfl) (common_calls _ _ 1 fun _ => le_rfl))
    (s.2.1 _ q (fun _ => rfl) hq) (s.2.2.1 n hn) (s.2.2.2 l hl) (s.2.1 _ q (fun _ => rfl) hq)
  refine ⟨r.1, Common.Law.calls_mono (r.2.1 1 fun z => ?_) (le_of_eq (by rw [one_mul, add_assoc])),
    r.2.2.1 (2 * ν) _ (fun _ _ => List.length_take_le ..) fun t π => ?_⟩
  · rcases z with z | z; (cases z <;> simp [Sets.wary]); simp [Sets.wary]
  · exact Common.Law.calls_mono (audit_calls (sets_ok _) t π) (Nat.mul_le_mul_right _ card_size.le)
theorem fitsAll_of (h : Fits) (r : Reaches) : FitsAll := fun X H c => ⟨fits_all (@h) X H c, fun y m =>
  (c .fast).elim fun i => (@r X .Fast (narrow .fast H) i).2 y ((congrArg (y ∈ ·.support) (fixed_trim (s := .fast) H _)).mp m)⟩
theorem carriesAll_of (h : FitsAll) : CarriesAll := fun X c U μ A => by
  have f H := (h (X H) H (c H)).1
  exact tests_all (anyScheme text) _ _ _ _ f U μ A
theorem hidesAll_of (h : CarriesAll) : HidesAll := fun X c m ν A q n hq hn => by
  have w := h X c ((anyScheme text).lasting m false true) (fun _ => uniform) A
  exact bounds_all m ν A q n hq hn w
theorem pinsAll : PinsAll := fun X p => by
  obtain ⟨a, b, -⟩ := pins X .Fast
  obtain ⟨-, -, c, d⟩ := pins X p
  refine ⟨fun f h => (congrArg (Prog.via (trim _)) (a f h)).trans rfl, fun k x y e => congrArg (Prog.via (trim _)) (b k x y e),
    fun k x m => ⟨fun y π e => ?_, fun r e => ?_⟩, fun k x π o e => ?_⟩
  · have := congrArg (fun r => Prod.map (Prod.map (Option.map (size p, ·)) id) id <$> Prog.via (trim _) r) ((c k x m).1 y π e)
    cases p <;> exact this
  · have := congrArg (fun r => Prod.map (Prod.map (Option.map (size p, ·)) id) id <$> Prog.via (trim _) r) ((c k x m).2 r e)
    cases p <;> exact this
  · have := congrArg (Prog.via (trim _)) (d k x π o e)
    cases p <;> exact this
end VrfRefine.AsconVrf
