import Vrf.Vole.Proof.Quantum.DigestCore
/-! # One more write at new points is not seen -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
attribute [local implicit_reducible] hashed hashedFaker
theorem Ov.or_assoc (A B C : Ov X R) : (A.or B).or C = A.or (B.or C) := funext fun _ => Option.or_assoc
namespace Kit
variable (κ : Kit R X ζ)
def coreC (n : ℕ) (b : Bool) (μ : PMF (ℕ → X.D)) (s : R.St) (σ : X.Salt) (x : Note R X × κ.Coin) : Kern (Pt.Ans (R := R) (X := X)) (Proof κ.O) :=
  fun g => μ.bind fun hs => κ.coreAt n b s σ x.1 x.2 hs g
def coreK (n : ℕ) (b : Bool) (μ : PMF (ℕ → X.D)) (σ : X.Salt) (r : Note R X) (s : R.St) (a : κ.T.Tops) :
    Kern (Pt.Ans (R := R) (X := X)) (Proof κ.O) := fun g => (unif _).bind fun k => κ.coreC n b μ s σ (r, a, k) g
/-- One more uniform digest. -/
def more (μ : PMF (ℕ → X.D)) (n : ℕ) : PMF (ℕ → X.D) := μ.bind fun hs => (unif X.D).map (update hs n)
variable {κ} (dg : κ.Digests) {g : Tab X R} {s : R.St} {σ : X.Salt} {r : Note R X} {k : κ.Coin} {hs : ℕ → X.D} {n : ℕ} {b : Bool}
  {A : Pt R X → Prop} {a : κ.T.Tops} {μ : PMF (ℕ → X.D)}
theorem plain_eq : κ.plainK = κ.coreK 0 false (.pure hs) := by
  funext σ r s a g
  refine ext_mean fun φ => ?_
  simp only [plainK, coreK, coreC, coreAt, mean_bind, mean_map, mean_pure]
  exact congrArg _ (funext fun k => (mean_const _ _).symm)
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
theorem step_mid (tr : ∀ z, z.isTree σ → ¬ A z) (lb : ∀ k l, A (.label σ (X.tag (κ.coms g σ r.2.1 a)) k l)) :
    onNew Pt.law A (κ.midK σ r s a) g = onNew Pt.law A (κ.coreK 0 true (.pure hs) σ r s a) g := by
  let f (P : Plan X) (k) : Kern (Pt.Ans (R := R) (X := X)) (Proof κ.O) := fun T =>
    .pure (κ.reply (Late.fill (planOv (κ.lastOf T s σ r (a, k)) P) T) s σ r (a, k), planOv (κ.lastOf T s σ r (a, k)) P)
  have e : κ.coreK 0 true (.pure hs) σ r s a = fun T => (unif _).bind fun P => (unif _).bind fun k => f P k T := by
    funext T
    have this (k P) : κ.writesAt 0 true T s σ r (a, k) hs P = planOv (κ.lastOf T s σ r (a, k)) P := funext fun _ => Option.or_none
    refine ext_mean fun φ => ?_
    simp only [coreK, coreC, coreAt, f, this, mean_bind, mean_map, mean_pure]
    exact mean_comm ..
  rw [e]
  unfold midK
  rw [onNew_bind, onNew_bind]
  refine congrArg _ (funext fun P => ?_)
  rw [onNew_bind, onNew_bind]
  refine congrArg _ (funext fun k => onNew_write (unif _) (fun _ => κ.labs g σ r.2.1 a P) (fun _ y z n => ?_)
    (law_labs (fun _ _ _ _ => rfl) g σ _ a P) fun B => ?_)
  · obtain ⟨_, _, rfl⟩ := labs_ne n; exact lb ..
  · refine ext_mean fun φ => ?_
    simp only [f, mean_bind, mean_map, mean_pure, midAt, labs_congr ok (g := patch A B g) (g' := g) fun z n => if_neg (tr z n)]
    rfl
include dg
theorem coreAt_succ (v) : let O := Chat.oneOv ((κ.talkOf g s σ r k).link g hs n) v
    κ.coreAt (n + 1) b s σ r k (update hs n v) g = (κ.coreAt n b s σ r k hs (Late.fill O g)).map fun y => (y.1, Over.or y.2 O) := by
  intro O
  have e : κ.Same σ g (Late.fill O g) := fun z _ d => (fill_none (by_contra fun c => d (by rw [Chat.oneOv_ne c]; exact (Chat.link_digest n).1))).symm
  have w : κ.wrote (n + 1) g s σ r k (update hs n v) = (κ.wrote n (Late.fill O g) s σ r k hs).or O := by
    rw [← e.wrote dg ok (hs := update hs n v) fun i l => update_of_ne l.ne .., wrote, Chat.written, update_self,
      Chat.link_congr (g' := g) (hs' := hs) (fun _ _ => rfl) n fun i l => update_of_ne l.ne ..]
    rfl
  have this (P) : κ.writesAt (n + 1) b g s σ r k (update hs n v) P = (κ.writesAt n b (Late.fill O g) s σ r k hs P).or O := by
    rw [writesAt, w, fill_or, ← Ov.or_assoc]; rfl
  simp only [coreAt, this, fill_or, PMF.map_comp]
  rfl
theorem step_digest (h : ∀ hs ∈ μ.support, ∀ B, A ((κ.talkOf (patch A B g) s σ r k).link (patch A B g) hs n)) :
    onNew Pt.law A (κ.coreC (n + 1) b (more μ n) s σ (r, k)) g = onNew Pt.law A (κ.coreC n b μ s σ (r, k)) g := by
  unfold coreC
  simp only [more, PMF.bind_bind, PMF.bind_map]
  rw [onNew_bind, onNew_bind]
  refine bind_congr_support _ fun hs m => onNew_write (unif X.D)
    (fun B => Chat.oneOv ((κ.talkOf (patch A B g) s σ r k).link (patch A B g) hs n)) (fun B v z c => by rw [Chat.oneOv_ne c]; exact h hs m B)
    (Chat.law_one _ (fun _ => (Chat.link_digest n).1) fun B B' e => ?_) fun B => congrArg _ (funext fun v => coreAt_succ dg ok v)
  have e : κ.Same σ (patch A B g) (patch A B' g) := fun z _ d => by rw [patch, patch, e z d]
  rw [e.talk ok, Chat.link_congr (e.asks dg) n fun _ _ => rfl]
theorem step_plan {y} (hy : ∀ hs ∈ μ.support, hs (ζ.top R) = y) (h : ∀ i, A (.grind y i) ∧ A (.delta y i)) :
    onNew Pt.law A (κ.coreC (ζ.top R + 1) true μ s σ (r, k)) g = onNew Pt.law A (κ.coreC (ζ.top R + 1) false μ s σ (r, k)) g := by
  unfold coreC
  rw [onNew_bind, onNew_bind]
  refine bind_congr_support _ fun hs m => onNew_write (unif (Plan X)) (fun _ => planOv y) (fun B P z c => ?_)
    (fun φ => (law_plan (fun _ _ => rfl) (fun _ => y) (fun _ _ _ => rfl) φ).symm) fun B => ?_
  · obtain ⟨i, rfl | rfl⟩ := planOv_ne c
    exacts [(h i).1, (h i).2]
  · generalize patch A B g = T
    obtain ⟨x, hx, c⟩ := follows (κ := κ) (g := T) (s := s) (σ := σ) (r := r) (k := k) (hs := hs) le_rfl T
    have l := (front_last dg ok same_wrote c).trans ((hx _ (by omega)).trans (hy hs m))
    have w (P P') : κ.writesAt (ζ.top R + 1) true T s σ r k hs P =
        (κ.writesAt (ζ.top R + 1) false (Late.fill (planOv y P) T) s σ r k hs P').or (planOv y P) := by
      have e : κ.Same σ T (Late.fill (planOv y P) T) := fun z m _ => (fill_none (plan_none (mine_last ok m))).symm
      rw [writesAt, writesAt, l, ← e.wrote dg ok (hs := hs) fun _ _ => rfl]
      funext z
      simp only [Ov.or, planIf, if_true, Bool.false_eq_true, if_false, Option.none_or]
      by_cases d : z.isLast
      · rw [wrote_none (by cases z <;> first | exact d.elim | exact id), Option.none_or, Option.or_none]
      · rw [plan_none d, Option.none_or, Option.or_none]
    refine ext_mean fun φ => ?_
    simp only [coreAt, mean_bind, mean_map]
    refine congrArg _ (funext fun P => (mean_const (unif (Plan X)) _).symm.trans (congrArg _ (funext fun P' => ?_)))
    rw [w P P', fill_or]
    rfl
end Kit
end Vrf.Vole
