import Vrf.Symmetric.AnyKey.Proof.Frames
import Vrf.Vole.Proof.CompleteCipher
/-! # Correctness of a frame -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom Fintype
open Common hiding beside right
open Quantum (Tabled)
open Nizk (World own)
open scoped ENNReal
variable {Q G Z W P K Y α : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}
theorem mem_each (g : (x : Q) → R x) {n : ℕ} {f : Fin n → Prog Q R α} {v} (h : v ∈ (fixed g (each n f)).support) (i) :
    v i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (mem_fixed_bind g).1 h
    obtain ⟨w, hw, h⟩ := (mem_fixed_bind g).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hw) i
/-- The owners of a scheme with no state keep their keys. -/
theorem chance_keys (S : Scheme Q R) (h : S.Stateless) (U : S.Users) (E : Env Q R) (A : (S.system U).Player α)
    (f : α → S.PK → S.SK × S.SK → (S.system U).Log → Prog Q R Prop) (i : α → Fin U.n) :
    (S.system U).chance E (fun a s => f a (s.1 (i a)) (s.2.1 (i a)) s.2.2) A = E.Pr (each U.n (fun _ => S.keygen) >>= fun k =>
      (A fun j => (k j).1).serve (S.system U).host (fun j => (k j).1, fun j => ((k j).2, (k j).2), []) >>= fun r =>
        f r.1 (k (i r.1)).1 ((k (i r.1)).2, (k (i r.1)).2) r.2.2.2) := by
  refine congrArg E.Pr ?_
  simp only [System.game, Quantum.Code.run, bind_map_left, Functor.map_map]
  refine bind_congr fun k => Nizk.bind_congr_leaves (Nizk.leaves_serve (Inv := fun s : (S.system U).State =>
    s.1 = (fun j => (k j).1) ∧ s.2.1 = fun j => ((k j).2, (k j).2)) (fun c s hs => ?_) _ ⟨rfl, rfl⟩) fun r hr => by rw [hr.1, hr.2]
  rcases c with x | e | (⟨j, x, a⟩ | j) | p
  · exact Hop.leaves_map _ fun _ => hs
  · exact Hop.leaves_map _ fun _ => hs
  · refine Nizk.leaves_map_iff.2 (Nizk.leaves_map_iff.2 (Nizk.leaves_mono (h ..) fun r e => ⟨hs.1, ?_⟩))
    exact (congrArg (fun u => Function.update s.2.1 j ((s.2.1 j).1, u)) e).trans ((Function.update_eq_self ..).trans hs.2)
  · exact hs
  · exact p.elim
namespace Frame
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)
/-- The statement and the witness of the owner. -/
def ownerSt (pk : F.PK) (k : F.Key) (x : F.In) : World RG V (F.St × W) := do
  let s ← F.stmt pk x (← F.keyed.value pk k x); pure (s, ← left (F.witness s k))
theorem noDraw_value (pk k x) : NoDraw (F.keyed.value pk k x) := noDraw_left (noDraw_map _ (F.plain.2.1 ..))
theorem noDraw_owned (pk k x) : NoDraw (F.ownerSt pk k x) := noDraw_bind (F.noDraw_value ..) fun _ =>
  noDraw_bind (F.noDraw_stmt ..) fun _ => noDraw_bind (noDraw_left (F.plain.2.2.2 ..)) fun _ => trivial
theorem rel_owned (H : F.Honest Γ fun _ => True) (g) {y} (hy : y ∈ (fixed g F.keygen).support) (x) :
    rel (val g (F.ownerSt y.1 y.2 x)).1 (val g (F.ownerSt y.1 y.2 x)).2 := by
  simp only [ownerSt, stmt, val_bind, val_left, val_map]
  exact ((H g).2 _ _ trivial ((H g).1 y hy) rfl rfl).1
theorem fails_le (hv : ∀ s π, NoDraw (Γ.verify s π)) (strict : Bool) (g pk k x) : let y := val (fun c => g (.inl c)) (F.ownerSt pk k x)
    let t := fun z => g (.inl (.inr z)); mean (fixed g ((F.scheme Γ Y).fails strict pk (k, k) x ())) ind ≤
      mean (fixed t (Γ.prove y.1 y.2)) fun π => ind (π.elim (strict = true) fun π => val t (Γ.verify y.1 π) = false) := by
  simp only [Scheme.fails, Math.fixed_seq, Normal.fixed_outer, Math.fixed_left, Math.fixed_map, fixed_eq_val _ (F.noDraw_value ..),
    fixed_eq_val _ (F.noDraw_stmt ..), fixed_eq_val _ (noDraw_left (F.plain.2.2.2 ..)), PMF.pure_map, PMF.pure_bind, mean_bind,
    mean_pure, Math.fixed_pure, own, ← Core.right.eq_1, Math.fixed_right, ownerSt, val_bind]
  refine mean_mono _ fun π _ => ?_
  cases π with
  | none => simp
  | some π =>
    simp only [Option.map_some, Option.elim_some, Math.fixed_seq, Normal.fixed_outer, Math.fixed_map, fixed_eq_val _ (F.noDraw_stmt ..),
      PMF.pure_map, PMF.pure_bind, mean_pure, Math.fixed_pure, Math.fixed_right, fixed_eq_val _ (hv ..)]
    refine ind_mono fun h => Bool.eq_false_iff.2 fun e => ?_
    erw [if_pos e] at h
    simp at h
theorem correct {E : Env _ (Two RG V)} (hE : Tabled E all) (H : F.Honest Γ fun _ => True) (hv : ∀ s π, NoDraw (Γ.verify s π))
    (hA : ∀ t s w π, rel s w → some π ∈ (fixed t (Γ.prove s w)).support → val t (Γ.verify s π) = true) {δ : ℝ}
    (hδ : ∀ B, Γ.incomplete E B ≤ δ) (μ : PMF Y) : Correct (F.scheme Γ Y) (beside E (.random fun _ => μ)) δ := by
  have st : (F.scheme Γ Y).Stateless := fun pk k x a => Nizk.leaves_via (Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
    Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => by exact rfl) _
  have key (g) {n} {k : Fin n → _} (hk : k ∈ (fixed g (each n fun _ => (F.scheme Γ Y).keygen)).support) (i) :
      k i ∈ (fixed (fun c => g (.inl c)) F.keygen).support := Math.fixed_left g F.keygen ▸ mem_each g hk i
  refine ⟨fun U A => le_antisymm ?_ (Env.pr_nonneg ..), fun U due A => ?_⟩
  · refine (chance_keys _ st U _ A (fun a pk k _ => (F.scheme Γ Y).fails false pk k a.2.1 a.2.2) Prod.fst).le.trans
      (Normal.pr_le_const (Normal.tabled_beside hE _) le_rfl fun g => ?_)
    simp only [Math.fixed_seq, ← mean_ind_true, mean_bind]
    refine ENNReal.toReal_le_of_le_ofReal le_rfl (ENNReal.ofReal_zero ▸ mean_le _ fun k hk => mean_le _ fun r _ =>
      (F.fails_le Γ hv ..).trans (mean_le _ fun π hπ => (ind_neg ?_).le))
    cases π with
    | none => simp
    | some π => simp [hA _ _ _ π (F.rel_owned Γ H _ (key g hk _) _) hπ]
  · refine (chance_keys _ st U _ A (fun a pk k l => (due l (a.1, a.2.1) ∧ ·) <$> (F.scheme Γ Y).fails true pk k a.2.1 a.2.2) Prod.fst).le.trans ?_
    let X := each U.n (fun _ => (F.scheme Γ Y).keygen) >>= fun k => (fun r => ((k r.1.1).1, (k r.1.1).2, r.1.2.1)) <$>
      (A fun j => (k j).1).serve ((F.scheme Γ Y).system U).host (fun j => (k j).1, fun j => ((k j).2, (k j).2), [])
    refine le_trans ?_ (hδ (aside (fun _ => μ) X >>= fun y => F.ownerSt y.1 y.2.1 y.2.2))
    rw [Nizk.System.incomplete, LawfulMonad.bind_assoc, Normal.aside_bind, ← Normal.beside_pr]
    refine Normal.pr_mono (Normal.tabled_beside hE _) fun g => ?_
    simp only [X, Math.fixed_seq, ← mean_ind_true, mean_bind, Math.fixed_map, mean_map, Math.fixed_left, fixed_eq_val _ (F.noDraw_owned ..),
      mean_pure, own, ← Core.right.eq_1, Math.fixed_right, Math.fixed_pure]
    refine mean_mono _ fun k hk => mean_mono _ fun r _ => (mean_mono _ fun _ _ => ind_mono And.right).trans
      ((F.fails_le Γ hv ..).trans (mean_mono _ fun π _ => ?_))
    have := F.rel_owned Γ H _ (key g hk r.1.1) r.1.2.1
    cases π with
    | none => simp [this]
    | some π => simp [this, fixed_eq_val _ (hv ..)]
end Frame

/-- A potential over all digests bounds the chance that no counter is valid, for any number of calls. -/
theorem incomplete_all {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} {short} (hT : O.T.Correct short) (hO : O.Plain)
    (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {St : Type} {U : Vole.Outer R St W K} (hU : U.Honest) (hK : U.Carries) {E₀ : Env Z V}
    (A : Vole.Tabled E₀) [Fintype O.C.D] {Φ : O.C.D → E₀.σ → ℝ≥0∞} (step : ∀ h z s, mean (E₀.answer z s) (fun r => Φ h r.2) ≤ Φ h s)
    (one : ∀ h s, (∀ g, A.Ext g s → O.Stuck short g h) → 1 ≤ Φ h s) {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ h, mean E₀.start (Φ h) ≤ .ofReal c)
    (F once t) (E : Env G RG) (B) : (O.system F U once t).incomplete (beside E E₀) B ≤ card O.C.D * c := by
  let Ψ := fun s => ∑ h, Φ h s
  have sum : ∀ z s, mean (E₀.answer z s) (fun r => Ψ r.2) ≤ Ψ s := fun z s =>
    (mean_sum _ _ _).le.trans (Finset.sum_le_sum fun h _ => step h z s)
  have le : ∀ h s, Φ h s ≤ Ψ s := fun h s => Cipher.le_sum_all (fun h => Φ h s) h
  have start := (mean_sum Finset.univ E₀.start Φ).le.trans
    (Finset.sum_le_card_nsmul Finset.univ (fun h => mean E₀.start (Φ h)) _ fun h _ => hc h)
  change mean E₀.start Ψ ≤ _ at start
  clear_value Ψ
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_true]
  refine (mean_mono _ (g' := fun u => Ψ u.2) fun u _ => (Ops.incomplete_le hT hO
    (accepted _ _ _ _ _ _ hS hR hT hO) hU hK A (Φ := Φ) step one F once t E B u).trans ?_).trans ?_
  · refine le_trans (mean_mono _ fun x _ => (mean_mono _ fun r _ => le _ _).trans (mean_lawWith_le_potential sum _ _))
      (mean_lawWith_le_potential (Ψ := fun u : E.σ × E₀.σ => Ψ u.2) (fun z u => ?_) B u)
    cases z with
    | inl z => exact (mean_map _ _ _).le.trans (mean_le _ fun _ _ => le_rfl)
    | inr z => exact (mean_map _ _ _).le.trans (sum z u.2)
  · refine (Cipher.mean_beside _ _ _).le.trans (mean_le _ fun _ _ => start.trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), nsmul_eq_mul, Finset.card_univ, ENNReal.ofReal_natCast]
theorem plain_naming {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} (h : O.Plain) (n : R.St → R.St) : (naming O n).Plain :=
  ⟨⟨fun _ => h.1.1 _, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6, h.1.7, h.1.8⟩, fun _ => h.2 _, h.3, h.4⟩
/-- The premises of Frame.correct on the verifier. -/
theorem fixed_accepts {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} {short} (hT : O.T.Correct short) (hO : O.Plain)
    (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (a F once t) : let Γ := O.system F (.fixed R a) once t
    (∀ s π, NoDraw (Γ.verify s π)) ∧ ∀ g s w π, R.Holds (s, a) w → some π ∈ (fixed g (Γ.prove s w)).support → val g (Γ.verify s π) = true := by
  have v (s π) : (O.system F (.fixed R a) once t).verify s π = O.verify s π := if_pos trivial
  refine ⟨fun s π => v s π ▸ Ops.noDraw_verify hT hO .., fun g s w π h m => ?_⟩
  obtain ⟨y, hy, m⟩ := (mem_fixed_bind g).1 m
  obtain rfl : y = (w, a) := by rw [Math.fixed_sample] at hy; exact (PMF.mem_support_pure_iff ..).1 hy
  have := accepted _ _ _ _ _ _ hS hR hT hO g _ w h π m
  rw [v]; exact Normal.pure_inj ((fixed_eq_val g (Ops.noDraw_verify hT hO ..)).symm.trans this)
end Vrf.Symmetric
