import VrfRefine.AsconRing.Statement.AesBounds
import VrfRefine.AsconRing.Proof.AesFits
import VrfRefine.AsconRing.Proof.AesMeans
import Vrf.Ring.Quantum.MainAnyKey
import Vrf.Ring.Quantum.MainHonest
/-! # The model's bounds pass to the crate -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Function Vrf.Ring Vrf.Ring.Code Vrf.Ring.Scheme Vrf.Core Vrf.Qrom Common MeasureTheory
open Vrf.Ring.QHonest (own_of reads_call calls_serve)
section
variable {Q I J C C' α β : Type} {R : Q → Type} {RC : C → Type} {RC' : C' → Type}
/-- Code that hands oracle calls on and makes one request at most for each keeps the budget. -/
theorem budget_run [Nonempty β] [∀ x, Nonempty (R x)] (c : Quantum.Code I (Two R RC) α J (Two R RC') β) (hC : ∀ x, Nonempty (RC x))
    (h₀ : ∀ j, ∃ y, c.first j = pure y) (h₁ : ∀ x s, c.host (.inl x) s = (·, s) <$> call (R := Two R RC') (.inl x))
    (h₂ : ∀ (o : Q ⊕ C' → Bool) k, (∀ m, (o (.inr m)).toNat ≤ k) → ∀ m s, Law.Calls o (c.host (.inr m) s) k)
    (h₃ : ∀ a s, ∃ b, c.last a s = pure b) {A : I → Prog _ (Two R RC) α} {q d h n}
    (p : Played Sum.isLeft Sum.isLeft 1 q d h A ∧ Common.Sends Sum.isLeft A n) :
    Played Sum.isLeft Sum.isLeft 1 q d h (c.run A) ∧ Common.Sends Sum.isLeft (c.run A) n := by
  have : ∀ x, Nonempty (Two R RC x) := fun x => by cases x <;> infer_instance
  have l (o) (a s) : Law.Calls o (c.last a s) 0 := let ⟨_, e⟩ := h₃ a s; e ▸ trivial
  refine ⟨?_, fun j => ?_⟩
  · have := around _ _ _ _ α β _ _ A c _ _ Sum.isLeft Sum.isLeft 1 q d h 1 0 (0 * 0) 0 p.1
      (by
        rintro (x | x) s hx
        · exact ⟨_, reads_call rfl le_rfl, h₁ x s⟩
        · exact nomatch hx)
      (fun j => by
        obtain ⟨y, e⟩ := h₀ j
        rw [e]
        refine own_of (m := fun _ => false) ?_ (calls_none _) _
        rintro (x | x) s hx
        exacts [(hx rfl).elim, h₂ _ 0 (fun _ => le_rfl) x s]) (l _)
    simpa using this
  · obtain ⟨y, e⟩ := h₀ j
    rw [Quantum.Code.run, e, pure_bind]
    refine Hop.calls_le (calls_serve (c := 1) (fun x s => ?_) (p.2 _) _) (fun r => l _ _ _) (by omega)
    rcases x with x | x
    · rw [h₁]; exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
    · exact h₂ _ 1 (fun _ => le_rfl) x s
theorem counted_map {a o : Q → Bool} {j q d h} {p : Prog Q R α} (f : α → β) (c : Vrf.Qrom.Counted a o j q d h p) : Vrf.Qrom.Counted a o j q d h (f <$> p) :=
  ((closed _ _ _ p a o).2 _ _ _ _ c).2.2.1 β (fun x => pure (f x)) 0 fun _ => trivial
theorem fixed_list (g : (x : Q) → R x) {f : α → Prog Q R β} (v : α → β) (l : List α) (h : ∀ a, fixed g (f a) = .pure (v a)) :
    fixed g (forEach l f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [forEach_cons, Vrf.Math.fixed_seq, h, ih, PMF.pure_bind, Vrf.Math.fixed_pure, List.map_cons]
end
variable {Z Ω : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {ρ : (z : design.Z) → Prog Z R (design.RZ z)}
instance (y) : Nonempty (Reach ρ y) := by rcases y with ((_ | e) | _) | _ <;> infer_instance
instance {U} (m) : Nonempty ((spelt ρ).Reply U m) := by
  rcases m with _ | (_ | _) | p
  exacts [⟨none⟩, ⟨none⟩, ⟨none⟩, p.elim]
variable {U q d h n : ℕ} {α β : Type}
theorem meets_relay (f : α → β) {A : (spelt ρ).Player (Reach ρ) U α} (p : Meets A q d h n) :
    (ringsOn ρ).Within (((spelt ρ).relay U false f).run A) q d h n :=
  have : ∀ x, Nonempty (Two (Reach ρ) ((spelt ρ).Reply U) x) := fun x => by cases x <;> infer_instance
  have : Nonempty β := (QHonest.nonempty_of (A fun _ => Classical.arbitrary _)).map f
  budget_run _ inferInstance (fun _ => ⟨_, rfl⟩) (fun _ _ => rfl) (fun _ _ e m _ => Law.calls_map.2
    (Wire.pass_calls (w := spelt ρ) (k := 0) (fun _ _ _ _ => trivial) e m).law) (fun _ _ => ⟨_, rfl⟩) p
theorem meets_side (c : (spelt ρ).Code) (b) {A : _ → Prog _ ((c.ring (Reach ρ)).Sides U) Prop} (p : Meets A q d h n) :
    Meets (((c.ring (Reach ρ)).side U b).run A) q d h n := by
  have : ∀ x, Nonempty (Two ((c.ring (Reach ρ)).system U false).Reply (fun _ : (c.ring (Reach ρ)).Either U => Option (Option (Slice U8) × Unit)) x) := by
    rintro ((_ | (_ | _) | p) | _)
    exacts [⟨none⟩, ⟨none⟩, ⟨none⟩, p.elim, ⟨none⟩]
  refine budget_run _ this (fun _ => ⟨_, rfl⟩) (fun _ _ => rfl) (fun o k e m s => Prog.Calls.law ?_) (fun _ _ => ⟨_, rfl⟩) p
  rcases m with (_ | (_ | _) | p) | ⟨i, l, x, m, a⟩
  exacts [⟨e _, fun _ => trivial⟩, ⟨e _, fun _ => trivial⟩, ⟨e _, fun _ => trivial⟩, p.elim, .ite ⟨e _, fun _ => trivial⟩ trivial]
theorem meets_answers (c : (spelt ρ).Code) (b) {A : ((c.ring (Reach ρ)).system U false).Tester} (p : Meets A q d h n) :
    Meets ((((c.ring (Reach ρ)).system U false).answers (fun _ => unif Out) b).run A) q d h n := by
  have : ∀ x, Nonempty (Two ((c.ring (Reach ρ)).system U false).Reply (fun _ : Fin U × Slice U8 => Option Out) x) := by
    rintro ((_ | (_ | _) | p) | _)
    exacts [⟨none⟩, ⟨none⟩, ⟨none⟩, p.elim, ⟨none⟩]
  refine budget_run _ this (fun _ => ⟨_, rfl⟩) (fun _ _ => rfl) (fun o k e m s => Prog.Calls.law ?_) (fun _ _ => ⟨_, rfl⟩) p
  rcases m with m | m
  · exact ⟨e _, fun _ => trivial⟩
  · refine Prog.Calls.bind (b := 0) ((Prog.Calls.call _).mono (e _)) fun y => .ite trivial (.map ?_)
    cases s.2.2 m
    exacts [fun _ => trivial, trivial]
variable (hρ : ∀ z, NoDraw (ρ z))
include hρ
theorem steered_eq {t X u} (hX : Computes X u (tablesOf ρ t)) {N B} (κ : PMF B) (Φ : QGoal In Block Out N B)
    (A : Talks (Reach ρ) Block N B (List (spelt ρ).Claim)) :
    steered (crateCode ρ X u) t κ Φ A =
      (Env.fixed t).Pr ((fun r => Φ r.2 r.1) <$> ((ringsOn ρ).judged (show Prog _ _ _ from List.map (spelt ρ).claim <$> A)).run κ) := by
  rw [tablesOf_eq] at hX
  have o (l : List (spelt ρ).Claim) : fixed t ((ringsOn ρ).outputs (l.map (spelt ρ).claim)) = .pure (l.filterMap fun d =>
      ((crateCode ρ X u).verify d.1 d.2.1 d.2.2.1 d.2.2.2).map (⟨d.1.map strings.pk, input d.2.1, ·⟩)) := by
    rw [Listed.outputs, Vrf.Math.fixed_map, fixed_list t _ _ fun d => (Vrf.Math.fixed_map ..).trans
      ((congrArg _ (Wire.fixed_check (spelt_exact hρ) d)).trans (PMF.pure_map ..)), PMF.pure_map, List.map_map, List.filterMap_map]
    refine congrArg (fun f => PMF.pure (List.filterMap f l)) (funext fun d => ?_)
    exact congrArg (Option.map _) (spelt_verify hX ..).symm
  have v {γ} (p : Prog _ (Reach ρ) γ) (s : Said Block N B) : (up p : Talks _ Block N B γ).serve (coining κ) s = (·, s) <$> p := by
    rw [up, serve_via]
    exact (congrArg (p.serve · s) (by funext x s; exact serve_call _ _ s)).trans ((serve_still call p s).trans (by rw [via_self]))
  rw [steered, Listed.judged, Talks.run, Talks.run, serve_seq, serve_map]
  simp only [Vrf.Math.fixed_pr, Vrf.Math.fixed_map, Vrf.Math.fixed_seq, v, o, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
  rfl
variable [MeasurableSpace Ω] {μ : Measure Ω} {t : Ω → (y : _) → Reach ρ y} {E₀ : Env Z R} {u} {F : Ω → ascon_ring_vrf.Ext}
  (mix : Mixes μ t ((routed ρ).upon E₀ Out)) (hF : Drawn ρ u t F)
include mix hF
theorem drawn_means : (spelt ρ).Means μ t ((routed ρ).upon E₀ Out) fun o => crateCode ρ (F o) u :=
  Wire.means mix fun o => Wire.carries (spelt_exact hρ) (spelt_fits hρ (hF o))
theorem owned_of (tb : Quantum.Tabled E₀ all) {ε} (H : (ringsOn ρ).Owned E₀ 1024 ε) : Owned μ t E₀ (fun o => crateCode ρ (F o) u) ε := by
  have ex := spelt_exact hρ
  have m := drawn_means hρ mix hF
  refine fun q d h n => ⟨fun A s k => ?_, fun D p A hD k => ?_, fun N B κ A p s k => ?_⟩
  · have := (H Out q d h n).1 ((spelt ρ).claims A)
      (Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_mono s fun _ e => (List.length_map _).trans_le e)) (counted_map _ k)
    exact ⟨this.1, fun plain => (m.1 _ A).trans (this.2.1 plain), (m.2.1 A).trans this.2.2⟩
  · let D' (x : In) : Set Out := {y | ∃ x', input x' = x ∧ y ∈ D x'}
    have j : D' ∘ (spelt ρ).inp = D := funext fun x => Set.ext fun y => ⟨fun ⟨_, a, b⟩ => ex.inp a ▸ b, fun b => ⟨x, rfl, b⟩⟩
    have h0 : 0 ≤ p := ENNReal.toReal_nonneg.trans (hD empty)
    refine j ▸ (m.2.2.1 D' A).trans (qHits _ _ _ _ _ _ _ (ringsOn ρ) E₀ D' p _ q d h tb h0 (fun x => ?_) (counted_map _ k))
    by_cases e : ∃ x', input x' = x
    · obtain ⟨x', rfl⟩ := e; exact (congrArg (mass _) (congrFun j x')).trans_le (hD x')
    · rw [show D' x = ∅ from Set.eq_empty_of_forall_notMem fun y ⟨x', a, _⟩ => e ⟨x', a⟩, mass]; simpa using h0
  · have := (H Out q d h n).2 N B κ (show Prog _ _ _ from List.map (spelt ρ).claim <$> A) p
      (Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_mono s fun _ e => (List.length_map _).trans_le e)) (counted_map _ k)
    have o : (Fintype.card Out : ℝ) = 2 ^ 256 := by rw [card_out]; norm_num
    simp only [o, add_assoc] at this ⊢
    exact ⟨this.1, fun j x D a b => (mix.capped fun o => (steered_eq hρ (hF o) κ (qhitsAll x D) A).le).trans (this.2.1 j x D a b),
      fun a b f D η x y => (mix.capped fun o => (steered_eq hρ (hF o) κ (qsteers a b f D) A).le).trans (this.2.2 a b f D η x y)⟩
theorem kept_of {T z s v} (H : (ringsOn ρ).Kept T E₀ z s v) : Kept μ t E₀ (fun o => crateCode ρ (F o) u) T z s v := fun U q d h n c₀ => by
  have ex := spelt_exact hρ
  have m := drawn_means hρ mix hF
  intro w L C C₀ S told sim hid Lands
  have k := H Out U q d h n card_out
  let id' (A : w.Player (Reach ρ) U Prop) := ((routed ρ).upon E₀ Out).Pr ((sim.game (unif Out)).run A ())
  have one (A : w.Player (Reach ρ) U Prop) (p : Meets A q d h n) : Lands A ∧ ∃ p, Averages μ (fun o => (S o).real (.fixed (t o)) A) p ∧
      |p - id' A| ≤ hid A :=
    ⟨(k.2.1 _ (meets_relay id p)).1, _, (m.2.2.2 U false).2.2.2 A,
      (congrArg (fun r => |_ - Env.Pr _ r|) (Wire.ideal_run ex _ c₀ _ A)).trans_le (k.2.1 _ (meets_relay id p)).2⟩
  have two {A A' : w.Player (Reach ρ) U Prop} {f : Ω → ℝ} (p : Meets A q d h n) (p' : Meets A' q d h n) (j : id' A = id' A')
      (e : ∀ o, f o = (S o).real (.fixed (t o)) A - (S o).real (.fixed (t o)) A') : ∃ p, Averages μ f p ∧ |p| ≤ hid A + hid A' := by
    obtain ⟨-, a, a₁, a₂⟩ := one A p
    obtain ⟨-, b, b₁, b₂⟩ := one A' p'
    refine ⟨a - b, ⟨funext e ▸ a₁.1.sub b₁.1, by rw [funext e, integral_sub a₁.1 b₁.1, a₁.2, b₁.2]⟩,
      (abs_sub_le _ (id' A) _).trans (add_le_add a₂ ?_)⟩
    rw [j, abs_sub_comm]; exact b₂
  refine ⟨k.1, one, fun A p => ⟨fun b => (one _ (meets_side c₀ b p)).1, two (meets_side c₀ true p) (meets_side c₀ false p) ?_ fun o =>
      Wire.anonymous_eq c₀ (crateCode ρ (F o) u) _ A⟩, fun A p => ⟨fun b => (one _ (meets_answers c₀ b p)).1,
      two (meets_answers c₀ true p) (meets_answers c₀ false p) ?_ fun o => Wire.pseudorandom_eq c₀ (crateCode ρ (F o) u) (unif Out) _ A⟩,
    fun A p => have := k.2.2.1 _ (meets_relay w.claim p); ⟨this.1, ((m.2.2.2 U false).2.1 A).trans this.2⟩,
    fun A p => have := k.2.2.2 _ (meets_relay w.frame p); ⟨this.1, ((m.2.2.2 U false).2.2.1 A).trans this.2⟩⟩
  · simpa only [via_lift] using Wire.side_ideal c₀ (L.told T Out U) (unif Out) ((routed ρ).upon E₀ Out) call A
  · simpa only [via_lift] using Wire.answers_ideal c₀ (unif Out) (L.told T Out U) (0 : Out) ((routed ρ).upon E₀ Out) call A
theorem correct_of {η} (H : (ringsOn ρ).Correct E₀ 1024 η) : Correct μ t (fun o => crateCode ρ (F o) u) η := fun U A l => by
  refine (((drawn_means hρ mix hF).2.2.2 U false).1 A).trans (H Out U _ fun pk => ?_)
  rw [Wire.relay_run]
  exact Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_via (Vrf.Nizk.leaves_mono (l _) fun _ e => (List.length_map _).trans e) _)
omit hρ mix hF in
theorem transfers : Transfers := fun _ _ _ _ _ _ _ _ _ _ _ _ hρ tb mix hF =>
  ⟨fun _ => owned_of hρ mix hF tb, fun _ _ _ _ => kept_of hρ mix hF, fun _ => correct_of hρ mix hF⟩
end VrfRefine.AsconRing
