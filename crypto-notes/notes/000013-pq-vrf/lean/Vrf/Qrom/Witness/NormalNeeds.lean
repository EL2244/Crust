import Vrf.Qrom.Witness.NormalPins
/-! # Broken cases: values that are known, and keys that are equal -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
section
variable (X V : Type) [Fintype X] [Fintype V] [Nonempty V] (n : ℕ) (c : Bool) (v₀ : V)
/-- The scheme whose value is always v₀, with the simulator of the small scheme. -/
@[reducible] def flat : Scheme Empty Nothing :=
  { toy X V with eval := fun _ _ _ => pure (some v₀), prove := fun _ k _ _ => pure ((some v₀, ()), k) }
abbrev flatUsers := (flat X V v₀).system ((flat X V v₀).lasting n c)
abbrev flatValues := scheme.valued (flat X V v₀) ((flat X V v₀).lasting n c) fun _ _ _ => trivial
def flatSim : (flatUsers X V n c v₀).Sim := { sim X V n c with keeps := fun a t => by have := (sim X V n c).keeps a t; cases a <;> exact this }
variable {X V c}
/-- Of two users with one key, the one that H′ does not serve in the ideal game. -/
def spare (k : Fin 2 → Unit) (x : X) : Fin 2 := if owner (S := users X V 2 c) named k ((), x) = some (0, x) then 1 else 0
/-- It has that user prove its value, and tests the output there. -/
def twin (Y : Type) (x : X) : (hashed (users X V 2 c) Y id named).Player Prop := fun k => do
  let i := spare (V := V) (c := c) k x
  let r ← req (T := hashed (users X V 2 c) Y id named) (.act (.prove i x ()))
  tries (S := users X V 2 c) id named Y (i, x) [r.1.getD (Classical.arbitrary V)] k
end
/-- A known value is guessed, also in time, and one call of H′ gains 1 - 1/|Y| against the honest simulator with no clash. -/
def Known : Prop := Sized fun X V _ _ _ c => ∀ v₀ x any (Y : Type) [Fintype Y] [Nonempty Y], let W := flatValues X V 1 c v₀
  (probed W any).chance .closed (guesses W any) (fun _ => pure (some ((0, x), v₀))) = 1 ∧
  (probed W false).guessing.chance .closed (foretold W) (fun _ => req (T := (probed W false).guessing) (.act (.inr ((0, x), v₀)))) = 1 ∧
  W.Short 0 ∧ clashes (S := flatUsers X V 1 c v₀) (named (X := X)) .closed = 0 ∧
  (honest W Y id named).delta (world .closed _ (unif Y)) (fun _ => unif Y) (tries id named Y (0, x) [v₀]) = 1 - 1 / Fintype.card Y
/-- The term Adv_prf of (a) is needed. Values are told from draws with advantage 1 - 1/|V|, and one call of H′ gains 1 - 1/|Y| however
small ε = 1/|V| is. -/
def NeedsValues : Prop := Sized fun X V _ _ _ c => ∀ v₀ x (Y : Type) [Fintype Y] [Nonempty Y], let M := flatSim X V 1 c v₀
  M.Still (fun _ => unif V) 0 ∧ clash (named (X := X)) M .closed (fun _ => unif V) = 0 ∧
  M.delta .closed (fun _ => unif V) (fun _ => (· = some v₀) <$> req (T := flatUsers X V 1 c v₀) (.output (0, x))) = 1 - 1 / Fintype.card V ∧
  (simulator id named M fun _ => unif V).delta (world .closed _ (unif Y)) (fun _ => unif Y) (tries id named Y (0, x) [v₀]) =
    1 - 1 / Fintype.card Y
/-- The term for clashes is needed. With two equal keys it is 1, and one call of H′ gains 1 - 1/|Y| against both simulators. -/
def NeedsClash : Prop := Sized fun X V _ _ _ c => ∀ (x : X) (Y : Type) [Fintype Y] [Nonempty Y],
  clash (named (X := X)) (sim X V 2 c) .closed (fun _ => unif V) = 1 ∧ clashes (S := users X V 2 c) (named (X := X)) .closed = 1 ∧
  (∀ k, Counted Sum.isLeft onHash 0 0 0 1 (twin (V := V) (c := c) Y x k)) ∧
  (simulator id named (sim X V 2 c) fun _ => unif V).delta (world .closed _ (unif Y)) (fun _ => unif Y) (twin Y x) = 1 - 1 / Fintype.card Y ∧
  (honest (values X V 2 c) Y id named).delta (world .closed _ (unif Y)) (fun _ => unif Y) (twin Y x) = 1 - 1 / Fintype.card Y
def NeedsClaim : Prop := Known ∧ NeedsValues ∧ NeedsClash

theorem one_of {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} (h : Leaves id p) : E.Pr p = 1 := by
  have := E.pr_not p
  rw [zero_of E (p := Not <$> p) (Hop.leaves_bind h fun _ u => not_not.2 u)] at this; linarith
theorem gap_eq {a b c : ℝ} (ha : a = 1) (hb : b = 1 - c) (hc : 0 ≤ c) : |a - b| = c := by
  rw [ha, hb, sub_sub_cancel, abs_of_nonneg hc]
section
variable {X V Y : Type} [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] {c : Bool} (v₀ : V) (x : X)
theorem flat_shut {n} (e) : ¬ System.Opened (S := flatUsers X V n c v₀) [] e := closedAt _ (fun _ => by simp) e
theorem flat_real : (hashed (flatUsers X V 1 c v₀) Y id named).real (world .closed _ (unif Y)) (tries id named Y (0, x) [v₀]) = 1 :=
  (real_tries (S := flatUsers X V 1 c v₀) id named (0, x) (by simp) (fun _ => v₀) (fun _ => rfl) le_rfl
    (mean_all fun _ => by simp)).trans (by simp)
theorem spare_shut (k) (e) (h : owner (S := users X V 2 c) named k (named k (spare (V := V) (c := c) k x, x)) = some e) :
    ¬ System.Opened (S := users X V 2 c) [(.prove (spare (V := V) (c := c) k x) x (), true)] e := by
  rintro ⟨l, s, o⟩
  rcases List.suffix_cons_iff.1 s with rfl | s
  · have : e = (spare (V := V) (c := c) k x, x) := by simpa [List.suffix_cons_iff, Prod.ext_iff] using o
    subst this
    change owner (S := users X V 2 c) named k ((), x) = _ at h
    unfold spare at h; split_ifs at h with u
    · simp [u] at h
    · exact u h
  · exact shut _ ⟨l, s, o⟩
theorem twin_real : (hashed (users X V 2 c) Y id named).real (world .closed _ (unif Y)) (twin Y x) = 1 := by
  let i (k) := spare (V := V) (c := c) k x
  refine .trans (congrArg (world .closed _ (unif Y)).Pr ((Law.map_bind ..).trans (congrArg _ (funext fun y => ?_))))
    ((pr_miss (users X V 2 c).start (fun y => call (((), x), (update y.2 (i y.1) ((y.2 (i y.1)).1, (y.2 (i y.1)).2) (i y.1)).1 x) >>= fun u =>
      anyOf [(y.2 (i y.1)).2 x] fun v => (some u = some ·) <$> call (((), x), v)) le_rfl (fun _ => rfl) ?_).trans (sub_zero _))
  · rfl
  · refine (congrArg (mean · _) (start_keys ..)).trans ((mean_map ..).trans (mean_all fun g => (mean_bind ..).trans ?_))
    refine (congrArg (mean · _) (ro_none _ rfl)).trans ((mean_map ..).trans (mean_all fun u => ?_))
    exact (miss_old _ (some u = some ·) (((), x), ·) _ List.mem_cons_self rfl _ (by simp [keys])).trans ENNReal.ofReal_zero.symm
theorem ideal_go {P Z : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (p : Prog _ (Two (Hash Nothing P Y) W) Prop) :
    (world .closed P (unif Y)).Pr (aside ν p) = (go ν (keeps fun _ => unif Y) (fun a _ => pure a) p (fun _ => none) fun _ => none).toReal := by
  rw [world_pr, Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]; rfl
theorem last_call {P Z : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (z : P) (y : Y) (T) :
    go ν (keeps (V := Nothing) fun _ => unif Y) (fun a _ => pure a) (.ask (.inl (.inr z)) fun u => .ret (some y = some u ∨ False)) T (fun _ => none) =
      (Fintype.card Y : ℝ≥0∞)⁻¹ :=
  (mean_bind ..).trans ((congrArg _ (funext fun u => (mean_pure ..).trans (ind_congr (by simp [eq_comm])))).trans
    ((mean_ind_eq _ y).trans (unif_apply _)))
end
theorem honest_act {Q J Y En : Type} {R : Q → Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J) (μ a k s m l) {r}
    (e : S.act k a s = pure r) : ((honest W Y cell name).game μ).host (.inr (.act a)) ((k, s, m), l) =
      pure (r.1, (k, r.2, update m a (some r.1)), (a, S.done a r.1) :: l) := by
  refine (congrArg (fun p => Prog.bind (Prog.via _ (_ <$> left (left (left p)))) _) e).trans ?_
  show Prog.bind (Prog.via _ (Option.elim (update m a (some r.1) a) _ _)) _ = _
  rw [update_self]; rfl
theorem known : Known := fun X V _ _ _ c v₀ x any Y _ _ => by
  refine ⟨(chance_pure fun _ => rfl).trans ((congrArg _ (mean_all fun _ => ind_pos ⟨⟨flat_shut _ _, fun _ h => nomatch h⟩, rfl⟩)).trans rfl),
    (chance_pure fun _ => rfl).trans ((congrArg _ (mean_all fun _ => ind_pos (.inl ⟨⟨closedAt _ (fun _ => by simp) _, fun _ h => nomatch h⟩, rfl⟩))).trans rfl),
    ⟨fun _ _ _ => trivial, fun _ p => p.elim⟩, zero_of _ (Hop.leaves_map _ fun _ => not_not.2 (alone _)),
    gap_eq (flat_real v₀ x) ((ideal_tries _ _ _ _ (by simp) (flatUsers X V 1 c v₀).start (·.1) (fun y => ((y.1, y.2, fun _ => none), []))
      rfl (fun _ => rfl) fun _ v => ?_).trans (by simp)) share_le⟩
  exact congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (matched_shut _ _ _ _ _ fun e _ => flat_shut _ e)))
theorem needsValues : NeedsValues := fun X V _ _ _ c v₀ x Y _ _ => by
  refine ⟨by rintro (⟨⟨⟩⟩ | _ | _ | ⟨⟨⟩⟩) _ ⟨⟩, zero_of _ (not_not.2 (alone _)),
    gap_eq (one_of _ (lv_assoc (lv_all fun _ => rfl))) ?_ share_le,
    gap_eq (flat_real v₀ x) ((ideal_tries _ _ _ _ (by simp) (pure ()) (fun _ _ => ()) (fun _ => ((fun _ => (), (), []), []))
      rfl (fun _ => rfl) fun _ v => ?_).trans (by simp)) share_le⟩
  · rw [sub_sub_cancel, ← real_one v₀, Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    exact congrArg _ ((mean_bind ..).trans (congrArg _ (funext fun u => (mean_pure ..).trans (ind_congr Option.some_inj))))
  · exact congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (matched_shut _ _ _ _ _ fun e _ => flat_shut _ e)))
theorem needsClash : NeedsClash := fun X V _ _ _ c x Y _ _ => by
  have two (k : Fin 2 → Unit) : ¬ Injective (named (X := X) k) := fun h => by simpa using @h (0, x) (1, x) rfl
  have fin : ((Fintype.card Y : ℝ≥0∞)⁻¹).toReal = 1 - (1 - 1 / Fintype.card Y) := by simp
  refine ⟨one_of _ (two _), one_of _ (Hop.leaves_map _ fun _ => two _), fun k => .classical ⟨Nat.zero_le _, fun _ => tries_calls ..⟩,
    gap_eq (twin_real x) ((ideal_go ..).trans (.trans (congrArg _ ?_) fin)) share_le,
    gap_eq (twin_real x) ((ideal_go ..).trans (.trans (congrArg _ ?_) fin)) share_le⟩
  · let i := spare (V := V) (c := c) (fun _ => ()) x
    refine (congrArg (fun p => go _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.via _ (Prog.bind (Prog.via _ (Prog.via _ p)) _)) _) _) _) _ _)
      (under_answer X V 2 c (fun y => call (R := Two Nothing (Two Nothing fun _ : Fin 2 × X => V)) (.inr (.inr y))) (.prove i x ()) [] _ true
        fun _ h => if_pos h)).trans ?_
    refine (go_new (by rfl)).trans (mean_all fun v => ?_)
    refine (congrArg (go _ _ _ · _ _) (tries_serve (S := users X V 2 c) id named (spare (V := V) (c := c) (fun _ => ()) x, x) [v] _ _ _
      (some <$> right (right (call (R := fun _ => Y) (spare (V := V) (c := c) (fun _ => ()) x, x)))) (fun v => left (right (call (R := fun _ => Y) (((), x), v))))
      rfl fun v => ?_)).trans ?_
    · exact congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (matched_shut _ _ _ _ _ (spare_shut x _))))
    exact (go_new (Proof.up_ne Sum.inr_ne_inl)).trans (mean_all fun y => last_call ..)
  · refine go_draw.trans (mean_all fun k₀ => go_draw.trans (mean_all fun k₁ => ?_))
    refine (congrArg (fun p => go _ _ _ (Prog.bind (Prog.bind p _) _) _ _) (honest_act _ _ _ _ _ _ _ _ _ rfl)).trans ?_
    refine (congrArg (go _ _ _ · _ _) (tries_serve (S := users X V 2 c) id named (spare (V := V) (c := c) _ x, x) [_] _ _ _
      (some <$> right (right (call (R := fun _ => Y) (spare (V := V) (c := c) _ x, x)))) (fun v => left (right (call (R := fun _ => Y) (((), x), v))))
      rfl fun v => ?_)).trans ?_
    · exact congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (matched_shut _ _ _ _ _ (spare_shut x _))))
    exact (go_new (by rfl)).trans (mean_all fun y => last_call ..)
theorem needsClaim : NeedsClaim := ⟨known, needsValues, needsClash⟩
end Vrf.Qrom.Normal.Witness
