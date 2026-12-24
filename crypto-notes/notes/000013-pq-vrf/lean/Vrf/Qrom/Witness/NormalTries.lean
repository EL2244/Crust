import Vrf.Qrom.Witness.NormalToy
import Vrf.Qrom.Normal
/-! # An attacker that tries values under H′ -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
variable {J Y En P V α σ : Type} {S : System Empty Nothing} (cell : En → S.Entry) (name : S.Pub → En → J)

/-- It asks for the output at e, and says yes if H′ gives that output at some value of the list. -/
def tries (Y : Type) (e : En) (l : List S.Out) : (hashed S Y cell name).Player Prop := fun k => do
  let o ← right (call (R := (hashed S Y cell name).Reply) (.output e))
  anyOf l fun v => (o = some ·) <$> left (right (call (R := fun _ => Y) (name k e, v)))
theorem tries_calls (e l k) : Law.Calls onHash (tries cell name Y e l k) l.length :=
  ⟨Nat.zero_le _, fun o => by
    have := Proof.calls_anyOf (m := onHash) (k := 1) l (f := fun v => (o = some ·) <$>
      (left (right (call (R := fun _ => Y) (name k e, v))) : Prog _ (Above cell name (Y := Y)) Y)) fun _ => ⟨le_rfl, fun _ => trivial⟩
    rw [mul_one] at this; exact this⟩
theorem tries_serve {G : Type} {RG : G → Type} (e l k) (h : (c : _) → σ → Prog G RG (Above cell name (Y := Y) c × σ)) (s : σ)
    (a : Prog G RG (Option Y)) (b : S.Out → Prog G RG Y) (ha : h (.inr (.output e)) s = (·, s) <$> a)
    (hb : ∀ v, h (.inl (.inr (name k e, v))) s = (·, s) <$> b v) :
    ((tries cell name Y e l k).serve h s >>= fun r => pure r.1) = a >>= fun o => anyOf l fun v => (o = some ·) <$> b v := by
  have any (o : Option Y) : (anyOf l fun v => (o = some ·) <$> left (right (call (R := fun _ => Y) (name k e, v)))).serve h s =
      (·, s) <$> anyOf l fun v => (o = some ·) <$> b v := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      refine (congrArg (Prog.bind · _) (hb v)).trans ((Law.map_bind ..).trans (.trans (congrArg _ (funext fun y => ?_))
        ((congrArg (_ <$> ·) (Law.map_bind ..)).trans (Law.bind_assoc ..)).symm))
      show (anyOf l _ >>= fun w => pure (o = some y ∨ w)).serve h s = _
      exact (serve_seq ..).trans ((congrArg (Prog.bind · _) ih).trans ((Law.map_bind ..).trans (.trans (by rfl) (Law.bind_assoc ..).symm)))
  refine (congrArg (fun p => Prog.bind (Prog.bind p _) _) ha).trans ((Law.bind_assoc ..).trans ((Law.map_bind ..).trans ?_))
  exact congrArg _ (funext fun o => (congrArg (Prog.bind · _) (any o)).trans ((Law.map_bind ..).trans (bind_ret _)))
theorem any_via {G G' : Type} {RG : G → Type} {RG' : G' → Type} (g : (x : G) → Prog G' RG' (RG x)) (f : V → Prog G RG Prop) (l) :
    (anyOf l f).via g = anyOf l fun v => (f v).via g := by
  induction l with
  | nil => rfl
  | cons v l ih => exact (via_bind ..).trans (congrArg _ (funext fun _ => (via_bind ..).trans (congrArg (· >>= _) ih)))

section
variable (μ : PMF Y) (t : Y → Prop) (f : V → P) (l : List V)
/-- The chance that all tries miss. -/
def miss (T : P → Option Y) : ℝ≥0∞ :=
  mean (lawWith (ro fun _ => μ) (anyOf l fun v => t <$> call (R := fun _ => Y) (f v)) T) fun r => ind (¬ r.1)
theorem miss_cons (v T) : miss μ t f (v :: l) T = mean (ro (fun _ => μ) (f v) T) fun r => ind (¬ t r.1) * miss μ t f l r.2 := by
  refine (mean_bind ..).trans (congrArg _ (funext fun r => ?_))
  show mean (lawWith _ (anyOf l _ >>= fun w => pure (t r.1 ∨ w)) r.2) _ = _
  simp only [mean_lawWith_seq, lawWith_pure, mean_pure, not_or, ind_and, mean_mul]; rfl
theorem miss_new (hf : Injective f) (hl : l.Nodup) (T) (h : ∀ v ∈ l, T (f v) = none) :
    miss μ t f l T = (mean μ fun y => ind (¬ t y)) ^ l.length := by
  induction l generalizing T with
  | nil => exact (mean_pure ..).trans (by simp)
  | cons v l ih =>
    rw [miss_cons, ro_none _ (h v (.head _)), mean_map, List.length_cons, pow_succ', ← mean_mul_const]
    refine congrArg _ (funext fun y => congrArg _ (ih hl.of_cons _ fun w m => ?_))
    simpa [hf.ne (show w ≠ v from fun q => (List.nodup_cons.1 hl).1 (q ▸ m))] using h w (.tail _ m)
theorem miss_old {w y} (m : w ∈ l) (hy : t y) (T) (h : T (f w) = some y) : miss μ t f l T = 0 := by
  induction l generalizing T with
  | nil => cases m
  | cons v l ih =>
    rw [miss_cons]
    by_cases e : f v = f w
    · rw [ro_some _ (e ▸ h), mean_pure, ind_neg (not_not.2 hy), zero_mul]
    · refine (mean_congr _ fun r hr => ?_).trans (mean_const _ 0)
      refine mul_eq_zero_of_right _ (ih ((List.mem_cons.1 m).resolve_left fun q => e (q ▸ rfl)) _ ?_)
      cases u : T (f v)
      · rw [ro_none _ u] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; simpa [Ne.symm e] using h
      · rw [ro_some _ u] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
end
variable [Fintype Y] [Nonempty Y]
theorem other (y : Y) : mean (unif Y) (fun u => ind (¬ some y = some u)) = .ofReal (1 - 1 / Fintype.card Y) := by
  have := mean_ind_add_not (unif Y) fun u => u = y
  rw [mean_ind_eq, unif_apply] at this
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  simp only [Option.some.injEq, eq_comm (a := y)]
  exact ENNReal.eq_sub_of_add_eq (by simp) ((add_comm ..).trans this)
/-- A chance in the world with H′ alone, from the chance of a miss. -/
theorem pr_miss (d : Prog Empty Nothing α) (p : α → Prog P (fun _ => Y) Prop) {F : α → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ a, mean (lawWith (ro fun _ => unif Y) (p a) fun _ => none) (fun r => ind (¬ r.1)) = F a)
    (m : mean (fixed (fun _ => ()) d) F = .ofReal c) : (world .closed P (unif Y)).Pr (left d >>= fun a => right (p a)) = 1 - c := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← Env.pr_not, ← ENNReal.toReal_ofReal hc, ← m, Env.Pr, ← mean_ind_true, Env.law_map, mean_map,
    world, Proof.mean_beside]
  refine congrArg _ (Eq.symm ((mean_pure ..).trans ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ?_))))
  erw [Proof.lawWith_left, mean_map, fixed_eq_lawWith, mean_map]
  exact congrArg _ (funext fun r => (congrArg (mean · _) (Proof.lawWith_right ..)).trans ((mean_map ..).trans (e _)))
theorem share_le : 0 ≤ 1 - 1 / (Fintype.card Y : ℝ) := sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos) (by positivity))
/-- In an ideal game whose H′ does not read the output, all tries miss with chance (1 - 1/|Y|)^h. -/
theorem ideal_tries (M : (hashed S Y cell name).Sim) (e : En) {l : List S.Out} (hl : l.Nodup) (d : Prog Empty Nothing α) (k : α → S.Pub)
    (s : α → (M.game fun _ => unif Y).σ) (first : (M.game fun _ => unif Y).first () = left (left d) >>= fun a => pure (k a, s a))
    (out : ∀ a, (M.game fun _ => unif Y).host (.inr (.output e)) (s a) = (·, s a) <$> some <$> right (right (call (R := fun _ => Y) e)))
    (hash : ∀ a v, (M.game fun _ => unif Y).host (.inl (.inr (name (k a) e, v))) (s a) =
      (·, s a) <$> left (right (call (R := fun _ => Y) (name (k a) e, v)))) :
    (world .closed _ (unif Y)).Pr ((M.game fun _ => unif Y).run (tries cell name Y e l) ()) = 1 - (1 - 1 / Fintype.card Y) ^ l.length := by
  refine .trans (congrArg _ ?_) (pr_miss (d >>= fun a => (a, ·) <$> sample (unif Y)) (fun a => anyOf l fun v => (some a.2 = some ·) <$> call (name (k a.1) e, v))
    (by have := share_le (Y := Y); positivity) (fun a => (miss_new _ _ _ l (Prod.mk_right_injective _) hl _ fun _ _ => rfl).trans (by rw [other]))
      ((mean_const ..).trans (ENNReal.ofReal_pow share_le _).symm))
  refine (congrArg (fun p => aside _ (p >>= _)) first).trans ((congrArg _ (Law.bind_assoc ..)).trans ((bind_aside ..).symm.trans ?_))
  refine .trans ?_ ((congrArg (· >>= _) (via_bind ..)).trans (Law.bind_assoc ..)).symm
  refine congrArg _ (funext fun a => (congrArg _ (tries_serve cell name e l (k a) _ (s a) _ _ (out a) (hash a))).trans ?_)
  refine congrArg (Prog.draw _) (funext fun y => ?_)
  have : (left (right (anyOf l fun v => (some y = some ·) <$> call (R := fun _ => Y) (name (k a) e, v))) :
      Prog _ (Two (Hash Nothing _ Y) (M.game fun _ => unif Y).V) _) = anyOf l fun v => (some y = some ·) <$> left (right (call (name (k a) e, v))) :=
    (congrArg left (any_via ..)).trans (any_via ..)
  show Prod.fst <$> Prog.serve (keeps _) (anyOf l _) _ = _
  exact (congrArg (fun p => Prod.fst <$> Prog.serve (keeps _) p _) this.symm).trans ((congrArg _ (serve_left ..)).trans
    ((Law.map_bind ..).trans (bind_ret _)))
/-- In the real game they miss only if the value is not among them. -/
theorem real_tries (e : En) {l : List S.Out} (hl : l.Nodup) (val : S.Pub × S.σ → S.Out)
    (out : ∀ y, S.output y.1 (cell e) y.2 = pure (some (val y))) {c : ℝ} (hc : 0 ≤ c)
    (m : mean (fixed (fun _ => ()) S.start) (fun y => ind (val y ∉ l)) = .ofReal c) :
    (hashed S Y cell name).real (world .closed _ (unif Y)) (tries cell name Y e l) = 1 - c * (1 - 1 / Fintype.card Y) ^ l.length := by
  have := share_le (Y := Y)
  refine .trans (congrArg (world .closed _ (unif Y)).Pr ?_) (pr_miss S.start (fun y => call (name y.1 e, val y) >>= fun u =>
    anyOf l fun v => (some u = some ·) <$> call (name y.1 e, v)) (F := fun y => ind (val y ∉ l) * .ofReal ((1 - 1 / Fintype.card Y) ^ l.length))
    (by positivity) (fun y => ?_) (by rw [mean_mul_const, m, ENNReal.ofReal_mul hc]))
  · refine (Law.map_bind ..).trans (congrArg _ (funext fun y => (tries_serve cell name e l y.1 _ y (some <$> right (call (name y.1 e, val y)))
      (fun v => right (call (name y.1 e, v))) (congrArg (fun p => _ <$> outer Y _ p) (out y)) fun _ => rfl).trans ?_))
    exact congrArg (Prog.ask _) (funext fun u : Y => (any_via (fun z => call (R := Hash Nothing _ Y) (.inr z))
      (fun v => (some u = some ·) <$> call (R := fun _ => Y) (name y.1 e, v)) l).symm)
  · refine (mean_bind ..).trans ((congrArg (mean · _) (ro_none _ rfl)).trans ((mean_map ..).trans (.trans (congrArg _ (funext fun u => ?_))
      (mean_const ..))))
    by_cases h : val y ∈ l
    · rw [ind_neg (not_not.2 h), zero_mul]; exact miss_old _ (some u = some ·) (name y.1 e, ·) l h rfl _ (by simp)
    · rw [ind_pos h, one_mul, ENNReal.ofReal_pow this, ← other u]
      exact miss_new _ (some u = some ·) (name y.1 e, ·) l (Prod.mk_right_injective _) hl _ fun v hv =>
        by simp [show v ≠ val y from fun q => h (q ▸ hv)]
end Vrf.Qrom.Normal.Witness
