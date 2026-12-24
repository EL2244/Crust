import Vrf.Qrom.Witness.NormalHolds
/-! # The reductions of (b), (c) and the classical case at an attacker with one call -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
/-- The attacker that tries one value, with no quantum register. -/
def once (X V : Type) [Fintype X] [Fintype V] [Nonempty V] (c : Bool) (Y : Type) (x : X) (v : V) :
    Attacker (Fin 1 → Unit) _ (Above (S := users X V 1 c) id named (Y := Y)) Prop :=
  ⟨bare, fun _ => 1, fun k => Quantum.after (tries (S := users X V 1 c) id named Y (0, x) [v] k) .ret⟩
/-- It meets the premises and gains ε (1 - 1/|Y|). The guesser and the prober win with chance ε, and the finder with the gain itself. -/
def Finds : Prop := Sized fun X V _ _ _ c => ∀ (Y : Type) [Fintype Y] [Nonempty Y] x v,
  let A := once X V c Y x v; let W := values X V 1 c; let o := (hashed (users X V 1 c) Y id named).mark; let ε : ℝ := 1 / Fintype.card V
  let L any wide := toChecks W id named (unif Y) any wide
  A.Caps o 1 0 0 1 ∧ A.Meets onHash (Law.Plain o · 1) 0 0 1 ∧ (∀ u : A.S.V, u + u = 0) ∧
  (honest W Y id named).delta (world .closed _ (unif Y)) (fun _ => unif Y) A.shadow = ε * (1 - 1 / Fintype.card Y) ∧
  (probed W false).guessing.chance .closed (foretold W) ((guesser W id named (unif Y)).run A.shadow) = ε ∧
  (probed W false).chance .closed (guesses W false) (fun k => (·.bind fun r => guess id named r.2 r.1) <$>
    aside (L false false).ν ((prober (L false false) A onHash 1).shadow k)) = ε ∧
  ∀ D n, (probed W true).chance .closed (guesses W true) (fun k => (·.bind fun r => guess id named r.2.2 r.2.1) <$>
    aside (L true false).ν ((Damp.finder (L true false) A (L true true).host o D n).shadow k)) = ε * (1 - 1 / Fintype.card Y)
/-- With 16 values and one bit of output the two bounds of (c) are 1/2 and 1/4, and that of (b) is below 1/2 (at depth 0, where `Real.log 0 = 0`). -/
def Bounds : Prop := 2 * √((0 + 1) * (0 + 1) * (1 / 16) : ℝ) = 1 / 2 ∧ √((4 * 0 + 1) * (0 + 1) * (1 / 16) : ℝ) = 1 / 4 ∧
  (2 + Real.log 0) * √(1 / 16 * (1 - 1 / 2)) < 1 / 2
def FindsClaim : Prop := Finds ∧ Bounds

section Steps
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Empty Nothing (R x × σ)}
  {last : α → σ → Prog Empty Nothing Prop} {T : Tab V} {s : σ}
variable (ν h last) in
/-- The chance of a program with private tables T under a host in the state s. -/
def go (p : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (s : σ) : ℝ≥0∞ :=
  mean (fixed (fun _ => ()) ((Prod.fst <$> p.serve (keeps ν) T).serve h s >>= fun r => last r.1 r.2)) ind
theorem go_draw {d : PMF β} {k} : go ν h last (.draw d k) T s = mean d fun b => go ν h last (k b) T s := mean_bind ..
theorem go_ask {x k} (r) {s'} (e : h x s = pure (r, s')) : go ν h last (.ask (.inl x) k) T s = go ν h last (k r) T s' :=
  congrArg (fun p => mean (fixed _ (Prog.bind (Prog.bind p _) _)) ind) e
theorem go_new {z k} (e : T z = none) : go ν h last (.ask (.inr z) k) T s = mean (ν z) fun v => go ν h last (k v) (update T z (some v)) s := by
  have : keeps (V := R) ν (.inr z) T = (fun v => (v, update T z (some v))) <$> sample (ν z) := by simp only [keeps, e]
  exact (congrArg (fun p => mean (fixed _ (Prog.bind (Prog.serve h (Prog.bind (Prog.bind p _) _) s) _)) ind) this).trans (mean_bind ..)
theorem go_old {z k v} (e : T z = some v) : go ν h last (.ask (.inr z) k) T s = go ν h last (k v) T s := by
  have : keeps (V := R) ν (.inr z) T = pure (v, T) := by simp only [keeps, e]
  exact congrArg (fun p => mean (fixed _ (Prog.bind (Prog.serve h (Prog.bind (Prog.bind p _) _) s) _)) ind) this
theorem go_end {a P} (e : last a s = pure P) : go ν h last (.ret a) T s = ind P :=
  (congrArg (fun p => mean (fixed _ p) ind) e).trans (mean_pure ..)
theorem chance_go {S : System Empty Nothing} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (win : S.Goal β) (f : α → β)
    (p : S.Pub → Prog _ (Two (Two Nothing S.Reply) V) α) : S.chance .closed win (fun k => f <$> aside ν (p k)) =
    (mean (fixed (fun _ => ()) S.start) fun y => go ν S.host (fun a => win (f a)) (p y.1) (fun _ => none) (y.1, y.2, [])).toReal := by
  rw [System.chance, Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
  refine congrArg _ ((congrArg (fun p => mean (fixed _ p) ind) (Law.map_bind ..)).trans ?_)
  refine (congrArg (mean · ind) (fixed_seq ..)).trans ((mean_bind ..).trans (congrArg _ (funext fun y => ?_)))
  exact congrArg (fun p => mean (fixed _ p) ind) ((congrArg (Prog.bind · _) (serve_map ..)).trans (Law.map_bind ..))
end Steps
variable {X V : Type} [Fintype X] [Fintype V] [Nonempty V] {c : Bool}
omit [Fintype X] [Fintype V] [Nonempty V] in
theorem real_one {W : Type} [Fintype W] [Nonempty W] (v : W) : (mean (unif W) fun u => ind (u = v)).toReal = 1 / Fintype.card W := by
  rw [mean_ind_eq]; simp
theorem owner_one : owner (S := users X V 1 c) (named (X := X)) = fun _ j => some (0, j.2) :=
  funext fun k => funext fun j => owner_name (S := users X V 1 c) named (alone k) (0, j.2)
theorem mean_all {β : Type} {d : PMF β} {F : β → ℝ≥0∞} {a} (h : ∀ b, F b = a) : mean d F = a := (congrArg _ (funext h)).trans (mean_const ..)
theorem mean_probed (x : X) (any) {n G} (i : Fin n) (F : V → ℝ≥0∞) (h : ∀ y : _ × (users X V n c).σ, G (y.1, y.2, []) = F ((y.2 i).1 x)) :
    mean (fixed (fun _ => ()) (probed (values X V n c) any).start) G = mean (unif V) F :=
  (congrArg (mean · _) (fixed_map ..)).trans ((mean_map ..).trans ((mean_congr _ fun y _ => h y).trans (mean_keys (i, x) F)))
theorem check {n} (any w : Bool) (y : _ × (users X V n c).σ) (e v) (b : Bool) (h : b ↔ (y.2 e.1).1 e.2 = v ∧ any ∧ w) :
    (probed (values X V n c) any).peek y.1 (.inr (w, e, v)) (y.2, []) = pure b :=
  congrArg Prog.ret (by rw [Bool.eq_iff_iff, h]; simpa using fun _ h => absurd h (shut _))
theorem fresh_nil {n any} (e) : System.Fresh (S := probed (values X V n c) any) [] e := ⟨shut e, fun _ h => nomatch h⟩
variable {Y : Type} [Fintype Y] [Nonempty Y] (x : X) (v : V)
theorem guesser_once : (probed (values X V 1 c) false).guessing.chance .closed (foretold _)
    ((guesser (values X V 1 c) id named (unif Y)).run (once X V c Y x v).shadow) = 1 / Fintype.card V := by
  unfold guesser toChecks guess; rewrite [owner_one]
  refine (congrArg (System.chance _ _ _) (funext fun k => (id_map _).symm)).trans ((chance_go _ _ id _).trans ?_)
  refine (congrArg _ (mean_probed x false 0 _ fun y => ?_)).trans (real_one v)
  refine (go_ask true rfl).trans ?_
  refine (go_new (by rfl)).trans (mean_all fun u => ?_)
  refine (go_ask () rfl).trans ?_
  refine (go_ask false (congrArg (_ <$> ·) (check false false y (0, x) v _ (by simp)))).trans ?_
  refine (go_new (by simp)).trans (mean_all fun u => ?_)
  refine (go_end rfl).trans (ind_congr ?_)
  exact ⟨fun h => Option.some.inj (h.resolve_right (by simp)).2, fun h => .inl ⟨⟨closedAt _ (fun _ => by simp) _, fun _ h => nomatch h⟩, congrArg _ h⟩⟩
theorem prober_once : let L := toChecks (values X V 1 c) id named (unif Y) false false
    (probed (values X V 1 c) false).chance .closed (guesses _ false) (fun k => (·.bind fun r => guess id named r.2 r.1) <$>
    aside L.ν ((prober L (once X V c Y x v) onHash 1).shadow k)) = 1 / Fintype.card V := by
  unfold toChecks guess; rewrite [owner_one]
  refine (chance_go ..).trans ((congrArg _ (mean_probed x false 0 _ fun y => ?_)).trans (real_one v))
  refine go_draw.trans (mean_all fun j => ?_)
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  refine (go_ask true rfl).trans ?_
  refine (go_new (by rfl)).trans (mean_all fun u => ?_)
  exact (go_end rfl).trans (ind_congr ⟨fun h => Option.some.inj h.2, fun h => ⟨fresh_nil _, congrArg _ h⟩⟩)
theorem finder_once (D n) : let L := toChecks (values X V 1 c) id named (unif Y) true
    (probed (values X V 1 c) true).chance .closed (guesses _ true) (fun k => (·.bind fun r => guess id named r.2.2 r.2.1) <$>
    aside (L false).ν ((Damp.finder (L false) (once X V c Y x v) (L true).host (hashed (users X V 1 c) Y id named).mark D n).shadow k)) =
      1 / Fintype.card V * (1 - 1 / Fintype.card Y) := by
  unfold toChecks guess; rewrite [owner_one]
  refine (chance_go ..).trans ((congrArg _ (mean_probed x true 0 (fun u => ind (u = v) * .ofReal (1 - 1 / Fintype.card Y)) fun y => ?_)).trans
    (by rw [mean_mul_const, ENNReal.toReal_mul, real_one, ENNReal.toReal_ofReal share_le]))
  refine go_draw.trans (mean_all fun j => ?_)
  refine (go_ask true rfl).trans ?_
  refine (go_new (by rfl)).trans (mean_all fun u => ?_)
  refine (go_ask false (congrArg (_ <$> ·) (check true false y (0, x) v _ (by simp)))).trans ?_
  refine (go_new (by simp)).trans ?_
  by_cases e : (y.2 0).1 x = v
  · refine .trans ?_ ((congrArg (· * _) (ind_pos e)).trans ((one_mul _).trans (other u).symm)).symm
    refine congrArg _ (funext fun u' => ?_)
    refine (go_ask true (congrArg (_ <$> ·) (check true true y (0, x) v _ (by simp [e])))).trans ?_
    refine (go_old (v := u) (by simp)).trans ?_
    by_cases q : u' = u
    · refine (congrArg (fun t => go _ _ _ (Tree.shadow t _) _ _) (if_pos q)).trans ?_
      exact (go_end rfl).trans (ind_congr (by simp [q]))
    · refine (congrArg (fun t => go _ _ _ (Tree.shadow t _) _ _) (if_neg q)).trans ?_
      exact (go_end rfl).trans (ind_congr (iff_of_true ⟨fresh_nil _, congrArg _ e⟩ fun h => q (Option.some.inj h).symm))
  · refine .trans ?_ ((congrArg (· * _) (ind_neg e)).trans (zero_mul _)).symm
    refine mean_all fun u' => ?_
    refine (go_ask false (congrArg (_ <$> ·) (check true true y (0, x) v _ (by simp [e])))).trans ?_
    refine (go_old (v := u') (by simp)).trans ?_
    refine (congrArg (fun t => go _ _ _ (Tree.shadow t _) _ _) (if_pos (c := u' = u') rfl)).trans ?_
    exact (go_end rfl).trans ind_false
theorem finds : Finds := fun X V _ _ _ c Y _ _ x v => by
  have meets (m : _ → Bool) (h : m (.inr (.output (0, x))) = false) :
      (once X V c Y x v).Meets m (Law.Plain (hashed (users X V 1 c) Y id named).mark · 1) 0 0 1 :=
    ⟨mass_bare, fun _ => ⟨by rw [h]; exact zero_le_one, fun _ => ⟨by rw [h]; exact Bool.toNat_le _, fun _ => trivial⟩⟩⟩
  exact ⟨meets _ rfl, meets _ rfl, fun _ => rfl, ((gains X V c Y x [v] (by simp)).2.2).trans (by simp), guesser_once x v, prober_once x v,
    finder_once x v⟩
theorem bounds : Bounds := by
  have q (a b : ℝ) (hb : 0 ≤ b) (e : a = b * b) : √a = b := by rw [e, Real.sqrt_mul_self hb]
  refine ⟨by rw [q _ (1 / 4)] <;> norm_num, by rw [q _ (1 / 4)] <;> norm_num, ?_⟩
  have : √(1 / 16 * (1 - 1 / 2) : ℝ) < 1 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [Real.log_zero]; linarith
theorem findsClaim : FindsClaim := ⟨finds, bounds⟩
end Vrf.Qrom.Normal.Witness
