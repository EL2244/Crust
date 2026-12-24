import Vrf.Math.Rounds.Proof.Chain
/-! # Witnesses and controls for games and lucky answers

Answers are numbers below 32. -/
noncomputable section
namespace Vrf.Rounds.Wit
open Classical Common Nizk Function
open scoped ENNReal
abbrev Val {Z : Type} : Z → Type := fun _ => Fin 32
def ν {Z : Type} : (z : Z) → PMF (Val z) := fun _ => unif _
/-- The chance of the mark after these calls. -/
def marked {Z D : Type} (Γ : Game (Val (Z := Z)) D) (l : List Z) : ℝ :=
  chance (Γ.run ν Env.closed (own (l.foldr (fun z p => call z >>= fun _ => p) (pure ())))) (·.2.2)
def loose {Z : Type} : Links (Val (Z := Z)) Unit := ⟨fun _ _ => none, fun _ => ∅⟩
/-- The answer at true is lucky if it equals the one at false, which is revealed before. -/
def echo : Luck (Val (Z := Bool)) Unit := ⟨loose, fun z => if z then [false] else [], fun T z v => z ∧ T false = some v⟩
/-- Two hashes of one input: both must be zero, and a call of either reveals both. -/
def twin : Game (Val (Z := Bool)) Unit := ⟨loose, fun _ => [false, true], fun T => T false = some 0 ∧ T true = some 0⟩
/-- The premises hold, and one call meets the bound exactly. -/
def Met : Prop := (echo.Ok ν (1 / 32) 0 0 ∧ marked echo.game [true] = bound (1 / 32) 0 0 1 1) ∧
  twin.Ok ν (1 / 1024) 0 0 0 ∧ marked twin [true] = bound (1 / 1024) 0 0 0 1
/-- Every answer is lucky. -/
def sure : Luck (Val (Z := Unit)) Unit := ⟨loose, fun _ => [], fun _ _ _ => True⟩
/-- An answer is lucky once it stands in the table. -/
def fickle : Luck (Val (Z := Unit)) Unit := ⟨loose, fun _ => [], fun T z v => T z = some v⟩
/-- Each point names all digests, and the table is won once both points are known. -/
def crowd : Game (Val (Z := Bool)) (Fin 32) :=
  ⟨⟨fun _ v => some v, fun _ => .univ⟩, fun z => [z], fun T => T false ≠ none ∧ T true ≠ none⟩
/-- All answers have one digest. -/
def flat : Game (Val (Z := Bool)) Unit := ⟨⟨fun _ _ => some (), fun _ => ∅⟩, fun z => [z], fun _ => False⟩
/-- sure needs ε = 1. fickle meets rare at ε = 0 and is not steady. crowd needs k = 32, and c = 1. flat needs γ = 1. The
twin with cells of one point breaks rare at the joint chance. -/
def Needs : Prop := (sure.Ok ν 1 0 0 ∧ bound (1 / 32) 0 0 1 1 < marked sure.game [()]) ∧
  ((∀ T z, T z = none → chance (ν z) (fickle.lucky T z) ≤ 0) ∧ bound 0 0 0 1 1 < marked fickle.game [()]) ∧
  (crowd.Ok ν 0 (1 / 32) 32 1 ∧ bound 0 (1 / 32) 0 1 2 < marked crowd [false, true] ∧
    bound 0 (1 / 32) 32 0 2 < marked crowd [false, true]) ∧
  (flat.Ok ν 0 1 0 1 ∧ bound 0 (1 / 32) 0 1 2 < marked flat [false, true]) ∧
  ¬ ({ twin with cell := fun z => [z] } : Game ..).Ok ν (1 / 1024) 0 0 0

variable {Z D : Type}
theorem hit (a : Fin 32) : mean (unif (Fin 32)) (fun v => ind (v = a)) = 32⁻¹ := by rw [mean_ind_eq, unif_apply]; simp
theorem chance_hit (a : Fin 32) : chance (unif (Fin 32)) (· = a) = 1 / 32 := by rw [chance_eq, hit]; simp
theorem chance_none {α : Type} (p : PMF α) {E : α → Prop} (h : ∀ a ∈ p.support, ¬ E a) : chance p E = 0 := by
  rw [chance_eq, (mean_ind_eq_zero p E).2 h]; rfl
theorem chance_all {α : Type} (p : PMF α) {E : α → Prop} (h : ∀ a ∈ p.support, E a) : chance p E = 1 := by
  rw [chance_eq, mean_congr p (g' := fun _ => 1) fun a ha => ind_pos (h a ha), mean_const]; rfl
theorem chance_le_one {α : Type} (p : PMF α) (E : α → Prop) : chance p E ≤ 1 :=
  chance_le_of_mean zero_le_one (by simpa using mean_ind_le_one p E)
theorem marked_one (Γ : Game (Val (Z := Z)) D) {z : Z} (self : z ∈ Γ.cell z) :
    marked Γ [z] = chance (reveal ν (Γ.cell z) fun _ => none) fun T => Γ.Won T ∨ Γ.Clash T := by
  rw [marked, chance_eq, chance_eq]; congr 1
  refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_pure _ _).trans ((mean_map _ _ _).trans ((mean_bind _ _ _).trans ?_))))
  exact Game.env_inr Env.closed self ((), fun _ => none, False) fun T _ v _ => (mean_pure _ _).trans (ind_congr (by simp))
theorem marked_both (Γ : Game (Val (Z := Bool)) D) (self : ∀ z, z ∈ Γ.cell z)
    (h : ∀ T, T false ≠ none → T true ≠ none → Γ.Won T ∨ Γ.Clash T) : marked Γ [false, true] = 1 := by
  refine chance_all _ fun r hr => ?_
  obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  obtain ⟨-, a1, -⟩ := Game.mem_env_inr Env.closed (self false) ha
  obtain ⟨b0, b1, -, b2⟩ := Game.mem_env_inr Env.closed (self true) hb
  exact b2 ▸ .inr (h _ ((mem_reveal b0).1.ne_none (by simp [a1])) (by simp [b1]))
theorem no_clash (T : Table (Val (Z := Z))) : ¬ loose.Clash T := fun ⟨_, _, _, _, ⟨_, _, h⟩, _⟩ => by cases h
theorem both (F : Table (Val (Z := Bool)) → ℝ≥0∞) : mean (reveal ν [false, true] fun _ => none) F =
    mean (unif (Fin 32)) fun a => mean (unif (Fin 32)) fun b => F fun z => some (bif z then b else a) := by
  rw [reveal_cons, ro_none ν rfl, mean_bind, mean_map]
  refine congrArg _ (funext fun a => ?_)
  rw [reveal_one (by simp), mean_map]
  exact congrArg _ (funext fun b => congrArg F (funext fun z => by cases z <;> simp))
theorem twin_chance : chance (reveal ν [false, true] fun _ => none) twin.Won = 1 / 1024 := by
  rw [chance_eq, both]
  simp only [twin, cond_true, cond_false, Option.some.injEq, ind_and, mean_mul, mean_mul_const, hit]
  norm_num

theorem met : Met := by
  refine ⟨⟨⟨fun _ _ => (chance_none _ fun _ _ => by simp [echo, loose]).le, fun _ => by simp [echo, loose], ?_, ?_, ?_⟩, ?_⟩,
    ⟨fun _ _ => (chance_none _ fun _ _ => by simp [twin, loose]).le, fun _ => by simp [twin, loose],
      fun z => by cases z <;> simp [twin], fun _ _ _ => List.Subset.refl _, fun _ => by simp [twin, loose, Links.Loose],
      by simp [twin], fun T z hT _ _ hz => ?_⟩, ?_⟩
  · rintro (_ | _) x hx <;> simp_all [echo, loose, Links.Loose]
  · rintro T T' z v - h q ⟨rfl, e⟩
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (h false (by simp [echo]))
    exact ⟨rfl, by rw [hw, ← e, q.1 _ _ hw]⟩
  · rintro T (_ | _) - - - h -
    · exact (chance_none _ fun _ _ => by simp [echo]).le.trans (by norm_num)
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (h false (by simp [echo]))
      exact le_of_eq ((congrArg _ (funext fun v => by simp [echo, hw, eq_comm])).trans (chance_hit w))
  · rw [marked_one _ (by simp [Luck.game]), chance_eq]
    refine (congrArg _ ((both _).trans (c := 32⁻¹) ?_)).trans (by simp [bound])
    refine (mean_congr _ (g' := fun _ => _) fun a _ => ?_).trans (mean_const _ _)
    refine (congrArg _ (funext fun b => ind_congr ?_)).trans (hit a)
    simp [Luck.game, echo, no_clash, eq_comm]
  · have : T = fun _ => none := funext fun x => by
      by_contra n; exact hT x n z (by cases z <;> simp [twin]) hz
    subst this
    rw [← twin_chance, chance_eq, chance_eq]
    exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun _ _ h => h.1)
  · rw [marked_one _ (by simp [twin])]
    exact (congrArg _ (funext fun T => by simp [twin, no_clash])).trans (twin_chance.trans (by simp [bound]))

theorem needs : Needs := by
  have one : ∀ Λ : Luck (Val (Z := Unit)) Unit, Λ.also () = [] → (∀ T v, T () = some v → Λ.lucky T () v) →
      marked Λ.game [()] = 1 := fun Λ e h => by
    rw [marked_one _ (by simp [Luck.game])]
    refine chance_all _ fun T hT => ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((mem_reveal hT).2.1 () (by simp [Luck.game]))
    exact .inl ⟨(), v, hv, h T v hv⟩
  have c := marked_both crowd (by simp [crowd]) fun T a b => .inl ⟨a, b⟩
  have f := marked_both flat (by simp [flat]) fun T a b => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 a
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 b
    exact .inr ⟨false, true, (), by simp, ⟨v, hv, rfl⟩, w, hw, rfl⟩
  refine ⟨⟨⟨fun _ _ => (chance_none _ fun _ _ => by simp [sure, loose]).le, fun _ => by simp [sure, loose], by simp [sure],
      fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ => chance_le_one _ _⟩, ?_⟩,
    ⟨fun T z h => (chance_none _ fun _ _ => by simp [fickle, h]).le, ?_⟩,
    ⟨⟨fun _ d => le_of_eq ((congrArg _ (funext fun v => by simp [crowd])).trans (chance_hit d)), fun _ => by simp [crowd],
      by simp [crowd], by simp [crowd], fun _ => List.length_filter_le _ [_], by simp [crowd], fun T z _ _ _ hz => ?_⟩, ?_, ?_⟩,
    ⟨⟨fun _ _ => chance_le_one _ _, fun _ => by simp [flat], by simp [flat], by simp [flat],
      fun _ => List.length_filter_le _ [_], id, fun _ _ _ _ _ _ => (chance_none _ fun _ _ h => h.1).le⟩, ?_⟩, fun ok => ?_⟩
  · rw [one sure rfl fun _ _ _ => trivial]; norm_num [bound]
  · rw [one fickle rfl fun _ _ h => h]; norm_num [bound]
  · refine (chance_none _ fun T' hT h => ?_).le
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((mem_reveal hT).2.1 z (by simp [crowd]))
    exact (h.2.2.2 z v hz ⟨v, hv, rfl⟩).1 (by simp [crowd])
  · rw [c]; norm_num [bound]
  · rw [c]; norm_num [bound]
  · rw [f]; norm_num [bound]
  · have := ok.rare (update (fun _ => none) false (some 0)) true (fun z hz x hx => by cases List.mem_singleton.1 hx; exact hz)
      (no_clash _) (by simp [twin]) (by simp)
    rw [chance_eq, show ({ twin with cell := fun z => [z] } : Game ..).cell true = [true] from rfl, reveal_one (by simp),
      mean_map] at this
    refine absurd (le_trans (ENNReal.toReal_mono (mean_ind_ne_top _ _) ((hit 0).ge.trans (mean_ind_mono _ fun v _ h => ?_))) this)
      (by norm_num)
    exact ⟨by simp [twin, h], no_clash _, .update (by simp) _, fun _ _ _ ⟨_, _, e⟩ => by cases e⟩
end Vrf.Rounds.Wit
