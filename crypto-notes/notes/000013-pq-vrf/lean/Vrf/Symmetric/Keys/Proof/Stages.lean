import Vrf.Symmetric.Keys.Proof.Same
import Vrf.Qrom.Proof.Plant.Lucky
import Vrf.Vole.Proof.Val
/-! # Two stages bind: a key with two openings shows a lucky answer of one of its two hashes -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Function
open Vole (val)
open scoped ENNReal
variable {Ω Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

theorem logged_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    logged (p >>= f) = logged p >>= fun r => (fun s => (s.1, r.2 ++ s.2)) <$> logged (f r.1) := by
  induction p with
  | ret a => exact (id_map _).symm
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask z k ih =>
    refine congrArg (Prog.ask z) (funext fun v => (congrArg _ (ih v)).trans ?_)
    show _ = (_ <$> _) >>= _
    simp only [bind_map_left, List.cons_append]
    exact (_root_.map_bind ..).trans (by simp only [Functor.map_map])
/-- An accepting run calls a point in `Q`. -/
def Finds (g : Table V) (p : Prog Z V Prop) (Q : Z → Prop) : Prop := ∀ r ∈ (fixed g (logged p)).support, r.1 → ∃ z ∈ r.2, Q z
theorem mem_logged {g : Table V} {p : Prog Z V α} {r} (h : r ∈ (fixed g (logged p)).support) : r.1 ∈ (fixed g p).support := by
  rw [← logged_fst p, Qrom.fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, h, rfl⟩
theorem finds_anyOf {g : Table V} {f : α → Prog Z V Prop} {Q} (h : ∀ a, Finds g (f a) Q) (l : List α) : Finds g (anyOf l f) Q := by
  induction l with
  | nil => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact False.elim
  | cons a l ih =>
    intro r hr w
    change r ∈ (fixed g (logged (f a >>= fun u => anyOf l f >>= fun w => pure (u ∨ w)))).support at hr
    simp only [logged_bind, Vole.mem_fixed_bind, Qrom.fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, _, ⟨v, hv, e, he, rfl⟩, rfl⟩ := hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 he
    rcases w with w | w
    · obtain ⟨z, hz, q⟩ := h a u hu w; exact ⟨z, by simp [hz], q⟩
    · obtain ⟨z, hz, q⟩ := ih v hv w; exact ⟨z, by simp [hz], q⟩
theorem calls_anyOf {o : Z → Bool} {f : α → Prog Z V Prop} {n : ℕ} (h : ∀ a, Law.Calls o (f a) n) (l : List α) :
    Law.Calls o (anyOf l f) (n * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.length_cons, Nat.mul_succ, add_comm]
    exact Vole.lawCalls_bind (h a) fun u => Vole.lawCalls_map _ ih
theorem calls_right (o : Z → Bool) (p : Prog Z' V' α) : Law.Calls (Sum.elim o fun _ => false) (right (R := V) p) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩

namespace Expand
variable {T : Stages} (X : Expand T V') {G : Type} {RG : G → Type} (t : Table V') (L : ℕ)
/-- Some value of the first map has more than `L` keys. -/
def Full (c : T.C) (d : X.D₁) : Prop := ∃ p, L < {k | T.one c (val t (X.x₁ d)) k = p}.ncard
def Clash (c : T.C) (S : Set T.K) (d : X.D₂) : Prop :=
  ∃ k ∈ S, ∃ k' ∈ S, k ≠ k' ∧ T.two c (val t (X.x₂ d)) k = T.two c (val t (X.x₂ d)) k'
/-- The lucky answers: a first map with a full value, or a second map that merges two keys of a short list. -/
def lucky (g : Table (Two X.Ans RG)) : T.Pt ⊕ G → Prop
  | .inl (.first s) => X.Full t L (g (.inl (.point s))) (g (.inl (.first s)))
  | .inl (.second s p) => ¬ X.Full t L (g (.inl (.point s))) (g (.inl (.first s))) ∧
      X.Clash t (g (.inl (.point s))) {k | T.one (g (.inl (.point s))) (val t (X.x₁ (g (.inl (.first s))))) k = p} (g (.inl (.second s p)))
  | _ => False
theorem rare (ρ : (x : G) → PMF (RG x)) {ε : ℝ} (h₁ : ∀ c, mass (unif _) {d | X.Full t L c d} ≤ ε)
    (h₂ : ∀ c S, S.ncard ≤ L → mass (unif _) {d | X.Clash t c S d} ≤ ε) : Rare (X.law RG ρ) counts (X.lucky t L) ε := by
  refine ⟨fun g z h => ?_, fun g z => ?_⟩
  · rcases z with (_ | _ | _) | _ <;> first | rfl | exact h.elim
  · rcases z with (s | s | ⟨s, p⟩) | _
    · simp [lucky]
    · simp only [lucky, update_self, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, update_of_ne]
      exact (ofReal_mass _ _).ge.trans (ENNReal.ofReal_le_ofReal (h₁ _))
    · simp only [lucky, update_self, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, update_of_ne]
      by_cases f : X.Full t L (g (.inl (.point s))) (g (.inl (.first s)))
      · simp [f]
      · simp only [f, not_false_eq_true, true_and]
        exact (ofReal_mass _ _).ge.trans (ENNReal.ofReal_le_ofReal (h₂ _ _ (not_lt.1 fun l => f ⟨p, l⟩)))
    · simp [lucky]
/-- What follows the three hashes. -/
def tail (pk : T.PK) (c : T.C) (d₁ : X.D₁) (d₂ : X.D₂) : X.Run RG Prop :=
  (fun u => Twice (T.Opens u pk)) <$> (Core.right (X.x₁ d₁) >>= fun a₁ => Core.right (X.x₂ d₂) >>= fun a₂ => pure (c, a₁, a₂))
theorem twice_eq (pk : T.PK) : X.twice RG pk = .ask (.inl (.inl (.point pk.1))) fun c => .ask (.inl (.inl (.first pk.1))) fun d₁ =>
    .ask (.inl (.inl (.second pk.1 pk.2.1))) fun d₂ => X.tail pk c d₁ d₂ := rfl
theorem calls_twice (pk : T.PK) : Law.Calls (Sum.elim counts fun _ => false) (X.twice RG pk) 2 :=
  X.twice_eq pk ▸ ⟨Nat.zero_le _, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => Vole.lawCalls_map _
    (Vole.lawCalls_bind (a := 0) (b := 0) (calls_right _ _) fun _ => Vole.lawCalls_bind (a := 0) (b := 0) (calls_right _ _) fun _ => trivial)⟩⟩⟩
variable {X} (n₁ : ∀ d, NoDraw (X.x₁ d)) (n₂ : ∀ d, NoDraw (X.x₂ d))
include n₁ n₂
theorem fixed_tail (b : Table (Two (Two X.Ans RG) V')) (pk : T.PK) (c d₁ d₂) : fixed b (X.tail pk c d₁ d₂) =
    .pure (Twice (T.Opens (c, val (fun z => b (.inr z)) (X.x₁ d₁), val (fun z => b (.inr z)) (X.x₂ d₂)) pk)) := by
  have nd : NoDraw (X.tail (RG := RG) pk c d₁ d₂) := Vole.noDraw_map _ <|
    Vole.noDraw_bind (Vole.noDraw_via (fun _ => Vole.noDraw_call _) (n₁ _)) fun _ =>
      Vole.noDraw_bind (Vole.noDraw_via (fun _ => Vole.noDraw_call _) (n₂ _)) fun _ => trivial
  rw [Vole.fixed_eq_val _ nd]
  simp only [tail, Core.right, Vole.val_map, Vole.val_bind, Vole.val_call, Vole.val_via, Vole.val_pure]
/-- A key with two openings shows a lucky answer among the verifier's calls. -/
theorem finds (b : Table (Two (Two X.Ans RG) V')) (pk : T.PK) :
    Finds b (X.twice RG pk) fun z => ∃ y, z = .inl y ∧ X.lucky (fun z => b (.inr z)) L (fun z => b (.inl z)) y := by
  intro r hr w
  rw [twice_eq] at hr
  simp only [logged, fixed, Qrom.fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩ := hr
  have := mem_logged hr
  rw [fixed_tail n₁ n₂, PMF.mem_support_pure_iff] at this
  obtain ⟨k, k', ne, a, a'⟩ := this ▸ w
  by_cases f : X.Full (fun z => b (.inr z)) L (b (.inl (.inl (.point pk.1)))) (b (.inl (.inl (.first pk.1))))
  · exact ⟨.inl (.inl (.first pk.1)), by simp, _, rfl, f⟩
  · exact ⟨.inl (.inl (.second pk.1 pk.2.1)), by simp, _, rfl, f, k, a.1, k', a'.1, ne, a.2.trans a'.2.symm⟩
theorem binds (τ : PMF Ω) (tab : Ω → Table V') (share : Ω → ℝ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h₁ : ∀ w c, mass (unif _) {d | X.Full (tab w) L c d} ≤ share w)
    (h₂ : ∀ w c S, S.ncard ≤ L → mass (unif _) {d | X.Clash (tab w) c S d} ≤ share w)
    (avg : mean τ (fun w => .ofReal (share w)) ≤ .ofReal ε) : X.Binds τ tab ε := fun G RG ρ p m j q d h cp => by
  have := luckyBeside Ω _ Z' _ _ V' (X.law RG ρ) τ tab (fun w => X.lucky (tab w) L) p (fun l => anyOf (l.take m) (X.twice RG))
    counts j q d h (2 * m) share ε h0
    (fun w => ⟨(mass_nonneg _ _).trans (h₁ w (Classical.arbitrary _)), X.rare _ L ρ (h₁ w) (h₂ w)⟩) avg cp
    (fun l => Vole.lawCalls_mono (calls_anyOf X.calls_twice _) (Nat.mul_le_mul_left 2 (List.length_take_le _ _)))
    fun g _ w _ l _ r hr win => by
      obtain ⟨_, hz, y, rfl, lz⟩ := finds_anyOf (finds L n₁ n₂ _) _ r hr win
      exact ⟨y, hz, lz⟩
  simpa using this
end Expand
/-- A list of at most `L` keys has at most `L` choose 2 pairs. -/
theorem clash_le {K A P : Type} [Finite K] (μ : PMF A) (f : A → K → P) {δ : ℝ}
    (h : ∀ k k', k ≠ k' → mass μ {a | f a k = f a k'} ≤ δ) (h0 : 0 ≤ δ) {S : Set K} {L : ℕ} (hS : S.ncard ≤ L) :
    mass μ {a | ∃ k ∈ S, ∃ k' ∈ S, k ≠ k' ∧ f a k = f a k'} ≤ L.choose 2 * δ := by
  refine le_trans (mass_mono _ (E' := fun a => ∃ U ∈ S.toFinite.toFinset.powersetCard 2, ∃ k k', k ≠ k' ∧ U = {k, k'} ∧ f a k = f a k')
    fun a ⟨k, hk, k', hk', ne, e⟩ => ⟨{k, k'}, Finset.mem_powersetCard.2 ⟨by simp [Set.insert_subset_iff, hk, hk'], Finset.card_pair ne⟩,
      k, k', ne, rfl, e⟩) ((mass_union _ _ _ (b := δ) fun U hU => ?_).trans ?_)
  · obtain ⟨k, k', ne, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hU).2
    refine le_trans (mass_mono _ fun a ⟨x, y, xy, e, eq⟩ => ?_) (h k k' ne)
    have hx : x ∈ ({k, k'} : Finset K) := by simp [e]
    have hy : y ∈ ({k, k'} : Finset K) := by simp [e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · rw [Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose 2 hS)) h0
theorem Stages.binds (T : Stages) [Finite T.K] [Fintype T.A₁] [Nonempty T.A₁] [Fintype T.A₂] [Nonempty T.A₂] (L : ℕ) {ε δ : ℝ}
    (h₁ : ∀ c, mass (unif T.A₁) {a | ∃ p, L < {k | T.one c a k = p}.ncard} ≤ ε) (h0 : 0 ≤ δ)
    (h₂ : ∀ c k k', k ≠ k' → mass (unif T.A₂) {a | T.two c a k = T.two c a k'} ≤ δ) : T.Binds (max ε (L.choose 2 * δ)) :=
  fun _ _ V' τ tab => Expand.binds (X := T.direct V') L (fun _ => trivial) (fun _ => trivial) τ tab _
    (le_max_of_le_right (by positivity)) (fun _ c => le_max_of_le_left (h₁ c))
    (fun _ c _ hS => le_max_of_le_right (clash_le _ (T.two c) (h₂ c) h0 hS)) (mean_const _ _).le
theorem Expand.Binds.mono {T : Stages} {X : Expand T V'} {τ : PMF Ω} {tab ε ε'} (h : X.Binds τ tab ε) (l : ε ≤ ε') : X.Binds τ tab ε' :=
  fun G RG ρ p m j q d n c => (h G RG ρ p m j q d n c).trans (mul_le_mul_of_nonneg_left l (sq_nonneg _))
end Vrf.Symmetric.Keys
