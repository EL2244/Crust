import Vrf.Symmetric.Keys.Witness.Stages
import Vrf.Symmetric.Keys.Witness.Calls
import Vrf.Qrom.Witness.Counted
/-! # Pins for the owners: quantum queries, free calls, several names and both directions of the cipher -/
noncomputable section
namespace Vrf.Symmetric.Keys.Witness
open Classical Common Vrf.Core Qrom Equiv
open Vrf.Math (F2 Bits)

/-! ## Quantum owners -/
/-- For one query in superposition and no classical call, the three bounds read `(√n + 2)² ε`, where the verifier makes `n` calls. -/
def OneQuery : Prop :=
  (∀ (U Ω Z C Z' : Type) (V : Z → Type) (V' : Z' → Type) (μ : PMF U) (t : U → Qrom.Table V) (τ : PMF Ω) amb n s ε (tab : Ω → Qrom.Table V')
    (p : Prog _ _ C), Hard μ t τ amb n s ε → Counted all Sum.isLeft 1 1 1 0 p →
    wins (pair μ τ) (tabs t tab) p (fun u c => amb u.1 u.2 c) ≤ (√n + 2) ^ 2 * ε) ∧
  (∀ (Ω Z' G : Type) (V' : Z' → Type) (RG : G → Type) (T : Stages) (X : Expand T V') (τ : PMF Ω) tab ε ρ (p : X.Run RG (List T.PK)),
    X.Binds τ tab ε → Counted all (Sum.elim Expand.counts fun _ => false) 1 1 1 0 p →
    (beside (.random (X.law RG ρ)) (table τ tab)).Pr (p >>= fun l => anyOf (l.take 1) (X.twice RG)) ≤ (√2 + 2) ^ 2 * ε) ∧
  ∀ key ε (Ω Z' : Type) (V' : Z' → Type) (τ : PMF Ω) (tab : Ω → Qrom.Table V') p, HashedHard key ε →
    Counted all (Sum.elim all Sum.isLeft) 1 1 1 0 p → hashedWins key τ tab p ≤ 16 * ε
abbrev none' : Empty → Type := fun _ => Unit
/-- Deutsch's algorithm gives the sum of two bits, which the programs `f 0` and `f 1` read. -/
def deutsch {Q : Type} {R : Q → Type} (f : Fin 2 → Prog Q R F2) : Prog Q R F2 := (Quantum.Wit.deutsch.shadow ()).via f
/-- The commitment is ambiguous if it is the sum of the primitive's two bits. -/
def sumOwner : Prog (Fin 2 ⊕ Empty) (Two (fun _ => F2) none') F2 := deutsch fun i => Core.left (call i)
/-- The key (k, b) gives `a₁ + k` and `a₂ + k`, so (0, y) has two openings if `y = a₁ + a₂`. -/
@[reducible] def summed : Stages := ⟨Unit, F2 × Bool, Unit, F2, F2, F2, F2, fun _ a k => a + k.1, fun _ a k => a + k.1⟩
def stageOwner : (summed.direct none').Run none' (List summed.PK) := (fun y => [((), 0, y)]) <$>
  deutsch ![Expand.hash (summed.direct none') _ (.first ()), Expand.hash (summed.direct none') _ (.second () 0)]
/-- These owners make one query and win for sure. No owner with one classical call and no layer plays them. -/
def Superposed : Prop :=
  (Counted all Sum.isLeft 1 1 1 0 sumOwner ∧ (∀ j q, ¬ Counted all Sum.isLeft j q 0 1 sumOwner) ∧
    wins (pair (unif (Fin 2 → F2)) (.pure ())) (tabs id fun _ _ => ()) sumOwner (fun u c => c = u.1 0 + u.1 1) = 1) ∧
  let o := Sum.elim Expand.counts fun _ => false
  Counted all o 1 1 1 0 stageOwner ∧ (∀ j q, ¬ Counted all o j q 0 1 stageOwner) ∧
    (beside (.random ((summed.direct none').law none' nofun)) (table (.pure ()) fun _ _ => ())).Pr
      (stageOwner >>= fun l => anyOf (l.take 1) ((summed.direct none').twice none')) = 1

/-! ## What counts, and what is free -/
/-- The calls for the two maps count, and those for the point and of further oracles do not. The cipher answers in both
directions, as the ideal cipher does. -/
def Marks : Prop := (∀ (T : Stages) (G : Type) s p (x : G), Expand.counts (T := T) (G := G) (.inl (.point s)) = false ∧
    Expand.counts (T := T) (G := G) (.inl (.first s)) ∧ Expand.counts (T := T) (G := G) (.inl (.second s p)) ∧
    Expand.counts (T := T) (.inr x) = false) ∧
  ∀ (κ X : Type) [Fintype κ] [Fintype X], table (ciphers κ X) cipher = idealCipher κ X ∧
    ∀ (E : κ → Perm X) k x, cipher E (k, true, x) = E k x ∧ cipher E (k, false, x) = (E k).symm x
/-- A commitment that is ambiguous at the preimage of 0 loses to one call of the inverse. -/
def InverseLoses : Prop := let amb (E : Bits 128 → Perm (Bits 128)) (_ : Unit) (c : Bits 128) := E 0 c = 0
  ¬ Even (ciphers _ _) cipher (.pure ()) amb 3 (1 / 2 ^ 128) ∧ ¬ HardClassical (ciphers _ _) cipher (.pure ()) amb 2 fun _ => 1 / 2
/-- A commitment that is ambiguous at the side draw loses with no counted call. So does a key whose first map is the point
beside a side answer. -/
def FreeLoses : Prop :=
  (∀ (U Z : Type) (V : Z → Type) (μ : PMF U) (t : U → Qrom.Table V), let amb (_ : U) (w c : Bits 128) := c = w
    (∀ s, ¬ Hard μ t (unif _) amb 1 s (1 / 2)) ∧ ¬ HardClassical μ t (unif _) amb 1 fun _ => 1 / 2) ∧
  ∀ ε, Expand.Binds (T := ⟨Unit, Bool, Bits 128, Bits 128, Unit, Bits 128 × Bits 128, Unit, fun c a _ => (c, a), fun _ _ _ => ()⟩)
    (V' := fun _ : Unit => Bits 128) ⟨Unit, Unit, fun _ => call (), pure⟩ (unif (Bits 128)) (fun w _ => w) ε → 1 / 2 ≤ ε
/-- Two names win for sure where the ambiguous commitment is one of two. -/
def TwoNames : Prop := (∀ n s (ε : ℝ), Hard (V := none') (unif F2) (fun _ _ => ()) (.pure ()) (fun u _ c => c = u) n s ε → 1 ≤ 2 * n * ε) ∧
  (∀ ρ, (beside (.random ((summed.direct none').law none' ρ)) (table (.pure ()) fun _ _ => ())).Pr
    (anyOf [((), 0, 0), ((), 0, 1)] ((summed.direct none').twice none')) = 1) ∧
  ∀ ε, summed.Binds ε → (beside (.random ((summed.direct none').law none' nofun)) (table (.pure ()) fun _ _ => ())).Pr
    (anyOf [((), 0, 0), ((), 0, 1)] ((summed.direct none').twice none')) ≤ 4 * ε
/-- Under hashed cipher keys, the mode with no cipher and the mode with no key lose both games. -/
def HashedLose : Prop := ∀ key ∈ [fun _ => modeKey fun _ => 1, fun E a b y => Twice fun _ : Bits 128 => ∀ i, E (a i) (b i) = y i],
  ¬ HashedHard key (44 / (2 ^ 128 - 1)) ∧
  ¬ HashedClassical key (2 ^ 128 - 1) fun h => (22 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 + (h + 1) / 2 ^ 128
/-- In those games side calls are free. -/
def HashedFree : Prop := ∀ key (p : Prog Unit (fun _ => Bool) _), let q := Core.right (Core.right p)
  (∀ ε, HashedHard key ε → hashedWins key (unif Bool) (fun w _ => w) q ≤ 4 * ε) ∧
  ∀ b, HashedClassical key 1 b → hashedWins key (unif Bool) (fun w _ => w) q ≤ b 0
def OwnersClaim : Prop := OneQuery ∧ Superposed ∧ Marks ∧ InverseLoses ∧ FreeLoses ∧ TwoNames ∧ HashedLose ∧ HashedFree

theorem work_one (n : ℕ) : work ((1 : ℕ) * (1 : ℕ)) (1 : ℕ) n = (√n + 2) ^ 2 := by simp [work]
theorem work_zero (n : ℕ) : work ((0 : ℕ) * (0 : ℕ)) (0 : ℕ) n = n := by simp [work]
theorem oneQuery : OneQuery := by
  refine ⟨fun U Ω Z C Z' V V' μ t τ amb n s ε tab p h c => ?_, fun Ω Z' G V' RG T X τ tab ε ρ p h c => ?_,
    fun key ε Ω Z' V' τ tab p h c => ?_⟩
  · simpa only [work_one, Finset.mem_singleton, exists_eq_left, mul_one, zero_add] using
      (h _ _ _ tab (fun _ y => {y}) 1 (by simp)).1 p 1 1 1 0 c
  · have := h G RG ρ p 1 1 1 1 0 c
    rwa [work_one, show ((0 + 2 * 1 : ℕ) : ℝ) = 2 by norm_num] at this
  · have := h _ _ _ τ tab p 1 1 1 0 c
    rwa [work_one, show √((0 + 4 : ℕ) : ℝ) = 2 from Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num) |>.2 (by norm_num),
      show (2 + 2 : ℝ) ^ 2 = 16 by norm_num] at this
section
variable {Q α : Type} {R : Q → Type} {o : Q → Bool}
theorem blind {g g' : Qrom.Table R} (e : ∀ x, ¬ o x → g' x = g x) {p : Prog Q R α} (c : Law.Calls o p 0) : fixed g' p = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact bind_congr_support q fun b hb => ih b (c b hb)
  | ask x k ih =>
    have : o x = false := by simpa using c.1
    rw [fixed, fixed, e x (by simp [this])]; exact ih _ (by simpa using c.2 _)
/-- One counted call misses the point at which one of two tables differs from the first. -/
theorem misses {g : Qrom.Table R} (G : Fin 2 → Qrom.Table R) (e : ∀ i x, ¬ o x → G i x = g x) (m : ∀ x, ∃ i, G i x = g x)
    {p : Prog Q R α} (c : Law.Calls o p 1) : ∃ i, ∃ a ∈ (fixed g p).support, a ∈ (fixed (G i) p).support := by
  induction p with
  | ret a => exact ⟨0, a, by simp [fixed], by simp [fixed]⟩
  | draw q k ih =>
    obtain ⟨b, hb⟩ := q.support_nonempty
    obtain ⟨i, a, u, v⟩ := ih b (c b hb)
    exact ⟨i, a, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, u⟩, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, v⟩⟩
  | ask x k ih =>
    cases h : o x with
    | false =>
      obtain ⟨i, a, u, v⟩ := ih (g x) (by simpa [h] using c.2 _)
      exact ⟨i, a, u, by rw [fixed, e i x (by simp [h])]; exact v⟩
    | true =>
      obtain ⟨i, hi⟩ := m x
      obtain ⟨a, ha⟩ := (fixed g (k (g x))).support_nonempty
      exact ⟨i, a, ha, by rw [fixed, hi, blind (e i) (by simpa [h] using c.2 _)]; exact ha⟩
theorem not_one {p : Prog Q R α} {g : Qrom.Table R} (G : Fin 2 → Qrom.Table R) (e : ∀ i x, ¬ o x → G i x = g x)
    (m : ∀ x, ∃ i, G i x = g x) {a b : α} (ne : a ≠ b) (u : fixed g p = .pure a) (v : ∀ i, fixed (G i) p = .pure b) (j q) :
    ¬ Counted all o j q 0 1 p := fun c => by
  obtain ⟨p', c', s⟩ := Qrom.Witness.no_layer c
  obtain ⟨i, x, hx, hx'⟩ := misses G e m c'
  rw [← s.fixed_eq, u] at hx; rw [← s.fixed_eq, v] at hx'
  exact ne (((PMF.mem_support_pure_iff ..).1 hx).symm.trans ((PMF.mem_support_pure_iff ..).1 hx'))
theorem fixed_deutsch (g : Qrom.Table R) {f : Fin 2 → Prog Q R F2} {v : Fin 2 → F2} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (deutsch f) = .pure (v 0 + v 1) := by
  rw [← Quantum.LiftWitness.deutsch_fixed v, deutsch]
  generalize Quantum.Wit.deutsch.shadow () = p
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact (Vole.fixed_bind g (f x) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem counted_deutsch {f : Fin 2 → Prog Q R F2} (h : ∀ i, Reads all o (f i) 1) : Counted all o 1 1 1 0 (deutsch f) :=
  ((closed _ _ _ _ _ _).2 _ _ _ _ Qrom.Witness.oneQuery.1).2.2.2 _ _ f all o 1 h
end
/-- A program that passes on all tables passes for sure. -/
theorem sure' {Ω Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (τ : PMF Ω) (tab : Ω → Qrom.Table V')
    {p : Prog (Z ⊕ Z') (Two V V') Prop} (h : ∀ b, fixed b p = .pure True) : (beside (.random ν) (table τ tab)).Pr p = 1 := by
  rw [Env.Pr, ← mean_ind_true, beside_law, (mean_congr _ fun a ha => ind_pos ?_).trans (mean_const _ 1), ENNReal.toReal_one]
  obtain ⟨w, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨s, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  obtain ⟨g, e⟩ := Vole.exists_extends ν r.2
  have := (Vole.mem_fixed_of_ro ν hr e).2
  rw [fixed_fill, h, PMF.mem_support_pure_iff] at this
  exact this ▸ trivial
theorem won {Ω Z α : Type} {V : Z → Type} (τ : PMF Ω) (t : Ω → Qrom.Table V) (p : Prog Z V α) {win : Ω → α → Prop}
    (w : ∀ u, ∀ c ∈ (fixed (t u) p).support, win u c) : wins τ t p win = 1 := by
  rw [wins, mean_congr _ (g' := fun _ => 1) fun u _ => (mean_congr _ fun c hc => ind_pos (w u c hc)).trans (mean_const _ _)]
  simp
theorem summed_twice {a b y : F2} (e : y = a + b) : Twice (summed.Opens ((), a, b) ((), 0, y)) :=
  have (x : Bool) : summed.Opens ((), a, b) ((), 0, y) (a, x) := ⟨CharTwo.add_self_eq_zero a, (add_comm ..).trans e.symm⟩
  ⟨_, _, by simp, this true, this false⟩
attribute [local irreducible] deutsch
theorem superposed : Superposed := by
  have one (g) : fixed g sumOwner = .pure (g (.inl 0) + g (.inl 1) : F2) := fixed_deutsch g (v := fun i => g (.inl i)) fun _ => rfl
  have two (g) : fixed g stageOwner = .pure [((), 0, (g (.inl (.inl (.first ()))) + g (.inl (.inl (.second () 0))) : F2))] := by
    rw [stageOwner, Hop.fixed_map, fixed_deutsch g (v := ![g (.inl (.inl (.first ()))), g (.inl (.inl (.second () 0)))])
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), PMF.pure_map]; rfl
  refine ⟨⟨counted_deutsch fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine not_one (g := tabs id (fun _ _ => ()) (0, ())) (fun i => tabs id (fun _ _ => ()) (Pi.single i 1, ())) ?_ ?_
      (a := 0) (b := 1) zero_ne_one ((one _).trans (by simp [tabs])) (Fin.forall_fin_two.2 ⟨(one _).trans ?_, (one _).trans ?_⟩)
    · rintro i (x | x) h; exacts [(h rfl).elim, rfl]
    · rintro (x | x); exacts [⟨x + 1, by fin_cases x <;> rfl⟩, x.elim]
    all_goals simp [tabs]
  · exact won _ _ _ fun u c hc => by rw [one] at hc; exact (PMF.mem_support_pure_iff ..).1 hc
  · refine ((closed _ _ _ (deutsch _) _ _).2 _ _ _ _ (counted_deutsch (Fin.forall_fin_two.2 ⟨?_, ?_⟩))).2.2.1 _ _ 0 fun _ => trivial
    all_goals exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · let G (a b : F2) : Qrom.Table (Two (Two (summed.direct none').Ans none') none')
      | .inl (.inl (.point _)) => () | .inl (.inl (.first _)) => a | .inl (.inl (.second ..)) => b | .inl (.inr _) => () | .inr _ => ()
    refine not_one (g := G 0 0) ![G 1 0, G 0 1] ?_ ?_ (a := [((), 0, 0)]) (b := [((), 0, 1)]) (by simp) ((two _).trans (by simp [G]))
      (Fin.forall_fin_two.2 ⟨(two _).trans (by simp [G]), (two _).trans (by simp [G])⟩)
    · rintro i (((_ | _ | _) | x) | x) h
      exacts [rfl, (h rfl).elim, (h rfl).elim, rfl, rfl]
    · rintro (((_ | _ | _) | x) | x)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩]
  · exact sure' _ _ _ fun g => by
      rw [Vole.fixed_bind, two, PMF.pure_bind]; exact congrArg PMF.pure (eq_true (.inl (summed_twice rfl)))
theorem freeLoses : FreeLoses := by
  refine ⟨fun U Z V μ t => ?_, fun ε b => ?_⟩
  · intro amb
    have w : wins (pair μ (unif (Bits 128))) (tabs t (V' := fun _ : Unit => Bits 128) fun w _ => w) (Core.right (call ()))
        (fun u c => amb u.1 u.2 c) = 1 := won _ _ _ fun u c hc => (PMF.mem_support_pure_iff ..).1 hc
    refine ⟨fun s h => ?_, fun h => ?_⟩
    · have := (h _ _ _ (fun w (_ : Unit) => w) (fun _ y => {y}) 1 (by simp)).1 (Core.right (call ())) 0 0 0 0
        (.classical ⟨le_rfl, fun _ => trivial⟩)
      simp only [Finset.mem_singleton, exists_eq_left, w, work_zero] at this; norm_num at this
    · have := h _ _ _ (fun w (_ : Unit) => w) (fun _ => id) (Core.right (call ())) 0 one_pos ⟨le_rfl, fun _ => trivial⟩
      simp only [id, w] at this; norm_num at this
  · have := classicalOwner _ _ Unit _ (fun _ => Unit) _ _ _ _ ε (fun _ => .pure ()) (.ask (.inl (.inr ())) fun _ =>
      .ask (.inl (.inl (.point ()))) fun c => .ask (.inr ()) fun a => .ret [((), (c, a), ())]) 1 0 b
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    rw [sure'] at this
    · norm_num at this; linarith
    · exact fun g => congrArg PMF.pure (eq_true (.inl ⟨true, false, nofun, ⟨rfl, rfl⟩, rfl, rfl⟩))
theorem twoNames : TwoNames := by
  refine ⟨fun n s ε h => ?_, fun ρ => sure' _ _ _ fun g => congrArg PMF.pure (eq_true ?_), fun ε b => ?_⟩
  · have := (h Empty Unit none' (fun _ _ => ()) (fun _ _ => Finset.univ) 2 (by simp)).1 (.ret ()) 0 0 0 0 (.classical trivial)
    rw [won _ _ _ fun u _ _ => ⟨u.1, Finset.mem_univ _, rfl⟩, work_zero] at this
    push_cast at this; linarith
  · rcases Quantum.Wit.bit (g (.inl (.inl (.first ()))) + g (.inl (.inl (.second () 0))) : F2) with e | e
    exacts [.inl (summed_twice e.symm), .inr (.inl (summed_twice e.symm))]
  · have := classicalOwner _ _ _ _ none' summed _ _ _ ε nofun (pure [((), 0, 0), ((), 0, 1)]) 2 0
      (b Unit Empty none' (.pure ()) fun _ _ => ()) trivial
    norm_num at this ⊢; exact this
theorem hashedLose : HashedLose := by
  have lose {key} (p) (c : Law.Calls (Sum.elim all Sum.isLeft) p 4) (w : hashedWins key (V' := none') (.pure ()) (fun _ _ => ()) p = 1) :
      ¬ HashedHard key (44 / (2 ^ 128 - 1)) ∧
      ¬ HashedClassical key (2 ^ 128 - 1) fun h => (22 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 + (h + 1) / 2 ^ 128 :=
    ⟨fun h => by have := h _ _ _ (.pure ()) (fun _ _ => ()) p 0 0 0 4 (.classical c); rw [w, work_zero] at this; norm_num at this,
      fun h => by have := h _ _ _ (.pure ()) (fun _ _ => ()) p 4 (by norm_num) c; rw [w] at this; norm_num at this⟩
  simp only [HashedLose, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨lose (.ask (.inr (.inl (0, 0))) fun u => .ask (.inr (.inl (0, 1))) fun v => .ret (0, ![u.2, v.2])) ?_
      (won _ _ _ fun u c hc => ?_), lose (.ask (.inr (.inl (0, 0))) fun u => .ask (.inr (.inl (0, 1))) fun v =>
        .ask (.inl (u.1, true, u.2)) fun y => .ask (.inl (v.1, true, v.2)) fun y' => .ret (0, ![y, y'])) ?_ (won _ _ _ fun u c hc => ?_)⟩
  · simp [Law.Calls]
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hc
    convert mode_id _ _ using 1
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · simp [Law.Calls]
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hc
    exact ⟨0, 1, zero_ne_one, Fin.forall_fin_two.2 ⟨rfl, rfl⟩, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩
theorem ownersClaim : OwnersClaim := by
  refine ⟨oneQuery, superposed, ⟨fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩⟩, ?_, freeLoses,
    twoNames, hashedLose, fun key p => ?_⟩
  · have := loses (μ := ciphers _ _) (t := cipher) (amb := fun (E : Bits 128 → Perm (Bits 128)) (c : Bits 128) => E 0 c = 0) (h := 1)
      (.ask (.inl (0, false, 0)) .ret) ⟨le_rfl, fun _ => trivial⟩ fun E c hc => by
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hc; exact (E 0).apply_symm_apply 0
    exact ⟨this.1 _ _ _ (by norm_num), this.2 _ _ (by norm_num) (by norm_num)⟩
  · intro q
    have c : Law.Calls (Sum.elim all Sum.isLeft) q 0 := by
      induction p with
      | ret a => trivial
      | draw d k ih => exact fun b _ => ih b
      | ask x k ih => exact ⟨le_rfl, ih⟩
    exact ⟨fun ε h => (h _ _ _ _ _ q 0 0 0 0 (.classical c)).trans_eq (by rw [work_zero]; norm_num),
      fun b h => by simpa only [Nat.cast_zero] using h _ _ _ _ _ q 0 one_pos c⟩
end Vrf.Symmetric.Keys.Witness
