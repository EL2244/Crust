import Vrf.Select.Proof.TieSide
import Quantum.Lift.Proof.Mixture
/-! # Selection and chains, from the two claims on processes -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
variable {Z G K α : Type} {V : Z → Type} {RG : G → Type}
attribute [-instance] Subtype.instDecidableEq

theorem Skel.score_mono {B : Type} [Fintype Z] [∀ x, Fintype (V x)] [Fintype B] (ν : (x : Z) → PMF (V x)) (T : Skel Z α)
    (P : T.Ops V B) (ψ) {φ φ' : Table V → α → ℝ≥0∞} (h : ∀ g y, φ g y ≤ φ' g y) : T.score ν P ψ φ ≤ T.score ν P ψ φ' :=
  Common.mean_mono _ fun g _ => ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (h g _) _
theorem cell_eval (cell : Z → K) [∀ z, Fintype (V z)] [∀ k, Fintype (Fib cell k)] (ν : (z : Z) → PMF (V z)) {k} (z : Fib cell k)
    {β : Type} (f : V z → β) : (cellLaw cell ν k).map (fun w => f (w z)) = (ν z).map f := by
  rw [← tables_eval (fun z : Fib cell k => ν z) z, PMF.map_comp]; rfl

theorem tuplesAfter_of (core : CoreTuples) : TuplesAfter := by
  intro Z G Y α β V RG _ ν E a o t P S p verify test points q d h ok tab pl imp
  letI (k : Z) : Fintype (Fib id k) := Fintype.subtypeEq k
  refine (reduce id ν tab o (win := fun g y => P.Hit S g (points y)) pl (F := ∅) (bad := fun _ => False) (b := 0) (by simp)
    (fun g f y hy t => .inr (imp g f y hy t)) (fun y => List.ofFn (points y)) fun ks g B _ T Q ψ ho c okT hψ => ?_).trans_eq (add_zero _)
  refine le_trans (Skel.score_mono _ _ _ _ fun u y => ind_mono fun ⟨hit, inn⟩ => ?_)
    (core ks Y B α _ _ t ⟨fun i k => P.fits i k, fun i k w => P.read i k (w ⟨k, rfl⟩), P.μ⟩ S T Q ψ
      (fun y => if e : ∀ i, points y i ∈ ks then some fun i => ⟨_, e i⟩ else none) q d h
      (fun i k f => ⟨rfl, fun y => ((congrArg (· y) (cell_eval id ν (k := k.1) ⟨k, rfl⟩ (P.read i k))).le.trans ((ok i k f).2 y))⟩)
      c okT hψ)
  have e (i) : points y i ∈ ks := inn _ (List.mem_ofFn.2 ⟨i, rfl⟩) (ok i _ (hit.2.1 i)).1
  refine ⟨_, dif_pos e, fun i j n => hit.1 (congrArg Subtype.val n), hit.2.1, ?_⟩
  have := hit.2.2
  simp only [fun i => (show glue id ks g u (points y i) = _ from glue_at id g u ⟨_, e i⟩ ⟨_, rfl⟩)] at this
  exact this

theorem tuples_of (after : TuplesAfter) : Tuples := by
  intro Ω Z G Y α V RG _ ν ω E a o t P S p test points q d h ε ok hw avg
  have w0 : 0 ≤ Core.work q d (h + 1) ^ t := pow_nonneg (sq_nonneg _) _
  rw [ENNReal.ofReal_mul w0]
  refine le_trans (Common.mean_mono _ fun w _ => ?_) ((Common.mean_mul ..).le.trans (mul_le_mul_right avg _))
  obtain ⟨tab, pl, imp⟩ := hw w
  exact (unchecked ν imp).1.trans_le (after _ _ _ _ _ _ _ ν _ a o t P _ _ _ _ points q d h ok tab pl (unchecked ν imp).2)

theorem one_le_work (q d : ℝ) (h : ℕ) : 1 ≤ Core.work q d (h + 1) :=
  one_le_pow₀ ((Real.one_le_sqrt.2 (by simp)).trans (le_add_of_nonneg_right (by positivity)))
/-- A chain on the cells of ks, with each cell as one point. -/
theorem Chain.Ok.points {J} {D : Fin J → Type} {C : Chain V K D} [∀ z, Fintype (V z)] [∀ k, Fintype (C.Cell k)]
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] {ν o ε} (ok : C.Ok ν o ε) (script : α → (Fin J → Z) × K) (y₀ : α)
    (ks : Finset K) (g : Table V) : ∃ (uses kind : ks → Fin J → Prop) (digest : (i : Fin J) → (k : ks) → Ans C.cell V k → D i)
      (want : (i : Fin J) → (Fin J → Option ks) → ks → D i) (lucky : _ → (Fin J → Option ks) → ks → Prop)
      (script' : α → Option ((Fin J → Option ks) × ks)), (C.Apart → ∀ x i i', kind x i → kind x i' → i = i') ∧
      (∀ x i, kind x i → (cellLaw C.cell ν x).map (digest i x) = unif (D i)) ∧
      (∀ i m m' z, (∀ l, i < l → m l = m' l) → want i m z = want i m' z) ∧ (∀ u m z, lucky u m z → ∀ i, m i ≠ some z) ∧
      (∀ u m (z : ks), Common.mean (cellLaw C.cell ν z) (fun v => ind (lucky (update u z v) m z)) ≤ .ofReal ε) ∧
      ∀ u y, (C.Hit (glue C.cell ks g u) (script y).1 (script y).2 ∧
          ∀ k ∈ (script y).2 :: List.ofFn fun i => C.cell ((script y).1 i), o k → k ∈ ks) →
        ∃ m z, script' y = some (m, z) ∧ lucky u m z ∧ ∀ i,
          if uses z i then ∃ x, m i = some x ∧ kind x i ∧ digest i x (u x) = want i m z else m i = none := by
  let back (m : Fin J → Option ks) (l : Fin J) : Z :=
    (m l).elim ((script y₀).1 l) fun k => if e : Nonempty (C.Cell k) then e.some.1 else (script y₀).1 l
  refine ⟨fun k => C.uses k, fun k i => ∃ e : Nonempty (C.Cell k), C.kind e.some i,
    fun i k w => if e : Nonempty (C.Cell k) then C.digest i e.some (w e.some) else Classical.arbitrary _,
    fun i m k => C.want i (back m) k, fun u m k => C.lucky (glue C.cell ks g u) (back m) k ∧ ∀ i, m i ≠ some k,
    fun y => if e : (script y).2 ∈ ks ∧ ∀ i, C.uses (script y).2 i → C.cell ((script y).1 i) ∈ ks then
      some (fun i => if us : C.uses (script y).2 i then some ⟨_, e.2 i us⟩ else none, ⟨_, e.1⟩) else none,
    fun ap k i i' ⟨_, a⟩ ⟨_, b⟩ => ap _ _ _ a b, fun k i ⟨ne, e⟩ => ?_,
    fun i m m' k e => ok.later _ _ _ _ fun l _ hl => by simp only [back, e l hl], fun _ _ _ l => l.2,
    fun u m k => (mean_ind_mono _ fun _ _ l => l.1).trans (by simp only [glue_update]; exact ok.rare ..), fun u y ⟨hit, inn⟩ => ?_⟩
  · simp only [dif_pos ne]
    exact (cell_eval C.cell ν ne.some _).trans (ok.counts _ _ e).2.1
  · dsimp only
    generalize script y = s at hit inn
    obtain ⟨m, k⟩ := s
    have e : k ∈ ks ∧ ∀ i, C.uses k i → C.cell (m i) ∈ ks :=
      ⟨inn _ List.mem_cons_self (ok.last _ _ _ hit.2).1, fun i us =>
        inn _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)) (ok.counts _ _ (hit.1 i us).1).1⟩
    have one (i) (us : C.uses k i) (z : C.Cell (C.cell (m i))) : z = ⟨m i, rfl⟩ :=
      Subtype.ext ((ok.counts _ _ (hit.1 i us).1).2.2 _ z.2)
    have ne (i) : Nonempty (C.Cell (C.cell (m i))) := ⟨⟨_, rfl⟩⟩
    have eq (i) (us : C.uses k i) : back (fun i => if us : C.uses k i then some ⟨_, e.2 i us⟩ else none) i = m i := by
      simp only [back, dif_pos us, Option.elim, dif_pos (ne i), one i us]
    refine ⟨_, _, dif_pos e, ⟨ok.used _ _ _ _ (fun l us => (eq l us).symm) hit.2, fun i => ?_⟩, fun i => ?_⟩ <;>
      by_cases us : C.uses k i
    · simpa only [dif_pos us, ne_eq, Option.some.injEq, Subtype.mk.injEq] using (ok.last _ _ _ hit.2).2 i us
    · simp [us]
    · refine (if_pos us).mpr ⟨_, dif_pos us, ⟨ne i, ?_⟩, ?_⟩
      · rw [one i us (ne i).some]; exact (hit.1 i us).1
      · simp only [dif_pos (ne i)]; rw [one i us (ne i).some, ok.later i _ m k fun l ul _ => eq l ul, ← (hit.1 i us).2]
        exact congrArg _ (glue_at C.cell g u ⟨_, e.2 i us⟩ ⟨_, rfl⟩).symm
    · exact (if_neg us).mpr (dif_neg us)

theorem digestsAfter_of {apart bound} (pos : ∀ W ε M J, 0 ≤ W → 0 < M → 0 ≤ bound W ε M J) (core : CoreDigests apart bound) : DigestsAfter apart bound := by
  intro Z G K α β V RG J D C _ _ _ _ ν E a o p verify test script q d h F bad ε M b h0 hM hb hβ card ok ap tab pl imp
  obtain ⟨y₀, -⟩ := ((Core.beside (.random ν) E).law p).support_nonempty
  rw [ENNReal.ofReal_add (pos _ _ _ _ (zero_le_one.trans (one_le_work ..)) hM) hb]
  refine reduce C.cell ν tab o (win := fun g y => C.Hit g (script y).1 (script y).2) pl hβ imp
    (fun y => (script y).2 :: List.ofFn fun i => C.cell ((script y).1 i)) fun ks g B _ T Q ψ ho c okT hψ => ?_
  obtain ⟨uses, kind, digest, want, lucky, script', h₁, h₂, h₃, h₄, h₅, h₆⟩ := ok.points script y₀ ks g
  exact (Skel.score_mono _ _ _ _ fun u y => ind_mono (h₆ u y)).trans (core ks B α _ J D _ uses kind digest want lucky T Q ψ
    script' q d h ε M h0 hM card (fun u => h₁ (ap u)) h₂ h₃ h₄ h₅ c okT hψ)
theorem onChains_of {apart bound} (after : DigestsAfter apart bound) (q d h : ℕ) :
    OnChains apart (fun a o p => Player a o q d h p) (bound (Core.work q d (h + 1))) := by
  intro Z G K α V RG J D C _ _ _ _ ν E a o p test script F bad ε M b h0 hM hb hβ card ok ap tab pl imp
  exact (unchecked ν imp).1.trans_le
    (after _ _ _ _ _ _ _ J D C ν E a o p _ _ script q d h F bad ε M b h0 hM hb hβ card ok ap tab pl (unchecked ν imp).2)
theorem digests_of (core : CoreDigests True chainBound) : Digests :=
  onChains_of (digestsAfter_of (fun _ _ _ _ _ _ => by unfold chainBound; positivity) core)
theorem digestsShared_of (core : CoreDigests False sharedBound) : DigestsShared :=
  onChains_of (digestsAfter_of (fun _ _ _ _ _ _ => by unfold sharedBound; positivity) core)

theorem digestsAt : DigestsAt := fun W ε J => by
  have e : (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 := by rw [← pow_mul]
  simp only [chainBound, e, Real.sqrt_sq (show (0 : ℝ) ≤ 2 ^ 128 by positivity)]

theorem random_two (ν : (z : Z) → PMF (V z)) (ρ : (x : G) → PMF (RG x)) (ν' : (c : Z ⊕ G) → PMF (Two V RG c))
    (hl : ∀ z, ν' (.inl z) = ν z) (hr : ∀ x, ν' (.inr x) = ρ x) (p : Prog (Z ⊕ G) (Two V RG) α) :
    (Env.random ν').law p = (Core.beside (.random ν) (.random ρ)).law p := by
  let join (T : (z : Z) → Option (V z)) (T' : (x : G) → Option (RG x)) : (c : Z ⊕ G) → Option (Two V RG c) :=
    fun | .inl z => T z | .inr x => T' x
  have one (T T') : (lawWith (Env.random ν').answer p (join T T')).map Prod.fst =
      (lawWith (Core.beside (.random ν) (.random ρ)).answer p (T, T')).map Prod.fst := by
    induction p generalizing T T' with
    | ret a => simp only [lawWith, PMF.pure_map]
    | draw p k ih => simp only [lawWith, PMF.map_bind, ih]
    | ask x k ih =>
      rcases x with z | x
      · have up (v) : @update _ _ (fun a b => propDecidable (a = b)) (join T T') (.inl z) (some v) = join (update T z (some v)) T' :=
          funext fun | .inl y => by by_cases e : y = z <;> [(subst e; simp [join]); simp [join, e]] | .inr y => by simp [join]
        rcases e : T z with _ | v <;>
          simp only [lawWith, Core.beside, Env.random, join, e, PMF.map_bind, PMF.bind_map, PMF.pure_bind, hl, comp_def]
        · exact congrArg _ (funext fun v => (congrArg (fun T => (lawWith _ (k v) T).map Prod.fst) (up v)).trans (ih ..))
        · exact ih ..
      · have up (v) : @update _ _ (fun a b => propDecidable (a = b)) (join T T') (.inr x) (some v) = join T (update T' x (some v)) :=
          funext fun | .inr y => by by_cases e : y = x <;> [(subst e; simp [join]); simp [join, e]] | .inl y => by simp [join]
        rcases e : T' x with _ | v <;>
          simp only [lawWith, Core.beside, Env.random, join, e, PMF.map_bind, PMF.bind_map, PMF.pure_bind, hr, comp_def]
        · exact congrArg _ (funext fun v => (congrArg (fun T => (lawWith _ (k v) T).map Prod.fst) (up v)).trans (ih ..))
        · exact ih ..
  have e : (fun _ => none) = join (fun _ => none) fun _ => none := funext fun | .inl _ => rfl | .inr _ => rfl
  simp only [Env.law, Core.beside, Env.random, PMF.pure_bind, PMF.pure_map, e]
  exact one ..
theorem sides : Sides := fun Z G α V RG ν p => ⟨fun Ω ω tab => by
  rw [beside_law]
  refine congrArg _ (funext fun w => ?_)
  exact ((beside_law (.random ν) (.pure ()) (fun _ => tab w) p).trans (PMF.pure_bind ..)).symm,
  fun ρ ν' hl hr => random_two ν ρ ν' hl hr p⟩

theorem given_bind {β : Type} (g : Table V) (p : Prog (Z ⊕ G) (Two V RG) α) (f : α → Prog (Z ⊕ G) (Two V RG) β) :
    given g (p >>= f) = given g p >>= fun y => given g (f y) := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask x k ih => cases x <;> [exact ih _; exact congrArg _ (funext ih)]
theorem given_each {Y : Type} (g : Z → Y) : ∀ (t : ℕ) (x : Fin t → Z),
    given (RG := RG) g (each t fun i => call (R := Two (fun _ => Y) RG) (.inl (x i))) = pure fun i => g (x i)
  | 0, _ => congrArg Prog.ret (funext fun i => i.elim0)
  | t + 1, x => by
    rw [each, given_bind]
    show given g _ = _
    rw [given_bind, given_each g t]
    exact congrArg Prog.ret (funext fun i => by cases i using Fin.cases <;> rfl)
theorem work_mono (q d : ℝ) {c c' : ℝ} (h : c ≤ c') : Core.work q d c ≤ Core.work q d c' :=
  pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt h) _) 2
theorem tuplesPlain_of (after : TuplesAfter) : TuplesPlain := by
  intro X Y G RG _ _ ν t S A q d c hν hA
  let P : Places (fun _ : X => Y) Y t := ⟨fun _ _ => True, fun _ _ y => y, fun _ => unif Y⟩
  have dens : P.density S = (unif (Fin t → Y)).toOuterMeasure S := by
    rw [← Set.setOf_mem_eq (s := S), ← mean_ind, unif_pi]
    exact tsum_congr fun y => by rw [each_apply]; rfl
  have key := after X G Y _ _ _ RG (fun _ => unif Y) (.random fun x => ν (.inr x)) all all t P S (A.shadow ())
    (fun x => each t fun i => call (R := Two (fun _ => Y) RG) (.inl (x i))) (fun r => Injective r.1 ∧ r.2 ∈ S) id q d c
    (fun _ _ _ => ⟨rfl, fun y => by rw [show P.read _ _ = id from rfl, PMF.map_id]⟩) (Lifting.tabled_random ..)
    ⟨A, by
      have e₁ : Sum.elim (all : X → Bool) (all : G → Bool) = all := funext fun | .inl _ => rfl | .inr _ => rfl
      have e₂ : Sum.elim (all : X → Bool) (fun _ : G => false) = Sum.isLeft := funext fun | .inl _ => rfl | .inr _ => rfl
      rwa [e₁, e₂], fun _ _ _ => rfl⟩
    fun g _ y hy u => by
      have (x : Fin t → X) : given g (Prod.mk x <$> each t fun i => call (R := Two (fun _ => Y) RG) (.inl (x i))) = pure (x, fun i => g (x i)) :=
        (given_bind ..).trans (by rw [given_each]; rfl)
      simp only [checked, given_bind, this] at hy
      rw [show ∀ (p : Prog G RG _) f, (p >>= fun x => pure (f x)) = f <$> p from fun _ _ => rfl, law_map] at hy
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ⟨u.1, fun _ => trivial, u.2⟩
  rw [passes, ← random_two _ _ ν hν fun _ => rfl, dens] at key
  have fin : (unif (Fin t → Y)).toOuterMeasure S ≠ ⊤ := by rw [← Set.setOf_mem_eq (s := S), ← mean_ind]; exact mean_ind_ne_top _ _
  have le : Core.work q d (c + 1) ^ t ≤ Core.work q d (c + t) ^ t := by
    rcases t with _ | t
    · simp
    · exact pow_le_pow_left₀ (sq_nonneg _) (work_mono _ _ (by push_cast; linarith [t.cast_nonneg (α := ℝ)])) _
  refine le_trans (le_of_eq ?_) ((ENNReal.toReal_mono (by finiteness) key).trans ?_)
  · simp only [Env.Pr, checked, _root_.map_bind, Functor.map_map, bind_pure_comp]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans (one_le_work ..)) _)]
    exact mul_le_mul_of_nonneg_right le ENNReal.toReal_nonneg
end Vrf.Select
