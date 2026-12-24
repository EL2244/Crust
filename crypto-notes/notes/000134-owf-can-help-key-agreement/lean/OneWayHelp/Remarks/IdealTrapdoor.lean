import OneWayHelp.Remarks.Trapdoor
import OneWayHelp.Separation.Efficient
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.Ideal.RandomOracle
import Shared.Cryptography.Ideal.Simulation

/-!
# Trapdoor functions can be secure

This shows that the hypothesis of Remark 8.3 can be met. A random function turns trapdoors into descriptions, and every
description has its own random permutation.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Shared Filter Function Topology

variable {ℓ m q : ℕ}

/-- A random permutation is one-way. -/
theorem randomPermutation_oneWay {A : Str ℓ → QueryAlg (Str ℓ) (Str ℓ) (Str ℓ)} (hA : ∀ y, (A y).AtMost q) :
    ((unif (Str ℓ)).ex fun v => (unif (Equiv.Perm (Str ℓ))).pr fun σ => (A (σ v)).run σ = v) ≤
      ((q + 1) ^ 2 + 2 * (q + 1)) / 2 ^ ℓ := by
  have card : (Nat.card (Str ℓ) : ℝ) = 2 ^ ℓ := by rw [Nat.card_eq_fintype_card, card_str]; push_cast; rfl
  have each (v : Str ℓ) : ((unif (Equiv.Perm (Str ℓ))).pr fun σ => (A (σ v)).run σ = v) ≤
      ((randomOracle (Str ℓ) (Str ℓ)).pr fun O => O ((A (O v)).run O) = O v) + (q + 1) ^ 2 / 2 ^ ℓ := by
    have few : HasQueries (fun O : Str ℓ → Str ℓ => (A (O v)).run O) (1 + q) :=
      (HasQueries.query v).bind fun y => (hA y).hasQueries
    have close := (queryIndist_switching (X := Str ℓ) (1 + q)).close few (· = v)
    rw [Law.pr_map, Law.pr_map, pr_law] at close
    have weaker : ((randomOracle (Str ℓ) (Str ℓ)).pr fun O => (A (O v)).run O = v) ≤
        (randomOracle (Str ℓ) (Str ℓ)).pr fun O => O ((A (O v)).run O) = O v := Law.pr_mono _ fun O h => congrArg O h
    have pairs : ((1 + q).choose 2 / Fintype.card (Str ℓ) : ℝ) ≤ (q + 1) ^ 2 / 2 ^ ℓ := by
      rw [← Nat.card_eq_fintype_card, card, Nat.add_comm]
      exact div_le_div_of_nonneg_right (mod_cast Nat.choose_le_pow ..) (by positivity)
    linarith [(abs_sub_le_iff.1 close).2]
  refine (Law.ex_mono _ each).trans ?_
  rw [Law.ex_add, Law.ex_const]
  refine (add_le_add (randomOracle_oneWay hA) le_rfl).trans_eq ?_
  rw [card]
  ring

/-- The trapdoor function that is given by a function on trapdoors and a permutation for each description. -/
def Trapdoor.ideal (G : Str m → Str m) (π : Str m → Equiv.Perm (Str ℓ)) : Trapdoor ℓ m where
  gen := G
  eval p := substring 0 m (π p.1 p.2)
  invert p := (π (G p.1)).symm (substring 0 ℓ p.2)

/-- The same, except that it does not invert the function with the description `g`. -/
def Trapdoor.blinded (G : Str m → Str m) (π : Str m → Equiv.Perm (Str ℓ)) (g : Str m) : Trapdoor ℓ m :=
  { Trapdoor.ideal G π with invert := fun p => if G p.1 = g then 0 else (Trapdoor.ideal G π).invert p }

section
variable {A : Str m × Str m → QueryAlg (Query (Trapdoor ℓ m)) (Answer (Trapdoor ℓ m)) (Str ℓ)} (hA : ∀ p, (A p).AtMost q)
include hA

/-- Few queries do not find a trapdoor. -/
theorem pr_finds_trapdoor (π : Str m → Equiv.Perm (Str ℓ)) (v : Str ℓ) :
    ((unif (Str m)).ex fun t => (unif (Str m → Str m)).pr fun G => ∃ p, G p.1 = G t ∧
      Sum.inr (.inr p) ∈ (A (G t, substring 0 m (π (G t) v))).asked (ask (Trapdoor.ideal G π))) ≤ 2 * (q + 1) / 2 ^ m := by
  have card : (Nat.card (Str m) : ℝ) = 2 ^ m := by rw [Nat.card_eq_fintype_card, card_str]; push_cast; rfl
  let C : Query (Trapdoor ℓ m) → QueryAlg (Str m) (Str m) (Answer (Trapdoor ℓ m)) :=
    Sum.elim (fun t => .ask t fun g => .ret (.inl g)) <|
      Sum.elim (fun p => .ret (.inr (.inl (substring 0 m (π p.1 p.2))))) fun p =>
        .ask p.1 fun g => .ret (.inr (.inr ((π g).symm (substring 0 ℓ p.2))))
  have one (x) : (C x).AtMost 1 := by rcases x with _ | _ | _ <;> simp [C]
  have runs (G : Str m → Str m) : (fun x => (C x).run G) = ask (Trapdoor.ideal G π) :=
    funext fun x => by rcases x with _ | _ | _ <;> rfl
  let B (g : Str m) : QueryAlg (Str m) (Str m) (Str m) :=
    ((A (g, substring 0 m (π g v))).subst C).withTrace.map fun r => ((r.2.find? (·.2 = g)).map Prod.fst).getD 0
  have few (g : Str m) : (B g).AtMost q :=
    QueryAlg.AtMost.bind (n := 0) (((hA _).subst one).mono (Nat.mul_one q).le).withTrace fun _ => QueryAlg.atMost_ret _
  refine (Law.ex_mono _ fun t => Law.pr_mono _ ?_).trans ((randomOracle_oneWay few).trans_eq (by rw [card]; ring))
  rintro G ⟨p, same, asked⟩
  have seen : (p.1, G t) ∈ ((A (G t, substring 0 m (π (G t) v))).subst C).trace G := by
    refine QueryAlg.mem_trace.2 ⟨?_, same⟩
    rw [QueryAlg.asked_subst, runs]
    exact List.mem_flatMap.2 ⟨_, asked, List.mem_cons_self⟩
  obtain ⟨e, found⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, seen, by simp⟩ :
    ((((A (G t, substring 0 m (π (G t) v))).subst C).trace G).find? (·.2 = G t)).isSome)
  simp only [B, QueryAlg.run_map, QueryAlg.run_withTrace, found, Option.map_some, Option.getD_some]
  exact (QueryAlg.mem_trace.1 (List.mem_of_find?_eq_some found)).2.trans (by simpa using List.find?_some found)

/-- Without a trapdoor, they face a random permutation. -/
theorem pr_inverts_blinded (G : Str m → Str m) (g : Str m) :
    ((unif (Str m → Equiv.Perm (Str ℓ))).ex fun π => (unif (Str ℓ)).pr fun v =>
      (A (g, substring 0 m (π g v))).run (ask (Trapdoor.blinded G π g)) = v) ≤ ((q + 1) ^ 2 + 2 * (q + 1)) / 2 ^ ℓ := by
  rw [unif_fun, Law.ex_pi_update _ g]
  refine Law.ex_le_const _ fun π => ?_
  let C (σ : Str ℓ → Str ℓ) : Query (Trapdoor ℓ m) → Answer (Trapdoor ℓ m) :=
    Sum.map G (Sum.map (fun p => substring 0 m (if p.1 = g then σ p.2 else π p.1 p.2)) (Trapdoor.blinded G π g).invert)
  have one (x) : HasQueries (C · x) 1 := by
    rcases x with t | p | p
    · exact .const _
    · exact (HasQueries.query p.2).map (β := Answer (Trapdoor ℓ m)) fun y =>
        Sum.inr (Sum.inl (substring 0 m (if p.1 = g then y else π p.1 p.2)))
    · exact .const (α := Answer (Trapdoor ℓ m)) (Sum.inr (Sum.inr ((Trapdoor.blinded G π g).invert p)))
  have runs (σ : Equiv.Perm (Str ℓ)) : C σ = ask (Trapdoor.blinded G (update π g σ) g) := by
    funext x
    rcases x with t | p | p
    · rfl
    · refine congrArg (fun y => (Sum.inr (Sum.inl (substring 0 m y)) : Answer (Trapdoor ℓ m))) ?_
      by_cases same : p.1 = g <;> simp [same]
    · refine congrArg (fun y => (Sum.inr (Sum.inr y) : Answer (Trapdoor ℓ m))) ?_
      by_cases same : G p.1 = g <;> simp [Trapdoor.blinded, Trapdoor.ideal, same]
  choose D few simulates using fun y : Str ℓ => ((hA (g, substring 0 m y)).hasQueries.comp one).mono (Nat.mul_one q).le
  refine le_of_eq_of_le ?_ (randomPermutation_oneWay few)
  simp only [simulates, runs, update_self]
  exact Law.ex_comm ..

/-- So they do not invert. -/
theorem ex_inverted_le (le : ℓ ≤ m) : ((unif ((Str m → Str m) × (Str m → Equiv.Perm (Str ℓ)))).ex fun L =>
    (Trapdoor.ideal L.1 L.2).inverted fun p => (A p).run (ask (Trapdoor.ideal L.1 L.2))) ≤
      ((q + 1) ^ 2 + 4 * (q + 1)) / 2 ^ ℓ := by
  let found (G : Str m → Str m) (π : Str m → Equiv.Perm (Str ℓ)) (t : Str m) (v : Str ℓ) : Prop :=
    ∃ p, G p.1 = G t ∧ Sum.inr (.inr p) ∈ (A (G t, substring 0 m (π (G t) v))).asked (ask (Trapdoor.ideal G π))
  let wins (G : Str m → Str m) (π : Str m → Equiv.Perm (Str ℓ)) (t : Str m) (v : Str ℓ) : Prop :=
    (A (G t, substring 0 m (π (G t) v))).run (ask (Trapdoor.blinded G π (G t))) = v
  have split (G π) : ((Trapdoor.ideal G π).inverted fun p => (A p).run (ask (Trapdoor.ideal G π))) ≤
      ((unif _).ex fun t => (unif _).pr (found G π t)) + (unif _).ex fun t => (unif _).pr (wins G π t) := by
    rw [Trapdoor.inverted, ex_law, ← Law.ex_add]
    refine Law.ex_mono _ fun t => Law.pr_le_add _ fun v h => or_iff_not_imp_left.2 fun unseen => ?_
    refine (QueryAlg.run_congr ?_).trans h
    rintro (_ | _ | p) asked
    · rfl
    · rfl
    · exact congrArg (fun y => (Sum.inr (Sum.inr y) : Answer (Trapdoor ℓ m))) (ite_eq_right fun same => unseen ⟨p, same, asked⟩)
  have first : ((unif _).ex fun G => (unif _).ex fun π => (unif _).ex fun t => (unif _).pr (found G π t)) ≤
      2 * (q + 1) / 2 ^ ℓ := by
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun π => ?_
    have order : ((unif _).ex fun G => (unif _).ex fun t => (unif _).pr (found G π t)) =
        (unif _).ex fun v => (unif _).ex fun t => (unif _).pr fun G => found G π t v :=
      (Law.ex_comm ..).trans ((Law.ex_congr _ fun t => Law.ex_comm ..).trans (Law.ex_comm ..))
    exact order.trans_le (Law.ex_le_const _ fun v => (pr_finds_trapdoor hA π v).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two le)))
  have second : ((unif _).ex fun G => (unif _).ex fun π => (unif _).ex fun t => (unif _).pr (wins G π t)) ≤
      ((q + 1) ^ 2 + 2 * (q + 1)) / 2 ^ ℓ :=
    Law.ex_le_const _ fun G => (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun t => pr_inverts_blinded hA G (G t))
  rw [ex_unif_pair]
  refine (Law.ex_mono _ fun G => Law.ex_mono _ fun π => split G π).trans ?_
  simp only [Law.ex_add]
  exact (add_le_add first second).trans_eq (by ring)

end

theorem Within.atMost {Q A Y : Type} {P : Q → Prop} {n : ℕ} {a : QueryAlg Q A Y} (h : Within P n a) : a.AtMost n := by
  induction h with
  | ret n y => exact QueryAlg.atMost_ret y
  | ask _ _ ih => exact QueryAlg.atMost_ask_succ.2 ih

/-- An efficient adversary asks few queries. -/
theorem BlackBoxPPT.exists_queryAlg {Ω : Type} [Oracle Ω] {Θ : ℕ → Type} [∀ n, Oracle (Θ n)]
    [∀ n, Nonempty (Answer (Θ n))] {A : Ω → ∀ n, Law (Θ n)} (hA : BlackBoxPPT A)
    (short : Bounded enc fun n => Query (Θ n)) :
    ∃ q, PolyBounded q ∧ ∀ n, ∃ (coins : ℕ) (B : Ω → Str coins → Θ n), (∀ O, A O n = law (B O)) ∧
      ∀ r x, ∃ a : QueryAlg (Query Ω) (Answer Ω) (Answer (Θ n)), a.AtMost (q n) ∧ ∀ O, a.run (ask O) = ask (B O r) x := by
  obtain ⟨coins, F, few, time, draws⟩ := hA
  obtain ⟨c, machine⟩ := time.exists_queryAlg
  have few := few.ptime
  obtain ⟨m, hm, coinLength⟩ : Bounded enc fun n => Str (coins n) := by polytime
  obtain ⟨k, hk, queryLength⟩ := short
  have poly := polyBounded_of_pbound ((PBound.size.add ((hm.add hk).add (.const 1))).add (.const 1))
  refine ⟨fun n => ((enc n).size + (m n + k n + 1) + 1 + 1) ^ c, by fun_prop,
    fun n => ⟨coins n, fun O => F O n, fun _ => draws _ n, fun r x => ?_⟩⟩
  obtain ⟨a, within, runs⟩ := machine ⟨n, r, x⟩
  let tag (y : Answer (Θ n)) : Σ n, Σ _ : Str (coins n), Answer (Θ n) := ⟨n, r, y⟩
  have injective : Injective tag := fun _ _ h => by simpa [tag] using h
  refine ⟨a.map (invFun tag), QueryAlg.AtMost.bind (n := 0) (within.atMost.mono (Nat.pow_le_pow_left ?_ c))
    fun _ => QueryAlg.atMost_ret _, fun O => by rw [QueryAlg.run_map, runs]; exact leftInverse_invFun injective _⟩
  rw [codeLength_eq]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_left
    (Nat.succ_le_succ (Nat.add_le_add (coinLength n r) (queryLength n x))) _))

/-- The random choices at one length. -/
def IdealLayer (c ℓ : ℕ) : Type := (Str (ℓ ^ c) → Str (ℓ ^ c)) × (Str (ℓ ^ c) → Equiv.Perm (Str ℓ))

instance (c ℓ : ℕ) : Finite (IdealLayer c ℓ) := inferInstanceAs (Finite (_ × _))
instance (c ℓ : ℕ) : Nonempty (IdealLayer c ℓ) := inferInstanceAs (Nonempty (_ × _))
instance (c ℓ : ℕ) : TopologicalSpace (IdealLayer c ℓ) := ⊥
instance (c ℓ : ℕ) : DiscreteTopology (IdealLayer c ℓ) := ⟨rfl⟩

/-- Relative to some oracle, injective trapdoor functions are secure. -/
theorem trapdoor_can_be_secure {c : ℕ} (pos : 0 < c) : ∃ T, (TDF c).Implements T ∧ (TDF c).SecureRelativeTo T T := by
  have room (ℓ : ℕ) : ℓ ≤ ℓ ^ c := Nat.le_self_pow pos.ne' ℓ
  let T (ω : ∀ ℓ, IdealLayer c ℓ) (ℓ : ℕ) : Trapdoor ℓ (ℓ ^ c) := .ideal (ω ℓ).1 (ω ℓ).2
  let random (S : Finset ℕ) : Law (∀ ℓ, IdealLayer c ℓ) := (Law.pi fun ℓ : S => unif (IdealLayer c ℓ)).map (fillIn S)
  have := countable_adversaries (Ω := (TDF c).Candidate) (Θ := (TDF c).Adversary) fun _ => injective_id
  have (n : ℕ) : Nonempty (Answer ((TDF c).Adversary n)) := ⟨(0 : Str n)⟩
  choose q poly coins B draws a few runs using
    fun A : {A : (TDF c).Candidate → ∀ n, Law ((TDF c).Adversary n) // BlackBoxPPT A} =>
      A.2.exists_queryAlg (by polytime : Bounded enc fun n : ℕ => Str (n ^ c) × Str (n ^ c))
  have layer (ω : ∀ ℓ, IdealLayer c ℓ) (ℓ : ℕ) : ∀ᶠ ω' in 𝓝 ω, ω' ℓ = ω ℓ :=
    ((IsLocallyConstant.iff_continuous _).2 (continuous_apply ℓ)).eventually_eq ω
  have near {α : Type} (ω : ∀ ℓ, IdealLayer c ℓ) (a : QueryAlg (Query (TDF c).Candidate) (Answer (TDF c).Candidate) α) :
      ∀ᶠ ω' in 𝓝 ω, a.run (ask (T ω')) = a.run (ask (T ω)) := by
    induction a with
    | ret y => exact .of_forall fun _ => rfl
    | ask x k ih =>
      filter_upwards [layer ω x.1, ih (ask (T ω) x)] with ω' same rest
      have : ask (T ω') x = ask (T ω) x := congrArg
        (fun L : IdealLayer c x.1 => (⟨x.1, ask (Trapdoor.ideal L.1 L.2) x.2⟩ : Σ ℓ, Answer (Trapdoor ℓ (ℓ ^ c)))) same
      rw [QueryAlg.run_ask, QueryAlg.run_ask, this, rest]
  refine ((HoldsExcept.negligible (ρ := random)
    (fun A n ω => (unif _).ex fun r => (T ω n).inverted (B A n (T ω) r))
    (fun _ _ _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (fun A n => ?_)
    fun A => ?_).exists (by norm_num)).elim fun ω secure => ⟨T ω, fun ℓ t v => ?_, fun A hA d => ?_⟩
  rotate_left 2
  · simp only [T, Trapdoor.ideal, substring_substring (room ℓ), Equiv.symm_apply_apply]
  · have same (n : ℕ) : A (T ω) n = _ := draws ⟨A, hA⟩ n (T ω)
    simpa only [TDF, same, ex_law] using secure ⟨A, hA⟩ d
  · refine ((IsLocallyConstant.iff_eventually_eq _).2 fun ω => ?_).continuous
    filter_upwards [layer ω n, eventually_all.2 fun r => eventually_all.2 fun p : Str (n ^ c) × Str (n ^ c) =>
      near ω (a A n r p)] with ω' same rest
    exact Law.ex_congr _ fun r => congrArg₂ Trapdoor.inverted
      (congrArg (fun L : IdealLayer c n => Trapdoor.ideal L.1 L.2) same)
      (funext fun p => (runs A n r p _).symm.trans ((rest r p).trans (runs A n r p _)))
  · refine ⟨fun n => (q A n + 1) ^ 2 + 4 * (q A n + 1), by have := poly A; fun_prop, fun n => ?_⟩
    filter_upwards [eventually_ge_atTop {n}] with S drawn
    replace drawn : n ∈ S := Finset.singleton_subset_iff.1 drawn
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun r => ?_
    rw [Law.ex_map, Law.ex_pi_update _ ⟨n, drawn⟩]
    refine Law.ex_le_const _ fun t => ?_
    have fill (L : IdealLayer c n) : T (fillIn S (update t ⟨n, drawn⟩ L)) = update (T (fillIn S t)) n (.ideal L.1 L.2) := by
      funext ℓ
      by_cases same : ℓ = n
      · subst same
        simp only [T, fillIn_of_mem _ drawn, update_self]
      · by_cases mem : ℓ ∈ S
        · simp only [T, update_of_ne same, fillIn_of_mem _ mem,
            update_of_ne (mt Subtype.ext_iff.1 same : (⟨ℓ, mem⟩ : S) ≠ ⟨n, drawn⟩)]
        · simp only [T, update_of_ne same, fillIn_of_notMem _ mem]
    let C (O : Query (Trapdoor n (n ^ c)) → Answer (Trapdoor n (n ^ c))) (x : Query (TDF c).Candidate) :
        Answer (TDF c).Candidate :=
      ⟨x.1, update (β := fun ℓ => Query (Trapdoor ℓ (ℓ ^ c)) → Answer (Trapdoor ℓ (ℓ ^ c)))
        (fun ℓ => ask (T (fillIn S t) ℓ)) n O x.1 x.2⟩
    have one (x : Query (TDF c).Candidate) : HasQueries (C · x) 1 := by
      obtain ⟨ℓ, x⟩ := x
      by_cases same : ℓ = n
      · subst same
        simp only [C, update_self]
        exact (HasQueries.query x).map _
      · simp only [C, update_of_ne same]
        exact .const _
    have simulated (X : Trapdoor n (n ^ c)) : C (ask X) = ask (update (T (fillIn S t)) n X) := by
      funext ⟨ℓ, x⟩
      refine congrArg (Sigma.mk ℓ) ?_
      by_cases same : ℓ = n
      · subst same
        simp only [update_self]
      · simp only [update_of_ne same]
    choose D short simulates using fun p => ((few A n r p).hasQueries.comp one).mono (Nat.mul_one _).le
    refine le_of_eq_of_le (Law.ex_congr _ fun L => ?_) ((ex_inverted_le short (room n)).trans ?_)
    · rw [fill, update_self]
      exact congrArg _ (funext fun p => ((simulates p _).trans
        ((congrArg (a A n r p).run (simulated _)).trans (runs A n r p _))).symm)
    · push_cast
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end OneWayHelp
