import StatelessSigner.DistributedCoins
import StatelessSigner.CounterSkip
import StatelessSigner.QuantumForgeryBound
/-! A quantum program with classical queries is a distribution on strategies; forgery_sum_keys for it. -/
open Finset BigOperators Classical
namespace HashSigs
namespace QuantumForgery
variable {Q A O : Type} {R : Reg Q A}
/-- At every node the set of queries made so far meets I; at most n queries; none is quantum. -/
def Cl (I : (Q → Prop) → Prop) : Prog R O → (Q → Prop) → ℕ → Prop
  | .done _, s, _ => I s
  | .meas _ _ _ nx, s, n => I s ∧ ∀ i, Cl I (nx i) s n
  | .qry _, _, _ => False
  | .ask q nx, s, n => ∃ m, n = m + 1 ∧ ∀ a, Cl I (nx a) (fun y => q = y ∨ s y) m
theorem mix [Fintype A] [Nonempty O] (I) (p : Prog R O) : ∀ s n (ψ : R.St), Cl I p s n →
    ∃ (C : Type) (_ : Fintype C) (μ : C → ℝ) (T : C → Tree Q A O), (∀ c, 0 ≤ μ c) ∧ ∑ c, μ c = 1 ∧
      (∀ c F, ((T c).tr F).length ≤ n ∧ I fun y => s y ∨ y ∈ (T c).tr F) ∧
      ∀ F (E : O → (Q → Prop) → Prop) θ, asked θ = s → prob (fun _ => F) (fun o η => E o (asked η)) p θ ψ ≤
        ‖ψ‖ ^ 2 * ∑ c, μ c * ind (E ((T c).val F) fun y => s y ∨ y ∈ (T c).tr F) := by
  induction p with
  | done o =>
    intro s n ψ h
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => .ret o, by simp, by simp, by simpa [Tree.tr] using fun _ => show I s from h, ?_⟩
    rintro F E θ rfl
    simp [prob, tot, Tree.tr, Tree.val, mul_comm]
  | qry p ih => exact fun _ _ _ h => h.elim
  | meas k K hK nx ih =>
    intro s n ψ h
    choose C fC μ T a b c d using fun i => ih i s n (K i ψ) (h.2 i)
    have w : ∀ i, ‖ψ‖ ^ 2 * (‖K i ψ‖ ^ 2 / ‖ψ‖ ^ 2) = ‖K i ψ‖ ^ 2 := fun i => by
      by_cases z : ψ = 0
      · simp [z]
      · field_simp
    have r : 0 ≤ 1 - ∑ i, ‖K i ψ‖ ^ 2 / ‖ψ‖ ^ 2 := by
      rw [← sum_div]; linarith [div_le_one_of_le₀ (hK ψ) (by positivity)]
    refine ⟨Option (Σ i, C i), inferInstance, fun x => x.elim (1 - ∑ i, ‖K i ψ‖ ^ 2 / ‖ψ‖ ^ 2)
      fun x => ‖K x.1 ψ‖ ^ 2 / ‖ψ‖ ^ 2 * μ x.1 x.2, fun x => x.elim (.ret (Classical.arbitrary _)) fun x => T x.1 x.2,
      ?_, ?_, ?_, fun F E θ e => ?_⟩
    · rintro (_ | x)
      exacts [r, mul_nonneg (by positivity) (a _ _)]
    · simp [Fintype.sum_option, Fintype.sum_sigma, ← mul_sum, b]
    · rintro (_ | x) F
      · simpa [Tree.tr] using h.1
      · exact c _ _ _
    · refine (sum_le_sum (s := univ) fun i _ => d i F E θ e).trans ?_
      rw [Fintype.sum_option, Fintype.sum_sigma, mul_add, mul_sum]
      refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mul_nonneg r (ind_nonneg _))) (le_of_eq ?_)
      simp only [Option.elim_some, mul_assoc, ← mul_sum]
      simp only [mul_sum (a := ‖ψ‖ ^ 2), ← mul_assoc, w]
  | ask q nx ih =>
    rintro s _ ψ ⟨m, rfl, h⟩
    choose C fC μ T a b c d using fun x => ih x _ m ψ (h x)
    have sh : ∀ l : List Q, (fun y => s y ∨ y ∈ q :: l) = fun y => (q = y ∨ s y) ∨ y ∈ l := fun l => by
      funext y; simp only [List.mem_cons, eq_comm (a := y), eq_iff_iff]; tauto
    refine ⟨∀ x, C x, inferInstance, fun z => ∏ x, μ x (z x), fun z => .ask q fun x => T x (z x),
      fun z => prod_nonneg fun _ _ => a _ _, by rw [← Fintype.prod_sum]; simp [b], fun z F => ?_, ?_⟩
    · simp only [Tree.tr, sh, List.length_cons, Nat.add_le_add_iff_right]; exact c _ _ _
    · rintro F E θ rfl
      have := d (F q) F E ((q, F q) :: θ) (funext fun y => propext (asked_cons _ _ _))
      simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add, Tree.tr, Tree.val, sh] at this ⊢
      refine this.trans (le_of_eq ?_)
      congr 1
      let g := fun x (z : C x) => ind (E ((T x z).val F) fun y => (q = y ∨ asked θ y) ∨ y ∈ (T x z).tr F)
      have k := Fintype.prod_sum fun x (z : C x) => μ x z * if x = F q then g x z else 1
      simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true] at k
      rw [← k, prod_eq_single (F q) (fun x _ e => by simp [e, b]) (by simp)]
      simp [g]
end QuantumForgery
namespace Tree
variable {Q A O : Type} (T : Tree Q A O) (pad : Q) [Nonempty O]
def res : List (Q × A) → Tree Q A O
  | [] => T
  | e :: θ => match res θ with
    | .ask _ k => k e.2
    | r => r
def adv (θ : List (Q × A)) : Q := match T.res θ with
  | .ask q _ => q
  | _ => pad
noncomputable def out (θ : List (Q × A)) : O := match T.res θ with
  | .ret o => o
  | _ => Classical.arbitrary _
theorem run_res (F : Q → A) (n) (h : (T.tr F).length ≤ n) : let θ := run (T.adv pad) (fun _ => F) n
    T.out θ = T.val F ∧ ∀ y, y ≠ pad → (asked θ y ↔ y ∈ T.tr F) := by
  have : ∀ j, let θ := run (T.adv pad) (fun _ => F) j
      (T.res θ).val F = T.val F ∧ ((T.res θ).tr F).length ≤ (T.tr F).length - j ∧
      ∀ y, y ≠ pad → (asked θ y ∨ y ∈ (T.res θ).tr F ↔ y ∈ T.tr F) := by
    intro j
    induction j with
    | zero => simp [run, res, asked]
    | succ j ih =>
      simp only [run, res, adv, asked_cons] at ih ⊢
      generalize run _ _ j = θ at ih ⊢
      cases k : T.res θ <;> simp only [k, tr, val, List.length_cons, List.mem_cons] at ih ⊢
      · exact ⟨ih.1, by simp, fun y e => by rw [← ih.2.2 y e]; simp [e.symm]⟩
      · exact ⟨ih.1, by omega, fun y e => by rw [← ih.2.2 y e]; tauto⟩
  obtain ⟨a, b, c⟩ := this n
  simp only [out]
  generalize run _ _ n = θ at a b c ⊢
  cases k : T.res θ <;> simp only [k, tr, val, List.length_cons] at a b c ⊢
  · exact ⟨a, by simpa using c⟩
  · omega
end Tree
namespace Par
open QuantumForgery _root_.HashSigs.MarkingChances _root_.HashSigs.MarkingChances.Setup
variable {Γ Val Out U Seed K P O M R : Type} {π : Par Γ Val Out Val} [Inhabited Γ] [Inhabited Val]
  [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R]
  [Fintype Val] [Finite Out] [Inhabited R] [Nonempty Seed] [Nonempty K] [Nonempty U] [Nonempty M] [Nonempty P]
instance : Finite π.Body := Finite.of_injective (fun b : π.Body => (b.fs, b.fp, b.ctr, b.xs, b.path)) (by
  rintro ⟨⟩ ⟨⟩ h; simpa using h)
instance : Nonempty π.Body := ⟨⟨default, default, default, default, default⟩⟩
instance : Finite (GAns π Seed P R) := Finite.of_surjective
  (Sum.elim (fun x : Out × P => GAns.key x.1 x.2) (Sum.elim GAns.sig GAns.seed)) (by
    rintro (_ | _ | _)
    exacts [⟨.inl (_, _), rfl⟩, ⟨.inr (.inl _), rfl⟩, ⟨.inr (.inr _), rfl⟩])
/-- forgery_sum_keys for a quantum forger: its chance is bounded by the advantages of the reductions run on
a distribution μ of strategies. Against every oracle, that distribution gives each event of the output and of the
queries to Sign and Corrupt at least the chance that the program gives it. -/
theorem forgery_bound_quantum_form (G : Reg (MarkingChances.Qry (π.ty U Seed K P O M R Unit)) (GAns π Seed P R))
    (p : QuantumForgery.Prog G (U × M × P × R × π.Body)) (ψ : G.St) (hψ : ‖ψ‖ = 1) (n Q : ℕ)
    (h : Cl (fun s => ∀ u, Set.ncard {x : O × M | s (.sign u x.1 x.2)} ≤ Q) p (fun _ => False) n) :
    ∃ (C : Type) (_ : Fintype C) (μ : C → ℝ) (A : Forger π U Seed K P O M R C), (∀ c, 0 ≤ μ c) ∧ ∑ c, μ c = 1 ∧
      A.n = n ∧ (∀ f (E : _ → (_ → Prop) → Prop),
        prob (fun _ => f) (fun x θ => E x fun y => (∀ u, y ≠ .pub u) ∧ asked θ y) p [] ψ ≤ ∑ c, μ c *
          let θ := run (A.adv c) (fun _ => f) n; ind (E (A.out c θ) fun y => (∀ u, y ≠ .pub u) ∧ asked θ y)) ∧
      ∀ (W : π.Wide) (F : Fns π Seed K P O M R) (z : Γ), let Z := setup W F A z
      𝔼 sd : U → Seed, prob (fun _ => F.game sd) (fun f θ => π.Vf F.Hc F.H8 (F.vk (sd f.1)) f.2.1 f.2.2 ∧
          ¬ asked θ (.corrupt f.1) ∧ ∀ o, ¬ asked θ (.sign f.1 o f.2.1)) p [] ψ ≤
        (mean μ fun c => cr Z.Htop (Z.fix c).redCr) + ∑ u, Z.termsM u (π.skip W z) μ ∧
      ∀ c, (Z.fix c).Rules (π.skip W z) Q := by
  have := Fintype.ofFinite (GAns π Seed P R)
  obtain ⟨C, fC, μ, T, a, b, c, d⟩ := mix _ p _ n ψ h
  let pad : MarkingChances.Qry (π.ty U Seed K P O M R Unit) := .pub (Classical.arbitrary U)
  let A : Forger π U Seed K P O M R C := ⟨fun c => (T c).adv pad, fun c => (T c).out, n⟩
  refine ⟨C, fC, μ, A, a, b, rfl, fun f E => ?_, fun W F z => ?_⟩
  · refine (d f (fun x s => E x fun y => (∀ u, y ≠ .pub u) ∧ s y) [] (by funext; simp [asked])).trans (le_of_eq ?_)
    simp only [hψ, one_pow, one_mul]
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨e1, e2⟩ := (T x).run_res pad f n (c x _).1
    simp only [A, e1, false_or]
    congr 3
    funext y
    exact propext (and_congr_right fun g => (e2 y (g _)).symm)
  intro Z
  have m := Z.forgery_bound_dist (π.skip W z) μ a W.w_pos (Q := Q) fun x f u => ?_
  · refine ⟨le_trans ?_ m.1, m.2⟩
    refine (expect_le_expect fun sd _ => d (F.game sd) (fun f s => π.Vf F.Hc F.H8 (F.vk (sd f.1)) f.2.1 f.2.2 ∧
      ¬ s (.corrupt f.1) ∧ ∀ o, ¬ s (.sign f.1 o f.2.1)) [] (by funext; simp [asked])).trans ?_
    simp only [hψ, one_pow, one_mul]
    rw [expect_sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_expect]
    refine mul_le_mul_of_nonneg_left (le_trans (pr_snd (Ω := Unit) _).ge (pr_le' ?_)) (a x)
    rintro ⟨_, sd⟩ k
    obtain ⟨e1, e2⟩ := (T x).run_res pad (F.game sd) n (c x _).1
    refine (wins_iff W F A z (x, sd)).1 ?_
    simp only [Fns.Wins, A, e1]
    exact ⟨k.1, fun g => k.2.1 (.inr ((e2 _ (by simp [pad])).1 g)),
      fun o g => k.2.2 o (.inr ((e2 _ (by simp [pad])).1 g))⟩
  · have e := ((T x).run_res pad (fun q => down (f q)) n (c x _).1).2
    rw [run_map down ((T x).adv pad) (fun _ => f) _ n fun _ _ => rfl] at e
    simp only [asked_map] at e
    refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun y => ?_)) ((c x fun q => down (f q)).2 u)
    exact (e _ (by simp [pad])).trans (by simp)
end Par
end HashSigs
