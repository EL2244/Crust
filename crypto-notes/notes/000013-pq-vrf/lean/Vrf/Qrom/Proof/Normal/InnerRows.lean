import Vrf.Qrom.Proof.Normal.InnerBase
import Vrf.Math.Forced
/-! # Part (d): the game on hashed inputs against the simulator of the sample lemma -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q X Z Z' K α : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {n r : ℕ}

theorem holder_some {k : Fin n → K} {pk i} (h : holder k pk = some i) : k i = pk := by
  unfold holder at h; split_ifs at h with e; exact Option.some.inj h ▸ e.choose_spec
theorem holder_self {k : Fin n → K} (hk : Injective k) (i) : holder k (k i) = some i := by
  have e : ∃ j, k j = k i := ⟨i, rfl⟩
  rw [holder, dif_pos e, hk e.choose_spec]
/-- The hash with the values of O under the keys k. -/
def laid {U : Type} (k : Fin n → K) (O : X → Fin n → U) (z : K × X) : Prog (K × X) (fun _ => U) U :=
  (holder k z.1).elim (call z) fun i => pure (O z.2 i)
theorem laid_self {U : Type} {k : Fin n → K} (hk : Injective k) (O : X → Fin n → U) (i x) : laid k O (k i, x) = pure (O x i) := by
  simp only [laid, holder_self hk, Option.elim]
theorem law_laid {U : Type} [Fintype X] [Fintype U] [Nonempty U] (k : Fin n → K) (p : Prog (K × X) (fun _ => U) α) :
    (Env.random fun _ => unif U).law p = (unif (X → Fin n → U)).bind fun O => (Env.random fun _ => unif U).law (p.via (laid k O)) := by
  rw [law_ahead (own := fun z => (holder k z.1).map (z.2, ·)) (fun z z' f a a' => ?_) p, ← unif_map_equiv (Equiv.curry X (Fin n) U),
    PMF.bind_map]
  · refine congrArg _ (funext fun O => ?_)
    simp only [comp]; congr 2; funext z
    simp only [preset, laid]; cases holder k z.1 <;> rfl
  · obtain ⟨i, b, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨j, b', e⟩ := Option.map_eq_some_iff.1 a'
    obtain ⟨e', rfl⟩ := Prod.mk.inj e
    exact Prod.ext ((holder_some b).symm.trans (holder_some b')) e'.symm
theorem same_aside (ν : (z : Z) → PMF (V z)) {p p' : Prog (Q ⊕ Z) (Two R V) α} (e : p.Same p') : (aside ν p).Same (aside ν p') :=
  (e.serve _ _).map _
theorem pr_three {E : Env Q R} (hE : Tabled E all) {p p' p'' : Prog Q R Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, fixed g p True ≤ fixed g p' True + fixed g p'' True + .ofReal c) : E.Pr p ≤ E.Pr p' + E.Pr p'' + c := by
  have t (p : PMF Prop) := p.apply_ne_top True
  have := toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨t _, t _⟩) hc (mix_pr hE h)
  rwa [ENNReal.toReal_add (t _) (t _)] at this
theorem keyed (κ : PMF K) {a a' : K → PMF Prop} {bad : K → Prop} {c : ℝ≥0∞} (h : ∀ k, ¬ bad k → mean (a k) ind ≤ mean (a' k) ind + c) :
    κ.bind a True ≤ κ.bind a' True + κ.map bad True + c := by
  simp only [← mean_ind_true, mean_bind, mean_map]
  rw [add_right_comm, ← mean_add_const]
  exact mean_le_add_bad _ (fun k => mean_le_one _ ind_le_one) fun k _ => h k
theorem pr_keyed {E : Env Q R} (hE : Tabled E all) {c : ℝ} (hc : 0 ≤ c) {p p' : Prog Q R Prop} {κ : Prog Q R K} (bad : K → Prop)
    {a a' : ((x : Q) → R x) → K → PMF Prop} (e : ∀ g, fixed g p = (fixed g κ).bind (a g)) (e' : ∀ g, fixed g p' = (fixed g κ).bind (a' g))
    (h : ∀ g k, ¬ bad k → mean (a g k) ind ≤ mean (a' g k) ind + .ofReal c) : E.Pr p ≤ E.Pr p' + E.Pr (bad <$> κ) + c :=
  pr_three hE hc fun g => by rw [e, e', fixed_map]; exact keyed _ (h g)

variable {S : Scheme Q R} [Fintype S.In] [Nonempty S.In] [Fintype X] [Fintype S.Out] [Nonempty S.Out]
variable (S X n) in
abbrev Rep := Two (Hash R (S.PK × X) S.In) (Values S X n).Reply
/-- Answers to oracle calls, hashes and requests. -/
def answer (g : (x : Q) → Prog Z V (R x)) (H : S.PK × X → Prog Z V S.In) (out : Fin n × X → Prog Z V (Option S.Out)) :
    (c : (Q ⊕ S.PK × X) ⊕ (Values S X n).Ask) → Prog Z V (Rep X n S c)
  | .inl (.inl x) => g x
  | .inl (.inr z) => H z
  | .inr (.output e) => out e
  | .inr (.act a) => a.elim
  | .inr (.peek p) => p.elim
theorem via_answer {g H out} (f : (z : Z) → Prog Z' V' (V z)) (p : Prog _ (Rep X n S) α) : (p.via (answer g H out)).via f =
    p.via (answer (fun x => (g x).via f) (fun z => (H z).via f) fun e => (out e).via f) := by
  rw [via_via]; congr 1; funext c
  rcases c with (x | z) | e | a | p <;> first | rfl | exact a.elim | exact p.elim
variable (g : (x : Q) → R x) (k : Fin n → S.PK)
/-- The game in which the rows O hold the hashes under honest keys and the values. -/
def shown (O : X → Row S n) (p : Prog _ (Rep X n S) α) : PMF α := (Env.random fun _ => unif S.In).law
  (p.via (answer (fun x => pure (g x)) (laid k fun x i => (O x i).1) fun e => pure (O e.2 e.1).2))
/-- The game in which the value is F of the hash. -/
def play (F : Fin n → S.In → Option S.Out) (p : Prog _ (Rep X n S) α) : PMF α := (Env.random fun _ => unif S.In).law
  (p.via (answer (fun x => pure (g x)) call fun e => F e.1 <$> call (R := fun _ => S.In) (k e.1, e.2)))
theorem play_eq (hk : Injective k) (F) (p : Prog _ (Rep X n S) α) :
    play g k F p = (unif (X → Fin n → S.In)).bind fun O => shown g k (fun x i => (O x i, F i (O x i))) p := by
  rw [play, law_laid k]; congr 1; funext O
  simp only [shown, via_answer, via_pure, via_call, via_map, laid_self hk, map_pure]
theorem rows_run (A : (Fin n → S.PK) → Prog _ (Rep X n S) Prop) : (fromRows S X n).run A k = (A k).via (answer (fun x => left (left (call x)))
    (fun z => (holder k z.1).elim (left (right (call (R := fun _ => S.In) z))) fun i => (fun y => (y i).1) <$> call (Sum.inr z.2))
    fun e => (fun y => (y e.1).2) <$> call (Sum.inr e.2)) := by
  refine (congrArg (· >>= _) (serve_keep (h := (fromRows S X n).host) (s := k) ?_ (A k))).trans ((bind_map_left ..).trans (bind_pure _))
  rintro ((x | z) | e | a | p) <;> first | rfl | exact a.elim | exact p.elim
theorem rows_eq (ν : PMF (Row S n)) (A : (Fin n → S.PK) → Prog _ (Rep X n S) Prop) :
    (world (.fixed g) _ (unif S.In)).law (aside (fun _ => ν) ((fromRows S X n).run A k)) =
      (Samples.iid X ν).bind fun O => shown g k O (A k) := by
  rw [(aside_iid _ _).env_law, Env.law_sample_seq]; congr 1; funext O
  rw [world, law_beside, Env.law_fixed, fixed_aside, rows_run, via_answer, via_answer, shown]
  congr 3; funext z
  simp only [laid]; cases holder k z.1 <;> rfl
variable {A : Attacker _ _ (Rep X n S) Prop} {q d h : ℕ} (hA : A.Meets reading (Law.Plain all · 1) q d h)
include hA
theorem rows_meets (u) (hu : ∀ x, u (.inl (.inl x)) = false) : (A.inside (fromRows S X n)).Meets u (Samples.Lead all 1) q d h := by
  have := Samples.inside _ _ _ _ _ _ _ _ _ _ A (fromRows S X n) all reading u all 1 q d h 1 0 0 hA (fun c s _ => ⟨_, ?_, rfl⟩)
    (fun _ => trivial) (fun c s => Forced.calls_map _ _ _ _ ?_) fun _ _ => trivial
  · simpa using this
  · rcases c with (x | z) | e | a | p
    · exact ⟨rfl, one_pos, fun _ => trivial⟩
    · dsimp only; cases holder s z.1
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, fun _ => trivial]
    exacts [fun _ => trivial, a.elim, p.elim]
  · rcases c with (x | z) | e | a | p
    · exact ⟨by simp [hu], fun _ => trivial⟩
    · dsimp only; cases holder s z.1 <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, a.elim, p.elim]
variable (r) in
abbrev rowSim (A : Attacker _ _ (Rep X n S) Prop) (t : ℕ) := Samples.simulator (A.inside (fromRows S X n)) t ((r - t) / (2 * t)) r False
theorem rows_reads (i) : Samples.Reads ((A.inside (fromRows S X n)).tree i) (q + h) :=
  Samples.counted _ _ _ _ _ _ _ Sum.isRight _ _ _ _ (fun _ => rfl) ((rows_meets hA _ fun _ => rfl).2 i)
theorem sim_meets (l : q + h ≤ r) : (rowSim r A (q + h)).Meets Sum.isRight (Law.Plain all · 1) q d h :=
  Samples.keeps _ _ _ _ _ _ _ all _ 1 q d h _ (rows_meets hA _ fun _ => rfl) (rows_reads hA) _ _ _ (Samples.copies_le l)
theorem near (hS : Samples.Simulates) (l : q + h ≤ r) (hk : Injective k) (F : Fin n → S.In → Option S.Out) :
    let sim := (unif (Fin r → Fin n → S.In)).bind fun u =>
      fixed g (aside (fun _ => unif S.In) ((rowSim r A (q + h)).shadow (k, fun j i => (u j i, F i (u j i)))))
    let c := ENNReal.ofReal (2 * (6 * (q + h : ℕ) ^ 2 / r))
    mean (play g k F (A.shadow k)) ind ≤ mean sim ind + c ∧ mean sim ind ≤ mean (play g k F (A.shadow k)) ind + c := by
  have := le_of_within (φ := id) ((hS _ _ _ _ _ _ _ all Sum.isRight 1 q d h _ (rows_meets hA _ fun _ => rfl) (rows_reads hA)
    ((unif (Fin n → S.In)).map fun u i => (u i, F i (u i))) r False k (world (.fixed g) _ (unif S.In)) l).2
    (tabled_beside (Quantum.Lifting.tabled_fixed g _) _) _)
  rw [← (same_aside _ (inside_same hA (c := fromRows S X n) (fun _ _ _ => ⟨_, rfl⟩) k)).env_law, rows_eq, Env.law_sample_seq, iid_map, iid_map, iid_unif, iid_unif, PMF.bind_map, PMF.bind_map] at this
  simp only [world, law_beside, Env.law_fixed, comp_def, id] at this
  rw [play_eq g k hk]
  exact this
end Vrf.Qrom.Normal.Rows
