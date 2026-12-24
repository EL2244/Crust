import Quantum.Lift.Proof.Floors
import Vrf.Core.Statement.PinsNotions
import Vrf.Core.Proof.Plays
import Vrf.Core.Proof.Unique
import Vrf.Core.Proof.PinsKey
import Vrf.Core.Proof.Controls
/-! # Pins on the notions that the laws name -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
variable {Q α β : Type} {R : Q → Type}
set_option maxHeartbeats 1000000

theorem agrees : Agrees := by
  unfold Agrees; intro E
  have inj {γ : Type} {a b : γ} (h : PMF.pure a = PMF.pure b) : a = b := by
    have := congrArg (a ∈ PMF.support ·) h; simpa using this
  refine ⟨fun h => ?_, fun s => ?_, fun h => ?_, fun h => ?_⟩
  · have := h false; simp only [makes, List.foldr, call, bind, Prog.bind, pure, lawWith, E, PMF.pure_bind] at this; cases inj this
  · simp [makes, call, bind, Prog.bind, pure, lawWith, E]
  · have := h true; simp only [makes, List.foldr, call, bind, Prog.bind, pure, lawWith, E, PMF.pure_bind] at this; cases inj this
  · have := Proof.pr_eq (Proof.whole_tabled h _) (p := do pure ((← call ()) = (← call ()))) (p' := pure True) fun g => by
      simp [call, bind, Prog.bind, pure, fixed]
    rw [pr_pure, Env.Pr, ← Proof.law_via, ← Env.Pr] at this
    have e : (do pure ((← call ()) = (← call ())) : Prog Unit (fun _ => Bool) Prop).via (fun _ => (sample bit : Common.Closed Bool)) =
      sample bit >>= fun a => sample bit >>= fun b => pure (a = b) := rfl
    rw [e] at this; simp only [pr_bit, pr_pure] at this; norm_num at this
theorem meanings : Meanings := fun I Q G α β R RG o k => by
  refine ⟨fun c => forall₅_congr fun A j q d h => imp_congr_right fun _ => and_congr_right fun m => ?_,
    fun L => ⟨⟨(·.1), fun h => ⟨h, fun E _ => Proof.law_aside E _ _⟩⟩, fun h E A => congrArg (fun l : PMF Prop => (l True).toReal) (h.2 E A)⟩,
    fun _ _ _ _ => forall₄_congr fun _ _ _ _ => and_assoc, Proof.thenDo_run,
    fun game => ⟨⟨fun ⟨f, _, h⟩ => ⟨f, fun E A => by rw [h, Proof.thenDo_run]⟩, fun ⟨f, h⟩ => Proof.judged f h⟩,
      fun ⟨f, a, b⟩ => ⟨_, a, b⟩⟩⟩
  have one (l : PMF Prop) : l True = ∑' a, l a * if a then 1 else 0 := by
    rw [tsum_eq_single True fun a ha => by rw [if_neg fun t => ha (eq_true t), mul_zero], if_pos trivial, mul_one]
  have b (E : Env G RG) (M : Mixture E fun _ => true) :=
    (one _).trans (Lifting.born Unit G Prop RG E _ M (A.inside c) _ (j * k) q d 0 () (fun a => if a then 1 else 0) m)
  refine ⟨fun h E ⟨M⟩ => congrArg ENNReal.toReal ((h E M).trans (b E M).symm), fun h E M => Eq.trans ?_ (b E M)⟩
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h E ⟨M⟩)
theorem calls_rep {m : Q → Bool} {x : Q} [Nonempty (R x)] (a : α) : ∀ n N, Law.Calls m (makes (R := R) (List.replicate n x) a) N ↔ (m x → n ≤ N)
  | 0, _ => ⟨fun _ _ => Nat.zero_le _, fun _ => trivial⟩
  | n + 1, N => by
    show (_ ∧ ∀ _, Law.Calls m (makes (List.replicate n x) a) _) ↔ _
    simp only [calls_rep a n, forall_const]; cases m x <;> simp; omega
theorem plain_rep {m : Q → Bool} {x : Q} [Nonempty (R x)] (a : α) :
    ∀ n N, Law.Plain m (makes (R := R) (List.replicate n x) a) N ↔ n = 0 ∨ m x ∧ n ≤ N
  | 0, _ => ⟨fun _ => .inl rfl, fun _ => trivial⟩
  | n + 1, N => by
    show (_ ∧ _ ∧ ∀ _, Law.Plain m (makes (List.replicate n x) a) _) ↔ _
    simp only [plain_rep a n, forall_const]; cases m x <;> simp; omega
theorem makes_map (l : List Q) (a : α) (f : α → β) : f <$> makes (R := R) l a = makes l (f a) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (Prog.ask x) (funext fun _ => ih)
theorem routine (n g) (x : Bool) :
    Prod.fst <$> (call x : Prog Bool Floors.Bit _).serve (spends n g).host () = makes (List.replicate n (g x)) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Prog.ask _) (funext fun _ => ih)
theorem run_call (n g) (x : Bool) : (spends n g).run (fun _ => (fun _ => True) <$> call x) () = makes (List.replicate n (g x)) True := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Prog.ask _) (funext fun _ => ih)
theorem relays_spends {n g f on} : Relays (spends n g) f 0 on ↔ ∀ x (m : Bool → Bool), (∀ y, m y → on y) → m (g x) → n ≤ (m (f x)).toNat :=
  ⟨fun h x m hm => (calls_rep True n _).1 
      (run_call n g x ▸ h m (fun _ => (fun _ => True) <$> call x) _ hm (fun _ => ⟨le_rfl, fun _ => trivial⟩) ()),
    fun h => Proof.relays_of fun m hm => ⟨fun _ => trivial, fun x _ =>
      (congrArg (Law.Calls m · _) (makes_map _ _ _)).mpr ((calls_rep _ n _).2 (h x m hm)), fun _ _ => trivial⟩⟩
theorem spending : Spending := fun n g => by
  have caps (o : Bool → Bool) (h : o true) : (Floors.twice (I := Unit) (call true : Prog Bool Floors.Bit _) True).Caps o 1 3 2 0 :=
    ⟨Floors.mass_ground, fun _ => Floors.caps_twice.2 ⟨Proof.plain_call h le_rfl, le_rfl, le_rfl⟩⟩
  have one (f on) : Relays (spends 1 g) f 0 on ↔ ∀ x, on (g x) → f x = g x := relays_spends.trans
    ⟨fun h x o => by
      have := h x (· == g x) (fun y e => by rwa [beq_iff_eq.1 e]) (by simp)
      by_contra e; rw [beq_eq_false_iff_ne.2 e] at this; exact absurd this (by decide),
      fun h x m hm e => by rw [h x (hm _ e), e]; rfl⟩
  refine ⟨fun k => ⟨fun h => ?_, fun h => Proof.played fun x s _ => ⟨_, (plain_rep _ _ _).2 (.inr ⟨rfl, h⟩), rfl⟩⟩,
    fun a y => ⟨fun h => ?_, fun h => Proof.lifted_free (c := spends n fun _ => y) (fun x s _ => ?_) (fun _ => trivial)
      (fun _ _ e => absurd rfl e) (fun _ _ => trivial) _⟩,
    relays_spends.trans ⟨fun h => h true (fun _ => true) (fun _ _ => rfl) rfl, fun h x m _ e => by rw [id, show m x = true from e]; exact h⟩,
    one, fun f => (one f _).trans ⟨fun h => funext fun x => h x rfl, fun h x _ => h ▸ rfl⟩⟩
  · have := (Floors.caps_layers.1 ((h _ 1 3 2 0 (caps _ rfl)).1.2 ())).1
    have := (plain_rep _ _ _).1 (routine n g true ▸ this); omega
  · have := (Floors.caps_layers.1 ((h 3 2 0 (caps _ rfl)).1.1.2 ())).1
    have := (plain_rep _ _ _).1 (routine n (fun _ => y) true ▸ this)
    rcases this with e | ⟨e, l⟩
    · exact .inl e
    · rcases n with _ | n
      exacts [.inl rfl, .inr ⟨by omega, e⟩]
  · exact ⟨_, (plain_rep _ _ _).2 (h.imp_right fun h => ⟨h.2, h.1.le⟩), rfl⟩
theorem costing : Costing := fun a b c e k w => by
  simp [Scheme.Costs, calls_rep]
theorem routines : Routines := fun _ _ _ _ =>
  ⟨fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩, fun _ _ => rfl,
    fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem requests : Requests := fun _ _ =>
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩,
    fun _ A => (Proof.thenDo_run _ A ()).trans (bind_pure_comp ..),
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩
theorem refuses : Refuses := fun X Y Z => by
  refine ⟨fun m z => ?_, fun y v list x => ?_⟩
  · unfold Verifier.only; split
    · next h => rw [Option.some_inj]; exact ⟨fun e => e ▸ h.choose_spec, fun e => Finset.singleton_injective (h.choose_spec.symm.trans e)⟩
    · next h => exact ⟨(nomatch ·), fun e => absurd ⟨z, e⟩ h⟩
  · have (u : Option Y) : Verifier.only (u.elim ∅ list) = u.bind fun u => Verifier.only (list u) := by
      cases u
      · exact dif_neg fun ⟨_, e⟩ => Finset.singleton_ne_empty _ e.symm
      · rfl
    exact ⟨congrArg Prog.ret (this _), congrArg Prog.ret (this _)⟩
theorem values : Values := fun _ _ _ _ _ _ _ _ h => h
theorem passing : Passing := by
  refine ⟨fun Q R S n b s => ⟨?_, fun i j l x m a => ?_⟩, ?_, ?_⟩
  · rintro (e | (_ | _) | p) <;> rfl
  · by_cases h : s.1 i ∈ l ∧ s.1 j ∈ l
    exacts [(congrArg (Prod.fst <$> ·) (if_pos h)).trans (if_pos h).symm, (congrArg (Prod.fst <$> ·) (if_neg h)).trans (if_neg h).symm]
  all_goals simp [Ring.Matched]
theorem rounding : Rounding := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
theorem needsMore : NeedsMore := by
  unfold NeedsMore; dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · play [Scheme.refused, pr_pure]; exact fun _ e => by cases e
  · play [Scheme.refused, pr_pure]
  · play [Scheme.refused, pr_pure]
  · play [Scheme.refused, pr_pure]
  · play [System.pseudorandom, System.test, System.tested, System.checks, System.note, pr_point, pr_pure, ← bind_pure_comp]
  · play [System.pseudorandom, System.test, System.tested, System.checks, System.note, pr_point, pr_pure, ← bind_pure_comp]
  · play [System.pseudorandom, System.test, System.tested, System.checks, System.note, pr_point, pr_pure, ← bind_pure_comp]
  · play [System.pseudorandom, System.test, System.tested, Scheme.quits, pr_point, pr_pure, ← bind_pure_comp]
  · play [System.pseudorandom, System.test, System.tested, Scheme.quits, pr_point, pr_pure, ← bind_pure_comp]
  · play []
  · play []
  · exact ((limits Unit Unit Bool _ _ 0 1 le_rfl zero_le_one).2 _ _ 2).2 ⟨fun _ _ _ => rfl, by simp, by simp, by simp, by simp⟩
  · have : Verifier.only ({true, false} : Finset Bool) = none := dif_neg (by decide)
    simp [Scheme.gapAt, Scheme.fails, Verifier.seen, this, pr_one]
theorem needsPremises : NeedsPremises := by
  unfold NeedsPremises; dsimp only
  refine ⟨⟨fun g => ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Env.Pr, Env.law_fixed]; simp [call, bind, Prog.bind, pure, fixed]
  · simp [Env.Pr, Env.law, call, bind, Prog.bind, pure, lawWith, PMF.pure_map]
  · simp [Verifier.escapes, Verifier.seen, menu, anyOf, pr_zero]
  · have : Verifier.only ({true, false} : Finset Bool) = none := dif_neg (by decide)
    simp [Verifier.wrong, Verifier.Menu.truth, menu, anyOf, pr_one, this]
  · play [each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · play [System.pseudorandom, System.test, System.tested, System.checks, each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · play []
  · play [System.pseudorandom, System.test, System.tested, System.checks, pr_point, pr_pure, ← bind_pure_comp]
theorem needsWork : NeedsWork := by
  unfold NeedsWork; intro S U A
  refine ⟨⟨⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun n h => ?_⟩
  have l := (h 0 0 0 ⟨by simp [A, Quantum.mass], fun _ => ⟨le_rfl, fun _ => trivial⟩⟩).1.2 fun _ => ()
  have a : 1 ≤ n + 0 := l.1
  have b : 1 ≤ n + 0 - 1 := (l.2 true).1
  have c : 1 ≤ n + 0 - 1 - 1 := ((l.2 true).2 true).1
  omega
end Vrf.Core.Pins
