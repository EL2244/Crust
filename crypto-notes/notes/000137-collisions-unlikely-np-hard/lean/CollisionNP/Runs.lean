import CollisionNP.OneQuery
import CollisionNP.Protocol
import Shared.Probability.Concentration.Hoeffding

/-!
# Whole runs (Section 10.4)

With certified samplers for each draw, the lottery tells a run that probably accepts from one that hardly ever does.
Repetition sharpens this, until Merlin can prove the probability of acceptance to within any inverse polynomial.

The paper repeats the algorithm one copy after another. Here the copies run side by side, since a batch of draws is one draw.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-- Independent copies of a Markov chain. -/
theorem steps_pi {σ : Type} (step : σ → Law σ) (start : σ) (R Q : ℕ) :
    (Law.pure fun _ : Fin R => start).steps (fun v => Law.pi fun i => step (v i)) Q =
      ((Law.pure start).steps step Q).iid (Fin R) := by
  induction Q with
  | zero => exact (Law.pi_pure _).symm
  | succ Q ih => rw [Law.steps_succ, ih]; exact (Law.pi_bind _ fun _ => step).symm

/-- With enough samples, the frequency of an event tells a probability above `(k + 1) / G` from one below `k / G`. -/
theorem frequency_test {σ : Type} (μ : Law σ) (F : σ → Prop) [DecidablePred F] (G Q : ℕ) (k : ℤ) :
    let R := 400 * (G + 1) ^ 2 * (Q + 1)
    let passes := (μ.iid (Fin R)).pr fun v => R * (2 * k + 1) ≤ (2 * G * #{i | F (v i)} : ℕ)
    (k + 1 ≤ G * μ.pr F → 1 / 2 ≤ passes) ∧ (G * μ.pr F < k → passes ≤ 1 / (100 * (Q + 1))) := by
  intro R passes
  have : NeZero R := ⟨by simp [R]⟩
  have pos : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_neZero R)
  let far (v : Fin R → σ) : Prop := 1 / (2 * (G + 1)) ≤ |(#{i | F (v i)} : ℝ) / R - μ.pr F|
  have rare : (μ.iid (Fin R)).pr far ≤ 1 / (100 * (Q + 1)) := by
    have tail := Law.hoeffding_frequency (ι := Fin R) (ε := 1 / (2 * (G + 1))) μ F (by positivity)
    rw [Fintype.card_fin, show (2 * R * (1 / (2 * (G + 1))) ^ 2 : ℝ) = 200 * (Q + 1) by
      simp only [R]; push_cast; field_simp; norm_num] at tail
    refine tail.trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith [Real.add_one_le_exp (200 * (Q + 1))]
  have near (v : Fin R → σ) (h : ¬far v) : |2 * G * (#{i | F (v i)} / R - μ.pr F)| ≤ 1 := by
    have := (lt_div_iff₀ (by positivity)).1 (not_le.1 h)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * G)]
    linarith [abs_nonneg ((#{i | F (v i)} : ℝ) / R - μ.pr F)]
  have test (c : ℕ) : R * (2 * k + 1) ≤ (2 * G * c : ℕ) ↔ (2 * k + 1 : ℝ) ≤ 2 * G * (c / R) := by
    rw [← mul_div_assoc, le_div_iff₀' pos, ← Int.cast_le (R := ℝ)]
    push_cast
    rfl
  refine ⟨fun yes => le_trans ?_ (Law.pr_mono _ (E := (¬far ·)) fun v h => (test _).2 ?_),
    fun no => le_trans (Law.pr_mono _ fun v h => not_not.1 fun close => ?_) rare⟩
  · have : (1 / (100 * (Q + 1)) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Q.cast_nonneg (α := ℝ)])
    rw [Law.pr_not]
    linarith
  · linarith [(abs_le.1 (near v h)).1]
  · linarith [(abs_le.1 (near v close)).2, (test _).1 h]

variable {α : Type} {e : α → Tree}

section Chains

variable {σ : α → Type} [∀ a, Coded (σ a)] {step : ∀ a, σ a → Law (σ a)} {start : ∀ a, σ a} {accept : ∀ a, σ a → Prop}
  {Q : α → ℕ} (hstep : Drawable (ext e σ) fun s => step s.1 s.2) (short : Bounded e σ) (hσ : Recognized e σ)
  (hstart : PTime e start) (haccept : PDec (ext e σ) fun s => accept s.1 s.2) (hQ : PTime e Q)

include hstep short hσ hstart haccept hQ

/-- **The protocol.** Arthur sends the accurate strings and the lotteries, and Merlin replies with a whole run. -/
theorem amProvable_chain :
    let p (a : α) := ((Law.pure (start a)).steps (step a) (Q a)).pr (accept a)
    AMProvable e (fun a => 1 / 2 ≤ p a) fun a => p a ≤ 1 / (100 * (Q a + 1)) := by
  obtain ⟨W, ⟨S⟩⟩ := hstep.exists_twoSamplers (E := fun a => 200 * (Q a + 1) ^ 2) short hσ (by ptime) fun _ => by positivity
  let _ := S.coded
  have lottery := amProvable_of_two_samplers (accept := fun w => accept (W.input w)) (short.pull _ W.reads)
    (hσ.pull _ W.reads) S.short S.read (hstart.pull _ W.reads) (haccept.pull _ (W.reads_forget σ)) (hQ.pull _ W.reads)
    S.sampler₁ S.sampler₂
  simp only [S.together] at lottery
  exact W.descends lottery

/-- Merlin can prove how likely a chain of draws is to accept, to within any inverse polynomial. -/
theorem provableBelow_chain : ProvableBelow e fun a => ((Law.pure (start a)).steps (step a) (Q a)).pr (accept a) := by
  classical
  refine ⟨⟨_, .const 1, fun a => by rw [abs_of_nonneg (Law.pr_nonneg _ _), Nat.cast_one]; exact Law.pr_le_one _ _⟩, ?_⟩
  let R (x : Σ _ : α, ℕ × ℤ) : ℕ := 400 * (x.2.1 + 1) ^ 2 * (Q x.1 + 1)
  have hR : PTime (ext e fun _ => ℕ × ℤ) R := by unfold R; ptime
  have copy : PTime (ext (ext (ext e fun _ => ℕ × ℤ) fun x => Fin (R x) → σ x.1) fun v => Fin (R v.1))
      fun i => i.1.2 i.2 := by ptime
  have copies : Drawable (ext (ext e fun _ => ℕ × ℤ) fun x => Fin (R x) → σ x.1)
      fun v => Law.pi fun i => step v.1.1 (v.2 i) :=
    .pi (hstep.pull (fun i : Σ v : Σ x, Fin (R x) → σ x.1, Fin (R v.1) => ⟨i.1.1.1, i.1.2 i.2⟩)
      (PTree.self.fst.fst.fst.node copy)) hR.weaken
  have protocol := amProvable_chain (step := fun x (v : Fin (R x) → σ x.1) => Law.pi fun i => step x.1 (v i))
    (start := fun x _ => start x.1) (accept := fun x v => R x * (2 * x.2.2 + 1) ≤ (2 * x.2.1 * #{i | accept x.1 (v i)} : ℕ))
    copies (by ptime) (by ptime) (by ptime) (by polytime) hQ.weaken
  simp only [steps_pi] at protocol
  exact protocol.mono (fun x => (frequency_test _ (accept x.1) x.2.1 (Q x.1) x.2.2).1)
    fun x => (frequency_test _ (accept x.1) x.2.1 (Q x.1) x.2.2).2

end Chains

/-! ## Processes with a history -/

section Processes

variable {A : Type}

theorem process_succ (next : List A → Law A) (k : ℕ) :
    process next (k + 1) = (process next k).bind fun l => (next l).map fun b => l ++ [b] := rfl

theorem mem_support_process_succ {next : List A → Law A} {k : ℕ} {l' : List A} :
    l' ∈ (process next (k + 1)).support ↔ ∃ l ∈ (process next k).support, ∃ b ∈ (next l).support, l ++ [b] = l' := by
  simp only [process_succ, Law.mem_support_bind, Law.mem_support_map]

/-- A property that each outcome inherits from the earlier ones holds for all of them. -/
theorem process_invariant {next : List A → Law A} {p : A → Prop} {k : ℕ}
    (step : ∀ l, l.length < k → (∀ b ∈ l, p b) → ∀ b ∈ (next l).support, p b) :
    ∀ j ≤ k, ∀ l ∈ (process next j).support, l.length = j ∧ ∀ b ∈ l, p b
  | 0, _ => by simp [process]
  | j + 1, le => fun _ h => by
    obtain ⟨l, hl, b, hb, rfl⟩ := mem_support_process_succ.1 h
    obtain ⟨length, all⟩ := process_invariant step j (by omega) l hl
    exact ⟨by simp [length], List.forall_mem_append.2 ⟨all, by simpa using step l (by omega) all b hb⟩⟩

/-- A process as a Markov chain on the histories that are `allowed`. It stays put where the process would leave them. -/
def restrictedStep (next : List A → Law A) (allowed : List A → Prop) [DecidablePred allowed] (s : Subtype allowed) :
    Law (Subtype allowed) :=
  (next s.1).map fun b => if h : allowed (s.1 ++ [b]) then ⟨_, h⟩ else s

theorem process_eq_steps {next : List A → Law A} {allowed : List A → Prop} [DecidablePred allowed] (start : allowed [])
    {k : ℕ} (stays : ∀ j ≤ k, ∀ l ∈ (process next j).support, allowed l) :
    process next k = ((Law.pure ⟨[], start⟩).steps (restrictedStep next allowed) k).map Subtype.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    replace ih := ih fun j h => stays j (Nat.le_succ_of_le h)
    rw [process_succ, Law.steps_succ, Law.bind_map, ih, Law.map_bind]
    refine Law.bind_congr_support _ fun s hs => ?_
    have possible : s.1 ∈ (process next k).support := ih ▸ Law.mem_support_map.2 ⟨s, hs, rfl⟩
    rw [restrictedStep, Law.map_map]
    exact Law.map_congr_support _ fun b hb => by
      rw [dite_eq_left (stays _ le_rfl _ (mem_support_process_succ.2 ⟨_, possible, b, hb, rfl⟩))]

/-- Merlin can prove how likely a process of draws is to accept, to within any inverse polynomial. -/
theorem provableBelow_process [Coded A] {next : α → List A → Law A} {accept : α → List A → Prop}
    {rounds b : α → ℕ} (hnext : Drawable (ext e fun _ => List A) fun x => next x.1 x.2) (hA : Recognized e fun _ => A)
    (hrounds : PTime e rounds) (haccept : PDec (ext e fun _ => List A) fun x => accept x.1 x.2) (hb : PBound e b)
    (short : ∀ a l, l.length < rounds a → (∀ y ∈ l, codeLength y ≤ b a) → ∀ y ∈ (next a l).support, codeLength y ≤ b a) :
    ProvableBelow e fun a => (process (next a) (rounds a)).pr (accept a) := by
  obtain ⟨c, hc, le⟩ := hb.exists_ptime
  let allowed (a : α) (l : List A) : Prop := l.length ≤ rounds a ∧ ∀ y ∈ l, codeLength y ≤ c a
  have check : PDec (ext e fun _ => List A) fun l => allowed l.1 l.2 := by unfold allowed; ptime
  have start (a : α) : allowed a [] := by simp [allowed]
  have small : SmallIf e allowed := .list hrounds.pbound ⟨c, hc.pbound, fun _ y h => codeLength_eq y ▸ h⟩
  have step : Drawable (ext e fun a => Subtype (allowed a)) fun s => restrictedStep (next s.1) (allowed s.1) s.2 :=
    (hnext.pull (e' := ext e fun a => Subtype (allowed a)) (fun s => ⟨s.1, s.2.1⟩) .self).map (by polytime)
  refine (provableBelow_chain (start := fun a => ⟨[], start a⟩) (accept := fun a s => accept a s.1) step
    (small.imp fun _ h => ⟨h.1, fun a s => h.2 a s.1 s.2⟩) (hA.list.subtype check) (by ptime) (by polytime) hrounds).congr
    fun a => congrArg (Law.pr · (accept a)) (process_eq_steps (start a) fun j hj l hl => ?_)
  obtain ⟨rfl, all⟩ := process_invariant (short a) j hj l hl
  exact ⟨hj, fun y hy => (all y hy).trans (le a)⟩

end Processes

/-! ## Reductions -/

/-- A reduction's queries are short, so the answers that are drawn for them are short. -/
theorem Reduction.short_answers {Q A : Type} [Coded α] [Coded Q] [Coded A] (R : Reduction α Q A) {ν : Q → Law A}
    (hν : Drawable enc ν) : ∃ b, PBound enc b ∧ ∀ x l, l.length < R.algorithm.rounds x →
      ∀ y ∈ (ν (R.algorithm.query x l)).support, codeLength y ≤ b x := by
  obtain ⟨c, shortQuery⟩ := R.algorithm_polyTime.short
  obtain ⟨size, hsize, shortAnswer⟩ := hν.short
  obtain ⟨b, hb, le⟩ := PBound.uniform (e := (enc : α × List Bool → Tree)) (m := fun _ q => size q)
    (k := fun x => (codeLength x + 1) ^ c) (hsize.pull _ PTime.var) (by ptime)
  exact ⟨b, hb, fun x l h y hy => (shortAnswer _ y hy).trans (le x _ ((codeLength_eq _).ge.trans (shortQuery x l h)))⟩

/-- Merlin can prove a lower bound on the average over an algorithm's coins. -/
theorem ProvableBelow.mean_coins {F : α × List Bool → ℝ} {m : α → ℕ} [Coded α] (h : ProvableBelow enc F) (hm : PolyTime m) :
    ProvableBelow enc fun a => (unif (Fin (m a) → Bool)).ex fun ρ => F (a, List.ofFn ρ) := by
  have := hm.ptime
  have input : PTime (ext enc fun a => Fin (m a) → Bool) fun ρ => (ρ.1, List.ofFn ρ.2) := by ptime
  exact .mean (F := fun a ρ => F (a, List.ofFn ρ)) (h.pull _ input) (.strings Bool hm.ptime)

/-- If Merlin can prove how likely each verdict is, then he can prove both answers. -/
theorem Decides.inAMAndCoAM [Coded α] {verdict : α → Law Bool} {L : PromiseProblem α} {δ : ℝ} (h : Decides verdict L δ)
    (bounded : δ < 1 / 2) (provable : ∀ b, ProvableBelow enc fun x => (verdict x).pr (· = b)) : InAMAndCoAM L := by
  have gap : δ < 1 - δ := by linarith
  have other (x : α) (b : Bool) (h : (verdict x).pr (· = !b) ≤ δ) : 1 - δ ≤ (verdict x).pr (· = b) := by
    rw [Law.pr_congr _ (F := (¬· = b)) fun c => by cases b <;> simp, Law.pr_not] at h
    linarith
  exact ⟨(((provable true).amProvable gap).mono (fun x hx => other x true (h.1 x hx)) h.2).inAM,
    AMProvable.inAM (L := L.compl) (((provable false).amProvable gap).mono (fun x hx => other x false (h.2 x hx)) h.1)⟩

end CollisionNP
