import ConcreteGap.Circuit.Opening

/-!
# The rest of a stage, and the whole protocol

The parties compare their routes switch by switch. Then each packs the symbols of the successful visits and hashes them to
the next seed. After the last stage, the seed is the key.

This file is the top of the folder. `Makes` says that bits are computed with a given number of gates, by a circuit that is printed
in polynomial time, and `Session` puts two parties into one circuit. The steps of the protocol are in `Preparation`, `Opening`
and this file, and `Cost` adds up their gates.
-/

noncomputable section
namespace ConcreteGap.Family
open Complexity Circuit Layout Parameters
open Finset hiding ext box

variable {F : Family} {ι : Type} [Coded ι] {Γ : Scope F.Side ι} {t : ℕ → ℕ} {j : ℕ}

theorem Comparing.within {ι' : Type} [Coded ι'] {Γ' : Scope F.Side ι'} {n : ℕ} (h : F.Comparing Γ j n)
    (inside : Within F.code Γ' F.code Γ fun a => a) : F.Comparing Γ' j n :=
  ⟨h.toTalking.within inside, h.regular.within, h.passes.within, h.taken.within⟩

section
variable (hj : j < F.S.K) {n : ℕ}
include hj

/-- Each party decides whether to tell the truth about the next switch. -/
theorem Comparing.discloses (h : F.Comparing Γ j n) (hn : n < F.S.depth j) :
    F.Decides Γ j (fun k => (F.p k).spentCost j n) (·.Discloses · j · · n) := by
  have hN := F.known_buckets j
  have deeper := F.wired.2 j hj
  have clear (m) (hm : m ≤ j) : Test (counted F.code) (Γ.loop fun a => (F.p a.n).buckets j)
      (fun p => ∑ k ∈ range m, if meet (F.S.word k) (F.S.word j) = n then crossCost F.S.toLayout (F.p p.1.n).a k j + 1 else 0)
      fun p => (F.p p.1.n).Passes p.1.run.talk j p.2 (p.1.run.talk j p.2) n ∧
        ∀ k < m, meet (F.S.word k) (F.S.word j) = n → ¬(F.p p.1.n).Crosses p.1.run.talk k j p.2 (p.1.run.talk j p.2) := by
    induction m with
    | zero => exact .is (h.passes.get fun p => p.2) (by simp)
    | succ k ih =>
      by_cases here : meet (F.S.word k) (F.S.word j) = n <;>
        simp only [sum_range_succ, Nat.forall_lt_succ_right, here, ite_true, ite_false, false_imp_iff, true_imp_iff,
          and_true, ← and_assoc]
      swap; exact ih (by omega)
      refine Test.op (· ∧ ¬·) (ih (by omega)) (Test.crosses (c := fun p => p.1.run.talk) F.known_layout.weaken
        (h.heard.slice _ (fun p i => (p.2, i)) fun p live i hi => ⟨live.2, by simpa [F.label_eq, here] using hi⟩)
        ((h.past k hm).slice _ (fun p i => (p.2 / 2 ^ (F.S.depth k - F.S.depth j), i))
          fun p live i hi => ⟨?_, ?_⟩) (deeper k hm) .var)
      · simpa only [F.depth_eq] using
          (F.valid p.1.n).cover_lt (F.lt_K (lt_trans hm hj) _) (by simpa only [F.depth_eq] using deeper k hm) live.2
      · simpa only [talkLength, F.depth_eq] using hi
  refine .as (Vec.of _ (clear j le_rfl)) (fun a _ β hβ => ?_) (by simp [spentCost, crossCost, F.word_eq, F.label_eq, F.depth_eq])
  simp only [(F.valid a.n).discloses_iff (n := n) (F.lt_K hj _) (by simpa only [F.depth_eq] using deeper) hβ
    (by rwa [F.depth_eq]), F.word_eq]

open Classical in
/-- What a party says about one switch. -/
theorem Comparing.turn (h : F.Comparing Γ j n) (hn : n < F.S.depth j) (discloses : F.Decides Γ j free (·.Discloses · j · · n))
    (X : Party) :
    Mat F.code (Γ.assume (·.party = X)) (fun a => (F.p a.n).buckets j * 4) (fun a => (F.p a.n).buckets j) (fun _ => 1)
      fun a β i => a.run.talk j β (2 * (F.p a.n).a + (F.S.label j).length + 2 * n + X.toNat + i) := by
  have hN := F.known_buckets j
  have hlam := F.known_lam
  refine .as (Mat.entries (fun a => (F.p a.n).buckets j) (fun _ => 1) (Bit.choose (discloses.get fun p => p.1.2)
    (Bit.add (h.taken.get fun p => (p.1.2, (F.p p.1.1.n).lam + (F.S.depth j - (n + 1))))
      (Bit.const fun _ => (F.S.word j).getD n 0))
    (h.coins.get fun p => (X, 11, [], j, p.1.2, n)))) fun a live ⟨β, i⟩ ⟨(hβ : β < _), hi⟩ => ?_
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  have stage := F.lt_K hj a.n
  simp only [← F.depth_eq a.n, ← F.word_eq a.n, ← F.label_eq a.n] at hn ⊢
  exact .trans (if_ctx_congr .rfl (fun told => by rw [a.run.taken_setting _ stage hβ hn told, show a.party = X from live.2])
    fun _ => (spareTurn_eq _ stage hβ X hn).symm) ((a.run.follows stage hβ).turn X n hn).symm

/-- The parties compare one more switch. -/
theorem Comparing.next (h : F.Comparing Γ j n) (hn : n < F.S.depth j) (session : Session Γ t) :
    ∃ (ι' : Type) (_ : Coded ι') (Γ' : Scope F.Side ι'),
      Session Γ' (fun k => t k + (F.p k).buckets j * (2 * (F.p k).spentCost j n + 18)) ∧ F.Comparing Γ' j (n + 1) := by
  have hN := F.known_buckets j
  have := F.known_a
  have hA : PTime enc fun n => (F.p n).a := F.numbers.fst
  obtain ⟨Γ₁, session, inside, discloses⟩ := session.compute (h.discloses hj hn)
  replace h := h.within inside
  obtain ⟨_, _, Γ₂, session, inside, talking⟩ := h.say hj session alice (fun _ => 1) (fun _ => 4) (h.turn hj hn discloses alice)
    (fun k => by simp only [talkLength, F.label_eq, F.depth_eq]; omega) (by ptime) (.const 1)
  replace h := h.within inside
  replace discloses : F.Decides Γ₂ j free (·.Discloses · j · · n) := discloses.within
  obtain ⟨_, _, Γ₃, session, inside, talking⟩ := talking.say hj session bob (fun _ => 1) (fun _ => 4) (h.turn hj hn discloses bob)
    (fun k => by simp only [talkLength, F.label_eq, F.depth_eq]; omega) (by ptime) (.const 1)
  have passes : F.Decides Γ₃ j (fun _ => 2) (·.Passes · j · · (n + 1)) :=
    .as (Vec.of (fun a => (F.p a.n).buckets j) (Test.and (discloses.get fun p => p.2)
      (Test.eq (talking.heard.get fun p => (p.2, 2 * (F.p p.1.n).a + (F.S.label j).length + 2 * n))
        (talking.heard.get fun p => (p.2, 2 * (F.p p.1.n).a + (F.S.label j).length + 2 * n + 1)))))
      (by simp [passes_succ, Layout.turn, F.label_eq])
  exact ⟨_, _, _, (session.both passes).mono fun k => by dsimp only; linarith, talking.within inferInstance, h.regular.within,
    .last, h.taken.within⟩

/-- The hash of the common symbols. -/
theorem Comparing.digest (h : F.Comparing Γ j (F.S.depth j)) :
    Vec F.code Γ (fun a => (F.p a.n).buckets j +
      (compactCost ((F.p a.n).windows j) ((F.p a.n).stage j).μ (F.S.stage j).κ (F.p a.n).lam +
        hashCost ((F.p a.n).stage j).hash ((F.p a.n).arrayLength j) ((F.p a.n).seedLength (j + 1))))
      (fun a => (F.p a.n).seedLength (j + 1)) fun a => ((F.p a.n).stage j).hash.apply ((F.p a.n).arrayLength j)
        (pad (a.run.seed j).2.1) ((F.p a.n).array a.run.talk j (a.run.talk j) a.run.transcript.2.1) := by
  classical
  have hN := F.known_buckets j
  have hlam := F.known_lam
  have hμ := F.known (F.μ j)
  have hdegree := (F.known_hash j).F.degree
  have hwindows : PTime F.code fun a => (F.p a.n).windows j := by simp only [windows, F.κ_eq]; ptime
  have hlength : PTime F.code fun a => (F.p a.n).arrayLength j := by simp only [arrayLength, F.κ_eq]; ptime
  have successful : Vec F.code Γ (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).buckets j)
      fun a β => bitOf ((F.p a.n).Successful a.run.talk j β (a.run.talk j β)) :=
    .as (Vec.of (fun a => (F.p a.n).buckets j) (Test.and (h.regular.get fun p => p.2) (h.passes.get fun p => p.2)))
      (by simp [Successful, Passes, F.depth_eq])
  refine let_bits flags := successful;
    let_bits array := Vec.compact (F.S.stage j).κ
      (fun a => (F.p a.n).arrayLength j * ((F.p a.n).stage j).hash.F.degree) flags (h.taken.block _ _ fun _ β i => (β, i))
      (fun a => ⟨?_, (F.rows_fit _).2⟩) hN hwindows hμ hlam (by ptime);
    Vec.hash (F.known_hash j) hlength (fun a => ?_)
      (.as h.hashSeed.within (range := by simp [hashLength, F.lt_K hj, Hash.seedLength])) (.is array fun a _ i _ => ?_)
      (F.known ((F.ptime_samplerLength _).addNat ((F.ptime_hashLength _).addNat (F.ptime_samplerLength _))))
  · rw [windows, F.κ_eq, mul_assoc, mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.mul_pos (F.masks_fit _ j hj).μ_pos (Nat.two_pow_pos _))).le
  · have fits := F.hash_fits a.n j hj
    exact ⟨fits.fieldF.degree_pos, fits.fieldV.degree_pos, fits.fits.2.2.1⟩
  · simp only [Parameters.array, F.κ_eq]
    exact sum_congr rfl fun β hβ => if_ctx_congr .rfl (fun success =>
      a.run.taken_symbol _ (F.lt_K hj _) (mem_range.1 hβ) (F.valid _)
        (by simpa only [F.word_eq, F.forks_eq, F.depth_eq] using F.word_mem hj) success.1 (Nat.mod_lt _ (F.rows_fit _).2))
      fun _ => rfl

/-- **One stage.** -/
theorem Ready.next (ready : F.Ready Γ j) (session : Session Γ t) : ∃ (ι' : Type) (_ : Coded ι') (Γ' : Scope F.Side ι'),
    Session Γ' (fun n => t n + (F.p n).stageCost j) ∧ F.Ready Γ' (j + 1) := by
  have compared (m) (hm : m ≤ F.S.depth j) : ∃ (ι' : Type) (_ : Coded ι') (Γ' : Scope F.Side ι'),
      Session Γ' (fun k => t k + 2 * (F.p k).masksCost j +
        (F.p k).buckets j * ((F.p k).openingCost j + ∑ n ∈ range m, (2 * (F.p k).spentCost j n + 18))) ∧ F.Comparing Γ' j m := by
    induction m with
    | zero => exact ready.opening hj session
    | succ m ih =>
      obtain ⟨_, _, _, session, h⟩ := ih (by omega)
      obtain ⟨_, _, _, session, h⟩ := h.next hj hm session
      exact ⟨_, _, _, session.mono fun k => by rw [sum_range_succ]; linarith, h⟩
  obtain ⟨_, _, Γ₁, session, h⟩ := compared _ le_rfl
  obtain ⟨Γ₂, session, inside, digest⟩ := session.compute (h.digest hj)
  replace h := h.within inside
  have := F.known (F.ptime_samplerLength (j + 1))
  have := F.known (F.ptime_hashLength (j + 1))
  simp only [seedLength] at digest
  have sampler : Vec F.code Γ₂ (fun a => (F.p a.n).samplerLength (j + 1)) (fun a => (F.p a.n).samplerLength (j + 1))
      fun a => pad (a.run.seed (j + 1)).1 :=
    .as (Vec.of (fun a => (F.p a.n).samplerLength (j + 1)) (Bit.add (digest.get fun p => p.2) (h.offset.get fun p => p.2)))
      fun a _ i hi => by simp only [pad_of_lt _ hi, Run.seed, Parameters.seed]; rfl
  refine ⟨_, _, _, (session.both sampler).mono fun n => ?_, h.coins.within, h.orders.within, fun k hk => (h.sheets k hk).within,
    Nat.forall_lt_succ_right.2 ⟨fun k hk => (h.past k hk).within, ?_⟩, .last,
    .is (digest.slice _ fun a i => (F.p a.n).samplerLength (j + 1) + i) fun a _ i hi => ?_,
    .is (digest.slice _ fun a i => (F.p a.n).samplerLength (j + 1) + ((F.p a.n).hashLength (j + 1) + i)) fun a _ i hi => ?_⟩
  · simp only [stageCost, visitCost, digestCost, F.κ_eq, F.depth_eq]; linarith
  · simp only [talkLength, F.label_eq, F.depth_eq]; exact h.heard.within
  all_goals simp only [pad_of_lt _ hi, Run.seed, Parameters.seed]; rfl

end

variable (F) in
/-- **The parties' circuit.** For each size, a circuit that implements the protocol is printed in polynomial time. -/
theorem implemented : ∃ P : ℕ → Protocol 128, PTime enc P ∧ ∀ n, (P n).size ≤ (F.p n).size ∧ (F.p n).ImplementedBy (P n) := by
  have stages (j) (hj : j ≤ F.S.K) : ∃ (ι : Type) (_ : Coded ι) (Γ : Scope F.Side ι),
      Session Γ (fun n => (F.p n).preparationCost + ∑ k ∈ range j, (F.p n).stageCost k) ∧ F.Ready Γ j := by
    induction j with
    | zero => exact F.prepare
    | succ j ih =>
      obtain ⟨_, _, _, session, ready⟩ := ih (by omega)
      simpa only [sum_range_succ, add_assoc] using ready.next hj session
  obtain ⟨_, _, Γ, session, ready⟩ := stages _ le_rfl
  have key : Vec F.code Γ free (fun _ => 128) fun a => pad (a.run.seed F.S.K).1 :=
    .as ready.sampler (range := by simp [samplerLength, F.K_eq])
  have hnames : PTime enc fun n => (F.p n).names := by
    have : PTime enc fun n => (F.p n).a := F.numbers.fst
    have : PTime enc fun n => 2 ^ (F.p n).a := F.numbers.snd.fst
    have : PTime enc fun n => (F.p n).columns := F.numbers.snd.snd.fst
    have : PTime enc fun n => (F.p n).lam := F.numbers.snd.snd.snd.fst
    have : PTime enc fun n => (F.p n).W := F.numbers.snd.snd.snd.snd
    have := F.ptime_samplerLength 0
    have := F.ptime_samplerLength 1
    have := F.ptime_hashLength 0
    have union {κ : Type} [DecidableEq κ] (s : Finset κ) {f : ℕ → κ → Finset Name} (h : ∀ k, PTime enc (f · k)) :
        PTime enc fun n => s.biUnion (f n) := by
      induction s using Finset.induction_on with
      | empty => exact .const ∅
      | insert k s _ ih => simpa only [biUnion_insert] using (h k).union ih
    simp only [names, published, F.K_eq, F.classes_eq, F.forks_eq, F.buckets_eq, F.depth_eq, F.label_eq, F.code_eq, box]
    exact .union (.union (.union (by ptime) (union _ fun j => by ptime)) (union _ fun y => by ptime)) (union _ fun y => by ptime)
  obtain ⟨P, printed, right⟩ := (session.both key).finish _ hnames.sorted
  refine ⟨P, printed, fun n => ?_⟩
  obtain ⟨coins, gates, shown, fit, runs⟩ := right n
  choose wire isProj same using fit
  refine ⟨Nat.add_le_add (by simpa [coins] using (F.p n).card_names_le) (by simpa [F.K_eq] using gates), _, fun τ v => wire v τ,
    law_coinsOf (fun c => mem_sorted.2) coins, (IsProj.pi isProj).hasCirc, fun x m sends => ?_⟩
  obtain ⟨transcript, keys⟩ := runs x ⟨_, m, sends⟩ rfl
  exact ⟨funext fun v => (transcript v).trans (same v _), fun X => funext fun i => (keys X i).trans (by
    dsimp only [Parameters.key]; rw [F.K_eq]; rfl)⟩

end ConcreteGap.Family
