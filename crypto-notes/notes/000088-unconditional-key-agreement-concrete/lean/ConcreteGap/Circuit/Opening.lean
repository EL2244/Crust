import ConcreteGap.Circuit.Preparation

/-!
# The opening of a stage

All buckets of the class are visited side by side. Alice sends a position, Bob a tile, and Alice a label, each under its mask.
Then each party takes the symbol and the settings from the place that was named.
-/

noncomputable section
namespace ConcreteGap.Family
open Complexity Circuit Layout Parameters
open Finset hiding ext

variable {F : Family} {ι : Type} [Coded ι] {Γ : Scope F.Side ι} {t : ℕ → ℕ} {j : ℕ}

variable (F Γ) in
/-- Both parties know the first `m` bits of every visit of stage `j`, and all its masks. -/
structure Talking (j : ℕ) (m : ℕ → ℕ) : Prop extends F.Ready Γ j where
  masks : Mat F.code Γ free (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).talkLength j)
    fun a => (F.p a.n).masks j (a.run.seed j).1
  heard : Mat F.code Γ free (fun a => (F.p a.n).buckets j) (fun a => m a.n) fun a => a.run.talk j

variable {m : ℕ → ℕ}

theorem Talking.within {ι' : Type} [Coded ι'] {Γ' : Scope F.Side ι'} (h : F.Talking Γ j m)
    (inside : Within F.code Γ' F.code Γ fun a => a) : F.Talking Γ' j m :=
  ⟨h.toReady.within inside, h.masks.within, h.heard.within⟩

variable (hj : j < F.S.K)
include hj

/-- Each party computes the masks from its sampler seed. -/
theorem Ready.masks (ready : F.Ready Γ j) :
    Mat F.code Γ (fun a => (F.p a.n).masksCost j) (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).talkLength j)
      fun a => (F.p a.n).masks j (a.run.seed j).1 := by
  obtain ⟨π, same⟩ : ∃ π : F.Side → ℕ → F2, ∀ a, pad (a.run.seed j).1 = π a := ⟨_, fun _ => rfl⟩
  have seed := ready.sampler
  simp only [Parameters.masks, same] at seed ⊢
  simp only [masksCost, samplerLength, F.lt_K hj, ite_true, F.θ_eq] at seed ⊢
  by_cases pairwise : (F.S.stage j).θ = 2
  · rw [pairwise] at seed ⊢
    exact Mat.pairwiseMasks (F.known_modulus (F.maskField j)) seed (F.known_talkLength j) (F.known_buckets j)
  · have fixed := F.fixed_masks j pairwise
    simp only [talkLength, F.label_eq, F.depth_eq, fixed] at seed ⊢
    exact Mat.masks pairwise seed (fun a => (fixed a.n).2 ▸ (F.masks_fit a.n j hj).many) (F.known_buckets j)

/-- The party `X` says `l` more bits in every visit. It adds the mask, sends the sum, and both remove the mask. -/
theorem Talking.say (talking : F.Talking Γ j m) (session : Session Γ t) (X : Party) (l c : ℕ → ℕ)
    (speaker : Mat F.code (Γ.assume (·.party = X)) (fun a => (F.p a.n).buckets j * c a.n) (fun a => (F.p a.n).buckets j)
      (fun a => l a.n) fun a β i => a.run.talk j β (m a.n + i))
    (fits : ∀ n, m n + l n ≤ (F.p n).talkLength j) (hm : PTime enc m) (hl : PTime enc l) :
    ∃ (ι' : Type) (_ : Coded ι') (Γ' : Scope F.Side ι'), Session Γ' (fun n => t n + (F.p n).buckets j * (c n + 3 * l n)) ∧
      Within F.code Γ' F.code Γ (fun a => a) ∧ F.Talking Γ' j fun n => m n + l n := by
  have hN := F.known_buckets j
  have hN' : PTime enc fun n => (F.p n).buckets j :=
    hN.pull (fun n => ⟨n, F.runs.some n, X⟩) (PTime.self.pair (.const X))
  have := F.known hm
  have := F.known hl
  have sent := session.send (c := fun n => (F.p n).buckets j * (c n + l n)) X
    (fun n (k : ℕ × ℕ) => k.1 < (F.p n).buckets j ∧ k.2 < l n)
    (fun n ω k => ω.talk j k.1 (m n + k.2) + (F.p n).masks j (ω.seed j).1 k.1 (m n + k.2))
    (.as (let_bits plain := speaker;
      Mat.entries (fun a => (F.p a.n).buckets j) (fun a => l a.n)
        (Bit.add (plain.get fun p => (p.1.2, p.2)) (talking.masks.get fun p => (p.1.2, m p.1.1.n + p.2)))))
    (by ptime) fun n k hk => by
      have inside : m n + k.2 < (F.p n).talkLength j := by have := fits n; omega
      refine ⟨fun τ => τ.2.2 ⟨(j, k.1), mem_visits.2 ⟨F.lt_K hj n, hk.1⟩⟩ ⟨_, inside⟩,
        (IsProj.apply _).comp ((IsProj.apply _).comp IsProj.id.snd.snd), fun ω => ?_⟩
      simp only [Run.transcript, Run.seed, masked]
  have received := sent.both (s := fun a : F.Side => (F.p a.n).buckets j * l a.n)
    (D := fun a (k : ℕ × ℕ) => k.1 < (F.p a.n).buckets j ∧ k.2 < m a.n + l a.n) (y := fun a k => a.run.talk j k.1 k.2)
    (.as (let_bits message := .last; Mat.of (fun a => (F.p a.n).buckets j) (fun a => m a.n + l a.n)
      (Vec.append (talking.heard.slice (fun p => m p.1.n) fun p i => (p.2, i)) (Vec.of (fun p => l p.1.n)
        (Bit.op (· - ·) (message.get fun p => (p.1.2, p.2)) (talking.masks.get fun p => (p.1.2, m p.1.1.n + p.2))))))
      fun a _ k _ => ite_eq_left_iff.2 fun h => by simp [not_lt.1 h])
  exact ⟨_, _, _, received.mono fun n => by dsimp only; linarith, inferInstance,
    talking.toReady.within inferInstance, talking.masks.within, .last⟩

omit hj in
variable (F Γ) in
/-- The known pairs of every bucket are computed with `s` gates. -/
abbrev HasHulls (s : F.Side → ℕ) (j : ℕ) : Prop :=
  Cube F.code Γ s (fun a => (F.p a.n).buckets j) (fun _ => F.S.hullSize (F.S.word j) j) (fun a => 2 * (F.p a.n).a)
    fun a β => (F.p a.n).hullRow a.run.talk (F.S.word j) β j

omit hj in
/-- Each party lists the known pairs of every bucket. -/
theorem Ready.hulls (ready : F.Ready Γ j) :
    F.HasHulls Γ (fun a => (F.p a.n).buckets j * ((F.S.hullSize (F.S.word j) j - 1) * (10 * (F.p a.n).a + 2))) j :=
  .as (Makes.each (fun a => (F.p a.n).buckets j) (Mat.hull (c := fun p => p.1.run.talk) (β := fun p => p.2) (y := F.S.word j)
    F.known_layout.weaken j fun k hk same => (ready.past k hk).slice _ (fun p i => (p.2, i)) fun p live i hi =>
      ⟨by simpa only [F.buckets_eq, same] using live.2, by dsimp only [talkLength] at *; omega⟩) (F.known_buckets j))

/-- Bob's answer. -/
theorem Talking.tile (talking : F.Talking Γ j fun n => 0 + (F.p n).a) (hulls : F.HasHulls Γ free j) :
    Mat F.code (Γ.assume (·.party = bob))
      (fun a => (F.p a.n).buckets j * (F.S.hullSize (F.S.word j) j * (4 * (F.p a.n).a + 2) + (F.p a.n).a * (3 * (F.p a.n).a + 5)))
      (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).a) fun a β i => a.run.talk j β (0 + (F.p a.n).a + i) := by
  have hN := F.known_buckets j
  have hA := F.known_a
  have hy : F.S.word j ∈ F.S.classes := mem_image_of_mem _ (mem_range.2 hj)
  refine .as (Mat.of (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).a)
    (let_bits answer := Vec.order hA.weaken (o := fun p => drawOrder ((F.p p.1.n).orderCoins p.1.run.coin (F.S.word j) p.2))
      ((talking.orders.bucket hy).block _ _ (fun p k i => (p.2, k, i))
        fun p live k hk i hi => ⟨live.2.trans_eq (F.buckets_eq _ j), hk, hi⟩)
      (talking.coins.shift _ _) (fun p => (F.p p.1.n).position (p.1.run.talk j p.2))
      (.is (talking.heard.slice _ fun p i => (p.2, i)) fun _ _ _ hi => by rw [pad_of_lt _ hi]; rfl);
    let_bits new := Test.isNew (c := fun p => p.1.run.talk) (β := fun p => p.2) (y := F.S.word j) (j := j) F.known_layout.weaken
      (hulls.block _ _ fun p k i => (p.2, k, i)) (Makes.mono (Vec.of _ (Bit.ite (fun p => p.2 < (F.p p.1.1.n).a)
        (talking.heard.get fun p => (p.1.2, p.2)) (talking.coins.get fun p => (bob, 7, [], j, p.1.2, p.2 - (F.p p.1.1.n).a))))
        (by count));
    Vec.of (fun p => (F.p p.1.n).a)
      (Bit.choose new.within (answer.get fun p => p.2) (talking.coins.get fun p => (bob, 7, [], j, p.1.2, p.2)))))
    fun a _ ⟨β, i⟩ ⟨(hβ : β < _), (hi : i < _)⟩ => ?_
  have rule := congrFun (a.run.follows (F.lt_K hj _) hβ).tile ⟨i, hi⟩
  rw [spareTile_eq _ (F.lt_K hj _) hβ, F.word_eq, order_eq _ (F.classes_eq _ ▸ hy) (F.buckets_eq _ j ▸ hβ), ite_apply] at rule
  unfold Layout.position Layout.tile at *
  simpa [pad_of_lt _ hi] using rule.symm

omit hj in
variable (F Γ) in
/-- Both parties have decided a statement about every visit of stage `j`, with `s` gates for each. -/
abbrev Decides (j : ℕ) (s : ℕ → ℕ) (P : ∀ L : Layout, Conversation → (β : ℕ) → Talk → Prop) : Prop :=
  Vec F.code Γ (fun a => (F.p a.n).buckets j * s a.n) (fun a => (F.p a.n).buckets j)
    fun a β => bitOf (P (F.p a.n).toLayout a.run.talk β (a.run.talk j β))

open Classical in
/-- Alice's label. -/
theorem Talking.label (talking : F.Talking Γ j fun n => 2 * (F.p n).a) (regular : F.Decides Γ j free (·.Regular · j)) :
    Mat F.code (Γ.assume (·.party = alice)) (fun a => (F.p a.n).buckets j * ((F.S.label j).length * (2 * (F.p a.n).a + 4)))
      (fun a => (F.p a.n).buckets j) (fun _ => (F.S.label j).length) fun a β i => a.run.talk j β (2 * (F.p a.n).a + i) := by
  have hN := F.known_buckets j
  have hA := F.known_a
  refine .as (Mat.entries (fun a => (F.p a.n).buckets j) (fun _ => (F.S.label j).length) (Bit.choose (regular.get fun p => p.1.2)
    (Bit.add (Bit.sum (fun p => (F.p p.1.1.n).a) (Bit.mul (talking.coins.get fun p => (alice, 8, F.S.word j, p.1.1.2, p.1.2, p.2))
      (talking.heard.get fun p => (p.1.1.2, (F.p p.1.1.1.n).a + p.2))))
      (talking.coins.get fun p => (alice, 8, F.S.word j, p.1.2, p.2, (F.p p.1.1.n).a)))
    (talking.coins.get fun p => (alice, 9, [], j, p.1.2, p.2)))) fun a _ ⟨β, l⟩ ⟨(hβ : β < _), (hl : l < _)⟩ => ?_
  have stage := F.lt_K hj a.n
  rw [← F.label_eq a.n] at hl
  have rule := (a.run.follows stage hβ).label l hl
  rw [spareLabel_eq _ stage hβ hl, Parameters.label_eq (z := fun i => a.run.talk j β ((F.p a.n).a + i)) _
    (mem_image_of_mem _ (mem_range.2 stage)) hβ ((F.p a.n).tile (a.run.talk j β))
    (hl.trans_le ((F.valid _).label_short j stage)) fun _ => rfl, F.word_eq] at rule
  exact rule.symm

omit hj in
variable (F Γ) in
/-- What both parties hold when they have compared `n` switches. -/
structure Comparing (j n : ℕ) : Prop extends F.Talking Γ j fun k => 2 * (F.p k).a + (F.S.label j).length + 2 * n where
  regular : F.Decides Γ j free (·.Regular · j)
  passes : F.Decides Γ j free (·.Passes · j · · n)
  taken : Mat F.code Γ free (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).lam + F.S.depth j) fun a => a.run.taken a.party j

/-- **The opening of a stage**, up to the first switch. -/
theorem Ready.opening (ready : F.Ready Γ j) (session : Session Γ t) : ∃ (ι' : Type) (_ : Coded ι') (Γ' : Scope F.Side ι'),
    Session Γ' (fun n => t n + 2 * (F.p n).masksCost j + (F.p n).buckets j * (F.p n).openingCost j) ∧ F.Comparing Γ' j 0 := by
  have hN := F.known_buckets j
  have := F.known_a
  have := F.known_tiles
  have := F.known_lam
  have hA : PTime enc fun n => (F.p n).a := F.numbers.fst
  obtain ⟨Γ₁, session, inside, masks⟩ := session.compute (ready.masks hj)
  have talking : F.Talking Γ₁ j free := ⟨ready.within inside, masks, .as masks (by simp)⟩
  -- Alice names her position.
  obtain ⟨_, _, Γ₂, session, -, talking⟩ := talking.say hj session alice (fun n => (F.p n).a) free
    (.is (talking.coins.block _ _ fun _ β i => (alice, 4, [], j, β, i)) fun a _ k hk => by
      simpa only [Nat.zero_add, position] using
        (congrFun ((a.run.follows (F.lt_K hj _) hk.1).position.trans (position_eq _ (F.lt_K hj _) hk.1)) ⟨_, hk.2⟩).symm)
    (fun n => by rw [talkLength]; omega) (.const 0) hA
  -- Bob names the tile.
  obtain ⟨Γ₃, session, inside, hulls⟩ := session.compute talking.hulls
  obtain ⟨_, _, Γ₄, session, _, talking⟩ := (talking.within inside).say hj session bob (fun n => (F.p n).a)
    (fun n => F.S.hullSize (F.S.word j) j * (4 * (F.p n).a + 2) + (F.p n).a * (3 * (F.p n).a + 5))
    ((talking.within inside).tile hj hulls) (fun n => by rw [talkLength]; omega) (by ptime) hA
  simp only [Nat.zero_add, ← two_mul] at talking
  obtain ⟨Γ₅, session, inside, regular⟩ := session.compute
    (show F.Decides Γ₄ j (fun n => F.S.hullSize (F.S.word j) j * (4 * (F.p n).a + 2)) (·.Regular · j) from
      .as (Vec.of (fun a => (F.p a.n).buckets j) (Test.isNew (c := fun p => p.1.run.talk) (β := fun p => p.2) (y := F.S.word j)
        (j := j) F.known_layout.weaken (hulls.block _ _ fun p k i => (p.2, k, i)) (talking.heard.slice _ fun p i => (p.2, i))))
        (by simp [Regular, F.word_eq]))
  -- Alice tells its label.
  obtain ⟨_, _, Γ₆, session, _, talking⟩ := (talking.within inside).say hj session alice (fun _ => (F.S.label j).length)
    (fun n => (F.S.label j).length * (2 * (F.p n).a + 4)) ((talking.within inside).label hj regular)
    (fun n => by simp [talkLength, F.label_eq]) (by ptime) (.const _)
  have passes : F.Decides Γ₆ j (fun _ => (F.S.label j).length) (·.Passes · j · · 0) :=
    .as (Vec.of (fun a => (F.p a.n).buckets j) (Test.reaches (j := j) (m := 0) F.known_layout.weaken
      (talking.heard.slice _ (fun p i => (p.2, i)) fun p live i hi => ⟨live.2, by simpa [F.label_eq] using hi⟩) 0 le_rfl))
      (by simp [Passes])
  have taken : Mat F.code Γ₆
      (fun a => (F.p a.n).buckets j * (decoderCost (F.p a.n).a + 2 * 2 ^ (F.p a.n).a * ((F.p a.n).lam + F.S.depth j)))
      (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).lam + F.S.depth j) fun a => a.run.taken a.party j :=
    .as (Mat.of (fun a => (F.p a.n).buckets j) (fun a => (F.p a.n).lam + F.S.depth j)
      (Vec.select (talking.heard.slice (fun p => (F.p p.1.n).a) fun p i => (p.2, (F.p p.1.n).a + i))
        ((talking.sheets j hj).block _ _ fun p x i => (p.2, x, i))))
  replace regular : F.Decides Γ₆ j free (·.Regular · j) := regular.within
  obtain ⟨Γ₇, session, _, passes⟩ := session.compute passes
  refine ⟨_, _, _, (session.both taken.within).mono fun n => ?_,
    talking.within inferInstance, regular.within, passes.within, .last⟩
  have size := F.known_layout.hullSize ⟨n, F.runs.some n, alice⟩ (F.S.word j) j
  dsimp only at size ⊢
  simp only [openingCost, F.word_eq, F.label_eq, F.depth_eq, size]
  exact Nat.le_of_eq (by ring)

end ConcreteGap.Family
