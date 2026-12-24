import EKEX.Run.Shown
import Shared.LinearAlgebra.Subspaces

/-! # Almost all codes of a run have a header and a body

The short encoding of the messages fails for codes that are not in general position. Every code of a run is statistically close to
uniform, so this almost never happens. -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p] {V : ℕ}

/-- The code `C` has the body `β`. -/
def HasBody (β : S.Body r p) (C : Code p (S.Coord r)) : Prop := ∃ header, SelfOrthogonal 24 header ∧ S.decode r header β = C

def Charted (C : Code p (S.Coord r)) : Prop := ∃ β, S.HasBody r β C

/-- A schedule whose only code has the size of Bob's wide code after the reductions. -/
def middle : Schedule := ⟨S.marked, 0, fun _ => S.punctured r + S.n (r + 1), fun _ => S.excess r + S.added r⟩

def toMiddle : (S.middle r).Coord 0 ≃ Fin (S.punctured r) ⊕ S.Coord (r + 1) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; exact add_left_comm ..)

def TypicalWide (Y : Code p (S.Wide r)) : Prop := ∃ Z t, (S.middle r).Charted 0 (LinearCode.restrict Z (S.toMiddle r)) ∧ Y = lift Z t

def TypicalReply (m : S.Reply r p) : Prop :=
  (∃ Y, S.TypicalWide r Y ∧ m.commitment.code = push (S.merge r) Y) ∧ ∃ C b, S.Charted r C ∧
    b ∈ (randomFrame C (S.added r)).support ∧ (m.joined = fun j : Fin _ => S.temporary r b j) ∧ m.deleted = S.deletedEntry r b

def TypicalPast : ∀ r, S.Past p r → Prop
  | 0, _ => True
  | r + 1, m => TypicalPast r m.1 ∧ S.HasBody r m.2.1.1 m.2.1.2.code ∧ S.TypicalReply r m.2.2

/-- In each round the bodies lie on polynomials. -/
def Interpolated (D : ℕ → ℕ) : ∀ r, (Fin V → S.Past p r) → Prop
  | 0, _ => True
  | r + 1, m => Interpolated D r (fun i => (m i).1) ∧ ∀ k, OnPolynomial (D r) fun i => (m i).2.1.1 k

/-- Bob's wide code, when he is about to merge the pairs. -/
def wideAfter (M : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) (C : Code p (S.Coord r)) : Law (Code p (S.Wide r)) :=
  (randomFrame C (S.added r)).bind fun b => (S.bobMasks r).map fun g =>
    push (S.wideTurn r M) (push (signed (S.wideMask r g)) (push (S.widening r b).mulVecLin C))

/-- Bob's turns are isometries, so they keep a code uniform. -/
def Isometric (bob : BobScript p S.marked) : Prop := ∀ r, (S.wideLaw r p).map (push (S.wideTurn r (bob.turn r))) = S.wideLaw r p

variable {S r}

theorem codeLaw_signed {I : Type} [Coordinates I] (g : Signed I) (x) : (codeLaw p I x).map (push (signed g)) = codeLaw p I x := by
  conv_rhs => rw [← codeLaw_flip g.2, ← codeLaw_restrict g.1, Law.map_map]
  exact Law.map_congr _ fun _ => push_signed g

theorem Sized.dim_eq (sized : S.Sized r) {C : Code p (S.Coord r)} (h : S.Charted r C) : 2 * (C.dim : ℤ) = S.length r + S.excess r := by
  obtain ⟨β, Z, hZ, rfl⟩ := h
  rw [sized.decode_eq]
  have dim := ((selfOrthogonal_lift hZ (Chart.reduced_matrices Z (S.entry r β)).1).restrict (Chart.split sized.card)).2
  generalize (lift Z (Chart.matrices Z (S.entry r β) (S.hullDim r - 24))).restrict (Chart.split sized.card) = X at dim ⊢
  have := X.dim_add_dim_dual
  rw [Fintype.card_fin] at dim
  simp only [Sized, hullDim, length, Fintype.card_sum, Fintype.card_fin] at sized dim this ⊢
  by_cases low : S.excess r < 0
  · rw [ofHull, ite_eq_left low]; omega
  · rw [ofHull, ite_eq_right low]; omega

theorem Sized.pr_uncharted (sized : S.Sized r) : ((S.roundLaw r p).pr fun C => ¬S.Charted r C) ≤ slip := by
  refine (sized.close_decode.symm.pr_le _).trans_eq (add_eq_right.2 (Law.pr_eq_zero_iff.2 fun C h => not_not.2 ?_))
  obtain ⟨Z, hZ, h⟩ := Law.mem_support_bind.1 h
  exact (mem_support_law.1 h).imp fun β e => ⟨Z, (mem_support_uniformOn (exists_code sized.header_long)).1 hZ, e⟩

theorem Steps.pr_atypical (steps : S.Steps r) (sized : (S.middle r).Sized 0) : ((S.wideLaw r p).pr fun Y => ¬S.TypicalWide r Y) ≤ slip + slip := by
  classical
  have close := close_unreduce_code (p := p) (I := Fin (S.punctured r) ⊕ S.Coord (r + 1)) (g := S.pairs r) (x := S.excess r + S.added r)
    (by simp only [Sized, middle, hullDim, length, Fintype.card_sum, Fintype.card_fin] at sized ⊢; omega) sized.2.1
    (by have := steps.2.2.1; unfold added; omega)
  refine (close.symm.pr_le _).trans (add_le_add (le_trans ?_ (sized.pr_uncharted (p := p))) le_rfl)
  rw [roundLaw, ← codeLaw_restrict (S.toMiddle r), Law.pr_map, Law.pr_bind, Law.pr_eq]
  refine Law.ex_mono _ fun Z => ?_
  split_ifs with h
  · exact ((pr_law ..).trans (Law.pr_eq_zero _ fun ω => not_not.2 ⟨Z, _, h, rfl⟩)).le
  · exact Law.pr_le_one ..

variable {σ : S.Scripts p}

theorem hasBody_alone {s : S.Stage r p} (mem : s ∈ (S.alone σ r).support) (sized : S.Sized r) (charted : S.Charted r s.2.1) :
    S.HasBody r s.1.2 s.2.1 := by
  have fresh {past β} (h : s ∈ (S.complete r σ.1 (past, none) β).support) : S.HasBody r s.1.2 s.2.1 := by
    obtain ⟨Z, hZ, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨z, -, rfl⟩ := Law.mem_support_map.1 h
    exact ⟨Z, (mem_support_uniformOn (exists_code sized.header_long)).1 hZ, rfl⟩
  rcases r with _ | r
  · obtain ⟨β, -, h⟩ := Law.mem_support_bind.1 (show s ∈ ((unif _).bind (S.complete 0 σ.1 ((), none))).support from mem)
    exact fresh h
  simp only [alone, advance, singly, draft, Law.mem_support_bind] at mem
  obtain ⟨_, -, x, ⟨a, -, hx⟩, β, -, h⟩ := mem
  split_ifs at hx
  · obtain ⟨o, -, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨γ, hγ, rfl⟩ := Law.mem_support_map.1 hx
    simp only [complete, Law.support_pure, Finset.mem_singleton] at h
    subst h
    exact (mem_support_uniformOn charted).1 hγ
  · obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ hx)
    exact fresh h

variable (valid : S.Valid) (isometric : S.Isometric σ.2)
include valid isometric

theorem Valid.close_wideAfter (lt : r < S.last) : Close slip ((S.roundLaw r p).bind (S.wideAfter r (σ.2.turn r))) (S.wideLaw r p) := by
  refine (congrArg (Close slip _) ?_).mp <| ((valid.2.2 r lt).close_wide (valid.2.1 r lt.le)).bind_left fun Y =>
    (S.bobMasks r).map fun g => push (S.wideTurn r (σ.2.turn r)) (push (signed (S.wideMask r g)) Y)
  refine (Law.bind_comm ..).trans ((Law.bind_congr _ fun g => ?_).trans (Law.bind_const ..))
  exact (congrArg (Law.map · (push (S.wideTurn r (σ.2.turn r)))) (codeLaw_signed (S.wideMask r g) _)).trans (isometric r)

/-- **Every code of a run is almost uniform.** -/
theorem Valid.close_code (le : r ≤ S.last) : Close ((4 * r + 1) * slip) ((S.alone σ r).map fun s => s.2.1) (S.roundLaw r p) := by
  induction r with
  | zero =>
    have := ((valid.2.1 0 le).close_complete σ.1 ()).map fun s => s.2.1
    conv at this => arg 3; simp only [Law.prod_bind, withBody, Law.bind_map, Law.map_map, Law.map_const, Law.bind_const, Law.bind_pure]
    exact this.mono (by simp)
  | succ r ih =>
    let after (C : Code p (S.Coord (r + 1))) : Law (Code p (S.Coord (r + 1))) :=
      if σ.1.relays (r + 1) then law fun g : Mask _ => push (signed (Run.after _ g)) C else S.roundLaw (r + 1) p
    let step (Y : Code p (S.Wide r)) := after ((push (S.merge r) Y).restrict Sum.inr)
    have first (s : S.Stage r p) : Close slip ((S.advance r σ s).map fun s => s.2.1) ((S.wideAfter r (σ.2.turn r) s.2.1).bind step) := by
      refine (congrArg (Close slip _) ?_).mp (((valid.2.1 _ le).close_advance σ s).map _)
      simp only [answer, wideAfter, withBody, Law.bind_map, Law.map_map, Law.map_const, Law.bind_bind, Law.map_bind, next, step, after]
      split_ifs
      · rfl
      · simp only [freshOpened, Law.bind_bind, Law.map_bind, Law.bind_pure, Law.bind_const]
    have last : ((S.roundLaw (r + 1) p).bind (S.unrelay r)).bind step = S.roundLaw (r + 1) p := by
      have this (C) : (S.unrelay r C).bind step = after C := by
        refine (Law.bind_congr_support _ fun Y hY => congrArg after ?_).trans (Law.bind_const ..)
        obtain ⟨Z, hZ, hY⟩ := Law.mem_support_bind.1 hY
        obtain ⟨ω, rfl⟩ := mem_support_law.1 hY
        rw [restrict_push_merge, reduce_lift, restrict_unpuncture hZ]
      simp only [Law.bind_bind, this, after]
      split_ifs
      · exact (Law.bind_comm ..).trans ((Law.bind_congr _ fun g => codeLaw_signed ..).trans (Law.bind_const ..))
      · exact Law.bind_const ..
    have wide := (((ih (by omega)).bind_left _).trans (valid.close_wideAfter isometric le)).trans
      ((valid.2.2 r le).close_unrelay (valid.2.1 _ le)).symm
    rw [← last]
    exact ((Close.bind (S.alone σ r) first).trans (wide.bind_left step)).mono (by push_cast; linarith)

theorem Valid.pr_bodiless (le : r ≤ S.last) : ((S.alone σ r).pr fun s => ¬S.HasBody r s.1.2 s.2.1) ≤ 512 * slip := by
  have few : (r : ℝ) ≤ 127 := by exact_mod_cast le.trans valid.1
  have := (valid.close_code isometric le).pr_le fun C => ¬S.Charted r C
  rw [Law.pr_map] at this
  refine (Law.pr_mono_support (S.alone σ r) (F := fun s => ¬S.Charted r s.2.1) fun s mem => mt (hasBody_alone (σ := σ) mem (valid.2.1 r le))).trans ?_
  linarith [(valid.2.1 r le).pr_uncharted (p := p), slip_pos, mul_le_mul_of_nonneg_right few slip_pos.le]

theorem Valid.pr_atypicalPast (middles : ∀ r < S.last, (S.middle r).Sized 0) (le : r ≤ S.last) :
    ((S.alone σ r).pr fun s => ¬S.TypicalPast r s.1.1) ≤ 1024 * r * slip := by
  classical
  induction r with
  | zero => simp [TypicalPast]
  | succ r ih =>
    have few : (r : ℝ) ≤ 127 := by exact_mod_cast (Nat.le_of_succ_le le).trans valid.1
    have wide := (((valid.close_code isometric (r := r) (by omega)).bind_left _).trans (valid.close_wideAfter isometric le)).pr_le
      fun Y => ¬S.TypicalWide r Y
    have past (s : S.Stage r p) : ((S.advance r σ s).map fun s => s.1.1) =
        (S.answer r (σ.2.turn r) (σ.2.shift r) s.2).map fun a => S.record r s a.1 := by
      simp only [advance, singly, draft, Law.bind_bind, Law.bind_map]
      refine Law.bind_congr _ fun a => ?_
      split_ifs <;> simp only [complete, Law.bind_bind, Law.map_bind, Law.pure_bind, Law.bind_map, Law.map_map, Law.map_pure,
        Law.map_const, Law.bind_const]
    have each (s : S.Stage r p) : ((S.advance r σ s).pr fun s => ¬S.TypicalPast (r + 1) s.1.1) ≤
        (if ¬S.TypicalPast r s.1.1 ∨ ¬S.HasBody r s.1.2 s.2.1 then 1 else 0) + (S.wideAfter r (σ.2.turn r) s.2.1).pr fun Y => ¬S.TypicalWide r Y := by
      split_ifs with h
      · exact le_add_of_le_of_nonneg (Law.pr_le_one ..) (Law.pr_nonneg ..)
      simp only [not_or, not_not] at h
      rw [← Law.pr_map _ (fun s : S.Stage (r + 1) p => s.1.1) fun m => ¬S.TypicalPast (r + 1) m, past, zero_add]
      simp only [answer, wideAfter, Law.pr_map, Law.pr_bind]
      exact Law.ex_mono_support _ fun b frame => Law.pr_mono _ fun g => mt fun typical =>
        ⟨h.1, h.2, ⟨_, typical, rfl⟩, _, b, ⟨_, h.2⟩, frame, rfl, rfl⟩
    refine (Law.ex_mono (S.alone σ r) each).trans ?_
    rw [Law.ex_add, ← Law.pr_eq, Nat.cast_succ]
    rw [Law.map_bind, Law.pr_bind] at wide
    linarith [(S.alone σ r).pr_or_le (fun s => ¬S.TypicalPast r s.1.1) fun s => ¬S.HasBody r s.1.2 s.2.1, ih (by omega),
      valid.pr_bodiless isometric (r := r) (by omega), (valid.2.2 r le).pr_atypical (p := p) (middles r le), slip_pos,
      mul_le_mul_of_nonneg_right few slip_pos.le]

omit valid isometric in
/-- If few enough runs relay, the bodies that they send are those of the polynomials. -/
theorem interpolated_assemble (hV : V ≤ p * p) {D : ℕ → ℕ} (σ : Fin V → S.Scripts p)
    (room : ∀ r, (Finset.univ.filter fun i => (σ i).1.relays (r + 1)).card ≤ D (r + 1)) (r : ℕ) :
    ∀ s ∈ (S.assemble D r fun i => .inl (σ i)).support, S.Interpolated D r (fun i => (s i).1.1) ∧ ∀ k, OnPolynomial (D r) fun i => (s i).1.2 k := by
  have round {r} {prepare : Fin V → Law (S.Draft r p)} {s} (busy : Finset (Fin V)) (few : busy.card ≤ D r)
      (idle : ∀ i, ∀ x ∈ (prepare i).support, (S.prescribes r x).isSome → i ∈ busy)
      (h : s ∈ (together (S.prescribes r) (D r) prepare fun i => S.complete r (σ i).1).support) :
      (∀ i, ∃ x ∈ (prepare i).support, (s i).1.1 = x.1) ∧ ∀ k, OnPolynomial (D r) fun i => (s i).1.2 k := by
    simp only [together, Law.mem_support_bind, Law.mem_support_pi] at h
    obtain ⟨x, hx, body, hb, h⟩ := h
    choose f on agree using fun k => exists_onPolynomial hV few fun j => (S.prescribes r (x j)).getD 0 k
    have fits : Fits (D r) (fun i => S.prescribes r (x i)) body := (mem_support_uniformOn ⟨fun j k => f k j, on, fun j β e =>
      funext fun k => (agree k j (idle j _ (hx j) (congrArg Option.isSome e))).trans (congrArg (·.getD 0 k) e)⟩).1 hb
    have sent (i) : (s i).1 = ((x i).1, body i) := sent_of_complete (by
      rcases e : S.prescribes r (x i) with _ | β
      · exact mem_support_unif _
      · simp [ownBody, fits.2 i β e]) (h i)
    simp only [sent]
    exact ⟨fun i => ⟨_, hx i, rfl⟩, fits.1⟩
  induction r with
  | zero =>
    refine fun s h => ⟨trivial, (round ∅ (Nat.zero_le _) (fun i x hx => ?_) h).2⟩
    obtain rfl : x = ((), none) := Finset.mem_singleton.1 (Law.support_pure _ ▸ hx)
    exact nofun
  | succ r ih =>
    intro s h
    obtain ⟨before, old, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨drafts, on⟩ := round _ (room r) (fun i x hx some => Finset.mem_filter.2 ⟨Finset.mem_univ _, (of_draft hx).2 some⟩) h
    have this (i) : ∃ m, (s i).1.1 = S.record r (before i) m := have ⟨_, hx, e⟩ := drafts i; e ▸ (of_draft hx).1
    choose m e using this
    simp only [e]
    exact ⟨ih before old, on⟩

end EKEX.Schedule
