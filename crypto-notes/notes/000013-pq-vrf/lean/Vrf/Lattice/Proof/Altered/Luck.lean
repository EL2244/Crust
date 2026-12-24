import Vrf.Lattice.Proof.Altered.Play
import Vrf.Lattice.Proof.Unique.Lucky
/-! # A point that the simulator did not set answers one challenge -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Common.Hop Vrf.Core Vrf.Math Secrecy Claims Qrom Function
open UniqueProof (headAt rowsAt vecAt update_kind headAt_update challenge_share eval_shared noDraw_shared)
variable {P : Params}

/-- The point asks for the challenge of the body b, under a key that is not loose. -/
def Aims (g : Bytes → P.Stream) (z pk b : Bytes) : Prop := pk.length = P.offset 7 ∧ b.length = P.body ∧
  ¬ Loose (headAt g pk) (rowsAt g pk) ∧ ∃ x v claim, z = hashIn P pk x 1 (message (headAt g pk) (rowsAt g pk) v b claim)
def Luck (g : Bytes → P.Stream) (z : Bytes) : Prop :=
  ∃ pk b, Aims g z pk b ∧ ∀ j, (decode P.tables (headAt g pk) b).1.1 j % 2 = challenge (g z) j
variable {g : Bytes → P.Stream} {z pk pk' b b' : Bytes} {v : P.Stream}
theorem Aims.kind (h : Aims g z pk b) : kind P z = .hash 1 := by
  obtain ⟨l, -, -, x, v, claim, rfl⟩ := h; exact kind_hash l ..
theorem Aims.update {_ : DecidableEq Bytes} (h : Aims (update g z v) z pk b) : Aims g z pk b := by
  have k := h.kind
  rwa [Aims, headAt_update (by simp [k]), rowsAt, update_kind (by simp [k])] at h
theorem Aims.same (h : Aims g z pk b) (h' : Aims g z pk' b') :
    (decode P.tables (headAt g pk) b).1.1 = (decode P.tables (headAt g pk') b').1.1 := by
  obtain ⟨l, n, tight, x, v, claim, rfl⟩ := h
  obtain ⟨l', n', -, x', v', claim', e⟩ := h'
  obtain ⟨rfl, -, -, e⟩ := (hashIn_inj (l.trans l'.symm)).1 e
  exact by_contra fun ne => tight ⟨b, b', n, n', ne, (message_inj e).2⟩
theorem luck_share (hP : P.Sized) {_ : DecidableEq Bytes} (g : Bytes → P.Stream) (z : Bytes) :
    mean (unif P.Stream) (fun v => ind (Luck (update g z v) z)) ≤ .ofReal (1 / 2 ^ P.T) := by
  by_cases a : ∃ pk b, Aims g z pk b
  · obtain ⟨pk, b, a⟩ := a
    refine (mean_ind_mono _ fun v _ ⟨pk', b', h, e⟩ => ?_).trans
      (challenge_share hP fun j => (decode P.tables (headAt g pk) b).1.1 j % 2)
    rw [headAt_update (by simp [a.kind]), update_self] at e
    exact funext fun j => (e j).symm.trans (by rw [h.update.same a])
  · exact (mean_ind_mono _ (E' := fun _ => False) fun v _ ⟨_, _, h, _⟩ => a ⟨_, _, h.update⟩).trans (by simp)

/-- The hash in a table of both oracles. -/
def base (g : Qrom.Table (Valued P)) (p : Bytes) : P.Stream := g (.inl p)
def lucky (g : Qrom.Table (Valued P)) : Bytes ⊕ Input → Prop := Sum.elim (Luck (base g)) fun _ => False
/-- The laws of the two oracles. -/
def laws (P : Params) : (z : Bytes ⊕ Input) → PMF (Valued P z) | .inl _ => unif P.Stream | .inr _ => unif (Value P)
theorem base_update {_ : DecidableEq (Bytes ⊕ Input)} (g : Qrom.Table (Valued P)) (z : Bytes) (v : P.Stream) :
    base (update g (.inl z) v) = update (base g) z v := funext fun p => by
  by_cases h : p = z
  · rw [h, base, update_self, update_self]
  · rw [base, update_of_ne h, update_of_ne (Sum.inl_injective.ne h), base]
theorem rare (hP : P.Sized) : Qrom.Rare (laws P) (mark P) lucky (1 / 2 ^ P.T) := by
  refine ⟨?_, ?_⟩ <;> rintro g (z | z)
  · rintro ⟨pk, b, h, -⟩; simp [mark, h.kind]
  · exact False.elim
  · simp only [lucky, Sum.elim_inl]
    exact (mean_congr (unif P.Stream) fun v _ => by rw [base_update]).trans_le (luck_share hP (base g) z)
  · simp [lucky]

/-! ## The check -/
def check (P : Params) (c : Bytes × Input × Bytes) : Hashing P Prop :=
  if c.1.length = P.offset 7 ∧ P.body ≤ c.2.2.length then do
    let K := Head.read P (← shared P) c.1
    let K7 := Binding.read P (← xof P 2 (c.1.take (P.offset 6))) c.1
    let v := inputVec P (← hash P c.1 c.2.1 0 [])
    let s ← hash P c.1 c.2.1 1 (message K K7 v (c.2.2.take P.body) (c.2.2.drop P.body))
    pure (¬ Loose K K7 ∧ ∀ j, (decode P.tables K (c.2.2.take P.body)).1.1 j % 2 = challenge s j)
  else pure False
theorem noDraw_check (c) : NoDraw (check P c) := by
  unfold check; split_ifs
  exacts [noDraw_bind noDraw_shared fun _ _ _ _ => trivial, trivial]
theorem calls_check (c) : (check P c).Calls (kind P · = .hash 1) 1 := by
  unfold check; split_ifs with h
  · have s : (shared P).Calls (kind P · = .hash 1) (6 * 0) := .map (.each fun i => .call_zero (by simp only [kind_matrix]; rfl) 0)
    exact s.bind (b := 0 + (0 + (1 + 0))) fun _ => (Prog.Calls.call_zero (by simp only [kind_bind]; rfl) 0).bind fun _ =>
      (Prog.Calls.call_zero (by simp [kind_hash h.1]) 0).bind fun _ => (Prog.Calls.call_one _).bind fun _ => .pure _ 0
  · trivial
theorem found (c) (h : eval g (check P c)) : ∃ z ∈ asked g (check P c), Luck g z := by
  unfold check at h ⊢; split_ifs at h ⊢ with ok
  · simp only [eval_bind, asked_bind, xof, hash, eval_call, asked_call, eval_pure, eval_shared, List.mem_append,
      List.mem_singleton] at h ⊢
    exact ⟨_, .inl (.inl (.inl (.inr rfl))), c.1, _, ⟨ok.1, List.length_take_of_le ok.2, h.1, _, _, _, rfl⟩, h.2⟩
  · exact h.elim
theorem eval_check {x proof} (l : pk.length = P.offset 7) (n : P.body ≤ proof.length) : eval g (check P (pk, x, proof)) ↔
    ¬ Loose (headAt g pk) (rowsAt g pk) ∧ ∀ j, (decode P.tables (headAt g pk) (proof.take P.body)).1.1 j % 2 = challenge (g (hashIn P pk x 1
      (message (headAt g pk) (rowsAt g pk) (vecAt g pk x) (proof.take P.body) (proof.drop P.body)))) j := by
  simp only [check, l, n, and_self, if_true, eval_bind, xof, hash, eval_call, eval_pure, eval_shared]; rfl
/-- What an accepted proof meets. -/
theorem accepted {x proof} (h : eval g (verify P pk x proof) ≠ none) : P.body ≤ proof.length ∧
    (decode P.tables (headAt g pk) (proof.take P.body)).2 = 0 ∧
    ∀ j, (decode P.tables (headAt g pk) (proof.take P.body)).1.1 j % 2 = challenge (g (hashIn P pk x 1
      (message (headAt g pk) (rowsAt g pk) (vecAt g pk x) (proof.take P.body) (proof.drop P.body)))) j := by
  unfold verify at h
  dsimp only at h
  split_ifs at h with ok
  · refine ⟨by have := ok.2.1; rw [List.length_drop] at this; omega, ?_⟩
    simp only [eval_bind, xof, hash, eval_shared, message, headAt] at h ⊢
    generalize decode P.tables (Head.read P (sharedAt g) pk) (proof.take P.body) = r at h ⊢
    obtain ⟨⟨c, z₀, z⟩, M⟩ := r
    dsimp only at h ⊢
    split_ifs at h with m
    · simp only [eval_bind, eval_call] at h
      exact ⟨m, by_contra fun e => h (congrArg (Hop.eval g) (if_neg e))⟩
    · exact (h rfl).elim
  · exact (h rfl).elim
theorem eval_left {α : Type} (g : Qrom.Table (Valued P)) (p : Hashing P α) : eval g (left p) = eval (base g) p := eval_via ..
theorem asked_left {α : Type} (g : Qrom.Table (Valued P)) (p : Hashing P α) : asked g (left p) = (asked (base g) p).map .inl := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask x k ih => exact (congrArg (· ++ [.inl x]) (ih _)).trans (List.map_append (l₂ := [x])).symm
end Vrf.Lattice.Altered
