import BraidConjugacy.Rotation.Petal
import BraidConjugacy.Algorithms.Frames
import BraidConjugacy.Algorithms.Returns
import BraidConjugacy.Braids.Time

/-!
# Undoing the disguise of a rotation

We try each candidate for a petal, and keep one whose images can be moved to the end of the row. This gives one ring of
pegs. Then we delete its strands and repeat. Deleting strands never lengthens a word, so the words stay short. In the
end we have a petal around every peg except the centre.
-/

noncomputable section

namespace BraidConjugacy.Rotation

open FreeGroup Finset Complexity

variable {m n q i j k : ℕ} {β δ : Braid} {d : Word} {y : LoopCode}

/-! ## Loops whose state shrinks -/

/-- The product of the words that are produced in the first `k` rounds of a loop. -/
def collect {α : Type} (out : α → Word) (step : α → α) (k : ℕ) (a : α) : Word :=
  (List.range k).flatMap fun i => out (step^[i] a)

theorem collect_succ {α : Type} (out : α → Word) (step : α → α) (k : ℕ) (a : α) :
    collect out step (k + 1) a = out a ++ collect out step k (step a) := by
  simp [collect, List.range_succ_eq_map, List.flatMap_map]

theorem polyTime_collect {α : Type} [Coded α] {out : α → Word} {step : α → α}
    (hout : PolyTime out) (hstep : PolyTime step)
    (shrinks : ∀ a, (enc (step a)).size ≤ (enc a).size) : PolyTime fun p : ℕ × α => collect out step p.1 p.2 := by
  have small (a : α) (i : ℕ) : (enc (step^[i] a)).size ≤ (enc a).size := by
    induction i generalizing a with
    | zero => exact le_rfl
    | succ i ih => exact (ih (step a)).trans (shrinks a)
  obtain ⟨state, time, eq⟩ : ∃ state : ℕ × α → α, PolyTime state ∧ ∀ i a, step^[i] a = state (i, a) :=
    ⟨fun p => step^[p.1] p.2, PTime.polyTime <| .iterate_of_small (f := fun _ => step) (by polytime) (by polytime)
      (by polytime) (PTime.size (f := fun p : ℕ × α => p.2) (by polytime)) fun p i _ => small p.2 i, fun _ _ => rfl⟩
  simp only [collect, eq]
  polytime

theorem size_pair {α β : Type} [Coded α] [Coded β] (p : α × β) :
    (enc p).size = (enc p.1).size + (enc p.2).size + 1 := rfl

theorem size_deleteWord_le (S : Finset ℕ) (w : Word) : (enc (deleteWord S w)).size ≤ (enc w).size := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    have : rankIn (braid w • S) l.1 ≤ l.1 := Nat.count_le _
    rw [deleteWord]
    split_ifs <;> simp only [size_enc_cons, size_pair, size_enc_nat] <;> omega

/-! ## One ring -/

/-- Seen through `β`, the root `δ` has a ring, and `β` does not braid the strands inside the ring with each other. -/
structure ShowsRing (m q : ℕ) (δ β : Braid) : Prop where
  mem : β ∈ Br 0 (m + q)
  hasRing : HasRing m q (β⁻¹ * δ * β)
  hollow : delete (range m) β = 1

theorem delete_between {β' : Braid} (h : delete (range m) β = 1) (h' : delete (range m) β' = 1)
    (fixed : (β'⁻¹ * δ * β) • range m = range m) : delete (range m) (β'⁻¹ * δ * β) = delete (β • range m) δ := by
  have := delete_mul (range m) β' (β'⁻¹ * δ * β)
  rw [fixed, h', one_mul] at this
  rw [← this, mul_assoc, mul_inv_cancel_left, delete_mul, h, mul_one]

theorem ShowsRing.delete_eq (h : ShowsRing m q δ β) : delete (range m) (β⁻¹ * δ * β) = delete (β • range m) δ :=
  delete_between h.hollow h.hollow h.hasRing.inside.1

/-- The loop around the peg `j`, moved by the word `w`. -/
def pegLoop (w : Word) (j : ℕ) : LoopCode := (w, [(j, true)])

@[simp] theorem loop_pegLoop (w : Word) (j : ℕ) : loop (pegLoop w j) = braid w • of j := rfl

theorem isLoop_of (h : j < n) : IsLoop n (of j) := ⟨of_mem_Fr (Nat.zero_le j) h, of_ne_one j, simple_of j⟩

/-- A word that takes the last `q` generators to the images of the loop `pegLoop w j` under `d`, if there is one. -/
def ringThrough (n q : ℕ) (d w : Word) (j : ℕ) : Word :=
  let b := transport n ((List.range q).map fun k => pegLoop [] (n - 1 - k))
    ((List.range q).map fun k => pegLoop (powWord d k ++ w) j)
  b ++ invRev (deleteWord (range (n - q)) b)

/-- The test that `d` takes each of the last `q` generators to the one before it, as seen through `b`. -/
def turnsRing (n q : ℕ) (d b : Word) : Bool :=
  (List.range q).all fun k => loopEq n (pegLoop (powWord d k ++ b) (n - 1)) (pegLoop b (n - 1 - k))

theorem turnsRing_iff {b : Word} (h : IsRoot (m + q) q (braid d)) (hb : braid b ∈ Br 0 (m + q)) :
    turnsRing (m + q) q d b ↔ HasRing m q ((braid b)⁻¹ * braid d * braid b) := by
  have pos := h.pos
  have (k : ℕ) : loopEq (m + q) (pegLoop (powWord d k ++ b) (m + q - 1)) (pegLoop b (m + q - 1 - k)) ↔
      ((braid b)⁻¹ * braid d * braid b) ^ k • (of (m + q - 1) : F) = of (m + q - 1 - k) := by
    rw [loopEq_iff ((isLoop_of (j := m + q - 1) (by omega)).smul
      (by simpa [pegLoop, braid_powWord] using mul_mem (pow_mem h.mem k) hb))
      ((isLoop_of (j := m + q - 1 - k) (by omega)).smul hb)]
    simp only [loop_pegLoop, braid_append, braid_powWord, inv_conj_pow, mul_smul, inv_smul_eq_iff]
  simp only [turnsRing, List.all_eq_true, List.mem_range, this]
  exact ⟨fun k => ⟨h.conj hb, k⟩, (·.turns)⟩

theorem ringThrough_spec {w : Word} (h : IsRoot (m + q) q (braid d)) (hw : braid w ∈ Br 0 (m + q)) (hj : j < m + q) :
    ∀ b, b = ringThrough (m + q) q d w j → OnStrands 0 (m + q) b ∧ delete (range m) (braid b) = 1 ∧
      (IsPetal (m + q) q (braid d) (braid w • of j) →
        HasRing m q ((braid b)⁻¹ * braid d * braid b) ∧ perm (braid b) (m + q - 1) = perm (braid w) j) := by
  rintro _ rfl
  have pos := h.pos
  simp only [ringThrough, Nat.add_sub_cancel]
  set L := (List.range q).map fun k => pegLoop [] (m + q - 1 - k) with hL
  set L' := (List.range q).map fun k => pegLoop (powWord d k ++ w) j with hL'
  have loops : ∀ c ∈ L, IsLoop (m + q) (loop c) := List.forall_mem_map.2 fun k _ => by simpa using isLoop_of (by omega)
  have loops' : ∀ c ∈ L', IsLoop (m + q) (loop c) := List.forall_mem_map.2 fun k _ => by
    simpa only [loop_pegLoop, braid_append, braid_powWord] using (isLoop_of hj).smul (mul_mem (pow_mem h.mem k) hw)
  have moves := @transport_smul (m + q) L L'
  have strands := onStrands_transport loops loops'
  generalize transport (m + q) L L' = b at moves strands
  have inner := inv_mem (delete_range_mem m (braid b))
  have strands : OnStrands 0 (m + q) (b ++ invRev (deleteWord (range m) b)) :=
    onStrands_append.2 ⟨strands, onStrands_invRev.2 ((onStrands_deleteWord _ _).mono le_rfl (by simp))⟩
  refine ⟨strands, ?_, fun petal => ?_⟩
  · rw [braid_append, braid_invRev, braid_deleteWord, delete_mul, smul_range inner, delete_range inner, mul_inv_cancel]
  obtain ⟨-, β, hβ, e⟩ := petal.exists_ring ((encircles_of j).smul _)
  have same : L'.map loop = (L.map loop).map (β • ·) := by
    simp +contextual [hL, hL', e, braid_powWord, mul_smul]
  have key (k : ℕ) (hk : k < q) :
      braid (b ++ invRev (deleteWord (range m) b)) • (of (m + q - 1 - k) : F) = braid d ^ k • braid w • of j := by
    rw [braid_append, braid_invRev, braid_deleteWord, mul_smul, smul_of_of_outside inner (by omega), ← e k hk]
    refine moves loops hβ (Set.ext fun x => ?_) _ ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, by simp⟩
    simpa only [loopsOf, Set.mem_image, Set.mem_ofPred_eq, List.mem_map] using iff_of_eq (congrArg (x ∈ ·) same)
  have first := key 0 pos
  rw [Nat.sub_zero, pow_zero, one_smul] at first
  refine ⟨⟨h.conj strands.mem, fun k hk => ?_⟩, ((encircles_of _).smul _).unique (first ▸ (encircles_of j).smul _)⟩
  rw [inv_conj_pow, mul_smul, mul_smul, first, ← key k hk, inv_smul_smul]

/-- The images of the first generator, and its closest returns to them. -/
def candidates (n q : ℕ) (d : Word) : List LoopCode :=
  (List.range q).flatMap fun k => pegLoop (powWord d k) 0 :: listReturns n (pegLoop [] 0) (pegLoop (powWord d k) 0)

/-- A word that shows some ring of the root `d`. -/
def someRing (n q : ℕ) (d : Word) : Word :=
  if n ≤ 1 then [] else
    (((candidates n q d).map fun c => ringThrough n q d (normalise n c).1 0).find? (turnsRing n q d)).getD []

theorem someRing_spec (h : IsRoot n q (braid d)) (two : 2 ≤ n) :
    ∃ m, n = m + q ∧ OnStrands 0 n (someRing n q d) ∧ ShowsRing m q (braid d) (braid (someRing n q d)) := by
  have first : Essential n (of 0) := around_succ_self (i := 0) ▸ essential_around (by omega) (by omega) (by omega)
  have image (k : ℕ) : IsLoop n (braid d ^ k • of 0) := first.toIsLoop.smul (pow_mem h.mem k)
  have listed (u : F) : (∃ c ∈ candidates n q d, loop c = u) ↔ IsCandidate q (braid d) (of 0) u := by
    have (k : ℕ) := mem_listReturns (n := n) (u := u) (r := pegLoop [] 0) (s := pegLoop (powWord d k) 0)
      (by simpa using first.toIsLoop) (by simpa [braid_powWord] using image k)
    simp only [loop_pegLoop, braid_nil, one_smul, braid_powWord] at this
    simp only [candidates, IsCandidate, ← this, List.mem_flatMap, List.mem_range, List.mem_cons]
    constructor
    · rintro ⟨c, ⟨k, hk, rfl | hc⟩, rfl⟩
      exacts [⟨k, hk, .inl (by simp [braid_powWord])⟩, ⟨k, hk, .inr ⟨c, hc, rfl⟩⟩]
    · rintro ⟨k, hk, rfl | ⟨c, hc, rfl⟩⟩
      exacts [⟨_, ⟨k, hk, .inl rfl⟩, by simp [braid_powWord]⟩, ⟨c, ⟨k, hk, .inr hc⟩, rfl⟩]
  have loops (c : LoopCode) (hc : c ∈ candidates n q d) : IsLoop n (loop c) := by
    obtain ⟨k, -, e | e⟩ := (listed _).1 ⟨c, hc, rfl⟩
    exacts [e ▸ image k, ⟨mem_Fr_of_mem_crossings first.mem (image k).mem e.1, ne_one_of_mem_crossings e.1, e.2⟩]
  obtain ⟨u, candidate, hu, petal⟩ := h.exists_petal first
  obtain ⟨c, hc, rfl⟩ := (listed u).2 candidate
  obtain ⟨k, pos, -, standard⟩ := isStandard_normalise hu
  replace petal := petal (braid (normalise n c).1) k pos <| by
    rw [← loop_normalise hu, loop]
    exact standard.imp (fun e => by rw [e, around]) fun e => by rw [e, ← inv_mk, smul_inv', around]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (petal.exists_ring ((encircles_of 0).smul _)).1
  have spec (c : LoopCode) (hc : c ∈ candidates (m + q) q d) :=
    ringThrough_spec (j := 0) h (onStrands_normalise (loops c hc)).mem (by omega) _ rfl
  refine ⟨m, rfl, ?_⟩
  rw [someRing, ite_eq_right (by omega)]
  cases found : List.find? (turnsRing (m + q) q d) _ with
  | none =>
    exact absurd ((turnsRing_iff h (spec c hc).1.mem).2 ((spec c hc).2.2 petal).1)
      (List.find?_eq_none.1 found _ (List.mem_map.2 ⟨c, hc, rfl⟩))
  | some b =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    obtain ⟨strands, hollow, -⟩ := spec c hc
    exact ⟨strands, strands.mem, (turnsRing_iff h strands.mem).1 (List.find?_some found), hollow⟩

@[polytime] theorem polyTime_ringThrough :
    PolyTime fun p : ℕ × ℕ × Word × Word × ℕ => ringThrough p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold ringThrough; polytime

@[polytime] theorem polyTime_someRing : PolyTime fun p : ℕ × ℕ × Word => someRing p.1 p.2.1 p.2.2 := by
  have : PolyTime fun p : ℕ × ℕ × Word => candidates p.1 p.2.1 p.2.2 := by unfold candidates; polytime
  have : PolyTime fun p : ℕ × ℕ × Word × Word => turnsRing p.1 p.2.1 p.2.2.1 p.2.2.2 := by unfold turnsRing; polytime
  unfold someRing; polytime

/-! ## All the rings -/

/-- Deleting the strands of one ring from a root, which is given with its number of strands and its order. -/
def peel (r : ℕ × ℕ × Word) : ℕ × ℕ × Word :=
  (r.1 - r.2.1, r.2.1, deleteWord (braid (someRing r.1 r.2.1 r.2.2) • range (r.1 - r.2.1)) r.2.2)

theorem size_peel_le (r : ℕ × ℕ × Word) : (enc (peel r)).size ≤ (enc r).size := by
  have := size_deleteWord_le (braid (someRing r.1 r.2.1 r.2.2) • range (r.1 - r.2.1)) r.2.2
  simp only [peel, size_pair, size_enc_nat]
  omega

/-- A word that shows the first `k` rings. -/
def allRings (k : ℕ) (r : ℕ × ℕ × Word) : Word := collect (fun r => someRing r.1 r.2.1 r.2.2) peel k r

@[polytime] theorem polyTime_peel : PolyTime peel := by unfold peel; polytime

@[polytime] theorem polyTime_allRings : PolyTime fun p : ℕ × ℕ × ℕ × Word => allRings p.1 p.2 :=
  polyTime_collect polyTime_someRing polyTime_peel size_peel_le

/-- The peg `i` is not the centre of the rotation. -/
def OffCentre (q : ℕ) (δ : Braid) (i : ℕ) : Prop := ∀ k, 0 < k → k < q → perm (δ ^ k) i ≠ i

theorem allRings_of_le_one (h : n ≤ 1) : allRings k (n, q, d) = [] := by
  induction k generalizing n d with
  | zero => rfl
  | succ k ih => rw [allRings, collect_succ, ← allRings, peel, ih (by omega), someRing, ite_eq_left h]; rfl

/-- **Seen through all its rings, a rotation has every generator as a petal**, except at its centre. -/
theorem allRings_spec (h : IsRoot n q (braid d)) (hk : n ≤ k) : braid (allRings k (n, q, d)) ∈ Br 0 n ∧
    ∀ j < n, OffCentre q (braid d) (perm (braid (allRings k (n, q, d))) j) →
      IsPetal n q (braid d) (braid (allRings k (n, q, d)) • of j) := by
  induction n using Nat.strong_induction_on generalizing k d with | _ n ih => ?_
  have pos := h.pos
  obtain few | two := le_or_gt n 1
  · rw [allRings_of_le_one few, eq_one_of_mem_Br h.mem few]
    refine ⟨one_mem _, fun j hj off => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ : q = 1 ∧ j = 0 ∧ n = 1 := by have : ¬ 1 < q := (off 1 Nat.one_pos · (by simp)); omega
    simpa [IsPetal, images, around_succ_self (i := 0)] using Within.refl (of 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨m, rfl, -, shows⟩ := someRing_spec h two
  rw [allRings, collect_succ, ← allRings]
  simp only [peel, Nat.add_sub_cancel, braid_append]
  generalize braid (someRing (m + q) q d) = β at shows
  have ring := shows.hasRing
  have inner := (braid_deleteWord (β • range m) d).trans shows.delete_eq.symm
  obtain ⟨mem, petals⟩ := ih m (by omega) (k := k) (inner ▸ ring.isRoot_delete) (by omega)
  generalize braid (allRings k _) = μ at mem petals
  rw [inner] at petals
  refine ⟨mul_mem shows.mem (Br_mono le_rfl (by omega) mem), fun j hj off => ?_⟩
  rw [mul_smul]
  refine .of_conj shows.mem ?_
  obtain lt | le := lt_or_ge j m
  · refine ring.isPetal_of_delete (smul_mem_Fr mem (of_mem_Fr (Nat.zero_le j) lt))
      (petals j lt fun k h₁ h₂ e => off k h₁ h₂ ?_)
    have fixed := ring.inside.1
    rw [← delete_pow fixed, perm_delete_range (pow_mem (show _ ∈ MulAction.stabilizer Braid (range m) from fixed) k)
      (perm_mem_interval mem (Nat.zero_le j) lt).2, inv_conj_pow] at e
    simpa using congrArg (perm β) e
  · rw [smul_of_of_outside mem (.inr le)]
    exact ring.isPetal_of le hj

end BraidConjugacy.Rotation
