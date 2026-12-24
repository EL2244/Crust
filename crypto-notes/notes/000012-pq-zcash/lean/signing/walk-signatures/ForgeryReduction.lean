import CoverBound
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Walk
variable {α X Lab ι : Type*} {N : ℕ}

/-- node address = tweak: layer, first h digits, last w digits (other digits erased) -/
abbrev Addr (α : Type*) (N : ℕ) := ℕ × (Fin N → Option α)

def addr (h w t : ℕ) (D : Fin N → α) : Addr α N :=
  (t, fun p => if p.val < t ∧ (p.val < h ∨ t - w ≤ p.val) then some (D p) else none)

/-- graph edge; depends on the node and the digit only -/
def child (h w : ℕ) (u : Addr α N) (d : α) : Addr α N :=
  (u.1 + 1, fun p => if p.val < h ∨ u.1 + 1 - w ≤ p.val then
      (if p.val = u.1 then some d else u.2 p) else none)

lemma child_addr (h w : ℕ) (D : Fin N → α) (t : Fin N) :
    child h w (addr h w t D) (D t) = addr h w (t + 1) D := by
  unfold child addr
  refine Prod.ext rfl (funext fun p => ?_)
  by_cases e : p.val = t.val
  · obtain rfl : p = t := Fin.ext e
    simp
  · simp only [if_neg e]
    split_ifs <;> first | rfl | omega

lemma addr_zero (h w : ℕ) (D D' : Fin N → α) : addr h w 0 D = addr h w 0 D' := by
  simp [addr]

variable (H : Addr α N → X → (α → Lab) → Lab) (x : Addr α N → X) (z : α → Lab) (h w : ℕ)

/-- honest block of a node with k layers below it (z = fixed padding block of the last layer) -/
def blk : ℕ → Addr α N → α → Lab
  | 0, _ => z
  | k+1, u => fun d => H (child h w u d) (x (child h w u d)) (blk k (child h w u d))

def hblk (u : Addr α N) : α → Lab := blk H x z h w (N - u.1) u
/-- honest label -/
def lab (u : Addr α N) : Lab := H u (x u) (hblk H x z h w u)

lemma hblk_child (D : Fin N → α) (t : Fin N) :
    hblk H x z h w (addr h w t D) (D t) = lab H x z h w (addr h w (t + 1) D) := by
  unfold lab hblk
  have e : N - (addr h w t D).1 = (N - (t + 1)) + 1 := by
    have := t.2; show N - t.val = _; omega
  rw [e, blk]; simp only [child_addr]; rfl

/-- the labels fix the blocks -/
lemma hblk_eq (u : Addr α N) :
    hblk H x z h w u = if u.1 < N then fun d => lab H x z h w (child h w u d) else z := by
  unfold lab hblk
  split_ifs with c
  · rw [show N - u.1 = (N - (u.1 + 1)) + 1 by omega, blk]; rfl
  · rw [show N - u.1 = 0 by omega, blk]

/-- other secrets that give each node its label give the same blocks throughout -/
lemma hblk_sibling (x' : Addr α N → X) (e : ∀ u, H u (x' u) (hblk H x z h w u) = lab H x z h w u) :
    hblk H x' z h w = hblk H x z h w := by
  have : ∀ k (u : Addr α N), N - u.1 = k → hblk H x' z h w u = hblk H x z h w u := by
    intro k
    induction k with
    | zero => intro u c; rw [hblk_eq, hblk_eq, if_neg (by omega), if_neg (by omega)]
    | succ k ih =>
      intro u c
      rw [hblk_eq, hblk_eq, if_pos (by omega), if_pos (by omega)]
      funext d
      rw [← e, lab, ih _ (by show N - (u.1 + 1) = k; omega)]
  exact funext fun u => this _ u rfl

lemma lab_sibling (x' : Addr α N → X) (e : ∀ u, H u (x' u) (hblk H x z h w u) = lab H x z h w u) :
    lab H x' z h w = lab H x z h w := by
  funext u
  rw [← e, lab, hblk_sibling H x z h w x' e]

/-- a block depends only on the secrets of later layers -/
lemma hblk_below (x' : Addr α N → X) (u : Addr α N) (e : ∀ v, u.1 < v.1 → x' v = x v) :
    hblk H x' z h w u = hblk H x z h w u := by
  unfold hblk
  induction N - u.1 generalizing u with
  | zero => rfl
  | succ k ih =>
    funext d
    simp only [blk]
    rw [e _ (Nat.lt_succ_self _), ih _ fun v hv => e v (Nat.lt_of_succ_lt hv)]

/-- verifier: N+1 rows (sx t, sB t), N digits -/
def Accept (root : Lab) (D : Fin N → α) (sx : ℕ → X) (sB : ℕ → α → Lab) : Prop :=
  H (addr h w 0 D) (sx 0) (sB 0) = root ∧
  ∀ t : Fin N, H (addr h w (t + 1) D) (sx (t + 1)) (sB (t + 1)) = sB t (D t)

/-- public root (independent of the digest) -/
def root : Lab := lab H x z h w (0, fun _ => none)

lemma root_eq (D : Fin N → α) : root H x z h w = lab H x z h w (addr h w 0 D) := by
  simp [root, addr]

theorem correctness (D : Fin N → α) :
    Accept H h w (root H x z h w) D (fun t => x (addr h w t D))
      (fun t => hblk H x z h w (addr h w t D)) :=
  ⟨(root_eq H x z h w D).symm, fun t => (hblk_child H x z h w D t).symm⟩

/-- target collision at row t: same tweak, same label, different input -/
def TColl (D : Fin N → α) (sx : ℕ → X) (sB : ℕ → α → Lab) (t : ℕ) : Prop :=
  H (addr h w t D) (sx t) (sB t) = lab H x z h w (addr h w t D) ∧
  (sx t, sB t) ≠ (x (addr h w t D), hblk H x z h w (addr h w t D))

/-- up to any row T: a target collision at a row ≤ T, or row T is the honest input -/
theorem accept_dichotomy (D sx sB) (hA : Accept H h w (root H x z h w) D sx sB) (T : ℕ) (hT : T ≤ N) :
    (∃ t ≤ T, TColl H x z h w D sx sB t) ∨
      (sx T = x (addr h w T D) ∧ sB T = hblk H x z h w (addr h w T D)) := by
  have fin : ∀ T, H (addr h w T D) (sx T) (sB T) = lab H x z h w (addr h w T D) →
      (∃ t ≤ T, TColl H x z h w D sx sB t) ∨
      (sx T = x (addr h w T D) ∧ sB T = hblk H x z h w (addr h w T D)) := by
    intro T e
    by_cases c : (sx T, sB T) = (x (addr h w T D), hblk H x z h w (addr h w T D))
    · exact Or.inr (Prod.mk.inj c)
    · exact Or.inl ⟨T, le_rfl, e, c⟩
  induction T with
  | zero => exact fin 0 (hA.1.trans (root_eq H x z h w D))
  | succ T ih =>
    rcases ih (by omega) with ⟨t, ht, c⟩ | ⟨_, e⟩
    · exact Or.inl ⟨t, by omega, c⟩
    · refine fin _ ?_
      have := hA.2 ⟨T, by omega⟩
      rw [show sB (⟨T, by omega⟩ : Fin N).val = _ from e] at this
      exact this.trans (hblk_child H x z h w D ⟨T, by omega⟩)

end Walk

namespace Walk
variable {α X Lab ι : Type*} {n : ℕ}

def pre (h : ℕ) (D : Fin (h + n) → α) : Fin h → α := fun p => D (Fin.castAdd n p)
def rest (h : ℕ) (D : Fin (h + n) → α) : Fin n → α := fun p => D (Fin.natAdd h p)

/-- two digests visit the same node at instance layer t iff same instance and window match -/
theorem addr_eq_iff (h w t : ℕ) (D D' : Fin (h + n) → α) :
    addr h w (h + t) D' = addr h w (h + t) D ↔
      pre h D' = pre h D ∧ Match (rest h D) w t (rest h D') := by
  unfold addr pre rest Match
  simp only [Prod.mk.injEq, true_and, funext_iff]
  constructor
  · intro e
    refine ⟨fun p => ?_, fun p a b => ?_⟩
    · have := e (Fin.castAdd n p)
      have hp := p.2
      rw [if_pos (by simp only [Fin.val_castAdd]; omega), if_pos (by simp only [Fin.val_castAdd]; omega)] at this
      exact Option.some.inj this
    · have := e (Fin.natAdd h p)
      rw [if_pos (by simp only [Fin.val_natAdd]; omega), if_pos (by simp only [Fin.val_natAdd]; omega)] at this
      exact Option.some.inj this
  · rintro ⟨e1, e2⟩ p
    split_ifs with c
    · congr 1
      induction p using Fin.addCases with
      | left p => exact e1 p
      | right p => simp only [Fin.val_natAdd] at c; exact e2 p (by omega) (by omega)
    · rfl

/-- Reduction lemma. Ds i are the signed digests; j 0..j K are the checked instance layers.
If the forged digest D is not covered (same predicate as in cover_bound_instances), an accepting
path contains a target collision, or the honest secret of a node at a checked layer that lies on
no signed path (at any row). -/
theorem forgery_reduction (h w : ℕ) (H : Addr α (h + n) → X → (α → Lab) → Lab) (x) (z : α → Lab)
    (j : ℕ → ℕ) (K : ℕ) (hj : ∀ k ≤ K, j k ≤ n) (Ds : ι → Fin (h + n) → α) (D sx sB)
    (hA : Accept H h w (root H x z h w) D sx sB)
    (hc : ¬ ∀ k ≤ K, ∃ i, pre h (Ds i) = pre h D ∧ Match (rest h D) w (j k) (rest h (Ds i))) :
    (∃ t ≤ h + n, TColl H x z h w D sx sB t) ∨
    ∃ k ≤ K, sx (h + j k) = x (addr h w (h + j k) D) ∧
      sB (h + j k) = hblk H x z h w (addr h w (h + j k) D) ∧
      ∀ i t, addr h w t (Ds i) ≠ addr h w (h + j k) D := by
  obtain ⟨k, hk⟩ := not_forall.1 hc
  obtain ⟨hk, hn⟩ := Classical.not_imp.1 hk
  have := hj k hk
  rcases accept_dichotomy H x z h w D sx sB hA (h + j k) (by omega) with ⟨t, ht, c⟩ | ⟨a, b⟩
  · exact Or.inl ⟨t, by omega, c⟩
  · refine Or.inr ⟨k, hk, a, b, fun i t e => hn ⟨i, ?_⟩⟩
    obtain rfl : t = h + j k := congrArg Prod.fst e
    exact (addr_eq_iff h w _ D (Ds i)).1 e

#print axioms correctness
#print axioms accept_dichotomy
#print axioms addr_eq_iff
#print axioms forgery_reduction
end Walk
