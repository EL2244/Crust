import QuantumIdealCipher.Square.Storage
import QuantumIdealCipher.Chains.LeastMembers

/-! # Simulators of growing size on one memory

The simulators share one table and one pool. Each uses the first cells of the table and the middle of the pool, and has
its own work space. A table keeps its entries in its first cells, so nothing has to be moved when the next simulator
takes over, and the paper's map `Grow` is not needed. -/

noncomputable section
namespace QuantumIdealCipher.Storage
variable {net : Network} {ι : Type} {cells pool : ι → ℕ} {C W R : ι → Type}
  (st : ∀ j, Storage net (cells j) (pool j) (C j) (W j) (R j)) (s L : ℕ)

/-- The labels of the table, the flags of the pool, and the rest of each simulator's control register. -/
abbrev SharedControl (net : Network) (s L : ℕ) (R : ι → Type) : Type :=
  (Labels net.roundShape s × (Pool L → Bool)) × ∀ j, R j

/-- The words of the table and of the pool, and the work words of each simulator. -/
abbrev SharedWords : Type := (Cells net.roundShape s ⊕ Pool L) ⊕ Σ j, {w // (st j).role w = none}

instance decidableEqSharedControl : DecidableEq (SharedControl net s L R) := Classical.decEq _

instance decidableEqSharedWords : DecidableEq (SharedWords st s L) := Classical.decEq _

/-- The memory that all the simulators share. -/
def shared : Storage net s L (SharedControl net s L R) (SharedWords st s L) (∀ j, R j) where
  control := .refl _
  idle := {rest | ∀ j, rest j ∈ (st j).idle}
  someIdle := ⟨fun j => (st j).someIdle, fun j => (st j).someIdle.2⟩
  register := .inl
  role := Sum.getLeft?
  role_eq _ _ := Sum.getLeft?_eq_some_iff

theorem card_sharedWords [Fintype ι] [∀ j, Fintype (W j)] {k : ℕ} (each : ∀ j, Fintype.card (W j) ≤ k) :
    Fintype.card (SharedWords st s L) ≤ s * 2 + 2 * L + Fintype.card ι * k := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  exact add_le_add (by simp) (Finset.sum_le_card_nsmul _ _ _ fun j _ => (Fintype.card_subtype_le _).trans (each j))

variable [DecidableEq ι] {s L} (j : ι) (hs : cells j ≤ s) (hL : pool j ≤ L)

/-- Where the cells and the pool of simulator number `j` lie in the shared ones. -/
abbrev widen : Cells net.roundShape (cells j) ⊕ Pool (pool j) → Cells net.roundShape s ⊕ Pool L :=
  Sum.map (Prod.map (Fin.castLE hs) id) (Prod.map id (Fin.castLE hL))

theorem widen_injective : Function.Injective (widen (net := net) j hs hL) :=
  ((Fin.castLE_injective hs).prodMap Function.injective_id).sumMap
    (Function.injective_id.prodMap (Fin.castLE_injective hL))

/-- The registers of simulator number `j`. -/
def share : View (C j) (W j) (SharedControl net s L R) (SharedWords st s L) where
  get c := (st j).control.symm (((Labels.cut hs c.1.1).1, fun p => c.1.2 (p.1, p.2.castLE hL)), c.2 j)
  set c a :=
    (((Labels.cut hs).symm (((st j).control a).1.1, (Labels.cut hs c.1.1).2),
        fun p => if h : p.2.val < pool j then ((st j).control a).1.2 (p.1, ⟨p.2, h⟩) else c.1.2 p),
      Function.update c.2 j ((st j).control a).2)
  base := (st j).control.symm ((noLabels, Pool.flags _ 0), (st j).someIdle)
  word w :=
    if h : (st j).role w = none then .inr ⟨j, w, h⟩
    else .inl (widen j hs hL (((st j).role w).get (Option.isSome_iff_ne_none.2 h)))
  word_injective w w' same := by
    rcases role : (st j).role w with _ | k <;> rcases role' : (st j).role w' with _ | k' <;> simp [role, role'] at same
    · exact same
    · rw [((st j).role_eq _ _).1 role, ((st j).role_eq _ _).1 role', widen_injective j hs hL same]
  get_set _ _ := by simp
  set_get _ := Prod.ext (Prod.ext (by simp) (funext fun _ => by simp)) (by simp)
  set_set _ _ _ := by
    refine Prod.ext (Prod.ext (by simp) (funext fun p => ?_)) (by simp)
    by_cases middle : p.2.val < pool j <;> simp [middle]

theorem share_register (k) : (share st j hs hL).word ((st j).register k) = .inl (widen j hs hL k) := by simp [share]

variable {st j} {V : Type} [AddCommGroup V]

/-- The simulator's memory between calls, without its port. -/
abbrev memory {C W R : Type} (st : Storage net s L C W R) (T : Table net.roundShape s V) (h : ℤ) (rest : R) :
    Sketch C W V := ((st.sketch T h rest).1.2, fun w => (st.sketch T h rest).2 (.inr w))

theorem words_share (T : Table net.roundShape s V) (h : ℤ) (rest own) (w : W j) :
    ((shared st s L).memory T h rest).2 ((share st j hs hL).word w) = ((st j).memory (T.firstCells hs) h own).2 w := by
  rcases role : (st j).role w with _ | k
  · simp [sketch, share, role, shared]
  · rw [((st j).role_eq _ _).1 role, share_register]
    simp only [sketch, Sum.elim_inr, role_register]
    cases k <;> rfl

/-- If the table ends early and the pool stays in the middle, then simulator number `j` sees all that matters. -/
theorem sees_share {T T' : Table net.roundShape s V} {h h' : ℤ} (rest : ∀ j, R j) (own : R j)
    (ends : T.EndsBy (cells j)) (ends' : T'.EndsBy (cells j)) (later : (Labels.cut hs T'.1).2 = (Labels.cut hs T.1).2)
    (low : |h| ≤ pool j) (low' : |h'| ≤ pool j) :
    (share st j hs hL).Sees ((st j).memory (T.firstCells hs) h (rest j)) ((st j).memory (T'.firstCells hs) h' own)
      ((shared st s L).memory T h rest) ((shared st s L).memory T' h' (Function.update rest j own)) := by
  have outer (p : Pool L) (hp : ¬p.2.val < pool j) : h ≤ p.position ↔ h' ≤ p.position := by
    rw [abs_le] at low low'
    unfold Pool.position
    split_ifs <;> omega
  refine ⟨rfl, ?_, words_share hs hL T h _ _, words_share hs hL T' h' _ _, ?_⟩
  · simp only [share, sketch, Equiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ (funext fun p => ?_)) rfl
    · exact (Labels.cut hs).symm_apply_eq.2 (Prod.ext rfl later.symm)
    · exact dite_eq_iff'.2 ⟨fun _ => rfl, fun hp => decide_eq_decide.2 (outer p hp)⟩
  rintro ((⟨i, p⟩ | p) | _)
  · rcases lt_or_ge i.val (cells j) with front | back
    · exact .inl ⟨_, share_register st j hs hL (.inl (⟨i, front⟩, p))⟩
    · exact .inr (by simp [sketch, shared, ends.word i back, ends'.word i back, ZeroOrFresh])
  · by_cases middle : p.2.val < pool j
    · exact .inl ⟨_, share_register st j hs hL (.inr (p.1, ⟨p.2, middle⟩))⟩
    · exact .inr ⟨if_congr (outer p middle).symm rfl rfl, zeroOrFresh_zero.ite _⟩
  · exact .inr ⟨rfl, zeroOrFresh_zero⟩

/-- **In the shared memory, a simulator does what it does in its own.** -/
theorem Simulates.shared [Fintype ι] [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    {sim : OracleCircuit net.cipherShape (C j) (net.roundShape.Port ⊕ W j)} {request} {H H' : ℕ}
    (h : (st j).Simulates sim request (cells j) H H') (room : H ≤ pool j) (room' : H' ≤ pool j) :
    (shared st s L).Simulates (sim.place ((share st j hs hL).placement.withQuery _)) request (cells j) H H' := by
  constructor
  rintro V _ _ F K x _ generic fg fits ⟨T, height, rest, holds, low, idle⟩
  have small : (ideal F (withWords K x)).ncard ≤ cells j :=
    (Set.ncard_le_ncard (ideal_mono Oracle.le_learn) (generic.ideal_finite (Oracle.learn_fg (withWords_fg fg x)))).trans
      fits.rounds
  obtain ⟨front, ends⟩ := holds.firstCells hs small
  obtain ⟨_, ⟨front', height', own, holds', low', idle'⟩, moves⟩ :=
    h.moves generic fg fits ⟨_, height, _, front, low, idle j⟩
  obtain ⟨T', rfl, ends', later⟩ := ends.exists_with_front hs front'
  refine ⟨_, ⟨T', height', Function.update rest j own, holds'.of_firstCells hs ends', low', fun i => ?_⟩, ?_⟩
  · rcases eq_or_ne i j with rfl | other
    · simpa using idle'
    · simpa [other] using idle i
  · exact (sees_share hs hL rest own ends ends' later (by omega) (by omega)).calls moves

end QuantumIdealCipher.Storage
