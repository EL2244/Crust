import ShannonKEM.Quantum.Simulation.Gadgets
/-!
# Sharing qubits among gadgets

Many gadgets can read the same qubits in three ways: one after another (`inTurn`), at the same time
from copies (`shared`), or by passing the qubits round as in a Latin square (`grid`).
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.Gadget
open Classical Sum Function
variable {W W' ι κ μ I J Row Col : Type} {g g' d d' : ℝ}
  {f : RandomFunction → Bits W → Bits ι → Bits κ} {φ χ : RandomFunction → Bits W → Bits ι → Bit}

/-- A gadget on the outputs of another. -/
theorem into {h : RandomFunction → Bits W → Bits κ → Bits μ}
    {χ : RandomFunction → Bits W → Bits κ → Bit} (first : Writes g d f) (second : Gadget g' d' h χ) :
    Gadget (g + g') (d + d') (fun R c x => h R c (f R c x)) fun R c x => χ R c (f R c x) :=
  (andThen first (second.within inr inr_injective id)).keep inr inr_injective le_rfl le_rfl
    (fun _ _ _ _ => rfl) fun _ _ _ => zero_add _

/-- Two computations on the same input. -/
theorem pair {h : RandomFunction → Bits W → Bits ι → Bits μ} (first : Writes g d f)
    (second : Writes g' d' h) : Writes (g + g') (d + d') fun R c x => f R c x ⧺ h R c x :=
  (andThen first (within second inl inl_injective id)).congr le_rfl le_rfl (fun _ _ _ _ => rfl)
    fun _ _ _ => zero_add _

/-- Two signs on the same input. -/
theorem add (first : Signs g d φ) (second : Signs g' d' χ) :
    Signs (g + g') (d + d') fun R c x => φ R c x + χ R c x :=
  (andThen first (within second inl inl_injective id)).signs le_rfl le_rfl fun _ _ _ => rfl

/-- Copies of distinct qubits. -/
theorem copy [Fintype κ] (e : κ → ι) (distinct : Injective e) :
    Writes (Fintype.card κ * 2) 2 fun _ (_ : Bits W) (x : Bits ι) k => x (e k) :=
  (parallel (gate (W := W) (ι := Unit) (by simp) fun x => x ()) (fun k _ => e k)
    (fun _ _ h => Prod.ext (distinct h) rfl) fun _ => id).keep (·, ())
    (fun _ _ h => congrArg Prod.fst h) le_rfl le_rfl (fun _ _ _ _ => rfl)
    fun _ _ _ => Finset.sum_const_zero

/-- The values of classical wires. -/
theorem load [Fintype κ] (w : κ → W) :
    Writes (Fintype.card κ * 2) 2 fun _ (c : Bits W) (_ : Bits ι) k => c (w k) :=
  (parallel ((controlled (by simp) (Embedding.refl Empty) (Option.some ()) fun _ => 1).waste
    (by norm_num)) (fun (_ : κ) i => (i.elim : ι))
    (fun p => p.2.elim) fun k _ => w k).keep (·, ()) (fun _ _ h => congrArg Prod.fst h) le_rfl le_rfl
    (fun _ c _ k => by
      simpa using (by decide : ∀ b : Bit, (if b = 1 then 1 else 0) = b) (c (w k)))
    fun _ _ _ => Finset.sum_const_zero

/-- The input, filled up with zeros. -/
theorem pad [Fintype ι] [Fintype κ] (e : ι ↪ κ) :
    Writes (Fintype.card ι * 2) 2 fun _ (_ : Bits W) (x : Bits ι) => extend e x (0 : Bits κ) := by
  have split (k : κ) : (∃ i, e i = k ∧ extend e (inl : ι → ι ⊕ κ) inr k = inl i) ∨
      (¬ ∃ i, e i = k) ∧ extend e (inl : ι → ι ⊕ κ) inr k = inr k := by
    by_cases h : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := h
      exact .inl ⟨i, rfl, e.injective.extend_apply ..⟩
    · exact .inr ⟨h, extend_apply' _ _ _ h⟩
  refine keep (pair (copy (W := W) (id : ι → ι) injective_id) (zeros (κ := κ))) (extend e inl inr)
    (LeftInverse.injective (g := e ⧺ id) fun k => ?_) (add_zero _).le (add_zero _).le
    (fun _ _ x k => ?_) fun _ _ _ => rfl
  · rcases split k with ⟨i, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl
  · rcases split k with ⟨i, rfl, h⟩ | ⟨none, h⟩ <;> rw [h]
    · exact (e.injective.extend_apply x 0 i).symm
    · exact (extend_apply' x (0 : Bits κ) k none).symm

/-- Gadgets one after another, on the same input. -/
theorem inTurn [Fintype J] {f : J → RandomFunction → Bits W → Bits ι → Bits κ}
    {φ : J → RandomFunction → Bits W → Bits ι → Bit} (h : ∀ j, Gadget g d (f j) (φ j)) :
    Gadget (Fintype.card J * g) (Fintype.card J * d) (fun R c x (p : J × κ) => f p.1 R c x p.2)
      fun R c x => ∑ j, φ j R c x := by
  have some (s : Finset J) : Gadget (s.card * g) (s.card * d)
      (fun R c x (p : {j // j ∈ s} × κ) => f p.1 R c x p.2) fun R c x => ∑ j ∈ s, φ j R c x := by
    induction s using Finset.induction_on with
    | empty =>
      have none (p : {j // j ∈ (∅ : Finset J)} × κ) : False := Finset.notMem_empty _ p.1.2
      exact keep (zeros (κ := Unit)) (fun _ => ()) (fun p => (none p).elim) (by simp) (by simp)
        (fun _ _ _ p => (none p).elim) fun _ _ _ => Finset.sum_empty.symm
    | insert j s new ih =>
      rw [Finset.card_insert_of_notMem new, Nat.cast_succ]
      refine (ih.andThen ((h j).within inl inl_injective id)).keep
        (fun p => if old : p.1.1 ∈ s then inl (⟨p.1.1, old⟩, p.2) else inr p.2) ?_
        (by linarith) (by linarith) ?_ fun R c x => by rw [Finset.sum_insert new]; exact add_comm ..
      · rintro ⟨⟨a, ha⟩, k⟩ ⟨⟨b, hb⟩, k'⟩
        rcases Finset.mem_insert.1 ha with rfl | olda <;>
          rcases Finset.mem_insert.1 hb with rfl | oldb <;> simp [*]
      · rintro R c x ⟨⟨a, ha⟩, k⟩
        rcases Finset.mem_insert.1 ha with rfl | old <;> simp [*]
  exact (some Finset.univ).keep (fun p => (⟨p.1, Finset.mem_univ _⟩, p.2))
    (by rintro ⟨a, k⟩ ⟨b, k'⟩; simp) le_rfl le_rfl (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- Many copies of the input, by doubling. -/
theorem fanOut [Fintype ι] (n : ℕ) : ∀ (J : Type) [Fintype J], Fintype.card J ≤ 2 ^ n →
    Writes (Fintype.card J * Fintype.card ι * 2) (2 * n + 2)
      fun _ (_ : Bits W) (x : Bits ι) (p : J × ι) => x p.2 := by
  induction n with
  | zero =>
    intro J _ few
    exact (copy (Prod.snd : J × ι → ι) fun p q h =>
      Prod.ext (Fintype.card_le_one_iff.1 few _ _) h).congr (by simp) (by simp)
      (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  | succ n ih =>
    intro J _ few
    obtain ⟨a, b, total, le, half⟩ : ∃ a b, Fintype.card J = a + b ∧ b ≤ a ∧ a ≤ 2 ^ n :=
      ⟨(Fintype.card J + 1) / 2, Fintype.card J / 2, by omega⟩
    let e : J ≃ Fin a ⊕ Fin b := Fintype.equivOfCardEq (by simp [total])
    have more := copy (W := W)
      (fun p : Fin b × ι => (inr (Fin.castLE le p.1, p.2) : ι ⊕ Fin a × ι))
      (by rintro ⟨p, i⟩ ⟨q, j⟩; simp [Fin.ext_iff])
    have sort : Injective fun p : (Fin a ⊕ Fin b) × ι => p.1.map (·, p.2) (·, p.2) := by
      rintro ⟨p | p, i⟩ ⟨q | q, j⟩ <;> simp
    refine (andThen (ih (Fin a) (by simpa using half)) more).keep _
      (sort.comp (e.injective.prodMap injective_id)) ?_ (by push_cast; linarith) ?_
      fun _ _ _ => add_zero _
    · simp only [total, Fintype.card_fin, Fintype.card_prod]
      push_cast
      linarith
    · rintro R c x ⟨j, i⟩
      simp only [comp_apply, Prod.map]
      cases e j <;> rfl

/-- Copies of a gadget at the same time, each with its own wires and a copy of the input. -/
theorem shared [Fintype ι] [Fintype J] (h : Gadget g d f φ) (n : ℕ) (few : Fintype.card J ≤ 2 ^ n)
    (w : J → W → W') :
    Gadget (Fintype.card J * (Fintype.card ι * 2 + g)) (2 * n + 2 + d)
      (fun R c x (p : J × κ) => f R (fun v => c (w p.1 v)) x p.2)
      fun R c x => ∑ j, φ R (fun v => c (w j v)) x :=
  (into (fanOut n J few) (h.parallel Prod.mk (fun _ _ h => h) w)).congr (by linarith) le_rfl
    (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- One copy of a gadget for each pair of a row and a column. In round `t`, column `j` meets row
`t + j`, so there are as many rounds as rows. -/
theorem grid [Fintype I] [AddCommGroup I] [Fintype J]
    {f : RandomFunction → Bits W → Bits (Row ⊕ Col) → Bits κ}
    {φ : RandomFunction → Bits W → Bits (Row ⊕ Col) → Bit} (cell : Gadget g d f φ)
    (few : Fintype.card J ≤ Fintype.card I) (w : I → J → W → W') :
    Gadget (Fintype.card I * (Fintype.card J * g)) (Fintype.card I * d)
      (fun R c (x : Bits (I × Row ⊕ J × Col)) (p : I × J × κ) => f R (fun v => c (w p.1 p.2.1 v))
        (fun q => x (q.map (Prod.mk p.1) (Prod.mk p.2.1))) p.2.2)
      fun R c x => ∑ i, ∑ j, φ R (fun v => c (w i j v)) fun q => x (q.map (Prod.mk i) (Prod.mk j)) := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le few
  have round (t : I) := cell.parallel
    (fun j q => (q.map (Prod.mk (t + e j)) (Prod.mk j) : I × Row ⊕ J × Col))
    (by rintro ⟨j, p | p⟩ ⟨j', q | q⟩ <;> simp) fun j => w (t + e j) j
  refine (inTurn round).keep (fun p => (p.1 - e p.2.1, p.2)) ?_ le_rfl le_rfl
    (fun _ _ _ _ => by simp only [sub_add_cancel]) fun R c x => ?_
  · exact LeftInverse.injective (g := fun p => (p.1 + e p.2.1, p.2)) fun p => by simp
  · rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset I))]
    exact Finset.sum_congr rfl fun j _ =>
      Fintype.sum_equiv ⟨(· + e j), (· - e j), fun _ => by simp, fun _ => by simp⟩ _ _ fun _ => rfl

/-- The classical program chooses which qubit of a pool a gadget reads. By a binary tree of exchanges
it moves the one that the wires `w` name to the place `pool 0`. -/
theorem select (s : ℕ) : ∀ (pool : Bits (Fin s) → ι), Injective pool → ∀ (w : Fin s → W) (spare : ℝ),
    Gadget g d f φ (spare + 2 ^ s * 8) → ∃ π : Bits W → ι → ι,
      (∀ c, π c (pool 0) = pool fun j => c (w j)) ∧ (∀ c i, (∀ u, pool u ≠ i) → π c i = i) ∧
      Gadget g d (fun R c x => f R c fun i => x (π c i)) (fun R c x => φ R c fun i => x (π c i)) spare := by
  induction s with
  | zero =>
    exact fun pool _ w spare h => ⟨fun _ i => i, fun _ => congrArg pool (Subsingleton.elim _ _),
      fun _ _ _ => rfl, h.waste (by norm_num)⟩
  | succ s ih =>
    intro pool distinct w spare h
    obtain ⟨π, chosen, others, h⟩ := ih (fun u => pool (Fin.cons 0 u))
      (fun u v h => funext fun j => by simpa using congrFun (distinct h) j.succ) (fun j => w j.succ)
      (spare + 2 ^ s * 8) (h.waste (by rw [pow_succ]; linarith))
    rw [show (Fin.cons 0 0 : Bits (Fin (s + 1))) = 0 from Fin.cons_self_tail (0 : Bits (Fin (s + 1)))]
      at chosen
    -- The first bit of the name exchanges the two halves of the pool.
    obtain ⟨flip, inside, outside⟩ : ∃ flip : ι → ι,
        (∀ u, flip (pool u) = pool (Fin.cons (u 0 + 1) (Fin.tail u))) ∧ ∀ i, (∀ u, pool u ≠ i) → flip i = i :=
      ⟨extend pool (fun u => pool (Fin.cons (u 0 + 1) (Fin.tail u))) id,
        fun _ => by rw [distinct.extend_apply],
        fun i hi => by rw [extend_apply' _ _ _ fun ⟨u, hu⟩ => hi u hu]; rfl⟩
    have undo (i : ι) : flip (flip i) = i := by
      by_cases used : ∃ u, pool u = i
      · obtain ⟨u, rfl⟩ := used
        rw [inside, inside, Fin.cons_zero, Fin.tail_cons,
          (by decide : ∀ b : Bit, b + 1 + 1 = b), Fin.cons_self_tail]
      · simp only [outside i fun u hu => used ⟨u, hu⟩]
    have h := h.renamed (spare := spare) (Finset.univ.map ⟨pool, distinct⟩)
      (by rw [Finset.card_map, Finset.card_univ, Fintype.card_pi_const, ZMod.card]
          push_cast; rw [pow_succ]; linarith)
      (w 0) flip undo fun i hi => outside i fun u hu => hi (Finset.mem_map.2 ⟨u, Finset.mem_univ _, hu⟩)
    refine ⟨fun c i => if c (w 0) = 1 then flip (π c i) else π c i, fun c => ?_,
      fun c i hi => by simp only [others c i fun _ => hi _, outside i hi, ite_self], ?_⟩
    · refine Eq.trans ?_ (congrArg pool (Fin.cons_self_tail fun j => c (w j)))
      rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (c (w 0)) with bit | bit <;>
        simp [chosen, inside, bit] <;> rfl
    · have same (c : Bits W) (x : Bits ι) (i : ι) : (if c (w 0) = 1 then x ∘ flip else x) (π c i) =
          x (if c (w 0) = 1 then flip (π c i) else π c i) := by split_ifs <;> rfl
      simpa only [same] using h

end ShannonKEM.KEM.Simulation.Gadget
