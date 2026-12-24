import ShannonKEM.Quantum.Simulation.Products
import ShannonKEM.Quantum.Simulation.Oracles
/-!
# Gadgets that are wired to known bits

The look-ups need no classical counterpart, since a classical query reads a memory. So here we put only
the gadgets together.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω ι ι' κ μ U V : Type}

/-- With the knowledge `K`, a gadget of `g` gates in `d` layers writes `F x`. -/
def CanWrite (R : Ω → RandomFunction) (K : Set (Item Ω)) (g d : ℕ) (F : Ω → Bits ι → Bits κ) : Prop :=
  ∃ f, Writes (W := BitsIn K) g d f ∧ ∀ ω x, f (R ω) (fun w => w.1 ω) x = F ω x

/-- The same for the sign `(-1)^⟨y, F x⟩`, which adds `F x` to an answer register. -/
def CanAdd [Fintype κ] (R : Ω → RandomFunction) (K : Set (Item Ω)) (g d : ℕ) (F : Ω → Bits ι → Bits κ) :
    Prop :=
  ∃ φ, Signs (W := BitsIn K) g d φ ∧ ∀ ω x y, φ (R ω) (fun w => w.1 ω) (x ⧺ y) = ∑ o, y o * F ω x o

variable {R : Ω → RandomFunction} {K : Set (Item Ω)} {g g' d d' n : ℕ} {F F' : Ω → Bits ι → Bits κ}

/-- A sum against the indicators of distinct strings has at most one term. -/
theorem sum_indicators (D : Finset (Bits ι)) (x : Bits ι) (f : Bits ι → Bit) :
    ∑ u ∈ D, truth (∀ j, x j = u j) * f u = truth (x ∈ D) * f x := by
  have other (u) (h : u ≠ x) : truth (∀ j, x j = u j) * f u = 0 := by
    rw [truth_neg fun same => h (funext same).symm, zero_mul]
  by_cases member : x ∈ D
  · rw [Finset.sum_eq_single_of_mem x member fun u _ => other u, truth_pos member, truth_pos fun _ => rfl]
  · rw [Finset.sum_eq_zero fun u hu => other u fun h => member (h ▸ hu), truth_neg member, zero_mul]

namespace CanWrite

theorem congr (h : CanWrite R K g d F) (gates : g ≤ g') (depth : d ≤ d')
    (same : ∀ ω x k, F ω x k = F' ω x k) : CanWrite R K g' d' F' :=
  have ⟨f, gadget, spec⟩ := h
  ⟨f, Gadget.mono gadget (Nat.cast_le.2 gates) (Nat.cast_le.2 depth),
    fun ω x => (spec ω x).trans (funext (same ω x))⟩

theorem within (h : CanWrite R K g d F) (e : ι → ι') (distinct : Injective e) :
    CanWrite R K g d fun ω x => F ω fun i => x (e i) :=
  have ⟨_, gadget, spec⟩ := h
  ⟨_, Gadget.within gadget e distinct id, fun ω _ => spec ω _⟩

theorem pair {G : Ω → Bits ι → Bits μ} (h : CanWrite R K g d F) (h' : CanWrite R K g' d' G) :
    CanWrite R K (g + g') (d + d') fun ω x => F ω x ⧺ G ω x := by
  obtain ⟨⟨f, gadget, spec⟩, f', gadget', spec'⟩ := And.intro h h'
  exact ⟨_, Gadget.mono (Gadget.pair gadget gadget') (by simp) (by simp),
    fun ω x => by simp only [spec, spec']⟩

theorem into {G : Ω → Bits κ → Bits μ} (h : CanWrite R K g d F) (h' : CanWrite R K g' d' G) :
    CanWrite R K (g + g') (d + d') fun ω x => G ω (F ω x) := by
  obtain ⟨⟨f, gadget, spec⟩, f', gadget', spec'⟩ := And.intro h h'
  exact ⟨_, Gadget.mono (Gadget.into gadget gadget') (by simp) (by simp),
    fun ω x => by simp only [spec, spec']⟩

/-- Write `F x`, and then add a function of it and of `x`. -/
theorem thenAdd [Fintype μ] {G : Ω → Bits (ι ⊕ κ) → Bits μ} (h : CanWrite R K g d F)
    (h' : CanAdd R K g' d' G) : CanAdd R K (g + g') (d + d') fun ω x => G ω (x ⧺ F ω x) := by
  obtain ⟨⟨f, gadget, spec⟩, φ, gadget', spec'⟩ := And.intro h h'
  have second := Gadget.within gadget' (ι' := (ι ⊕ μ) ⊕ κ) (Sum.map inl id ⧺ fun o => inl (inr o))
    (by rintro ((_ | _) | _) ((_ | _) | _) <;> simp) id
  refine ⟨_, ((Gadget.within gadget inl inl_injective id).andThen second).signs (by simp) (by simp)
    fun _ _ _ => zero_add _, fun ω x y => Eq.trans (congrArg _ (funext ?_)) (spec' ω (x ⧺ F ω x) y)⟩
  rintro ((_ | k) | _)
  exacts [rfl, congrFun (spec ω x) k, rfl]

/-- Write `F x`, and add it. -/
theorem canAdd [Fintype κ] (h : CanWrite R K g d F) : CanAdd R K (g + Fintype.card κ) (d + 1) F := by
  have products := Gadget.parallel
    (Gadget.sign (W := BitsIn K) (ι := Bool) (by simp) fun x => x true * x false)
    (fun (o : κ) b => (cond b (inr o) (inl (inr o)) : (ι ⊕ κ) ⊕ κ))
    (by rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;> simp) fun _ => id
  exact h.thenAdd (G := fun _ x k => x (inr k))
    ⟨_, products.signs (by simp) (by simp) fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem timesMatrix [Fintype ι] [Fintype κ] {m : ℕ} (bytes : Fintype.card ι ≤ n * 8) (few : n ≤ 2 ^ 20)
    (rows : Fintype.card κ ≤ m) {M : Ω → ι → Bits κ} (stored : ∀ i, bitsOf (M · i) ⊆ K) :
    CanWrite R K (n * (528 + 4 * m) + 42 * m) (2 * m + 596) fun ω x k => ∑ i, x i * M ω i k :=
  ⟨_, Gadget.mono (Gadget.timesMatrix bytes few rows fun k i => (⟨(M · i k), stored i ⟨k, rfl⟩⟩ : BitsIn K))
    (by push_cast; rfl) (by push_cast; rfl), fun _ _ => rfl⟩

/-- A constant table with a few entries. -/
theorem table [Fintype ι] [Fintype κ] (constants : HasConstants K) (D : Finset (Bits ι))
    (room : D.card ≤ n * 8) (few : n ≤ 2 ^ 20) (short : Fintype.card ι ≤ 48 ∧ Fintype.card κ ≤ 1200)
    (T : Bits ι → Bits κ) :
    CanWrite R K (n * 8520 + 50400) 3080 fun _ x k => truth (x ∈ D) * T x k := by
  let wire (b : Bit) : BitsIn K := ⟨_, constants b⟩
  refine ⟨_, Gadget.mono (Gadget.readEntry (ι := {u // u ∈ D}) (by simpa using room) few short.1 short.2
    (fun u i => wire (u.1 i)) fun u k => wire (T u.1 k)) (by push_cast; rfl) (by norm_num),
    fun _ x => funext fun k => Eq.trans ?_ (sum_indicators D x (T · k))⟩
  exact Finset.sum_coe_sort D fun u => truth (∀ j, x j = u j) * T u k

end CanWrite

namespace CanAdd
variable [Fintype κ]

theorem congr (h : CanAdd R K g d F) (gates : g ≤ g') (depth : d ≤ d')
    (same : ∀ ω x, F ω x = F' ω x) : CanAdd R K g' d' F' :=
  have ⟨φ, gadget, spec⟩ := h
  ⟨φ, Gadget.mono gadget (Nat.cast_le.2 gates) (Nat.cast_le.2 depth), fun ω x y => by rw [spec, same]⟩

theorem within (h : CanAdd R K g d F) (e : ι → ι') (distinct : Injective e) :
    CanAdd R K g d fun ω x => F ω fun i => x (e i) :=
  have ⟨_, gadget, spec⟩ := h
  ⟨_, Gadget.within gadget (Sum.map e id) (distinct.sumMap injective_id) id, fun ω x y =>
    Eq.trans (congrArg _ (funext (by rintro (_ | _) <;> rfl))) (spec ω (fun i => x (e i)) y)⟩

theorem add (h : CanAdd R K g d F) (h' : CanAdd R K g' d' F') :
    CanAdd R K (g + g') (d + d') fun ω x => F ω x + F' ω x := by
  obtain ⟨⟨φ, gadget, spec⟩, φ', gadget', spec'⟩ := And.intro h h'
  exact ⟨_, Gadget.mono (Gadget.add gadget gadget') (by simp) (by simp),
    fun ω x y => by simp only [spec, spec', Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩

/-- Leave further bits of the answer alone. -/
theorem padded [Fintype μ] (h : CanAdd R K g d F) : CanAdd R K g d fun ω x => F ω x ⧺ (0 : Bits μ) := by
  obtain ⟨φ, gadget, spec⟩ := h
  refine ⟨_, Gadget.within gadget (Sum.map id inl) (injective_id.sumMap inl_injective) id, fun ω x y => ?_⟩
  refine Eq.trans (congrArg _ (funext ?_)) ((spec ω x fun o => y (inl o)).trans ?_)
  · rintro (_ | _) <;> rfl
  · simp [Fintype.sum_sum_type]

/-- A large table, with `128 n` groups of 128 entries. -/
theorem table [Fintype U] [Fintype V] [Nonempty κ]
    (short : Fintype.card U ≤ 58 ∧ Fintype.card V = 7 ∧ Fintype.card κ ≤ 1100) (few : n ≤ 2 ^ 12)
    (constants : HasConstants K) (groups : Finset (Bits U)) (room : groups.card ≤ n * 128)
    {T : Ω → Bits (U ⊕ V) → Bits κ} (stored : ∀ a, bitsOf (T · a) ⊆ K)
    (support : ∀ ω a, a ∘ inl ∉ groups → T ω a = 0) : CanAdd R K (n * 1231400 + 2400) 18810 T := by
  have side : Fintype.card (Bits V) = 128 := by rw [Fintype.card_fun, short.2.1]; rfl
  obtain ⟨slot⟩ : Nonempty ({u // u ∈ groups} ↪ Fin n × Bits V) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, side]; simpa using room)
  obtain ⟨group, named⟩ : ∃ group : Fin n × Bits V → Bits U, ∀ u, group (slot u) = u.1 :=
    ⟨_, slot.injective.extend_apply Subtype.val 0⟩
  let wire (b : Bit) : BitsIn K := ⟨_, constants b⟩
  obtain ⟨entry, entries⟩ : ∃ entry : _ → _ → κ → BitsIn K, ∀ G v o ω,
      (entry G v o).1 ω = if ∃ u, slot u = G then T ω (group G ⧺ v) o else 0 :=
    ⟨fun G v o => if ∃ u, slot u = G then ⟨(T · (group G ⧺ v) o), stored _ ⟨o, rfl⟩⟩ else wire 0,
      fun _ _ _ _ => by dsimp only; split_ifs <;> rfl⟩
  refine ⟨_, Gadget.mono (Gadget.lookUp short.1 short.2.1.le few side short.2.2
    (fun G i => wire (group G i)) (fun v i => wire (v i)) entry) (by push_cast; rfl) (by norm_num),
    fun ω a y => ?_⟩
  -- Only the entry with the address `a` contributes to the sum.
  simp only [entries, wire, elim_inl, elim_inr, truth_and, mul_assoc, ← Finset.mul_sum, sum_indicators,
    truth_pos (Finset.mem_univ _), one_mul]
  let value (u : Bits U) := ∑ o, y o * T ω (u ⧺ fun i => a (inr i)) o
  refine (Fintype.sum_of_injective slot slot.injective
    (fun u => truth (∀ j, (a ∘ inl) j = u.1 j) * value u.1) _ (fun G unused => ?_) fun u => ?_).symm.trans ?_
  · simp only [ite_eq_right (show ¬ ∃ u, slot u = G from unused), mul_zero, Finset.sum_const_zero]
  · simp only [ite_eq_left (⟨u, rfl⟩ : ∃ v, slot v = slot u), named, value, comp_apply]
  rw [Finset.sum_coe_sort groups fun u => truth (∀ j, (a ∘ inl) j = u j) * value u, sum_indicators]
  simp only [value, show (a ∘ inl ⧺ fun i => a (inr i)) = a from Sum.elim_comp_inl_inr a]
  by_cases member : a ∘ inl ∈ groups
  · rw [truth_pos member, one_mul]
  · simp [support ω a member]

end CanAdd
end ShannonKEM.KEM.Simulation
