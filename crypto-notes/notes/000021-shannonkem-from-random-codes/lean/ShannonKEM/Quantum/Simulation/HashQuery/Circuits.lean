import ShannonKEM.Quantum.Simulation.HashQuery.Trees
import ShannonKEM.Quantum.Simulation.Oracles
/-!
# Small circuits, counted closely

The attacker queries the hash function classically and in superposition. The rules here build a
classical circuit and a gadget at the same time. They count every operation, since the gates of a
simulated query are subtracted from the margin.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function
variable {Ω ι ι' κ μ : Type}

/-- With the knowledge `K`, a gadget computes `F` by `n` operations, and later undoes them, in `d` layers
altogether. A classical circuit has about the same cost. -/
structure Makes (R : Ω → RandomFunction) (K : Set (Item Ω)) (n d : ℕ) (F : Ω → Bits ι → Bits κ) :
    Prop where
  gadget : ∃ f, Writes (W := BitsIn K) (2 * n) d f ∧ ∀ ω x, f (R ω) (fun w => w.1 ω) x = F ω x
  circuit : Evaluates R K (n + 32 * d) F

/-- The same for a condition on the input. -/
abbrev Decides (R : Ω → RandomFunction) (K : Set (Item Ω)) (n d : ℕ) (p : Bits ι → Prop) : Prop :=
  Makes R K n d fun _ x (_ : Unit) => truth (p x)

variable {R : Ω → RandomFunction} {K : Set (Item Ω)} {n n' n₀ d d' d₀ : ℕ} {F F' : Ω → Bits ι → Bits κ}
  {p p' : Bits ι → Prop}

/-- Compares two counts of gates or layers. -/
local macro "costs" : tactic => `(tactic| (push_cast; linarith))

namespace Makes

theorem of_gadget {g d' : ℝ} {f : RandomFunction → Bits (BitsIn K) → Bits ι → Bits κ}
    (gadget : Writes g d' f) (gates : g ≤ 2 * n) (depth : d' ≤ d)
    (spec : ∀ ω x, f (R ω) (fun w => w.1 ω) x = F ω x) (circuit : Evaluates R K (n + 32 * d) F) :
    Makes R K n d F := ⟨⟨f, Gadget.mono gadget gates depth, spec⟩, circuit⟩

theorem congr (h : Makes R K n d F) (le : n ≤ n' ∧ d ≤ d') (same : ∀ ω x k, F ω x k = F' ω x k) :
    Makes R K n' d' F' := by
  obtain ⟨⟨f, gadget, spec⟩, circuit⟩ := h
  exact of_gadget gadget (by linarith [(Nat.cast_le (α := ℝ)).2 le.1]) (Nat.cast_le.2 le.2)
    (fun ω x => (spec ω x).trans (funext (same ω x))) (circuit.congr (by omega) same)

theorem le (h : Makes R K n d F) (le : n ≤ n' ∧ d ≤ d') : Makes R K n' d' F :=
  h.congr le fun _ _ _ => rfl

/-- Keep some of the outputs. -/
theorem keep (h : Makes R K n d F) (e : μ → κ) (distinct : Injective e) :
    Makes R K n d fun ω x k => F ω x (e k) := by
  obtain ⟨⟨f, gadget, spec⟩, circuit⟩ := h
  exact ⟨⟨fun R c x k => f R c x (e k), Gadget.keep gadget e distinct le_rfl le_rfl (fun _ _ _ _ => rfl)
    fun _ _ _ => rfl, fun ω x => by simp only [spec]⟩, fun _ sub _ hx => (circuit sub hx).comp e⟩

/-- Read a part of a longer input. -/
theorem within (h : Makes R K n d F) (e : ι → ι') (distinct : Injective e) :
    Makes R K n d fun ω x => F ω fun i => x (e i) := by
  obtain ⟨⟨f, gadget, spec⟩, circuit⟩ := h
  exact ⟨⟨_, Gadget.within gadget e distinct id, fun ω _ => spec ω _⟩,
    fun _ sub _ hx => circuit sub (hx.comp e)⟩

/-- Compute `F`, and then `G`, which reads its result beside the input. -/
theorem andThen {G : Ω → Bits (ι ⊕ κ) → Bits μ} (h : Makes R K n d F) (h' : Makes R K n' d' G) :
    Makes R K (n + n') (d + d') fun ω x => F ω x ⧺ G ω (x ⧺ F ω x) := by
  obtain ⟨⟨f, gadget, spec⟩, circuit⟩ := h
  obtain ⟨⟨f', gadget', spec'⟩, circuit'⟩ := h'
  exact of_gadget (Gadget.andThen gadget gadget') (by costs) (by costs)
    (fun ω x => by simp only [spec, spec']) fun _ sub _ hx => ((circuit sub hx).bind fun _ sub' value =>
      value.append (circuit'.more sub sub' ((hx.more sub').append value))).le (by omega)

theorem pair {G : Ω → Bits ι → Bits μ} (h : Makes R K n d F) (h' : Makes R K n' d' G) :
    Makes R K (n + n') (d + d') fun ω x => F ω x ⧺ G ω x := h.andThen (h'.within inl inl_injective)

theorem bind {G : Ω → Bits (ι ⊕ κ) → Bits μ} (h : Makes R K n d F) (h' : Makes R K n' d' G) :
    Makes R K (n + n') (d + d') fun ω x => G ω (x ⧺ F ω x) := (h.andThen h').keep inr inr_injective

theorem into {G : Ω → Bits κ → Bits μ} (h : Makes R K n d F) (h' : Makes R K n' d' G) :
    Makes R K (n + n') (d + d') fun ω x => G ω (F ω x) := h.bind (h'.within inr inr_injective)

theorem query : Makes R K 150562 388 R :=
  of_gadget Gadget.query (by norm_num) (by norm_num) (fun _ _ => rfl)
    fun _ _ _ hx => hx.query.le (by omega)

variable [Fintype κ]

/-- A string that the solver has stored. -/
theorem stored {v : Ω → Bits κ} (h : bitsOf v ⊆ K) :
    Makes R K (Fintype.card κ) 2 fun ω (_ : Bits ι) => v ω :=
  of_gadget (Gadget.load fun k => (⟨(v · k), h ⟨k, rfl⟩⟩ : BitsIn K)) (by costs) (by costs)
    (fun _ _ => rfl) fun _ sub _ _ => ((Known.given h).more sub).le (Nat.zero_le _)

theorem zeros : Makes R K 2 0 fun _ (_ : Bits ι) => (0 : Bits κ) :=
  of_gadget Gadget.zeros (by costs) (by costs) (fun _ _ => rfl) fun _ _ _ _ => Known.const _

/-- A copy of a field of the input. -/
theorem field (e : κ → ι) (distinct : Injective e) :
    Makes R K (Fintype.card κ) 2 fun _ (x : Bits ι) k => x (e k) :=
  of_gadget (Gadget.copy e distinct) (by costs) (by costs) (fun _ _ => rfl)
    fun _ _ _ hx => (hx.comp e).le (Nat.zero_le _)

/-- Fill up a result with zeros. -/
theorem padded {G : Ω → Bits ι → Bits μ} (h : Makes R K n d G) (e : μ → κ) (distinct : Injective e) :
    Makes R K (n + 2) d fun ω x => extend e (G ω x) 0 := by
  refine ((h.pair (zeros (κ := κ))).keep (extend e inl inr)
    (LeftInverse.injective (g := e ⧺ id) fun k => ?_)).congr ⟨le_rfl, le_rfl⟩ fun _ _ k => ?_
  all_goals
    by_cases used : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := used
      simp only [distinct.extend_apply, Sum.elim_inl]
    · simp only [extend_apply' _ _ _ used, Sum.elim_inr, id]

/-- Combine two fields of the input, bit by bit. -/
theorem zipFields (op : Bit → Bit → Bit) (a b : κ → ι) (distinct : Injective (a ⧺ b)) :
    Makes R K (Fintype.card κ) 2 fun _ (x : Bits ι) k => op (x (a k)) (x (b k)) :=
  within (F := fun _ x k => op (x (inl k)) (x (inr k)))
    (of_gadget (Gadget.bitwise₂ op) (by costs) (by costs) (fun _ _ => rfl)
      fun _ _ _ hx => (Known.zipWith op (hx.comp inl) (hx.comp inr)).le (by omega)) _ distinct

/-- Combine a result with a field of the input. -/
theorem zipField (h : Makes R K n d F) (op : Bit → Bit → Bit) (e : κ → ι) (distinct : Injective e) :
    Makes R K (n + Fintype.card κ) (d + 2) fun ω x k => op (F ω x k) (x (e k)) :=
  h.bind (zipFields op inr (fun k => inl (e k)) (by rintro (_ | _) (_ | _) <;> simp [distinct.eq_iff]))

theorem zipWith (op : Bit → Bit → Bit) (h : Makes R K n d F) (h' : Makes R K n' d' F') :
    Makes R K (n + n' + Fintype.card κ) (d + d' + 2) fun ω x k => op (F ω x k) (F' ω x k) :=
  (h.pair h').into (zipFields op inl inr (by rintro (_ | _) (_ | _) <;> simp))

/-- One condition for each output. -/
theorem conditions {p : κ → Bits ι → Prop} (h : ∀ k, Decides R K n d (p k)) :
    Makes R K (Fintype.card κ * n) (Fintype.card κ * d) fun _ x k => truth (p k x) := by
  choose f gadget spec using fun k => (h k).gadget
  refine ⟨⟨fun R c x k => f k R c x (), (Gadget.inTurn gadget).keep (·, ())
    (fun _ _ h => congrArg Prod.fst h) (by costs) (by costs) (fun _ _ _ _ => rfl)
    fun _ _ _ => Finset.sum_const_zero, fun ω x => by simp only [spec]⟩, fun _ sub x hx => ?_⟩
  exact (Known.bitwise (u := fun ω k => truth (p k (x ω))) le_rfl fun k => (h k).circuit sub hx).le
    (by rw [Nat.mul_add, Nat.mul_left_comm])

end Makes

namespace Decides

theorem of_iff (h : Decides R K n d p) (le : n ≤ n' ∧ d ≤ d') (same : ∀ x, p x ↔ p' x) :
    Decides R K n' d' p' := Makes.congr h le fun _ x _ => truth_congr (same x)

theorem reading (h : Decides R K n d p) (e : ι → ι') (distinct : Injective e) :
    Decides R K n d fun x => p fun i => x (e i) := Makes.within h e distinct

theorem bit (i : ι) : Decides R K 1 2 fun x : Bits ι => x i = 1 :=
  (Makes.field (fun _ : Unit => i) fun _ _ _ => rfl).congr (by simp) fun _ x _ => by
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (x i) with h | h <;> simp [h, truth]

theorem never : Decides R K 2 0 fun _ : Bits ι => False :=
  Makes.zeros.congr ⟨le_rfl, le_rfl⟩ fun _ _ _ => (truth_neg id).symm

theorem and (h : Decides R K n d p) (h' : Decides R K n' d' p') :
    Decides R K (n + n' + 1) (d + d' + 2) fun x => p x ∧ p' x :=
  (Makes.zipWith (· * ·) h h').congr (by simp) fun _ _ _ => truth_and.symm

theorem or (h : Decides R K n d p) (h' : Decides R K n' d' p') :
    Decides R K (n + n' + 1) (d + d' + 2) fun x => p x ∨ p' x :=
  (Makes.zipWith (fun a b => truth (a = 1 ∨ b = 1)) h h').congr (by simp) (by simp)

theorem not (h : Decides R K n d p) : Decides R K (n + 3) (d + 2) fun x => ¬ p x :=
  (Makes.zipWith (fun a _ => truth (¬ a = 1)) h never).congr (by simp) (by simp)

variable [Fintype κ]

/-- A field of the input equals a constant. -/
theorem equals (l : ℕ) (e : κ → ι) (distinct : Injective e) (v : Bits κ)
    (short : Fintype.card κ ≤ 2 ^ l ∧ Fintype.card κ ≤ 128 * l) :
    Decides R K (Fintype.card κ + 3) (4 * l + 6) fun x : Bits ι => (fun k => x (e k)) = v :=
  reading (p := (· = v)) (.of_gadget (writes_equals l short.1 v) (by costs) (by costs) (fun _ _ => rfl)
    fun _ _ _ hx => Known.le (hx.equals (.const v)) (by omega)) e distinct

/-- Two strings are equal if their sum is zero. -/
theorem of_sum {a b : Bits ι → Bits κ} (h : Makes R K n d fun _ x k => a x k + b x k)
    (short : Fintype.card κ ≤ 1024) : Decides R K (n + Fintype.card κ + 3) (d + 46) fun x => b x = a x :=
  (h.into (equals 10 id injective_id 0 (by omega))).congr (by omega)
    fun _ _ _ => truth_congr (funext_iff.trans ((forall_congr' fun _ =>
      (by decide : ∀ a b : Bit, a + b = 0 ↔ b = a) _ _).trans funext_iff.symm))

/-- Many copies of the outcome. -/
theorem copies (h : Decides R K n d p) (κ : Type) [Fintype κ] (short : Fintype.card κ ≤ 2048) :
    Makes R K (n + Fintype.card κ) (d + 24) fun _ x (_ : κ) => truth (p x) :=
  Makes.into h (G := fun _ x _ => x ()) ⟨⟨fun _ _ x _ => x (), Gadget.keep (Gadget.fanOut 11 κ short)
    (·, ()) (fun _ _ h => congrArg Prod.fst h) (by rw [Fintype.card_unit]; costs) (by costs)
    (fun _ _ _ _ => rfl) fun _ _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ hx => (hx.comp fun _ => ()).le (Nat.zero_le _)⟩

/-- Choose between two results. -/
theorem ite [∀ x, Decidable (p x)] (hp : Decides R K n₀ d₀ p) (h : Makes R K n d F)
    (h' : Makes R K n' d' F') (short : Fintype.card κ ≤ 2048) :
    Makes R K (n₀ + n + n' + 4 * Fintype.card κ) (d₀ + d + d' + 30)
      fun ω x => if p x then F ω x else F' ω x := by
  have difference := (h.within (inl : ι → ι ⊕ κ) inl_injective).zipField (· + ·) inr inr_injective
  have change := Makes.zipWith (· * ·) ((hp.reading inl inl_injective).copies κ short) difference
  refine (h'.bind (change.zipField (· + ·) inr inr_injective)).congr (by omega) fun ω x k => ?_
  show truth (p x) * (F ω x k + F' ω x k) + F' ω x k = _
  split_ifs with c
  · rw [truth_pos c]
    exact (by decide : ∀ a b : Bit, 1 * (a + b) + b = a) _ _
  · rw [truth_neg c]
    exact (by decide : ∀ a b : Bit, 0 * (a + b) + b = b) _ _

end Decides
end ShannonKEM.KEM.Simulation.HashQuery
