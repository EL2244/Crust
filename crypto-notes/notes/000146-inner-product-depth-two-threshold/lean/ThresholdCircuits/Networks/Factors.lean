import ThresholdCircuits.Formulas.Basic

/-!
# Products of local functions

The nodes of a network, before anything is summed. Each node sees some of the bits, and its entries are affordable:
they are not too large, and they have a small formula. Where only the existence of a network matters, some cost will do.
-/

namespace ThresholdCircuits

open Finset

/-- What one node may cost: the number of binary digits of its entries, and the size and degree of their formula. -/
@[ext] structure Cost where
  (height size degree : ℕ)

instance : Add Cost := ⟨fun c d => ⟨c.height + d.height, c.size + d.size, c.degree + d.degree⟩⟩

instance : Preorder Cost where
  le c d := c.height ≤ d.height ∧ c.size ≤ d.size ∧ c.degree ≤ d.degree
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem Cost.le_def {c d : Cost} : c ≤ d ↔ c.height ≤ d.height ∧ c.size ≤ d.size ∧ c.degree ≤ d.degree := .rfl
@[simp] theorem Cost.add_height (c d : Cost) : (c + d).height = c.height + d.height := rfl
@[simp] theorem Cost.add_size (c d : Cost) : (c + d).size = c.size + d.size := rfl
@[simp] theorem Cost.add_degree (c d : Cost) : (c + d).degree = c.degree + d.degree := rfl

/-- The cost of a product of at most `n` nodes. -/
@[simp] def Cost.times (n : ℕ) (c : Cost) : Cost := ⟨n * c.height, n * c.size + 1, n * c.degree + 1⟩

/-- The cost of summing over `n` bits. -/
@[simp] def Cost.bits (n : ℕ) : Cost := ⟨n, 2 * n, n⟩

variable {ι ι' κ α V V' : Type} {c c' : Cost}

/-- One cell for each bit. -/
def bitCells (x : ι → Bool) (i : ι) : ℕ := (x i).toNat

/-- Each bit of `φ x` is a bit of `x` that is related to it by `R`, or a constant. -/
def IsRenaming (φ : (ι' → Bool) → ι → Bool) (R : ι → ι' → Prop) : Prop :=
  ∀ i, (∃ j, R i j ∧ ∀ x, φ x i = x j) ∨ ∃ b, ∀ x, φ x i = b

/-- A node with the entries `f` costs at most `c`. -/
structure Affordable (c : Cost) (f : (ι → Bool) → ℤ) : Prop where
  abs_le : ∀ x, |f x| ≤ 2 ^ c.height
  cheap : Cheap bitCells c.size c.degree f

namespace Affordable

variable {f g : (ι → Bool) → ℤ}

theorem mono (h : Affordable c f) (hc : c ≤ c') : Affordable c' f :=
  ⟨fun x => (h.abs_le x).trans (pow_le_pow_right₀ (by norm_num) hc.1), h.cheap.mono hc.2.1 hc.2.2⟩

theorem one (hs : 1 ≤ c.size) (hm : 1 ≤ c.degree) : Affordable c fun _ : ι → Bool => 1 :=
  ⟨fun _ => by simpa using one_le_pow₀ (by norm_num), .const 1⟩

theorem mul (hf : Affordable c f) (hg : Affordable c' g) : Affordable (c + c') fun x => f x * g x where
  abs_le x := by
    rw [abs_mul, Cost.add_height, pow_add]
    exact mul_le_mul (hf.1 x) (hg.1 x) (abs_nonneg _) (by positivity)
  cheap := hf.cheap.mul hg.cheap

theorem prod (I : Finset α) {f : α → (ι → Bool) → ℤ} (h : ∀ a ∈ I, Affordable c (f a)) :
    Affordable (c.times #I) fun x => ∏ a ∈ I, f a x where
  abs_le x := by
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => (h a ha).abs_le x).trans (by simp [pow_mul'])
  cheap := by simpa using Cheap.prod I fun a ha => (h a ha).cheap

theorem comp (h : Affordable c f) {φ : (ι' → Bool) → ι → Bool} {R} (hφ : IsRenaming φ R) :
    Affordable c fun x => f (φ x) := by
  refine ⟨fun _ => h.abs_le _, h.cheap.comp φ fun i => ?_⟩
  obtain ⟨j, -, e⟩ | ⟨b, e⟩ := hφ i
  exacts [.inl ⟨j, fun x => by simp [bitCells, e]⟩, .inr ⟨b.toNat, fun x => by simp [bitCells, e]⟩]

theorem sum [Fintype κ] [DecidableEq κ] {f : (ι ⊕ κ → Bool) → ℤ} (h : Affordable c f) :
    Affordable (c + .bits (Fintype.card κ)) fun x : ι → Bool => ∑ z, f (Sum.elim x z) where
  abs_le x := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => h.abs_le _).trans (by simp [pow_add, mul_comm]))
  cheap := by
    refine (Cheap.sum_cells ((Equiv.refl κ).arrowCongr finTwoEquiv.symm) (f := fun x z => f (Sum.elim x z))
      (h.cheap.comp (fun p : _ × _ => Sum.elim p.1 p.2) fun i => .inl ⟨i, fun p => ?_⟩)).mono (by simp; omega) le_rfl
    rcases i with i | k
    · rfl
    · show (p.2 k).toNat = finTwoEquiv.symm (p.2 k)
      cases p.2 k <;> rfl

/-- Test that some bits have given values. -/
theorem tests [Fintype κ] (i : κ → ι) (a : κ → Bool) :
    Affordable ⟨0, 2 * Fintype.card κ + 1, Fintype.card κ + 1⟩
      fun x : ι → Bool => if ∀ k, x (i k) = a k then 1 else 0 where
  abs_le x := by split_ifs <;> simp
  cheap :=
    ((Cheap.tests bitCells i (n := 2) fun k => ⟨(a k).toNat, Bool.toNat_lt _⟩).mono (by simp; omega) le_rfl).congr
    fun x => if_congr (forall_congr' fun k => by unfold bitCells; cases x (i k) <;> cases h : a k <;> simp [h]) rfl rfl

/-- Every function has some formula. -/
theorem exists_formula [Fintype ι] {H : ℕ} (h : ∀ x, |f x| ≤ 2 ^ H) : ∃ s m, Affordable ⟨H, s, m⟩ f :=
  ⟨_, _, h, .table (n := 2) (c := 2 ^ H) id (fun _ _ => Bool.toNat_lt _) (by simpa using h) fun x x' e =>
    congrArg f (funext fun i => (by decide : ∀ a b : Bool, a.toNat = b.toNat → a = b) _ _ (e i))⟩

theorem exists_cost [Fintype ι] (f : (ι → Bool) → ℤ) : ∃ c, Affordable c f := by
  classical
  obtain ⟨s, m, h⟩ := exists_formula (f := f) (H := ∑ x, (f x).natAbs) fun x => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (single_le_sum (f := fun x => (f x).natAbs) (by simp) (mem_univ x)).trans Nat.lt_two_pow_self.le
  exact ⟨_, h⟩

end Affordable

/-- `F` is a product of one affordable node for each point of `S`, which reads only the bits that it sees. -/
def Factors (S : Finset V) (sees : V → ι → Prop) (c : Cost) (F : (ι → Bool) → ℤ) : Prop :=
  ∃ f : V → (ι → Bool) → ℤ, (∀ v, Affordable c (f v)) ∧ (∀ v, DependsOn (f v) {i | sees v i}) ∧
    ∀ x, F x = ∏ v ∈ S, f v x

namespace Factors

variable {S S' : Finset V} {sees : V → ι → Prop} {F G : (ι → Bool) → ℤ}

theorem congr (h : Factors S sees c F) (e : ∀ x, G x = F x) : Factors S sees c G := (funext e : G = F) ▸ h

theorem mono (h : Factors S sees c F) (hS : S ⊆ S') (hc : c ≤ c') : Factors S' sees c' F := by
  classical
  obtain ⟨f, ha, hr, e⟩ := h
  refine ⟨fun v x => if v ∈ S then f v x else 1, fun v => .mono ?_ hc, fun v x x' h => by simp only [hr v h],
    fun x => by rw [e, prod_ite_mem, inter_eq_right.2 hS]⟩
  by_cases hv : v ∈ S <;> simp only [hv, ite_true, ite_false]
  exacts [ha v, .one (ha v).cheap.one_le.1 (ha v).cheap.one_le.2]

theorem abs_le (h : Factors S sees c F) (x : ι → Bool) : |F x| ≤ 2 ^ (#S * c.height) :=
  let ⟨_, ha, _, e⟩ := h; e x ▸ (Affordable.prod S fun v _ => ha v).abs_le x

theorem single {p : V} (hp : p ∈ S) (ha : Affordable c F) (hr : DependsOn F {i | sees p i}) : Factors S sees c F := by
  classical
  refine ⟨fun v x => if v = p then F x else 1, fun v => ?_, fun v => ?_, fun x => by simp [hp]⟩ <;>
    by_cases hv : v = p <;> simp only [hv, ite_true, ite_false]
  exacts [ha, .one ha.cheap.one_le.1 ha.cheap.one_le.2, hr, fun _ _ _ => rfl]

theorem one : Factors S sees ⟨0, 1, 1⟩ fun _ => 1 :=
  ⟨fun _ _ => 1, fun _ => .one le_rfl le_rfl, fun _ _ _ _ => rfl, by simp⟩

theorem mul (hF : Factors S sees c F) (hG : Factors S sees c' G) : Factors S sees (c + c') fun x => F x * G x := by
  obtain ⟨f, af, rf, ef⟩ := hF
  obtain ⟨g, ag, rg, eg⟩ := hG
  exact ⟨_, fun v => (af v).mul (ag v), fun v x x' h => by simp only [rf v h, rg v h],
    fun x => by simp only [ef, eg, prod_mul_distrib]⟩

/-- Each node may take its bits from a place of its own. -/
theorem comp_each {sees' : V → ι' → Prop} (h : Factors S sees c F) (φ : V → (ι' → Bool) → ι → Bool)
    (hφ : ∀ v, IsRenaming (φ v) fun i j => sees v i → sees' v j) :
    ∃ F', Factors S sees' c F' ∧ ∀ x' x, (∀ v, φ v x' = x) → F' x' = F x := by
  obtain ⟨f, ha, hr, e⟩ := h
  refine ⟨_, ⟨_, fun v => (ha v).comp (hφ v), fun v x x' h => hr v fun i hi => ?_, fun _ => rfl⟩,
    fun x' x h => by simp only [h, e]⟩
  obtain ⟨j, hj, e⟩ | ⟨b, e⟩ := hφ v i
  · rw [e, e, h j (hj hi)]
  · rw [e, e]

theorem comp {sees' : V → ι' → Prop} (h : Factors S sees c F) (φ : (ι' → Bool) → ι → Bool)
    (hφ : IsRenaming φ fun i j => ∀ v, sees v i → sees' v j) : Factors S sees' c fun x => F (φ x) := by
  obtain ⟨F', h', e⟩ := h.comp_each (sees' := sees') (fun _ => φ) fun v i =>
    (hφ i).imp_left fun ⟨j, hj, e⟩ => ⟨j, hj v, e⟩
  exact h'.congr fun x => (e x _ fun _ => rfl).symm

theorem rename {sees' : V → ι' → Prop} (h : Factors S sees c F) (ρ : ι → ι') (hρ : ∀ i v, sees v i → sees' v (ρ i)) :
    Factors S sees' c fun x => F fun i => x (ρ i) :=
  h.comp _ fun i => .inl ⟨ρ i, hρ i, fun _ => rfl⟩

/-- Nodes that are moved to the same point merge. -/
theorem push {S' : Finset V'} {sees' : V' → ι → Prop} (h : Factors S sees c F) (π : V → V') (hS : ∀ v ∈ S, π v ∈ S')
    (hπ : ∀ v i, sees v i → sees' (π v) i) : Factors S' sees' (c.times #S) F := by
  classical
  obtain ⟨f, ha, hr, e⟩ := h
  refine ⟨fun p x => ∏ v ∈ S with π v = p, f v x, fun p => (Affordable.prod _ fun v _ => ha v).mono ?_,
    fun p x x' h => prod_congr rfl fun v hv => hr v fun i hi => h i ((mem_filter.1 hv).2 ▸ hπ v i hi),
    fun x => by rw [e, prod_fiberwise_of_maps_to hS]⟩
  have := card_filter_le S (π · = p)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Cost.times, add_le_add_iff_right] <;> exact Nat.mul_le_mul_right _ this

/-- A node can sum over the bits that only it sees. -/
theorem sum [Fintype κ] [DecidableEq κ] {sees' : V → ι ⊕ κ → Prop} {F : (ι ⊕ κ → Bool) → ℤ} (h : Factors S sees' c F)
    (owner : κ → V) (hS : ∀ k, owner k ∈ S) (hl : ∀ v i, sees' v (.inl i) → sees v i)
    (hr : ∀ v k, sees' v (.inr k) → owner k = v) :
    Factors S sees (c + .bits (Fintype.card κ)) fun x => ∑ z, F (Sum.elim x z) := by
  classical
  obtain ⟨f, ha, reads, e⟩ := h
  let φ (v : V) (x : ι ⊕ {k // owner k = v} → Bool) : ι ⊕ κ → Bool :=
    Sum.elim (fun i => x (.inl i)) fun k => if h : owner k = v then x (.inr ⟨k, h⟩) else false
  have hφ (v : V) : IsRenaming (φ v) fun _ _ => True := by
    rintro (i | k)
    · exact .inl ⟨.inl i, trivial, fun _ => rfl⟩
    · by_cases h : owner k = v
      exacts [.inl ⟨.inr ⟨k, h⟩, trivial, fun _ => dite_eq_left h⟩, .inr ⟨false, fun _ => dite_eq_right h⟩]
  refine ⟨fun v x => ∑ z, f v (φ v (Sum.elim x z)), fun v => ((ha v).comp (hφ v)).sum.mono ?_,
    fun v x x' h => sum_congr rfl fun z _ => reads v ?_, fun x => ?_⟩
  · have := Fintype.card_subtype_le (owner · = v)
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.bits]
    omega
  · rintro (i | k) hi
    exacts [h i (hl v i hi), rfl]
  · rw [← prod_coe_sort, Fintype.prod_sum]
    refine Fintype.sum_equiv
      ⟨fun z v k => z k.1, fun Z k => Z ⟨_, hS k⟩ ⟨k, rfl⟩, fun _ => by rfl, fun Z => ?_⟩ _ _ fun z => ?_
    · funext ⟨v, hv⟩ ⟨k, hk⟩
      obtain rfl : owner k = v := hk
      rfl
    · rw [e, ← prod_coe_sort]
      refine prod_congr rfl fun v _ => reads v ?_
      rintro (i | k) hi
      exacts [rfl, by simp [φ, hr v k hi]]

/-- Choose one of several products by an index, of which every node sees a copy. -/
theorem select [Fintype α] [Fintype κ] {F : α → (ι → Bool) → ℤ} (h : ∀ a, Factors S sees c (F a))
    (name : α ↪ (κ → Bool)) (copy : S → κ → ι) (hcopy : ∀ (v : S) k, sees v (copy v k)) :
    ∃ F', Factors S sees ⟨c.height, Fintype.card α * (c.size + 2 * Fintype.card κ + 1) + 1,
        c.degree + Fintype.card κ + 1⟩ F' ∧
      (∀ a x, (∀ v k, x (copy v k) = name a k) → F' x = F a x) ∧
      ∀ x v, (∀ a, ¬∀ k, x (copy v k) = name a k) → F' x = 0 := by
  classical
  choose f ha hr e using h
  let g (v : S) (x : ι → Bool) : ℤ := ∑ a, f a v x * if ∀ k, x (copy v k) = name a k then 1 else 0
  have hit (v : S) (x a) (hx : ∀ k, x (copy v k) = name a k) : g v x = f a v x := by
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans (by simp [hx])
    rw [ite_eq_right <| by exact fun h => hb (name.injective (funext fun k => (h k).symm.trans (hx k))), mul_zero]
  have miss (v : S) (x) (hx : ∀ a, ¬∀ k, x (copy v k) = name a k) : g v x = 0 :=
    sum_eq_zero fun a _ => by rw [ite_eq_right (hx a), mul_zero]
  refine ⟨_, ⟨fun v x => if h : v ∈ S then g ⟨v, h⟩ x else 1, fun v => ?_, fun v x x' h => ?_, fun _ => rfl⟩,
    fun a x hx => ?_, fun x v hx => prod_eq_zero v.2 (by simp [miss v x hx])⟩
  · by_cases hv : v ∈ S <;> simp only [hv, dite_eq_left, dite_eq_right, not_false_eq_true]
    · refine ⟨fun x => ?_, Cheap.sum univ (fun a _ =>
        ((ha a v).mul (.tests (copy ⟨v, hv⟩) (name a))).cheap) (Nat.succ_pos _)⟩
      by_cases hx : ∃ a, ∀ k, x (copy ⟨v, hv⟩ k) = name a k
      · obtain ⟨a, hx⟩ := hx
        exact hit _ x a hx ▸ (ha a v).abs_le x
      · rw [miss _ x (not_exists.1 hx), abs_zero]; positivity
    · exact .one (by simp) (by simp)
  · dsimp only
    split_ifs with hv
    · exact sum_congr rfl fun a _ => by simp only [hr a v h, fun k => h _ (hcopy ⟨v, hv⟩ k)]
    · rfl
  · exact (prod_congr rfl fun v hv => by simp [hv, hit _ x a (hx _)]).trans (e a x).symm

end Factors

end ThresholdCircuits
