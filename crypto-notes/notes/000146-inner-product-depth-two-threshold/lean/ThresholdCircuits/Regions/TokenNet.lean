import ThresholdCircuits.Regions.Strings
import ThresholdCircuits.Networks.Wires
import ThresholdCircuits.Formulas.Digits

/-!
# Networks of tokens on the edges of a cluster

The wires of a scheme carry bits. Here we group them into tokens, put networks side by side, and split the entries into
binary digits, so that a node becomes a table that a formula can look up in a bounded number of steps.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {Γ G A ι ι' α : Type}

/-- `n e` wires for each `e`. -/
abbrev Wires (n : α → ℕ) : Type := Σ e, Fin (n e)

/-- The two ends of an edge. -/
def edgeEnds (step : G → Γ → Γ) (e : G × Γ) : Γ × Γ := (e.2, step e.1 e.2)

/-- The load with `n e` wires from one end of `e` to the other. -/
def loadOn [Fintype α] (ends : α → Γ × Γ) (n : α → ℕ) : Load Γ := ∑ e, n e • {ends e}

theorem loadOf_wires [Fintype α] (ends : α → Γ × Γ) (n : α → ℕ) (t N : ℕ) :
    loadOf (fun w : Wires (t * n ·) × Fin N => ends w.1.1) = (t * N) • loadOn ends n := by
  rw [loadOf_fst fun w : Wires (t * n ·) => ends w.1, loadOf, Fintype.sum_sigma, loadOn, smul_sum, smul_sum]
  exact sum_congr rfl fun e _ => by simp only [sum_const, card_univ, Fintype.card_fin, smul_smul]; congr 1; ring

/-- A node that reads tokens costs at most `c`. -/
structure Code.Affordable (code : Code A) (c : Cost) (f : (ι → A) → ℤ) : Prop where
  abs_le : ∀ x, |f x| ≤ 2 ^ c.height
  cheap : Cheap code.cells c.size c.degree f

/-- The node `f p` reads only the legs at `p` and the tokens on the edges at `p`. -/
def AreLocal (step : G → Γ → Γ) (loc : ι → Γ) {n : G × Γ → ℕ} (f : Γ → (ι ⊕ Wires n → A) → ℤ) : Prop :=
  ∀ p, DependsOn (f p) {i | Sees loc (fun w : Wires n => edgeEnds step w.1) p i}

variable [Fintype Γ] [DecidableEq Γ] [Fintype G] [DecidableEq G] [Fintype A]

/-- `T` is the value of a network with `n e` tokens on the edge `e`, whose nodes cost at most `c`. -/
def TokenNet (code : Code A) (step : G → Γ → Γ) (loc : ι → Γ) (n : G × Γ → ℕ) (c : Cost) (T : (ι → A) → ℤ) : Prop :=
  ∃ f : Γ → (ι ⊕ Wires n → A) → ℤ,
    (∀ p, code.Affordable c (f p)) ∧ AreLocal step loc f ∧ ∀ x, T x = ∑ z, ∏ p, f p (Sum.elim x z)

/-- A function of `D` tokens with values in `{-1, 0, 1}` can be looked up in a table. -/
theorem affordable_table [Fintype ι] {N D : ℕ} {f : (ι → Bits N) → ℤ} (small : ∀ x, |f x| ≤ 1)
    (hD : Fintype.card ι ≤ D) : (wordCode N).Affordable ⟨0, 2 ^ ((D + 2) * (N + 1)), D + 2⟩ f := by
  have cells : Fintype.card (ι × Fin (wordCode N).length) ≤ D := by
    rwa [Fintype.card_prod, Fintype.card_fin, wordCode, mul_one]
  have table := Cheap.table (cells := (wordCode N).cells) (f := f) (n := 2 ^ N) (c := 1) id (fun _ _ => Fin.isLt _)
    small fun x x' h => congrArg f (funext fun i => (wordCode N).equiv.injective (funext fun k => Fin.ext (h (i, k))))
  refine ⟨small, table.mono ?_ (Nat.add_le_add_right cells 2)⟩
  have pos := N.two_pow_pos
  calc _ ≤ (2 ^ N) ^ D * (D * 2 ^ N + 1 + 2) + 1 := by gcongr
    _ ≤ (2 ^ N) ^ D * 2 ^ N * (D + 4) := by linarith only [Nat.le_mul_of_pos_right ((2 ^ N) ^ D) pos, pow_pos pos D]
    _ ≤ (2 ^ N) ^ D * 2 ^ N * (2 ^ D * 4 * 2 ^ N) :=
      Nat.mul_le_mul_left _ (le_trans (by have := D.lt_two_pow_self; omega) (Nat.le_mul_of_pos_right _ pos))
    _ = 2 ^ ((D + 2) * (N + 1)) := by ring

namespace TokenNet

variable {step : G → Γ → Γ} {loc : ι → Γ} {n : G × Γ → ℕ} {code : Code A} {c c' : Cost} {T : (ι → A) → ℤ}

theorem mono (h : TokenNet code step loc n c T) (hc : c ≤ c') : TokenNet code step loc n c' T :=
  let ⟨f, cost, h⟩ := h
  ⟨f, fun p => ⟨fun x => ((cost p).abs_le x).trans (pow_le_pow_right₀ one_le_two hc.1),
    (cost p).cheap.mono hc.2.1 hc.2.2⟩, h⟩

theorem congr {T' : (ι → A) → ℤ} (h : TokenNet code step loc n c T) (e : ∀ x, T' x = T x) :
    TokenNet code step loc n c T' :=
  (funext e : T' = T) ▸ h

/-- Group the bits of a network into tokens. -/
theorem of_net {t N : ℕ} {T : (ι × Fin N → Bool) → ℤ}
    (h : Net univ (fun i => loc i.1) ((t * N) • loadOn (edgeEnds step) n) c T) :
    TokenNet (bitCode N) step loc (t * n ·) (c + .times (t * (∑ e, n e) * N) ⟨0, 1, 1⟩)
      fun x => T fun i => x i.1 i.2 := by
  obtain ⟨F, ⟨f, cost, reads, eF⟩, e⟩ := h.on_wires (loadOf_wires (edgeEnds step) n t N).ge (by simp [Within])
  let bits (x : ι ⊕ Wires (t * n ·) → Bits N) :=
    Sum.elim (fun i : ι × Fin N => x (.inl i.1) i.2) fun w : _ × Fin N => x (.inr w.1) w.2
  have stored (i) : IsCell (bitCode N).cells fun x => bitCells (bits x) i := by
    have bit (b : Bool) : b.toNat = finTwoEquiv.symm b := by cases b <;> rfl
    exact .inl ⟨i.elim (Prod.map .inl id) (Prod.map .inr id), fun x => by rcases i <;> exact bit _⟩
  refine ⟨fun p x => f p (bits x), fun p => ⟨fun x => (cost p).abs_le _, ?_⟩, fun p x x' h => reads p ?_,
    fun x => (e _).trans (Fintype.sum_equiv (Equiv.curry ..) _ _ fun z => eF _)⟩
  · exact ((cost p).cheap.comp bits stored).mono (by simp [mul_sum]) (by simp [mul_sum])
  · exact Sum.rec (fun i hi => congrFun (h (.inl i.1) hi) _) fun w hw => congrFun (h (.inr w.1) hw) _

/-- Several networks side by side. -/
theorem prod [Fintype α] [DecidableEq α] {loc' : ι' → Γ} {n : α → G × Γ → ℕ} {T : α → (ι → A) → ℤ}
    (h : ∀ a, TokenNet code step loc (n a) c (T a)) (leg : α → ι → ι') (hleg : ∀ a i, loc' (leg a i) = loc i) :
    TokenNet code step loc' (∑ a, n a ·) (c.times (Fintype.card α)) fun x => ∏ a, T a fun i => x (leg a i) := by
  choose f cost reads e using h
  have j (e) : (Σ a, Fin (n a e)) ≃ Fin (∑ a, n a e) := Fintype.equivOfCardEq (by simp)
  let ρ (a : α) : ι ⊕ Wires (n a) → ι' ⊕ Wires (∑ a, n a ·) := Sum.map (leg a) fun w => ⟨w.1, j w.1 ⟨a, w.2⟩⟩
  let split : (Wires (∑ a, n a ·) → A) ≃ ∀ a, Wires (n a) → A :=
    { toFun z a w := z ⟨w.1, j w.1 ⟨a, w.2⟩⟩
      invFun z w := z ((j w.1).symm w.2).1 ⟨w.1, ((j w.1).symm w.2).2⟩
      left_inv z := funext fun w => congrArg (fun k => z ⟨w.1, k⟩) ((j w.1).apply_symm_apply _)
      right_inv z := funext₂ fun a w =>
        congrArg (fun k : Σ a, Fin (n a w.1) => z k.1 ⟨w.1, k.2⟩) ((j w.1).symm_apply_apply ⟨a, w.2⟩) }
  refine ⟨fun p x => ∏ a, f a p fun i => x (ρ a i), fun p => ⟨fun x => ?_, .prod_univ fun a => ?_⟩,
    fun p x x' h => prod_congr rfl fun a _ => ?_, fun x => ?_⟩
  · rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => (cost a p).abs_le _).trans (by simp [pow_mul'])
  · exact (cost a p).cheap.comp (fun (x : _ → A) i => x (ρ a i)) fun i => .inl ⟨(ρ a i.1, i.2), fun _ => rfl⟩
  · exact reads a p (Sum.rec (fun i hi => h _ ((hleg a i).trans hi)) fun w hw => h _ hw)
  · simp only [e, Fintype.prod_sum]
    refine (Fintype.sum_equiv split _ _ fun z => prod_comm.trans ?_).symm
    exact prod_congr rfl fun a _ => prod_congr rfl fun p _ => congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

variable {N : ℕ} {code : Code (Bits N)} {T : (ι → Bits N) → ℤ}

theorem abs_le (h : TokenNet code step loc n c T) (x) : |T x| ≤ 2 ^ (N * ∑ e, n e + c.height * Fintype.card Γ) := by
  obtain ⟨f, cost, -, e⟩ := h
  have term (z) : |∏ p, f p (Sum.elim x z)| ≤ ∏ _p : Γ, 2 ^ c.height :=
    (abs_prod ..).trans_le (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => (cost p).abs_le _)
  rw [e]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => term z).trans (by simp [pow_add, pow_mul]))

/-- Take one binary digit of each node. What is left of a node is a table on `D` tokens. -/
theorem digits [Fintype ι] {D : ℕ} (h : TokenNet code step loc n c T) (hD : Fintype.card ι + ∑ e, n e ≤ D) :
    ∃ part : (Γ → Fin (c.height + 1)) → (ι → Bits N) → ℤ, (∀ x, ∑ e, 2 ^ (∑ p, (e p).1) * part e x = T x) ∧
      ∀ e, TokenNet (wordCode N) step loc n ⟨0, 2 ^ ((D + 2) * (N + 1)), D + 2⟩ (part e) := by
  obtain ⟨f, cost, reads, e⟩ := h
  choose! digit small sum using fun z => exists_digits (H := c.height) (z := z)
  refine ⟨fun e x => ∑ z, ∏ p, digit (f p (Sum.elim x z)) (e p), fun x => ?_, fun e =>
    ⟨fun p x => digit (f p x) (e p), fun p => ?_, fun p x x' h => by simp only [reads p h], fun _ => rfl⟩⟩
  · simp only [e, mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine sum_comm.trans (sum_congr rfl fun z _ => ?_)
    exact (Fintype.prod_sum fun p (e : Fin _) => 2 ^ e.1 * digit (f p (Sum.elim x z)) e).symm.trans
      (prod_congr rfl fun p _ => sum _ ((cost p).abs_le _))
  · exact affordable_table (fun x => small _ ((cost p).abs_le x) _) (by simpa using hD)

end TokenNet

end ThresholdCircuits
