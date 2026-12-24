import ShannonKEM.SquareRootBound.Trial.RecombiningRows
/-! This file defines two branch-free Gaussian eliminations on matrices of bits and bounds their
gate counts. The first, `sys`, turns the columns of a uniform matrix into unit vectors, except with
probability at most `(1 / 2) ^ Nat.card ρ'` per column, where `ρ'` indexes the additional checks
(`sys_ok`). The second, `slv`, takes a solvable linear system and computes a given linear function
of its solution, provided that all solutions give the same value (`slv_spec`). -/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {X α ρ ρ' κ I J Z : Type} {W : Wires X}

/-- The vector `sel m` marks the first position at which `m` is nonzero. -/
def sel [Fintype I] (m : I → Bit) : I → Bit := fun j => bit (∀ l, (l = j → m l ≠ 0) ∧ ((elements I).idxOf l < (elements I).idxOf j → m l = 0))
/-- If `m` is not zero, the marked position holds a one. -/
theorem sel_spec [Fintype I] (m : I → Bit) (j : I) (h : m j ≠ 0) : sel m ⬝ᵥ m = 1 := by
  generalize e : (elements I).idxOf j = t
  induction t using Nat.strongRecOn generalizing j with
  | ind t ih =>
    subst e
    by_cases q : ∃ l, (elements I).idxOf l < (elements I).idxOf j ∧ m l ≠ 0
    · obtain ⟨l, q1, q2⟩ := q; exact ih _ q1 l q2 rfl
    · rw [dotProduct, Fintype.sum_eq_single j, sel, bit_one.2 fun l => ⟨fun e => e ▸ h, fun lt => byContradiction fun n => q ⟨l, lt, n⟩⟩, ne0 h, mul_one]
      intro l ne
      rw [sel, bit, ite_eq_right, zero_mul]
      intro all
      rcases Nat.lt_trichotomy ((elements I).idxOf l) ((elements I).idxOf j) with c | c | c
      · exact q ⟨l, c, (all l).1 rfl⟩
      · have g (k : I) := List.getElem_idxOf (List.idxOf_lt_length_of_mem (enum_spec.2 k))
        exact ne ((g l).symm.trans (by simp only [c]; exact g j))
      · exact h ((all j).2 c)
/-- The cost of deciding whether `j` is the first nonzero position. -/
theorem sel_cost [Fintype I] {b : X → I → Bit} (h : HasV W b) (j : I) : C1 (Nat.card I * 2) W fun x => sel (b x) j :=
  B1.all _ fun l => C1.un (n := 0) (fun v => bit ((l = j → v ≠ 0) ∧ ((elements I).idxOf l < (elements I).idxOf j → v = 0))) (h l).c1

/-- A rule for elimination. Step `a`, with the pivot column `b`, reads the rows `η a` of each
column, combines them with the coefficients `φ a b`, and adds `c a b` to the column if the result is
1. -/
structure Step (α I ρ : Type) where
  η : α → I → ρ
  φ : α → (ρ → Bit) → I → Bit
  c : α → (ρ → Bit) → ρ → Bit
variable [Fintype I]
/-- The bit that decides whether step `a`, with the pivot column `b`, changes the column `x`. -/
def Step.ψ (s : Step α I ρ) (a : α) (b x : ρ → Bit) : Bit := (x ∘ s.η a) ⬝ᵥ s.φ a b
/-- The column `x` after that step. -/
def Step.T (s : Step α I ρ) (a : α) (b x : ρ → Bit) : ρ → Bit := fun i => x i + s.ψ a b x * s.c a b i
/-- A column after the steps of a list, from the last to the first. Step `a` pivots on the column
`P a`, as the earlier steps have left it. -/
def Step.G (s : Step α I ρ) (P : α → ρ → Bit) : List α → (ρ → Bit) → ρ → Bit
  | [], x => x
  | a :: l, x => s.T a (s.G P l (P a)) (s.G P l x)
/-- The combination of the columns `c j` with the coefficients `z j`. -/
def comb [Fintype J] (z : J → Bit) (c : J → ρ → Bit) : ρ → Bit := fun i => z ⬝ᵥ (fun j => c j i)
variable (s : Step α I ρ)
theorem Step.ψ_lin (a b) (x y : ρ → Bit) (k : Bit) : s.ψ a b (fun i => x i + k * y i) = s.ψ a b x + k * s.ψ a b y := by
  rw [Step.ψ, Step.ψ, Step.ψ, ← dot_smul, ← dot_add]; rfl
/-- For fixed pivot columns, the elimination is linear. -/
theorem Step.G_comb [Fintype J] (P) (z : J → Bit) (c : J → ρ → Bit) (l : List α) : s.G P l (comb z c) = comb z fun j => s.G P l (c j) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext i
    simp only [Step.G, ih, Step.T]
    rw [show s.ψ a _ (comb z _) = _ from dot_swap z (fun j => s.G P l (c j) ∘ s.η a) _]
    rw [comb, comb, dotProduct, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Fintype.sum_congr _ _ fun j => ?_
    simp only [Step.T, Step.ψ]; ring
/-- The elimination depends only on the pivot columns of its steps. -/
theorem Step.G_congr {P P' : α → ρ → Bit} (l : List α) (h : ∀ a ∈ l, P a = P' a) : s.G P l = s.G P' l := by
  induction l with
  | nil => rfl
  | cons a l ih => funext x; rw [Step.G, Step.G, ih fun b m => h b (List.mem_cons_of_mem _ m), h a List.mem_cons_self]
/-- The cost of eliminating in all columns of `M`, if `g` gates compute `φ` and `c` from a pivot
column. -/
theorem Step.cost [Fintype ρ] [Fintype J] {g : ℕ}
    (hs : ∀ (V : Wires X) a (b : X → ρ → Bit), HasV V b → Cost g V (both (vec fun x => s.φ a (b x)) (vec fun x => s.c a (b x))))
    {M : X → Table J ρ} (piv : α → J) (h : HasM W M) (l : List α) :
    Cost (l.length * (g + Nat.card J * (Nat.card I * 2 + Nat.card ρ * 2))) W (ent fun x j => s.G (M x ∘ piv) l (M x j)) := by
  induction l with
  | nil => exact .done h.ent
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul]
    refine ih.bind fun V _ t => (hs V a _ (hasM t (piv a))).bind fun V' up u => Cost.all _ fun j => ?_
    have t := fun i => up (hasM t j i)
    refine Cost.bind (C1.dot (x := fun x => s.G (M x ∘ piv) l (M x j) ∘ s.η a) (fun i => t _) fun i => u _ (.inl ⟨i, rfl⟩)) fun V'' up' w => ?_
    exact Cost.all _ fun i => C1.op (n := 0) (· + ·) (up' (t i)).c1 ((w _ rfl).op (· * ·) (up' (u _ (.inr ⟨i, rfl⟩))))

/-! The elimination `sys` pivots at fixed rows, with the help of the additional checks, which are
the rows indexed by `ρ'`. -/
variable [Fintype ρ']
/-- Step `a` reads row `a`. If the pivot column is zero there, it also reads the first additional
check in which that column has a one. -/
def sysφ (a : α) (b : α ⊕ ρ' → Bit) : Unit ⊕ ρ' → Bit := Sum.elim (fun _ => 1) fun r => (1 + b (inl a)) * sel (b ∘ inr) r
/-- The elimination that aims to turn pivot column `a` into the unit vector of row `a`. -/
def sys : Step α (Unit ⊕ ρ') (α ⊕ ρ') where
  η a := Sum.map (fun _ => a) id
  φ := sysφ
  c a b i := ((b ∘ Sum.map (fun _ => a) id) ⬝ᵥ sysφ a b) * (b i + 1 * unit (inl a) i)
theorem sys_ψ (a : α) (b x : α ⊕ ρ' → Bit) : sys.ψ a b x = x (inl a) + (1 + b (inl a)) * ((sel (b ∘ inr)) ⬝ᵥ (x ∘ inr)) := by
  rw [Step.ψ, dotProduct_comm, dot_sum, ← dot_smul]
  exact congrArg₂ (· + ·) (by simp [dotProduct, sys, sysφ]) rfl
/-- Step `a` leaves the unit vectors of the other pivot rows alone. -/
theorem sys_unit (a a' : α) (b : α ⊕ ρ' → Bit) : sys.ψ a b (unit (inl a')) = if a = a' then 1 else 0 := by
  rw [sys_ψ, dot_zero (z := unit (inl a') ∘ inr) fun k => ite_eq_right nofun, mul_zero, add_zero]; simp [unit]
theorem sys_c (a : α) (b : α ⊕ ρ' → Bit) : sys.c a b = fun i => 0 + sys.ψ a b b * (b i + 1 * unit (inl a) i) := funext fun _ => (zero_add _).symm
/-- The elimination is invertible, whether or not it finds its pivots. -/
theorem sys_inj (P : α → α ⊕ ρ' → Bit) (l : List α) : ∀ x y, sys.G P l x = sys.G P l y → x = y := by
  induction l with
  | nil => exact fun _ _ => id
  | cons a l ih =>
    intro x y q
    refine ih x y ?_
    simp only [Step.G] at q
    generalize sys.G P l x = x at *; generalize sys.G P l y = y at *; generalize sys.G P l (P a) = b at *
    have z : sys.ψ a b (sys.c a b) = 0 := by
      rw [sys_c, Step.ψ_lin, Step.ψ_lin, sys_unit, ite_eq_left rfl, show sys.ψ a b (fun _ => 0) = 0 from by rw [Step.ψ, dotProduct_comm]; exact dot_zero fun _ => rfl]
      generalize sys.ψ a b b = v; revert v; decide
    have e := congrArg (sys.ψ a b) q
    unfold Step.T at e
    rw [Step.ψ_lin, Step.ψ_lin, z, mul_zero, mul_zero, add_zero, add_zero] at e
    funext i
    have := congrFun q i
    simpa only [Step.T, e, add_left_inj] using this
/-- A uniform function stays uniform if its value at one point is drawn again. -/
theorem avg_set [Finite α] [DecidableEq α] [Finite Z] [Nonempty Z] (a : α) (f : (α → Z) → ℚ) : avg f = avg fun x => avg fun y => f (Function.update x a y) := by
  let s := fun p : (α → Z) × Z => (Function.update p.1 a p.2, p.1 a)
  have ss (p) : s (s p) = p := by simp [s]
  have := avg_inv s s ss ss fun p => f p.1
  simp only [avg_prod, avg_const] at this
  exact this.symm
variable [Fintype α] [Fintype ρ] [Fintype J]
/-- On uniform pivot columns, a step fails only if its column is zero in all additional checks. So
the elimination almost always turns all of them into unit vectors. -/
theorem sys_ok (l : List α) (hl : l.Nodup) :
    (Pr fun P : α → α ⊕ ρ' → Bit => ¬ ∀ a ∈ l, sys.G P l (P a) = unit (inl a)) ≤ l.length * (1 / 2) ^ Nat.card ρ' := by
  induction l with
  | nil => exact avg_le_const fun _ => by rw [ind_neg (by simp)]; simp
  | cons a l ih =>
    have hn := List.nodup_cons.1 hl
    have h2 : (Pr fun P : α → α ⊕ ρ' → Bit => ∀ r, sys.G P l (P a) (inr r) = 0) = (1 / 2) ^ Nat.card ρ' := by
      rw [Pr, avg_set a]
      refine (avg_congr fun P => ?_).trans (avg_const _)
      rw [← avg_all (fun (_ : ρ') (v : Bit) => v = 0) _ fun _ => half, ← unif_restrict (e := (inr : ρ' → α ⊕ ρ')) (fun _ _ => inr.inj) _]
      refine Eq.trans (avg_congr fun y => ?_) (Unif.of_inj (sys_inj P l) _)
      rw [sys.G_congr (P := Function.update P a y) (P' := P) l fun b m =>
        Function.update_of_ne (fun e : b = a => hn.1 (e ▸ m)) .., Function.update_self]
    have := ih hn.2
    refine Rat.le_trans (avg_le fun P => ind_or (a := ¬ ∀ a ∈ l, sys.G P l (P a) = unit (inl a)) (b := ∀ r, sys.G P l (P a) (inr r) = 0) fun q => ?_) ?_
    · refine byContradiction fun n => q fun a' m => ?_
      obtain ⟨n1, n2⟩ := not_or.1 n
      obtain ⟨r, n2⟩ := Classical.not_forall.1 n2
      funext i
      rw [Step.G, Step.T]
      rcases List.mem_cons.1 m with rfl | m
      · rw [sys_c, sys_ψ, sel_spec _ r n2]; simp only []
        generalize sys.G P l (P a') (inl a') = u; generalize sys.G P l (P a') i = v; generalize unit (inl a') i = w; revert u v w; decide
      · rw [Classical.not_not.1 n1 a' m, sys_unit, ite_eq_right fun e : a = a' => hn.1 (e ▸ m), zero_mul, add_zero]
    · unfold Pr at h2 this
      rw [avg_add, h2, List.length_cons, Nat.cast_succ]; linarith
/-- The cost of preparing one step from its pivot column. -/
theorem sys_cost (V : Wires X) (a : α) (b : X → α ⊕ ρ' → Bit) (h : HasV V b) :
    Cost ((1 + Nat.card ρ') * (Nat.card ρ' * 2 + 3) + (Nat.card α + Nat.card ρ') * 2) V (both (vec fun x => sys.φ a (b x)) (vec fun x => sys.c a (b x))) := by
  have c1 := Cost.vec (W := V) (n := Nat.card ρ' * 2 + 1) (v := fun x => sysφ a (b x)) fun i => by
    cases i with
    | inl _ => exact (Has.const 1).c1
    | inr r => exact (C1.op (n := 0) (fun u v => (1 + u) * v) (h _).c1 (sel_cost (b := fun x => b x ∘ inr) (fun _ => h _) r)).le (by omega)
  refine Cost.le (c1.bind fun V1 u1 t1 => Cost.bind (C1.dot (x := fun x => b x ∘ Sum.map (fun _ => a) id) (fun _ => u1 (h _)) (hasV t1)) fun V2 u2 t2 =>
    Cost.bind (m := 0) (Cost.vec (v := fun x => sys.c a (b x)) fun i => (t2 _ rfl).op (fun u v => u * (v + 1 * unit (inl a) i)) (u2 (u1 (h i)))) fun V3 u3 t3 =>
    .done fun g q => q.elim (fun q => u3 (u2 (t1 g q))) (t3 g)) ?_
  simp only [Nat.card_sum, Nat.card_unique]; linarith

/-! The elimination `slv` solves a linear system. Each column carries below it, in the rows indexed
by `κ`, a record of the operations applied to it. -/
/-- The elimination that pivots at the first row of `ρ` in which the pivot column has a one, and
adds that column to every column with a one in this row. -/
def slv : Step J ρ (ρ ⊕ κ) where
  η _ := inl
  φ _ b := sel (b ∘ inl)
  c _ b := b
/-- The cost of finding the pivot row. -/
theorem slv_cost (V : Wires X) (a : J) (b : X → ρ ⊕ κ → Bit) (h : HasV V b) :
    Cost (Nat.card ρ * (Nat.card ρ * 2)) V (both (vec fun x => slv.φ a (b x)) (vec fun x => slv.c a (b x))) :=
  Cost.both (m := 0) (Cost.vec (sel_cost (b := fun x => b x ∘ inl) fun _ => h _)) (.done h.vec)
/-- Let `x` agree in the rows `ρ` with the combination `e` of the columns, and let every combination
that vanishes there also vanish in the rows `κ`. Then the elimination adds the combination `e` to
the rows `κ` of `x`. -/
theorem slv_spec (P : J → ρ ⊕ κ → Bit) (x : ρ ⊕ κ → Bit) (e : J → Bit) (hx : x ∘ inl = comb e P ∘ inl)
    (ker : ∀ z, (∀ i, comb z P (inl i) = 0) → ∀ k, comb z P (inr k) = 0) (k : κ) :
    slv.G P (elements J) x (inr k) = x (inr k) + comb e P (inr k) := by
  have lin (z z' : J → Bit) (c : Bit) (i) : comb (fun j => z j + c * z' j) P i = comb z P i + c * comb z' P i := by
    simp only [comb, dot_add, dot_smul]
  have h1 (l : List J) : ∀ x, ∃ z, ∀ i, slv.G P l x i = x i + comb z P i := by
    induction l with
    | nil => exact fun x => ⟨fun _ => 0, fun i => by rw [comb, dotProduct_comm, dot_zero fun _ => rfl]; exact (add_zero _).symm⟩
    | cons a l ih =>
      intro x
      obtain ⟨z, hz⟩ := ih x
      obtain ⟨z', hz'⟩ := ih (P a)
      refine ⟨fun j => z j + slv.ψ a (slv.G P l (P a)) (slv.G P l x) * (z' j + 1 * unit a j), fun i => ?_⟩
      rw [lin, lin, show comb (unit a) P i = P a i from dot_unit .., Step.G, Step.T, show slv.c a _ i = _ from hz' i, hz]
      ring
  have h2 (l : List J) : ∀ a ∈ l, ∀ i, slv.G P l (P a) (inl i) = 0 := by
    induction l with
    | nil => nofun
    | cons a l ih =>
      intro a' m i
      rw [Step.G, Step.T, Step.ψ, dotProduct_comm]
      rcases List.mem_cons.1 m with rfl | m
      · by_cases z : slv.G P l (P a') (inl i) = 0
        · rw [show slv.c a' _ (inl i) = _ from z, z, mul_zero, add_zero]
        · rw [show slv.φ a' _ ⬝ᵥ (_ ∘ slv.η a') = 1 from sel_spec _ i z, one_mul]; exact CharTwo.add_self_eq_zero _
      · rw [dot_zero (z := _ ∘ slv.η a) (ih a' m), ih a' m, zero_mul, add_zero]
  have h3 (l : List J) : slv.G P l x ∘ inl = slv.G P l (comb e P) ∘ inl := by
    induction l with
    | nil => exact hx
    | cons a l ih => 
      funext i
      show (slv.G P l x ∘ inl) i + ((slv.G P l x ∘ inl) ⬝ᵥ _) * _ = _
      rw [ih]; rfl
  obtain ⟨z, hz⟩ := h1 (elements J) x
  have := ker (fun j => z j + 1 * e j) (fun i => by
    have a : slv.G P (elements J) x (inl i) = 0 := (congrFun (h3 _) i).trans (by
      rw [Function.comp, Step.G_comb]; exact dot_zero fun j => h2 _ j (enum_spec.2 j) i)
    have b : x (inl i) = comb e P (inl i) := congrFun hx i
    rw [hz, b] at a; rw [lin]; linear_combination a) k
  rw [lin, one_mul] at this
  rw [hz, CharTwo.add_eq_zero.1 this]
end ShannonKEM
