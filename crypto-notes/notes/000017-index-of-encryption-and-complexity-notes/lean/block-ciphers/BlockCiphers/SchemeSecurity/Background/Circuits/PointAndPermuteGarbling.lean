import BlockCiphers.ShortWitnesses.Summation.ReplacingUnselectedKeys

/-! Defines point-and-permute garbling of an acyclic graph of gates (`Wiring.garble`). For fixed coins, each garbled
bit is computed by three gates from the truth tables and input pads. If the opened rows carry given labels, then
evaluation recovers their select bits and pads, whatever the other rows contain (`Wiring.eval_fill`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

variable {In : Type} {lam W s : ℕ} {ε : ℝ}

/-- The type of gates. -/
abbrev Gate (W : ℕ) : Type := Fin W × Fin W
/-- The gate to which a row belongs. -/
abbrev Row.gate (r : Row W) : Gate W := (r.1, r.2.1)

/-- Each gate reads two nodes (inputs or gates) of smaller rank, the right one ranking below the left one. -/
structure Wiring (In : Type) (W : ℕ) : Type where
  (left right : Gate W → In ⊕ Gate W)
  rk : In ⊕ Gate W → ℕ
  right_lt : ∀ g, rk (right g) < rk (left g)
  left_lt : ∀ g, rk (left g) < rk (.inr g)

/-- A node is an input or a gate. -/
abbrev Node (In : Type) (W : ℕ) : Type := In ⊕ Gate W

namespace Wiring
variable {V : Type} (w : Wiring In W)

/-- The value at each node. -/
def eval (gate : Gate W → V → V → V) (x : In → V) : Node In W → V
  | .inl a => x a
  | .inr g => gate g (eval gate x (w.left g)) (eval gate x (w.right g))
termination_by v => w.rk v
decreasing_by exacts [w.left_lt g, (w.right_lt g).trans (w.left_lt g)]

/-- The values at the nodes are the unique solution of the equations of the graph. -/
theorem eval_eq {gate : Gate W → V → V → V} {x : In → V} {v : Node In W → V} (hx : ∀ a, v (.inl a) = x a)
    (hv : ∀ g, v (.inr g) = gate g (v (w.left g)) (v (w.right g))) : w.eval gate x = v := by
  funext n
  induction n using eval.induct w with
  | case1 a => rw [eval, hx]
  | case2 g hl hr => rw [eval, hv, hl, hr]

end Wiring

/-- The pair of labels whose entry 0 is L and whose entry 1 carries the key k. -/
def pairLabel (L : Label lam) (k : Key lam) (b : F2) : Label lam := if b = 0 then L else Fin.cons (L 0 + 1) k

theorem pairLabel_zero (L : Label lam) (k : Key lam) : pairLabel L k 0 = L := rfl
theorem tail_pairLabel_one (L : Label lam) (k : Key lam) : Fin.tail (pairLabel L k 1) = k := rfl
theorem pairLabel_sel (L : Label lam) (k : Key lam) (b : F2) : pairLabel L k b 0 = L 0 + b := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [pairLabel]
/-- The same pair, indexed starting from its label at v. -/
theorem pairLabel_pairLabel (L : Label lam) (k : Key lam) (v b : F2) :
    pairLabel (pairLabel L k v) (Fin.tail (pairLabel L k (v + 1))) b = pairLabel L k (b + v) := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one v with rfl | rfl <;>
    simp [pairLabel, CharTwo.add_self_eq_zero, add_assoc]

/-- The randomness of a garbling: per gate, a label for the value 0 and a key for the value 1. -/
abbrev Coins (lam W : ℕ) : Type := (Gate W → Label lam) × (Gate W → Key lam)

/-- Two select bits pick a row; removing the pads of the two keys gives a label. The result is the select bit
and the pads of that label. -/
def openRow (pad : Key lam → Pads lam W) (R : Row W → Label lam) (g : Gate W) (A B : F2 × Pads lam W) :
    F2 × Pads lam W :=
  let r : Row W := (g.1, g.2, A.1, B.1)
  let L := R r + A.2 (r, 0) + B.2 (r, 1)
  (L 0, pad (Fin.tail L))

/-- At each node, the select bit plus the value. -/
def Coins.mask (ω : Coins lam W) : In ⊕ Gate W → F2 := Sum.elim 0 fun g => ω.1 g 0
/-- For a node and a value, the pads of the corresponding key. -/
def Coins.pads (ω : Coins lam W) (pad : Key lam → Pads lam W) (T : In → F2 → Pads lam W) :
    In ⊕ Gate W → F2 → Pads lam W := Sum.elim T fun g b => pad (Fin.tail (pairLabel (ω.1 g) (ω.2 g) b))

namespace Wiring
variable (w : Wiring In W) (pad : Key lam → Pads lam W)

/-- The garbled rows, given truth tables c and pads T for the input keys. -/
def garble (ω : Coins lam W) (c : Row W → F2) (T : In → F2 → Pads lam W) (r : Row W) : Label lam :=
  let a := r.2.2.1 + ω.mask (w.left r.gate)
  let b := r.2.2.2 + ω.mask (w.right r.gate)
  pairLabel (ω.1 r.gate) (ω.2 r.gate) (c (r.1, r.2.1, a, b)) + ω.pads pad T (w.left r.gate) a (r, 0) +
    ω.pads pad T (w.right r.gate) b (r, 1)

theorem garble_local [Finite In] (ω : Coins lam W) :
    LocalCirc (fun p : (Row W → F2) × (In → F2 → Pads lam W) => w.garble pad ω p.1 p.2) 3 := by
  have pads (v b q) : IsProj fun p : (Row W → F2) × (In → F2 → Pads lam W) => ω.pads pad p.2 v b q := by
    cases v <;> simp only [Coins.pads, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine .pi fun r => LocalCirc.add (s := 2) (t := 0) (LocalCirc.add (s := 1) (t := 0) ?_ ?_) ?_
  · exact (IsShift.of_F2 _).localCirc.comp_proj (by fun_prop)
  all_goals exact (pads _ _ _).localCirc

theorem garble_shift (ω : Coins lam W) (c : Row W → F2) : EntryShift (w.garble pad ω c) := by
  intro T a b
  refine .pi fun r => ?_
  have pads (v b' q) : EntryShift fun T : In → F2 → _ => ω.pads pad T v b' q := by
    cases v
    exacts [.comp (.apply q) (.entry _ _), .const _]
  have const {v} (hv : v ≠ .inl a) (τ : Pads lam W) :
      ω.pads pad (fun a' b' => open Classical in if a' = a ∧ b' = b then τ else T a' b') v = ω.pads pad T v := by
    rcases v with a' | g
    · funext b'
      exact ite_eq_right fun h => hv (congrArg _ h.1)
    · rfl
  unfold garble
  by_cases h : w.left r.gate = .inl a
  · have h' : w.right r.gate ≠ .inl a := fun e => (w.right_lt r.gate).ne (by rw [h, e])
    simp only [const h']
    exact ((pads _ _ _ T a b).const_add _).add_const _
  · simp only [const h]
    exact (pads _ _ _ T a b).const_add _

variable (x : In → F2) (act : In → Pads lam W)

/-- Given active labels A for the gates: the select bit and the pads of the active label at each node. -/
def active (A : Gate W → Label lam) : In ⊕ Gate W → F2 × Pads lam W :=
  Sum.elim (fun a => (x a, act a)) fun g => (A g 0, pad (Fin.tail (A g)))
/-- The row that gets opened at a gate. -/
def activeRow (A : Gate W → Label lam) (g : Gate W) : Row W :=
  (g.1, g.2, (active pad x act A (w.left g)).1, (active pad x act A (w.right g)).1)
/-- Opened rows carry the labels A; every other row is copied from U. -/
def fill (A : Gate W → Label lam) (U : Row W → Label lam) (r : Row W) : Label lam :=
  if r = w.activeRow pad x act A r.gate then
    A r.gate + (active pad x act A (w.left r.gate)).2 (r, 0) + (active pad x act A (w.right r.gate)).2 (r, 1)
  else U r

/-- Removing the two active pads from the opened row of a gate gives its active label. -/
theorem fill_activeRow (A : Gate W → Label lam) (U : Row W → Label lam) (g : Gate W) :
    let r := w.activeRow pad x act A g
    w.fill pad x act A U r + (active pad x act A (w.left g)).2 (r, 0) + (active pad x act A (w.right g)).2 (r, 1) =
      A g := by
  intro r
  have cancel (L u v : Label lam) : L + u + v + u + v = L := by
    rw [add_right_comm _ v u, LinearBits.add_add_cancel_right, LinearBits.add_add_cancel_right]
  rw [fill, ite_eq_left (by rfl)]
  exact cancel ..

/-- Evaluating the rows recovers the active labels. -/
theorem eval_fill (A : Gate W → Label lam) (U : Row W → Label lam) :
    w.eval (openRow pad (w.fill pad x act A U)) (fun a => (x a, act a)) = active pad x act A :=
  w.eval_eq (fun _ => rfl) fun g =>
    congrArg (fun L : Label lam => (L 0, pad (Fin.tail L))) (w.fill_activeRow pad x act A U g).symm

/-- The active labels are determined by the rows. -/
theorem eq_of_fill_eq {A A' : Gate W → Label lam} {U U' : Row W → Label lam}
    (h : w.fill pad x act A U = w.fill pad x act A' U') : A = A' := by
  have same : active pad x act A = active pad x act A' := by rw [← w.eval_fill pad x act A U, h, eval_fill]
  funext g
  rw [← w.fill_activeRow pad x act A U g, ← w.fill_activeRow pad x act A' U' g, h]
  simp only [activeRow, same]

theorem law_fill : (law fun p : (Gate W → Label lam) × (Row W → Label lam) => w.fill pad x act p.1 p.2) = unif _ := by
  refine (law_fst_of_bijective (e := fun p : (Row W → Label lam) × (Gate W → Label lam) =>
    (w.fill pad x act p.2 p.1, fun g => p.1 (w.activeRow pad x act p.2 g))) ?_) ▸
      (law_equiv (Equiv.prodComm _ _) _).symm
  refine Finite.injective_iff_bijective.1 fun ⟨U, A⟩ ⟨U', A'⟩ h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl := w.eq_of_fill_eq pad x act h1
  refine Prod.ext (funext fun r => ?_) rfl
  by_cases hr : r = w.activeRow pad x act A r.gate
  · exact hr ▸ congrFun h2 r.gate
  · simpa only [fill, ite_eq_right hr] using congrFun h1 r

theorem ev_fill {ev : Gate W → F2 × Pads lam W} {A : Gate W → Label lam} {U : Row W → Label lam}
    (hev : ∀ g, ev g = openRow pad (w.fill pad x act A U) g (Sum.elim (fun a => (x a, act a)) ev (w.left g))
      (Sum.elim (fun a => (x a, act a)) ev (w.right g))) (g : Gate W) : ev g = active pad x act A (.inr g) :=
  congrFun ((w.eval_eq (v := Sum.elim _ ev) (fun _ => rfl) hev).symm.trans (w.eval_fill pad x act A U)) (.inr g)

variable {pad} [Fintype In]

/-- For fixed active labels, the unopened rows are pseudorandom: each of them is masked by the pad of its
first idle source, and apart from that it depends only on idle keys of later nodes. -/
theorem idle_rows (h : Pseudorandom s ε pad) (c : Row W → F2) {val : Gate W → F2}
    (hval : ∀ g, val g = c (g.1, g.2, Sum.elim x val (w.left g), Sum.elim x val (w.right g)))
    (A : Gate W → Label lam) :
    (law fun p : (Gate W → Key lam) × (In → F2 → Pads lam W) => w.garble pad (fun g => pairLabel (A g) (p.1 g) (val g),
      fun g => Fin.tail (pairLabel (A g) (p.1 g) (val g + 1))) c (plant₂ act x p.2)) ≈[s, W ^ 2 * ε]
      law (w.fill pad x act A) := by
  let K := Key lam × (F2 → Pads lam W)
  let idle : In ⊕ Gate W → K → Pads lam W := Sum.elim (fun a k => k.2 (x a + 1)) fun _ k => pad k.1
  let sel (v) := (active pad x act A v).1
  -- the pads of a node, indexed by the select bit
  let pads (k : In ⊕ Gate W → K) (v) (d : F2) := if d = sel v then (active pad x act A v).2 else idle v (k v)
  let label (k : In ⊕ Gate W → K) (r : Row W) := pairLabel (A r.gate) (k (.inr r.gate)).1 (c (r.1, r.2.1,
    r.2.2.1 + (sel (w.left r.gate) + Sum.elim x val (w.left r.gate)),
    r.2.2.2 + (sel (w.right r.gate) + Sum.elim x val (w.right r.gate))) + val r.gate)
  obtain ⟨B, hB⟩ := (Set.finite_range w.rk).bddAbove
  have le (v) : w.rk v ≤ B := hB ⟨v, rfl⟩
  have posts := Pseudorandom.posts (s := s) (F := idle) (e := Sum.elim 0 fun _ => ε)
    (fun v => v.casesOn
      (fun a => .of_law_eq ((law_snd fun z : F2 → _ => z (x a + 1)).trans (law_apply _)))
      fun g => h.comp_key (law_fst fun k => k))
    (B - w.rk ·) (fun r : Row W => if r.2.2.2 = sel (w.right r.gate) then w.left r.gate else w.right r.gate)
    (ad := fun r => (r, if r.2.2.2 = sel (w.right r.gate) then 0 else 1)) (fun _ _ e => congrArg (·.2.1) e)
    (g := fun k r => label k r + if r.2.2.2 = sel (w.right r.gate) then (active pad x act A (w.right r.gate)).2 (r, 1)
      else pads k (w.left r.gate) r.2.2.1 (r, 0)) fun r k k' hk => by
        have h1 := w.left_lt r.gate
        have h2 := w.right_lt r.gate
        have := le (.inr r.gate)
        have own : k (.inr r.gate) = k' (.inr r.gate) := hk _ (by split_ifs <;> omega)
        simp only [label, own]
        split_ifs with hr
        · rfl
        · simp only [pads, hk (w.left r.gate) (by rw [ite_eq_right hr]; omega)]
  have keys : (law fun k : In ⊕ Gate W → K => (fun g => (k (.inr g)).1, fun a => (k (.inl a)).2)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' _ fun _ _ => rfl) fun p =>
      ⟨Sum.elim (fun a => (0, p.2 a)) fun g => (p.1 g, 0), rfl⟩
  have := Indist.map_proj posts (f := w.fill pad x act A) (by unfold fill; fun_prop)
  rw [law_map, unif_map] at this
  rw [← law_comp keys]
  convert this using 1
  · simp [Fintype.sum_sum_type, pow_two]
  refine law_congr fun k => funext fun r => ?_
  set ω : Coins lam W := (fun g => pairLabel (A g) (k (.inr g)).1 (val g),
    fun g => Fin.tail (pairLabel (A g) (k (.inr g)).1 (val g + 1)))
  have mask (v) : ω.mask v = sel v + Sum.elim x val v := by
    cases v
    exacts [(CharTwo.add_self_eq_zero _).symm, pairLabel_sel ..]
  have padsEq (v d) : ω.pads pad (plant₂ act x fun a => (k (.inl a)).2) v (d + ω.mask v) = pads k v d := by
    rcases v with a | g
    · simp only [Coins.pads, Coins.mask, plant₂, pads, sel, active, idle, Sum.elim_inl, Pi.zero_apply, add_zero]
      by_cases hd : d = x a
      · simp only [hd, ite_true]
      · simp only [hd, ite_false, F2.add_one_eq_of_ne hd]
    · simp only [mask, Coins.pads, ω, pairLabel_pairLabel, pads, sel, active, idle, Sum.elim_inr]
      rw [add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero, pairLabel]
      by_cases hd : d = A g 0
      · simp [hd, CharTwo.add_self_eq_zero]
      · simp [hd, CharTwo.add_eq_zero]
  have real : w.garble pad ω c (plant₂ act x fun a => (k (.inl a)).2) r =
      label k r + pads k (w.left r.gate) r.2.2.1 (r, 0) + pads k (w.right r.gate) r.2.2.2 (r, 1) := by
    simp only [garble, padsEq]
    simp only [mask, ω, pairLabel_pairLabel, label]
  rw [real, fill]
  obtain ⟨i, j, α, β⟩ := r
  by_cases hβ : β = sel (w.right (i, j))
  · by_cases hα : α = sel (w.left (i, j))
    · subst hα hβ
      rw [ite_eq_left (by rfl)]
      simp only [label, pads, ite_true, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, ← hval (i, j), pairLabel_zero]
    · rw [ite_eq_right fun e => hα (congrArg (·.2.2.1) e)]
      simp only [pads, hβ, hα, ite_true, ite_false]
      exact add_right_comm ..
  · rw [ite_eq_right fun e => hβ (congrArg (·.2.2.2) e)]
    simp only [pads, hβ, ite_false]

/-- The rows are indistinguishable from uniform, and the gate masks are those for which evaluation is correct. -/
theorem garble_sim (h : Pseudorandom s ε pad) (c : Row W → F2) {val : Gate W → F2}
    (hval : ∀ g, val g = c (g.1, g.2, Sum.elim x val (w.left g), Sum.elim x val (w.right g)))
    {ev : (Row W → Label lam) → Gate W → F2 × Pads lam W}
    (hev : ∀ R g, ev R g = openRow pad R g (Sum.elim (fun a => (x a, act a)) (ev R) (w.left g))
      (Sum.elim (fun a => (x a, act a)) (ev R) (w.right g))) :
    (law fun p : Coins lam W × (In → F2 → Pads lam W) =>
      (w.garble pad p.1 c (plant₂ act x p.2), fun g => p.1.1 g 0)) ≈[s, W ^ 2 * ε]
      law fun R => (R, fun g => (ev R g).1 + val g) := by
  -- view the coins as active labels together with idle keys
  let flip (p : (Gate W → Label lam) × (Gate W → Key lam) × (In → F2 → Pads lam W)) :
      Coins lam W × (In → F2 → Pads lam W) := ((fun g => pairLabel (p.1 g) (p.2.1 g) (val g),
    fun g => Fin.tail (pairLabel (p.1 g) (p.2.1 g) (val g + 1))), p.2.2)
  have coins : law flip = unif _ := by
    refine law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun q =>
      (Equiv.prodAssoc ..) (flip ((Equiv.prodAssoc ..) q)), fun p => ?_, fun q => ?_⟩) <;>
    simp [flip, pairLabel_pairLabel, add_right_comm _ (1 : F2), CharTwo.add_self_eq_zero, pairLabel_zero,
      tail_pairLabel_one]
  rw [← law_comp coins, ← law_comp (w.law_fill pad x act)]
  refine Indist.law_prod fun A => ?_
  have := (w.idle_rows x act h c hval A).map_proj (f := fun R => (R, fun g => A g 0 + val g)) (by fun_prop)
  simp only [law_map] at this
  simpa only [flip, pairLabel_sel, w.ev_fill pad x act (hev _), active, Sum.elim_inr] using this

end Wiring

end Pke.Kdm
