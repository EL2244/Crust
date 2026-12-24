import NoAdvice.Method.FastTime
import NoAdvice.Method.Private
import NoAdvice.Tools.Runs
import NoAdvice.Tools.SinglePads
import ThreeXors.IndependentFactors.Rows.RowsArePseudorandom

/-! # The columns of the reduction for rows

From a program, the reduction builds one affine form in the wires for each row. The coefficients of a wire make up a
column, and each column is hidden by an array of pads. The value of the forms is a sample of the rows.

Three XORs changes the coins until this is plain. The change is an identity between distributions and costs an algorithm
nothing. It remains to replace the arrays, in the order of the gates, and for that the rest of each column is computed.
This is the second half of the proof of Proposition 17.8. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical Print
reuse Pke.IndependentFactors.Print in ThreeXors.IndependentFactors.Rows.DistributionOfForms :
  Fixed liveKeys redraw law_redraw point law_point other other_mem other_congr view exists_view_eq
reuse Pke.IndependentFactors in ThreeXors.IndependentFactors.Rows.HybridOverColumns :
  centerInputs centerInputs_centerInputs centerInputs_mem unifOn_map_centerInputs

/-! ## The change of coins -/
section Exact
variable {X W I : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype I] {T : PadTree X} {w : Wiring (Item T W)}
  {D : Finset X} {S : w.Wire W → T.Node → Finset X} {Z : ℕ} (p : Pads T (fun _ : w.Wire W => D) S Unit I Z 0 1)
  (r : Run w X W)

/-- What lies under the pads in the columns, for the fixed coins x and the keys q of the pads. -/
def underPads (x : Fixed I D S) (q : w.Wire W → PadCoin I T D) : w.Wire W → I → Table X :=
  centerInputs r.2.1 (other p r.1 r.2.1 r.2.2.1 r.2.2.2 x fun γ => q (.inr γ))

/-- Once some coins x are fixed, so is the value of the forms, and the columns are pads plus what lies under them, up to
an involution. -/
theorem law_columns (runs : IsRun (itemWin T D fun v => S (.inl v)) r) :
    (law fun x : Idle D S × (Common D S × Own I D S) × AllKeys I w D =>
      Form.view r.2.2.1 (coinForms p x.2 (shownOfRun (·.1) r x.1))) =
    (unif (Fixed I D S)).bind fun x =>
      (law fun (q : w.Wire W → PadCoin I T D) u => fill p u (q u) + underPads p r x q u).map
        fun C => (centerInputs r.2.1 C, point p r.2.1 x) := by
  obtain ⟨δ, hδ⟩ := exists_view_eq p runs
  refine (law_equiv (Equiv.prodAssoc ..) _).symm.trans (?_ : law (view p r.1 r.2.1 r.2.2.1 r.2.2.2) = _)
  rw [← law_comp_fst fun k => law_add_right (δ k), ← law_comp_snd fun _ => law_redraw (c := r.2.1),
    ← law_equiv (Equiv.prodAssoc ..), law_prod]
  refine Law.bind_congr _ fun x => ?_
  rw [law_map]
  refine law_congr fun q => (hδ x q).trans (Prod.ext ?_ rfl)
  exact (congrArg₂ (· + ·) rfl (centerInputs_centerInputs _ _).symm).trans
    (map_add (centerInputs r.2.1) (fun u => fill p u (q u)) (underPads p r x q)).symm

/-- The same description fits uniform columns beside an independent sample of the rows. -/
theorem law_uniformColumns (c : W → F2) :
    (unifOn (.pi Set.univ fun _ : w.Wire W => .pi Set.univ fun _ : I => Bl D)).prod (law (sample p)) =
    (unif (Fixed I D S)).bind fun x =>
      (law fun (y : w.Wire W → Submodule.pi Set.univ fun _ : I => Bl D) u => (y u).1).map
        fun C => (centerInputs c C, point p c x) := by
  rw [← law_point p (c := c), unifOn_pi]
  conv_lhs => rw [← unifOn_map_centerInputs c]
  exact (Law.bind_comm (unif _) _ fun x C => .pure (C, point p c x)).symm

end Exact

/-! ## What is computed -/

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X W I : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {w : ∀ a, Wiring (Item (T a) (W a))}
  [∀ a, Coded (w a).Gate] {D : ∀ a, Finset (X a)} {S : ∀ a, (w a).Wire (W a) → (T a).Node → Finset (X a)} {Z : α → ℕ}
  {p : ∀ a, Pads (T a) (fun _ : (w a).Wire (W a) => D a) (S a) Unit (I a) (Z a) 0 1}

omit [∀ a, DecidableEq (X a)] in
theorem ptime_centerInputs {G : α → Type} [∀ a, Coded (G a)] [∀ a, Fintype (G a)] {c : ∀ a, W a → F2}
    {C : ∀ a, W a × W a ⊕ G a → I a → Table (X a)} (hZ : Unif.Listed e fun a => X a → F2) (hI : Unif.Listed e I)
    (hc : PTime e c) (hC : PTime e C) : PTime e fun a => centerInputs (c a) (C a) := by
  have := hc.listed
  have := listed_sum_right hC.listed
  simp only [centerInputs, center, LinearMap.coe_mk, AddHom.coe_mk]
  ptime

/-- Everything that the reduction for rows is made of is computed. -/
structure URowPads (e : α → Unif.Tree)
    (p : ∀ a, Pads (T a) (fun _ : (w a).Wire (W a) => D a) (S a) Unit (I a) (Z a) 0 1) : Prop where
  points : Unif.Listed e fun a => X a → F2
  tree : UPadTree e T
  keyLen : PTime e fun a => (T a).keyLen
  bits : Unif.Listed e W
  rows : Unif.Listed e I
  gates : Unif.Listed e fun a => (w a).Gate
  rank : PTime e fun a => (w a).rank
  base : PTime e D
  windows : PTime e fun a => wireRows (T a) (w a) (D a) (S a)
  pads : UPads e p
  items : PTime e fun a => itemWin (T a) (D a) fun v => S a (.inl v)

namespace URowPads

theorem pull (h : URowPads e p) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : URowPads e' fun a => p (φ a) :=
  ⟨h.points.pull φ hφ, h.tree.pull φ hφ, h.keyLen.pull φ hφ, h.bits.pull φ hφ, h.rows.pull φ hφ, h.gates.pull φ hφ,
    h.rank.pull φ hφ, h.base.pull φ hφ, h.windows.pull φ hφ, h.pads.pull φ hφ, h.items.pull φ hφ⟩

/-- A uniform column can be drawn. -/
theorem column (h : URowPads e p) : Coins e fun a => Submodule.pi Set.univ fun _ : I a => Bl (D a) :=
  have ⟨_, _, _, _, rows, _, _, _, _, _, _⟩ := h
  .subspace (.pi rows (by ptime) (by ptime)) (by ptime)

@[ptime] theorem forms {x : ∀ a, (Common (D a) (S a) × Own (I a) (D a) (S a)) × AllKeys (I a) (w a) (D a)}
    {d : ∀ a, (w a).Coef (X a) (W a) × (Item (T a) (W a) → F2 × F2 → Table (X a))} (h : URowPads e p) (hx : PTime e x)
    (hd : PTime e d) : PTime e fun a => coinForms (p a) (x a) (d a) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  have ind (a x) : (indicator (w a) x : Form (X a) _) = pairForm (w a).Gate x.1 x.2 := rfl
  unfold coinForms Print.forms Print.rest fill
  simp only [ind]
  ptime

@[ptime] theorem under {r : ∀ a, Run (w a) (X a) (W a)} {x : ∀ a, Fixed (I a) (D a) (S a)}
    {q : ∀ a, (w a).Wire (W a) → PadCoin (I a) (T a) (D a)} (h : URowPads e p) (hr : PTime e r) (hx : PTime e x)
    (hq : PTime e q) : PTime e fun a => underPads (p a) (r a) (x a) (q a) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  have ind (a x) : (indicator (w a) x : Form (X a) _) = pairForm (w a).Gate x.1 x.2 := rfl
  have factors : PTime e fun a => factor (r a).1 (r a).2.2.1 := by
    unfold factor
    simp only [Form.eval_apply]
    ptime
  refine ptime_centerInputs h.points h.rows hr.snd.fst ?_
  unfold other Print.rest fill liveKeys plantPair oppositeAt liveAt
  simp only [ind]
  ptime

end URowPads

/-! ## The hybrid argument -/

variable [HasInput α]

/-- The array of pads of every wire looks like a uniform column. -/
def FillsHide (e : α → Unif.Tree) (p : ∀ a, Pads (T a) (fun _ : (w a).Wire (W a) => D a) (S a) Unit (I a) (Z a) 0 1) :
    Prop :=
  Secure (ext e fun a => (w a).Wire (W a)) (fun u => law (fill (p u.1) u.2))
    fun u => unifOn (.pi Set.univ fun _ : I u.1 => Bl (D u.1))

omit [∀ a, Fintype (W a)] [∀ a, (T a).IsCoded] in
theorem FillsHide.along [HasInput α'] (h : FillsHide e p) {φ : α' → α} (hφ : Extends e' e φ) :
    FillsHide e' fun a => p (φ a) :=
  Secure.pull (e' := ext e' fun a => (w (φ a)).Wire (W (φ a))) h (fun u => ⟨φ u.1, u.2⟩)
    (hφ.code.ext_map fun a => (w a).Wire (W a)) fun u => hφ.same u.1

variable (hides : FillsHide e p) (h : URowPads e p) {r : ∀ a, Run (w a) (X a) (W a)} (hr : PTime e r)
  (runs : ∀ a, IsRun (itemWin (T a) (D a) fun v => S a (.inl v)) (r a))
include hides h hr runs

/-- The pads hide what lies under them. First come the gates, by decreasing rank, and then the inputs. -/
theorem FillsHide.underPads {x : ∀ a, Fixed (I a) (D a) (S a)} (hx : PTime e x) :
    Secure e (fun a => law fun (q : (w a).Wire (W a) → PadCoin (I a) (T a) (D a)) u =>
        fill (p a) u (q u) + underPads (p a) (r a) (x a) q u)
      fun a => law fun (y : (w a).Wire (W a) → Submodule.pi Set.univ fun _ : I a => Bl (D a)) u => (y u).1 := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  let top (a) := ∑ γ, (w a).rank γ
  have le_top (a γ) : (w a).rank γ ≤ top a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ)
  have pad := Secure.weaken hides
    (Ξ := fun u : Σ a, (w a).Wire (W a) => (w u.1).Wire (W u.1) → PadCoin (I u.1) (T u.1) (D u.1))
  have one := pad.add_mem (fun q => NoAdvice.underPads (p q.1.1) (r q.1.1) (x q.1.1) q.2 q.1.2)
    fun q => centerInputs_mem (N := .pi Set.univ fun _ : I q.1.1 => Bl (D q.1.1)) _
      (fun u i _ => other_mem (p _) (runs _) _ _ u i) _
  refine secure_in_order (fun a => Sum.elim (fun _ => top a + 1) fun γ => top a - (w a).rank γ)
    (fun a q u k => fill (p a) u k + NoAdvice.underPads (p a) (r a) (x a) q u)
    (fun a _ (y : Submodule.pi Set.univ fun _ : I a => Bl (D a)) => y.1)
    (fun a u q q' earlier => funext fun k => congrArg _ ?_) one (by ptime) (by unfold top; ptime) (by ptime)
    h.column.weaken (by unfold fill; ptime) (by ptime)
  obtain v | γ := u
  · simp only [NoAdvice.underPads, fun γ => earlier (.inr γ) (Nat.lt_succ_of_le (Nat.sub_le _ _))]
  · exact other_congr (p a) (runs a) (x a) γ fun γ' lt =>
      earlier (.inr γ') (Nat.sub_lt_sub_left (lt.trans_le (le_top _ γ')) lt)

/-- **The columns.** On a run r, the columns and the value of the forms look like uniform columns beside an independent
sample of the rows. -/
theorem FillsHide.columns :
    Secure e (fun a =>
        law fun x : Idle (D a) (S a) × (Common (D a) (S a) × Own (I a) (D a) (S a)) × AllKeys (I a) (w a) (D a) =>
          Form.view (r a).2.2.1 (coinForms (p a) x.2 (shownOfRun (·.1) (r a) x.1)))
      fun a => (unifOn (.pi Set.univ fun _ => .pi Set.univ fun _ => Bl (D a))).prod (law (sample (p a))) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  have fixed := Extends.fst (e := e) (ι := fun a => Fixed (I a) (D a) (S a))
  have hidden := (hides.along fixed).underPads (h.pull _ fixed.code) (hr.pull _ fixed.code) (fun x => runs x.1) .var
  have moved := hidden.map (fun x C => (centerInputs (r x.1).2.1 C, point (p x.1) (r x.1).2.1 x.2))
    (.pair (ptime_centerInputs (by ptime) (by ptime) (by ptime) .var) (by unfold point sample common liveAt; ptime))
  exact Secure.congr (Secure.bind (by exact moved)) (fun a => law_columns (p a) (r a) (runs a))
    fun a => law_uniformColumns (p a) (r a).2.1

end NoAdvice
