import NoAdvice.PublicKeys.Generators
import NoAdvice.PublicKeys.Reduction
import NoAdvice.Method.Acyclic
import NoAdvice.Method.FastTime
import NoAdvice.Method.Private
import ThreeXors.Background.Library
import ThreeXors.Background.Garbling.PolynomialTimeGarbling

/-! # Garbled circuits

Yao's garbling is secure against algorithms. The reduction computes the values of the gates and an order of them. Every
row that the evaluator does not open is then masked by the pad of an unknown key, and otherwise depends only on the keys
of later gates. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Garbling
open Fast Pke Pke.Garble Unif
reuse Pke.Garble in ThreeXors.Background.Garbling.PointAndPermute :
  coins law_coins activeLabel_coins garble_activeRow

/-! ## What masks a row

The circuit N has the hidden program x, the input y and the gate values `val`. The evaluator holds the pads `act` of the
inputs and the labels A of the gates. -/
section Rows
variable {n : ℕ} {X I Γ O : Type} (pad : V n → Pads n Γ) (fam : Γ → F2 → V n → Pads n Γ) (N : Net X I Γ O)
  (x : X → F2) (y : I → F2) (act : I → Pads n Γ) (val : Γ → F2) (A : Γ → Label n) (rk : I ⊕ Γ → ℕ)

/-- What the evaluator does not know about a node: the other key of a gate, or the other pads of an input. -/
abbrev Unknown (n : ℕ) (Γ : Type) : Type := V n × (F2 → Pads n Γ)
/-- The pad of the node v that the evaluator does not hold. -/
def idlePad (v : I ⊕ Γ) (c : Unknown n Γ) : Pads n Γ :=
  v.elim (fun i => c.2 (y i + 1)) fun g => fam g ((A g).1 + 1) c.1
/-- The select bit that the evaluator sees at a node. -/
def selected (v : I ⊕ Γ) : F2 := v.elim y fun g => (A g).1
/-- The row is masked by its left source. -/
abbrev LeftOwns (ρ : Row Γ) : Prop :=
  ρ.2.2 = selected y A (N.right ρ.1) ∨ ρ.2.1 ≠ selected y A (N.left ρ.1) ∧ rk (N.right ρ.1) < rk (N.left ρ.1)
/-- The source whose unknown pad masks a row, and the side on which it enters. -/
def owner (ρ : Row Γ) : (I ⊕ Γ) × F2 := if LeftOwns N y A rk ρ then (N.left ρ.1, 0) else (N.right ρ.1, 1)
/-- The garbled rows, as a function of everything that is unknown. -/
def rows (k : I ⊕ Γ → Unknown n Γ) : Row Γ → Label n :=
  (garble pad N (coins val A fun g => (k (.inr g)).1) x (plant₂ act y fun i => (k (.inl i)).2)).1
/-- A row without the pad of its owner. -/
def message (k : I ⊕ Γ → Unknown n Γ) (ρ : Row Γ) : Label n :=
  rows pad N x y act val A k ρ + idlePad fam y A (owner N y A rk ρ).1 (k (owner N y A rk ρ).1) (ρ, (owner N y A rk ρ).2)

/-- Apart from the pad of its owner, a row that stays closed depends only on nodes of smaller rank than the owner. -/
theorem message_congr (merges : Merges pad N fam) (ne : ∀ g, rk (N.left g) ≠ rk (N.right g))
    (later : ∀ g, rk (.inr g) < rk (N.left g) ∧ rk (.inr g) < rk (N.right g)) {ρ : Row Γ}
    (closed : ρ ≠ activeRow N y A ρ.1) {k k' : I ⊕ Γ → Unknown n Γ}
    (same : ∀ v, rk v < rk (owner N y A rk ρ).1 → k v = k' v) :
    message pad fam N x y act val A rk k ρ = message pad fam N x y act val A rk k' ρ := by
  let mask (v : I ⊕ Γ) : F2 := v.elim (fun _ => 0) fun g => (A g).1 + val g
  let pads (c : Unknown n Γ) (v : I ⊕ Γ) (d : F2) : Pads n Γ :=
    if d = selected y A v then v.elim act fun g => pad (A g).2 else idlePad fam y A v c
  let out := (N.table ρ.1 (ρ.2.1 + mask (N.left ρ.1)) (ρ.2.2 + mask (N.right ρ.1))).elim id x
  -- A row is a label of its gate, plus one pad of each source.
  have row (k : I ⊕ Γ → Unknown n Γ) : rows pad N x y act val A k ρ =
      ((A ρ.1).1 + val ρ.1 + out, if out = val ρ.1 then (A ρ.1).2 else (k (.inr ρ.1)).1) +
        pads (k (N.left ρ.1)) (N.left ρ.1) ρ.2.1 (ρ, 0) + pads (k (N.right ρ.1)) (N.right ρ.1) ρ.2.2 (ρ, 1) := by
    have bit : ∀ d a v : F2, d + (a + v) = v ↔ d = a := by decide
    have side (v d q) (entry : ∀ g k, v = .inr g → pad k q = fam g d k q) :
        pads (k v) v d q = v.elim (plant₂ act y (fun i => (k (.inl i)).2) · (d + mask v) q)
        fun g => pad (if d + mask v = val g then (A g).2 else (k (.inr g)).1) q := by
      by_cases active : d = selected y A v
      · rw [show pads (k v) v d = _ from ite_eq_left active]
        obtain i | g := v
        · exact congrFun (ite_eq_left ((add_zero d).trans active)).symm q
        · exact congrArg (pad · q) (ite_eq_left ((bit ..).2 active)).symm
      · rw [show pads (k v) v d = _ from ite_eq_right active]
        obtain i | g := v <;> simp only [selected, Sum.elim_inl, Sum.elim_inr] at active
        · simp only [mask, idlePad, plant₂, Sum.elim_inl, add_zero, ite_eq_right active, F2.add_one_eq_of_ne active]
        · simp only [mask, idlePad, Sum.elim_inr, bit, ite_eq_right active, entry g _ rfl, F2.add_one_eq_of_ne active]
    rw [side _ _ _ (merges.left ρ), side _ _ _ (merges.right ρ)]
    rfl
  have cancel (a b : Label n) : a + b + b = a := by rw [add_assoc, LinearBits.add_self, add_zero]
  unfold message
  by_cases left : LeftOwns N y A rk ρ
  · have idle : ρ.2.1 ≠ selected y A (N.left ρ.1) :=
      left.elim (fun right left => closed (Prod.ext rfl (Prod.ext left right))) And.left
    simp only [owner, ite_eq_left left] at same ⊢
    simp only [row, pads, ite_eq_right idle]
    rw [add_right_comm (_ + _), cancel, add_right_comm (_ + _), cancel, same _ (later _).1]
    rcases left with active | ⟨-, lt⟩
    · simp only [ite_eq_left active]
    · rw [same _ lt]
  · simp only [owner, ite_eq_right left] at same ⊢
    simp only [row, pads, ite_eq_right fun active => left (.inl active)]
    rw [cancel, cancel, same _ (later _).2]
    by_cases active : ρ.2.1 = selected y A (N.left ρ.1)
    · simp only [ite_eq_left active]
    · rw [same _ ((le_of_not_gt fun lt => left (.inr ⟨active, lt⟩)).lt_of_ne (ne _))]

end Rows

variable {α : Type} {e : α → Unif.Tree} {n : α → ℕ} {X I Γ O : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (I a)]
  [∀ a, Coded (Γ a)] [∀ a, Coded (O a)] [∀ a, Finite (X a)] [∀ a, Fintype (I a)] [∀ a, Fintype (Γ a)]
  [∀ a, Finite (O a)] {N : ∀ a, Net (X a) (I a) (Γ a) (O a)} {f : ∀ a, (X a → F2) → (I a → F2) → O a → F2}

omit [∀ a, Finite (X a)] [∀ a, Finite (O a)] in
/-- The nodes are numbered so that every gate comes before its sources. -/
theorem exists_order (h : ∀ a, (N a).Computes (f a)) (hN : UNet e N) (hI : Listed e I) (hΓ : Listed e Γ) :
    ∃ rk : ∀ a, I a ⊕ Γ a → ℕ, PTime (ext e fun a => I a ⊕ Γ a) (fun p => rk p.1 p.2) ∧
      ∀ a g, rk a ((N a).left g) ≠ rk a ((N a).right g) ∧
        rk a (.inr g) < rk a ((N a).left g) ∧ rk a (.inr g) < rk a ((N a).right g) := by
  obtain ⟨left, right, -, -⟩ := hN
  obtain ⟨rk, hrk, lt⟩ := exists_ptime_rank (e := e)
    (R := fun a (v w : I a ⊕ Γ a) => ∃ g, w = .inr g ∧ ((N a).left g = v ∨ (N a).right g = v)) (hI.sum hΓ) (by ptime)
    fun a => by
      obtain ⟨rk, hrk⟩ := (h a).acyclic
      obtain ⟨place, mono⟩ := exists_equivFin_lt_of_rank_lt (α := I a ⊕ Γ a) (Sum.elim 0 (rk · + 1))
      refine ⟨fun v => (place v).rev, ?_⟩
      rintro (i | g') _ ⟨g, rfl, source⟩
      · exact Fin.rev_lt_rev.2 (mono _ _ (Nat.succ_pos _))
      · exact Fin.rev_lt_rev.2 (mono _ _ (Nat.succ_lt_succ (hrk g g' source)))
  obtain ⟨place, hplace, -, mono⟩ := (hI.sum hΓ).exists_equivFin_rank hrk
  exact ⟨fun a v => place a v, hplace.unlam.finVal, fun a g => ⟨Fin.val_ne_of_ne ((place a).injective.ne ((h a).ne g)),
    mono a _ _ (lt a _ _ ⟨g, rfl, .inl rfl⟩), mono a _ _ (lt a _ _ ⟨g, rfl, .inr rfl⟩)⟩⟩

omit [∀ a, Finite (O a)] in
/-- The values of the gates are computed from the program and the input. -/
theorem ptime_values {x : ∀ a, X a → F2} {y : ∀ a, I a → F2} {val : ∀ a, Γ a → F2} (h : ∀ a, (N a).Computes (f a))
    (hN : UNet e N) (hΓ : Listed e Γ) (hx : PTime e x) (hy : PTime e y)
    (solves : ∀ a g, val a g =
      ((N a).table g (((N a).left g).elim (y a) (val a)) (((N a).right g).elim (y a) (val a))).elim id (x a)) :
    PTime e val := by
  obtain ⟨left, right, table, -⟩ := hN
  refine ptime_of_acyclic (F := fun a v g =>
      ((N a).table g (((N a).left g).elim (y a) v) (((N a).right g).elim (y a) v)).elim (fun b => b) (x a))
    hΓ (.const F2) (.const 0) (by ptime) solves fun a => (h a).acyclic.imp fun rk lt g v v' same => ?_
  have source (s) (hs : (N a).left g = s ∨ (N a).right g = s) : s.elim (y a) v = s.elim (y a) v' := by
    cases s
    exacts [rfl, same _ (lt _ _ hs)]
  rw [source _ (.inl rfl), source _ (.inr rfl)]

omit [∀ a, Fintype (I a)] in
/-- At every node, the pad that the evaluator does not hold looks uniform, whatever labels it holds. -/
theorem looksUniform_idlePad [HasInput α] {fam : ∀ a, Γ a → F2 → V (n a) → Pads (n a) (Γ a)}
    (safe : LooksUniform (ext e fun a => Γ a × F2) fun p => fam p.1 p.2.1 p.2.2) (y : ∀ a, I a → F2) :
    LooksUniform (ext (ext e fun a => Γ a → Label (n a)) fun p => I p.1 ⊕ Γ p.1)
      fun q => idlePad (fam q.1.1) (y q.1.1) q.1.2 q.2 := by
  refine Secure.sum (e := ext e fun a => Γ a → Label (n a)) ?_ ?_
  · exact .of_eq fun q => (law_snd fun z : F2 → Pads (n q.1.1) (Γ q.1.1) => z (y q.1.1 q.2 + 1)).trans (law_apply _)
  · exact (Secure.pull (e' := ext (ext e fun a => Γ a → Label (n a)) fun p => Γ p.1) safe
      fun q => ⟨q.1.1, q.2, (q.1.2 q.2).1 + 1⟩).congr (fun q => law_fst (fam q.1.1 q.2 _)) fun _ => rfl

/-- **A garbled circuit can be simulated from its output** (Lemma 7.5(h) of the paper). The generator `fam` that turns a
key into its pads may depend on the gate and on the select bit. -/
theorem secure_of_merges [HasInput α] [∀ a, DecidableEq (Γ a)] {pad : ∀ a, V (n a) → Pads (n a) (Γ a)}
    {x : ∀ a, X a → F2} {y : ∀ a, I a → F2} {act : ∀ a, I a → Pads (n a) (Γ a)} (h : ∀ a, (N a).Computes (f a))
    {fam : ∀ a, Γ a → F2 → V (n a) → Pads (n a) (Γ a)} (merges : ∀ a, Merges (pad a) (N a) (fam a))
    (safe : LooksUniform (ext e fun a => Γ a × F2) fun p => fam p.1 p.2.1 p.2.2)
    (hfam : PTime (ext e fun a => Γ a × F2 × V (n a)) fun p => fam p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hN : UNet e N) (hn : PTime e n) (hΓ : Listed e Γ) (hO : Listed e O)
    (hpad : PTime (ext e fun a => V (n a)) fun p => pad p.1 p.2)
    (hx : PTime e x) (hy : PTime e y) (hact : PTime e act) :
    Secure e (fun a => law fun q : Garble.Coins (n a) (Γ a) × (I a → F2 → Pads (n a) (Γ a)) =>
        garble (pad a) (N a) q.1 (x a) (plant₂ (act a) (y a) q.2))
      fun a => law fun q : (Γ a → Label (n a)) × (Row (Γ a) → Label (n a)) =>
        simulate (pad a) (N a) (y a) (act a) q.1 q.2 (f a (x a) (y a)) := by
  have hI := hy.listed
  obtain ⟨rk, hrk, order⟩ := exists_order h hN hI hΓ
  have hgarble := ptime_garble (pad := pad) hN hn hΓ hO (by ptime)
  choose val solves out using fun a => (h a).value (x a) (y a)
  have hval := ptime_values h hN hΓ hx hy solves
  obtain ⟨left, right, table, hout⟩ := hN
  -- The labels that the evaluator will see are drawn first. They determine the open rows and the owners of the others.
  have howner : PTime (ext e fun a => (Γ a → Label (n a)) × Row (Γ a))
      fun p => owner (N p.1) (y p.1) p.2.1 (rk p.1) p.2.2 := by
    unfold owner LeftOwns selected
    ptime
  have hrow : PTime (ext e fun a => (Γ a → Label (n a)) × Γ a) fun p => activeRow (N p.1) (y p.1) p.2.1 p.2.2 := by
    unfold activeRow
    ptime
  have hidle : PTime (ext e fun a => (Γ a → Label (n a)) × (I a ⊕ Γ a) × Unknown (n a) (Γ a)) fun p =>
      idlePad (fam p.1) (y p.1) p.2.1 p.2.2.1 p.2.2.2 := by
    unfold idlePad
    ptime
  -- The closed rows look uniform.
  have masked := Generator.posts (e := ext e fun a => Γ a → Label (n a)) (fun p => idlePad (fam p.1) (y p.1) p.2)
    (fun p => rk p.1) (fun p ρ => (owner (N p.1) (y p.1) p.2 (rk p.1) ρ).1)
    (fun p ρ => (ρ, (owner (N p.1) (y p.1) p.2 (rk p.1) ρ).2))
    (fun p k ρ => if ρ = activeRow (N p.1) (y p.1) p.2 ρ.1 then 0
      else message (pad p.1) (fam p.1) (N p.1) (x p.1) (y p.1) (act p.1) (val p.1) p.2 (rk p.1) k ρ)
    (looksUniform_idlePad safe y) (fun _ _ _ eq => congrArg (·.2.1) eq)
    (fun p ρ k k' same => ite_congr rfl (fun _ => rfl) fun closed =>
      message_congr _ _ _ _ _ _ _ _ _ (merges _) (fun g => (order _ g).1) (fun g => (order _ g).2) closed same)
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
    (by unfold message rows coins plant₂; ptime)
  refine (Secure.law_prod (Ξ := fun a => Γ a → Label (n a))
    (Y := fun a q => simulate (pad a) (N a) (y a) (act a) q.1 q.2 _)
    (X := fun a q => (rows (pad a) (N a) (x a) (y a) (act a) (val a) q.1 q.2,
      fun o => (q.1 ((N a).out o)).1 + val a ((N a).out o))) ?_).congr (fun a => ?_) fun _ => rfl
  · -- The simulator fills in the open rows.
    refine (masked.map
      (fun p u => simulate (pad p.1) (N p.1) (y p.1) (act p.1) p.2 u fun o => val p.1 ((N p.1).out o))
      (by unfold simulate activePad; ptime)).congr
      (fun ⟨a, A⟩ => law_congr fun k => Prod.ext (funext fun ρ => ?_) rfl) fun p => by rw [out]; rfl
    by_cases opened : ρ = activeRow (N a) (y a) A ρ.1
    · have := garble_activeRow (pad a) (y a) (solves a) (coins (val a) A fun g => (k (.inr g)).1)
        (plant₂ (act a) (y a) fun i => (k (.inl i)).2) ρ.1
      rw [activeLabel_coins, ← opened] at this
      exact this.trans (Eq.trans (by simp only [plant₂, ite_true]) (ite_eq_left opened).symm)
    · simp only [simulate, ite_eq_right opened, message, add_assoc, LinearBits.add_self, add_zero]
  · -- The labels and the unknown parts together are uniform coins for the garbler.
    have unknown : (law fun k : I a ⊕ Γ a → Unknown (n a) (Γ a) =>
        (fun g => (k (.inr g)).1, fun i => (k (.inl i)).2)) = unif _ :=
      law_of_surjective (AddMonoidHom.mk' _ fun _ _ => rfl) fun p =>
        ⟨Sum.elim (fun i => (0, p.2 i)) fun g => (p.1 g, 0), rfl⟩
    rw [← law_comp_fst (fun _ => law_coins (val a)), ← law_equiv (Equiv.prodAssoc ..).symm,
      ← law_comp_snd fun _ => unknown]
    rfl

/-- The case of one generator for all pads. -/
theorem secure [HasInput α] [∀ a, DecidableEq (Γ a)] {pad : ∀ a, V (n a) → Pads (n a) (Γ a)}
    {x : ∀ a, X a → F2} {y : ∀ a, I a → F2} {act : ∀ a, I a → Pads (n a) (Γ a)} (h : ∀ a, (N a).Computes (f a))
    (safe : LooksUniform e pad) (hN : UNet e N) (hn : PTime e n) (hΓ : Listed e Γ) (hO : Listed e O)
    (hpad : PTime (ext e fun a => V (n a)) fun p => pad p.1 p.2)
    (hx : PTime e x) (hy : PTime e y) (hact : PTime e act) :
    Secure e (fun a => law fun q : Garble.Coins (n a) (Γ a) × (I a → F2 → Pads (n a) (Γ a)) =>
        garble (pad a) (N a) q.1 (x a) (plant₂ (act a) (y a) q.2))
      fun a => law fun q : (Γ a → Label (n a)) × (Row (Γ a) → Label (n a)) =>
        simulate (pad a) (N a) (y a) (act a) q.1 q.2 (f a (x a) (y a)) :=
  secure_of_merges h (fun _ => merges_const _ _) safe.weaken (by ptime) hN hn hΓ hO hpad hx hy hact

end NoAdvice.Garbling
