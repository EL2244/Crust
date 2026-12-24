import CircuitMinimization.Identity.Wires
import ManyRounds.Definitions.Security

/-! # Networks are short sums of products

This is Step 2 of Lemma 7.3. The identity (Fact 7.1) is `wires_are_short_sum`, from the project on circuit minimization (note 000075).
It concerns only the wires, so the sites may check whatever they like. -/

noncomputable section
namespace ManyRounds
open Finset Function Classical Complexity Cryptography
open CircuitMinimization.Identity (Arc End head tail Consistent arcs logProducts wires_are_short_sum sum_prod_sides)

/-- A site is a list of Q blocks of J bits. -/
abbrev Site (Q J : ℕ) : Type := CircuitMinimization.Identity.Cell Q J

variable {Key X Wire : Type} [Bits X] {Q J n₀ z : ℕ}

/-- The remark after Definition 6.13: it is enough that each factor depends on few bits. -/
theorem IsSumOfProducts.of_local [Nonempty (Idx X)] {I G : Type} [Fintype I] [Fintype G] {f : Key → X → F2}
    (reads : I → G → Idx X → Prop) (narrow : ∀ i g, Nat.card {b // reads i g b} ≤ z) (factor : Key → I → G → X → F2)
    (loc : ∀ key i g x x', (∀ b, reads i g b → bit b x = bit b x') → factor key i g x = factor key i g x')
    (sum : ∀ key x, f key x = ∑ i, ∏ g, factor key i g x) : IsSumOfProducts f (Fintype.card I) (Fintype.card G) z := by
  have list (i g) : ∃ l : Fin z → Idx X, ∀ b, reads i g b → ∃ k, l k = b := by
    let e (b : {b // reads i g b}) : Fin z := (Finite.equivFin _ b).castLE (narrow i g)
    have inj : Injective e := (Fin.castLE_injective _).comp (Finite.equivFin _).injective
    exact ⟨extend e Subtype.val fun _ => Classical.arbitrary _, fun b h => ⟨e ⟨b, h⟩, inj.extend_apply ..⟩⟩
  choose list listed using list
  have table (key i g) : ∃ T : (Fin z → F2) → F2, ∀ x, factor key i g x = T fun k => bit (list i g k) x := by
    refine ⟨_, fun x => (FactorsThrough.extend_apply (f := fun x k => bit (list i g k) x) (fun x x' same => ?_) 0 x).symm⟩
    exact loc key i g x x' fun b read => (listed i g b read).elim fun k hk => hk ▸ congrFun same k
  choose table same using table
  let eI := (Fintype.equivFin I).symm
  let eG := (Fintype.equivFin G).symm
  refine ⟨fun i g => list (eI i) (eG g), fun key => ⟨fun i g => table key (eI i) (eG g), fun x => ?_⟩⟩
  rw [sum, ← eI.sum_comp]
  exact sum_congr rfl fun i _ => (eG.prod_comp _).symm.trans (prod_congr rfl fun g _ => same ..)

/-- A network that verifies f. Its wires lie along distinct arcs between the sites, and each input bit goes to one site.
The sites all accept exactly when the wires carry their true values and f is 1. -/
structure Network (Q J n₀ : ℕ) (Wire : Type) (f : Key → X → F2) where
  arc : Wire → Arc Q J n₀
  distinct : Injective arc
  input : Idx X → Site Q J
  accepts : Key → Site Q J → X → (Wire → F2) → Prop
  locally : ∀ key c x x' v v', (∀ b, input b = c → bit b x = bit b x') →
    (∀ w, (arc w).1 = c ∨ (arc w).2.1 = c → v w = v' w) → accepts key c x v → accepts key c x' v'
  verifies : ∀ key x, ∃ value, ∀ v, (∀ c, accepts key c x v) ↔ v = value ∧ f key x = 1

local instance : DecidableEq (End Q J n₀) := inferInstance

namespace Network
variable {f : Key → X → F2} (N : Network Q J n₀ Wire f)

/-- The site c accepts the bits at its own ends, and sends 0 along its unused arcs. -/
def Content (key : Key) (x : X) (α : End Q J n₀ → F2) (c : Site Q J) : Prop :=
  N.accepts key c x (fun w => if (N.arc w).1 = c then α (tail (N.arc w)) else α (head (N.arc w))) ∧
    ∀ a : Arc Q J n₀, a.1 = c → (¬∃ w, N.arc w = a) → α (tail a) = 0

theorem Content.congr {N : Network Q J n₀ Wire f} {key : Key} {x x' : X} {α α' : End Q J n₀ → F2} {c : Site Q J}
    (h : N.Content key x α c) (inputs : ∀ b, N.input b = c → bit b x = bit b x') (ends : ∀ e, e.1 = c → α e = α' e) :
    N.Content key x' α' c := by
  refine ⟨N.locally key c x x' _ _ inputs (fun w near => ?_) h.1, fun a here unused => ends (tail a) here ▸ h.2 a here unused⟩
  split
  · next here => exact ends _ here
  · next far => exact ends _ (near.resolve_left far)

/-- The value of the network is the parity of the number of consistent assignments that all sites accept. -/
theorem sum_consistent (key : Key) (x : X) :
    f key x = ∑ α, (if Consistent α then 1 else 0) * if ∀ c, N.Content key x α c then 1 else 0 := by
  obtain ⟨value, verifies⟩ := N.verifies key x
  let truth (e : End Q J n₀) : F2 := extend N.arc value 0 (if e.2.2 then (e.1, e.2.1) else (e.2.1.1, e.1, e.2.1.2))
  have at_tail (a) : truth (tail a) = extend N.arc value 0 a := rfl
  have unique (α : End Q J n₀ → F2) : (Consistent α ∧ ∀ c, N.Content key x α c) ↔ α = truth ∧ f key x = 1 := by
    constructor
    · rintro ⟨consistent, content⟩
      obtain ⟨wires, one⟩ := (verifies fun w => α (tail (N.arc w))).1 fun c => by
        simpa only [consistent _, ite_self] using (content c).1
      have tails (a) : α (tail a) = truth (tail a) := by
        by_cases used : ∃ w, N.arc w = a
        · obtain ⟨w, rfl⟩ := used
          rw [at_tail, N.distinct.extend_apply, ← wires]
        · rw [at_tail, extend_apply' _ _ _ used]
          exact (content a.1).2 a rfl used
      refine ⟨funext fun ⟨c, (c', k), b⟩ => ?_, one⟩
      cases b
      · exact (consistent (c', c, k)).trans (tails _)
      · exact tails (c, c', k)
    · rintro ⟨rfl, one⟩
      have consistent : Consistent truth := fun _ => rfl
      refine ⟨consistent, fun c => ⟨?_, fun a _ unused => (at_tail a).trans (extend_apply' _ _ _ unused)⟩⟩
      simpa only [consistent _, ite_self, at_tail, N.distinct.extend_apply] using (verifies value).2 ⟨rfl, one⟩ c
  have term (α : End Q J n₀ → F2) : ((if Consistent α then 1 else 0) * if ∀ c, N.Content key x α c then 1 else 0) =
      if α = truth then f key x else 0 := by
    rw [boole_mul, ← ite_and]
    simp only [unique]
    rcases Pke.F2.eq_zero_or_one (f key x) with h | h <;> simp [h]
  simp only [term, sum_ite_eq', mem_univ, ite_true]

theorem isSumOfProducts [Nonempty (Idx X)] {w : ℕ} (pos : 0 < Q) (hops : 0 < w)
    (narrow : ∀ q g, Nat.card {b // N.input b q = g} ≤ z) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 ^ logProducts (arcs Q J n₀) Q (2 ^ J) w ∧ IsSumOfProducts f m (2 ^ J) z := by
  obtain ⟨I, _, cut, F, few, identity⟩ := wires_are_short_sum Q J n₀ pos hops
  refine ⟨_, few, ?_⟩
  rw [← show Fintype.card (Str J) = 2 ^ J by simp]
  -- A factor sums over the bits at the ends in one subcube.
  let Fine key (i : I) (g : Str J) x (β : {e : End Q J n₀ // e.1 (cut i) = g} → F2) : Prop :=
    ∀ c : Site Q J, c (cut i) = g → N.Content key x (fun e => if h : e.1 (cut i) = g then β ⟨e, h⟩ else 0) c
  refine .of_local (fun i g b => N.input b (cut i) = g) (fun _ _ => narrow _ _)
    (fun key i g x => ∑ β, F i g β * if Fine key i g x β then 1 else 0) (fun key i g x x' same => ?_) fun key x => ?_
  · have agree (β : {e : End Q J n₀ // e.1 (cut i) = g} → F2) : Fine key i g x β ↔ Fine key i g x' β :=
      ⟨fun h c hc => (h c hc).congr (fun b hb => same b (hb ▸ hc)) fun _ _ => rfl,
        fun h c hc => (h c hc).congr (fun b hb => (same b (hb ▸ hc)).symm) fun _ _ => rfl⟩
    simp only [agree]
  · simp only [N.sum_consistent key x, identity, sum_mul]
    refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
    have split (α : End Q J n₀ → F2) : (∀ c, N.Content key x α c) ↔ ∀ g, Fine key i g x fun e => α e.1 :=
      ⟨fun h g c hc => (h c).congr (fun _ _ => rfl) fun e he => by rw [dite_eq_left (he ▸ hc)],
        fun h c => (h _ c rfl).congr (fun _ _ => rfl) fun e he => by rw [dite_eq_left (he ▸ rfl)]⟩
    convert sum_prod_sides (fun e : End Q J n₀ => e.1 (cut i)) fun g β => F i g β * if Fine key i g x β then 1 else 0
      using 1
    · refine sum_congr (by ext; simp) fun α _ => ?_
      rw [prod_mul_distrib, Fintype.prod_boole]
      exact congrArg _ (if_congr (split α) rfl rfl)
    · exact prod_congr rfl fun g _ => sum_congr (by ext; simp) fun _ _ => rfl

end Network

end ManyRounds
