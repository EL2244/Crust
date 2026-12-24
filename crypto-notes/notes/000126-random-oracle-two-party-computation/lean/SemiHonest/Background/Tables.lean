import Shared.Probability.Basic
import Shared.Cryptography.Ideal.Basic

/-!
# Partial knowledge of a random oracle

A *table* records the oracle's answers at some points. Given a table, the rest of the oracle is still uniform. The same holds
given the answers that an adaptive computation has seen (`Table.ex_resample`). Two computations whose queries meet only
inside the table might as well have had independent oracles (`Table.ex_eq_ex_ex`); this is the product formula (A.1) of the
paper, and its Lemma 9.7.
-/

noncomputable section
namespace SemiHonest
open Classical Finset

variable {Z V α β : Type}

/-! ## Local functions -/

/-- `φ H` is determined by the answers of `H` at the points of `D H`. The set of queries of an algorithm satisfies
`Local D D`. -/
def Local (D : (Z → V) → Finset Z) (φ : (Z → V) → α) : Prop := ∀ H H', (∀ z ∈ D H, H' z = H z) → φ H' = φ H

namespace Local
variable {D D' : (Z → V) → Finset Z} {φ : (Z → V) → α} {ψ : (Z → V) → β}

theorem const (a : α) : Local D fun _ => a := fun _ _ _ => rfl

theorem map (h : Local D φ) (f : α → β) : Local D fun H => f (φ H) := fun H H' e => congrArg f (h H H' e)

theorem map₂ {γ : Type} (h : Local D φ) (h' : Local D ψ) (f : α → β → γ) : Local D fun H => f (φ H) (ψ H) :=
  fun H H' e => by simp only [h H H' e, h' H H' e]

theorem mono (h : Local D φ) (sub : ∀ H, D H ⊆ D' H) : Local D' φ := fun H H' e => h H H' fun z hz => e z (sub H hz)

end Local

/-! ## Tables -/

/-- The answers of an oracle at some of its points. -/
abbrev Table (Z V : Type) := Z → Option V

namespace Table

def empty : Table Z V := fun _ => none

/-- The answers of `H` on `D`. -/
def of (H : Z → V) (D : Finset Z) : Table Z V := fun z => if z ∈ D then some (H z) else none

/-- Record the answer `v` at `z`. -/
def set (σ : Table Z V) (z : Z) (v : V) : Table Z V := Function.update σ z (some v)

def Agrees (σ : Table Z V) (H : Z → V) : Prop := ∀ z v, σ z = some v → H z = v

theorem agrees_of {H H' : Z → V} {D : Finset Z} : (of H D).Agrees H' ↔ ∀ z ∈ D, H' z = H z :=
  ⟨fun h z hz => h z _ (ite_eq_left hz), by simp only [Agrees, of]; grind⟩

theorem agrees_set {σ : Table Z V} {z : Z} (new : σ z = none) {v : V} {H : Z → V} :
    (σ.set z v).Agrees H ↔ σ.Agrees H ∧ H z = v := by
  simp only [Agrees, set, Function.update_apply]
  exact ⟨fun h => ⟨fun z' v' e => h z' v' (by grind), h z v (by simp)⟩, by grind⟩

variable [Fintype Z]

/-- The points that the table records. -/
def dom (σ : Table Z V) : Finset Z := univ.filter (σ · ≠ none)

theorem mem_dom {σ : Table Z V} {z : Z} : z ∈ σ.dom ↔ σ z ≠ none := by simp [dom]

theorem notMem_dom {σ : Table Z V} {z : Z} : z ∉ σ.dom ↔ σ z = none := by simp [dom]

@[simp] theorem dom_empty : (empty : Table Z V).dom = ∅ := by ext; simp [mem_dom, empty]

@[simp] theorem dom_of (H : Z → V) (D : Finset Z) : (of H D).dom = D := by ext; simp [mem_dom, of]

@[simp] theorem dom_set (σ : Table Z V) (z : Z) (v : V) : (σ.set z v).dom = insert z σ.dom := by
  ext z'; by_cases h : z' = z <;> simp [mem_dom, set, h]

variable [Finite V] [Nonempty V]

/-- The answer at `z`, as it appears to someone who knows the table. -/
def answer (σ : Table Z V) (z : Z) : Law V := (σ z).elim (unif V) .pure

/-- An oracle that is uniform among those that agree with the table. -/
def law (σ : Table Z V) : Law (Z → V) := .pi σ.answer

@[simp] theorem law_empty : (empty : Table Z V).law = unif (Z → V) := (unif_fun Z V).symm

theorem mem_support_law {σ : Table Z V} {H : Z → V} : H ∈ σ.law.support ↔ σ.Agrees H := by
  rw [law, Law.mem_support_pi]
  refine forall_congr' fun z => ?_
  cases h : σ z <;> simp [answer, h]

/-- **Lazy sampling.** The answer at a new point can be drawn first, and the rest of the oracle afterwards. -/
theorem law_eq_bind {σ : Table Z V} {z : Z} (new : σ z = none) : σ.law = (unif V).bind fun v => (σ.set z v).law := by
  have (v : V) : (σ.set z v).answer = Function.update σ.answer z (.pure v) := by
    funext z'; by_cases h : z' = z <;> simp [answer, set, h]
  simp only [law, this, Law.pi_update]
  ext φ
  rw [Law.ex_pi_update _ z, Law.ex_comm]
  simp [answer, new]

theorem ex_law_set {σ : Table Z V} {z : Z} (new : σ z = none) (φ : V → (Z → V) → ℝ) :
    (σ.law.ex fun H => φ (H z) H) = (unif V).ex fun v => (σ.set z v).law.ex (φ v) := by
  rw [law_eq_bind new]
  exact Law.ex_congr _ fun v => Law.ex_congr_support _ fun H hH => by
    rw [((agrees_set new).1 (mem_support_law.1 hH)).2]

/-- Two independent oracles can exchange their answers outside the queries of a computation on the first. -/
theorem ex_exchange (σ : Table Z V) {D : (Z → V) → Finset Z} (hD : Local D D) (φ : (Z → V) → (Z → V) → ℝ) :
    (σ.law.ex fun H => σ.law.ex fun G => φ ((D H).piecewise H G) ((D H).piecewise G H)) =
      σ.law.ex fun H => σ.law.ex (φ H) := by
  have := Fintype.ofFinite V
  let e (w : (Z → V) × (Z → V)) := ((D w.1).piecewise w.1 w.2, (D w.1).piecewise w.2 w.1)
  have twice : Function.Involutive e := fun w => by
    have : D ((D w.1).piecewise w.1 w.2) = D w.1 := hD _ _ fun z hz => ite_eq_left hz
    ext z <;> by_cases h : z ∈ D w.1 <;> simp [e, this, h]
  have mass (w) : (σ.law.prod σ.law).mass (e w) = (σ.law.prod σ.law).mass w := by
    simp only [Law.mass_prod, law, Law.mass_pi, ← prod_mul_distrib]
    exact prod_congr rfl fun z _ => by by_cases h : z ∈ D w.1 <;> simp [e, h, mul_comm]
  exact (congrArg (Law.ex · fun w => φ w.1 w.2) (Law.eq_map_of_mass_equiv twice.toPerm mass)).symm

/-- The oracle can be drawn afresh outside the queries of a computation. -/
theorem ex_resample (σ : Table Z V) {D : (Z → V) → Finset Z} (hD : Local D D) (φ : (Z → V) → ℝ) :
    (σ.law.ex fun H => σ.law.ex fun G => φ ((D H).piecewise H G)) = σ.law.ex φ := by
  simpa using σ.ex_exchange hD fun H _ => φ H

/-- **The product formula.** On the event that two computations have no query in common outside the table, it makes no
difference whether they use one oracle or two independent ones. -/
theorem ex_eq_ex_ex (σ : Table Z V) {D E : (Z → V) → Finset Z} (hD : Local D D) (hE : Local E E)
    {u : (Z → V) → α} {v : (Z → V) → β} (hu : Local D u) (hv : Local E v) (φ : α → β → ℝ) :
    (σ.law.ex fun H => if D H ∩ E H ⊆ σ.dom then φ (u H) (v H) else 0) =
      σ.law.ex fun H => σ.law.ex fun G => if D H ∩ E G ⊆ σ.dom then φ (u H) (v G) else 0 := by
  rw [← σ.ex_resample hD]
  refine Law.ex_congr_support _ fun H hH => Law.ex_congr_support _ fun G hG => ?_
  have first : ∀ z ∈ D H, (D H).piecewise H G z = H z := fun z hz => ite_eq_left hz
  have second {F : Finset Z} (h : D H ∩ F ⊆ σ.dom) : ∀ z ∈ F, (D H).piecewise H G z = G z := fun z hz => by
    by_cases hD : z ∈ D H
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (mem_dom.1 (h (mem_inter.2 ⟨hD, hz⟩)))
      rw [first z hD, mem_support_law.1 hH z c hc, mem_support_law.1 hG z c hc]
    · exact ite_eq_right hD
  rw [hD _ _ first, hu _ _ first]
  by_cases h : D H ∩ E G ⊆ σ.dom
  · rw [hE _ _ (second h), hv _ _ (second h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rwa [hE _ G fun z hz => (second h' z hz).symm])]

end Table
end SemiHonest
