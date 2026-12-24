import PathHiding.Encoding.Contexts

/-!
# What is locked under an unused label stays hidden (Lemmas 11.5 and 11.7)

The reader has labels only for the bits that a slot actually holds. But the key to the other labels is in the parent's
program, and so on up to the root. So we first erase the unused labels of one address from all the ancestors, one at a
time from the top. This makes the loss linear in the depth.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

namespace Setting
variable (A : Setting) {j k : ℕ}

/-- Erases the messages under the unused labels at `g`, when the random half of the slot there is `r`. -/
def eraseUnused (g : A.Address) (r : GarbledGate A.N) (M : A.Address → A.Messages) : A.Address → A.Messages :=
  fun g' ξ v => if g' = g ∧ ¬v = bit ξ ((wiringWord A.nodeObfuscator (right g), r) : A.Slot) then 0 else M g' ξ v

/-- A simulated parent that omits the unused labels at `g`. -/
def ascendErased (g : A.Address) (i : ℕ) (x : A.Frontier) : Law A.Frontier :=
  (unif A.SimulationCoins).bind fun c =>
    A.innerNode (A.eraseUnused g (x.2.2 g) (A.simulatedMessages i c (A.labelsOf x.1))) (A.simulatedSlots i c x.2.1 x.2.2)

/-- The paper's `Ψ`, in which all ancestors omit them. -/
def erasedContext (g : A.Address) (i : ℕ) (x : A.Frontier) : Law A.View := (countdown (A.ascendErased g) i x).map A.publish

theorem feasible_erasedContext : ∃ e, ∀ (A : Setting) g, ∀ i ≤ A.d, Feasible A.budget e (A.erasedContext g i) :=
  ⟨_, fun A g => feasible_publish.choose_spec A (up := A.ascendErased g) fun i => .fix fun c =>
    (feasible_innerNode.choose_spec A (fun p : A.LabelKey × GarbledGate A.N =>
      A.eraseUnused g p.2 (A.simulatedMessages i c (A.labelsOf p.1))) (by small) (by small)).comp
        (fun x : A.Frontier => ((x.1, x.2.2 g), A.simulatedSlots i c x.2.1 x.2.2)) (by small)⟩

/-- It does not depend on the unused labels at `g`. -/
theorem erasedContext_congr {g : A.Address} {key key' : A.LabelKey} {e : A.Slots}
    (same : ∀ g' ξ v, ¬(g' = g ∧ ¬v = bit ξ (A.slot e g)) → A.labelsOf key g' ξ v = A.labelsOf key' g' ξ v) (i : ℕ)
    (Θ : Str A.O.length) : A.erasedContext g i (key, Θ, e) = A.erasedContext g i (key', Θ, e) := by
  cases i with
  | zero =>
    have known : A.knownLabels e (A.labelsOf key) = A.knownLabels e (A.labelsOf key') :=
      funext fun g' => funext fun ξ => same g' ξ _ fun ⟨eq, ne⟩ => ne (eq ▸ rfl)
    simp only [erasedContext, countdown, Law.map_pure, publish, known]
  | succ i =>
    have messages (c : A.SimulationCoins) : A.eraseUnused g (e g) (A.simulatedMessages i c (A.labelsOf key)) =
        A.eraseUnused g (e g) (A.simulatedMessages i c (A.labelsOf key')) := by
      funext g' ξ v
      refine ite_congr rfl (fun _ => rfl) fun used => funext fun b => Prod.ext ?_ rfl
      simp only [simulatedMessages, pathMessages, Plan.messages]
      split_ifs
      exacts [same g' ξ v used, rfl]
    simp only [erasedContext, countdown, ascendErased, messages]

/-- What the labels at one address leave in the view: the used labels, and the locked messages. -/
def traces (slot : A.Slot) (M : A.Messages) (labels : A.Labels) (ξ : A.Cell) (v : F2) : Str A.N × A.Payload :=
  (if v = bit ξ slot then labels ξ v else 0, M ξ v + expand A.G A.Payload (labels ξ v))

@[small_rule] theorem small_traces : ∃ k, ∀ (A : Setting) slot M, Small A.size k (A.traces slot M) := by small

/-- A label that occurs nowhere else hides its message. -/
theorem locked_alike : ∃ e, ∀ (A : Setting) (m : A.Payload),
    (law fun label => ((0 : Str A.N), m + expand A.G A.Payload label)) ∼[A.budget, e] law fun u : A.Payload => (0, u) :=
  ⟨_, fun A m => ((expand_alike.choose_spec A.secureGenerator A.Payload (by small)).map (fun u => ((0 : Str A.N), m + u))
    (by small)).congr (law_map ..).symm (law_comp (law_add_left m) fun u => ((0 : Str A.N), u)).symm⟩

theorem law_traces (slot : A.Slot) (M : A.Messages) : law (A.traces slot M) = Law.pi fun ξ => Law.pi fun v =>
    law fun label : Str A.N => (if v = bit ξ slot then label else 0, M ξ v + expand A.G A.Payload label) := by
  simp only [← law_pi_eq_pi]
  rfl

/-- For uniform labels, the traces hide the messages under the unused ones. -/
theorem traces_alike : ∃ e, ∀ (A : Setting) (slot : A.Slot) (M M' : A.Messages), (∀ ξ, M ξ (bit ξ slot) = M' ξ (bit ξ slot)) →
    law (A.traces slot M) ∼[A.budget, e] law (A.traces slot M') :=
  ⟨_, fun A slot M M' same => .congr (left := A.law_traces slot M) (right := A.law_traces slot M') <|
    .pi (by small) fun ξ => .pi (by small) fun v =>
      .by_cases (v = bit ξ slot) (fun used => .of_eq (by rw [used, same])) fun unused =>
        ((locked_alike.choose_spec A (M ξ v)).trans (locked_alike.choose_spec A (M' ξ v)).symm).congr
          (law_congr fun _ => by rw [ite_eq_right unused]) (law_congr fun _ => by rw [ite_eq_right unused])⟩

/-- The view, computed from the label key punctured at `g` and from the traces of the labels at `g`. -/
def fromTraces (g : A.Address) (i : ℕ) (M : A.Address → A.Messages) (e : A.Slots)
    (p : (Fin (A.layerBits + A.gateBits) → Str A.N) × (A.Cell → F2 → Str A.N × A.Payload)) : Law A.View :=
  (A.obfuscation fun g' => if g' = g then (0, fun ξ v => (p.2 ξ v).2) else A.lock (A.labelsOf (dummy g p.1 0) g') (M g')).bind
    fun Θ => A.erasedContext g i (dummy g p.1 fun ξ v => (p.2 ξ v).1, Θ, e)

theorem feasible_fromTraces : ∃ e, ∀ (A : Setting) g, ∀ i ≤ A.d, ∀ M slots, Small A.size j M →
    Feasible A.budget e (A.fromTraces g i M slots) :=
  ⟨_, fun A g i le M slots _ => (A.feasible_obfuscation _ (by small) (by small)).bind
    ((feasible_erasedContext.choose_spec A g i le).comp _ (by small))⟩

theorem eq_fromTraces {g : A.Address} {M M' : A.Address → A.Messages} (same : ∀ g' ≠ g, M' g' = M g') (i : ℕ) (e : A.Slots) :
    (A.innerNode M' e).bind (A.erasedContext g i) = (law fun key =>
      ((keyTree A.G A.Labels).coPath key g, A.traces (A.slot e g) (M' g) (A.labels key g))).bind (A.fromTraces g i M e) := by
  simp only [innerNode, law_bind, Law.bind_bind, Law.map_bind, fromTraces]
  refine congrArg _ (funext fun key => congrArg₂ Law.bind (congrArg _ (funext fun g' => ?_))
    (funext (A.erasedContext_congr (fun g' ξ v used => ?_) i)))
  · by_cases here : g' = g
    · rw [ite_eq_left here, here]
      rfl
    · rw [ite_eq_right here, labelsOf_dummy, ite_eq_right here, same g' here]
  · rw [labelsOf_whole, labelsOf_dummy]
    by_cases here : g' = g
    · rw [ite_eq_left here, here]
      exact (ite_eq_left (not_not.1 fun ne => used ⟨here, ne⟩)).symm
    · rw [ite_eq_right here]

/-- **Lemma 11.5.** If the ancestors omit the unused labels at `g`, then the node may omit what those labels lock. -/
theorem erase_below_erased : ∃ e, ∀ (A : Setting) g, ∀ i ≤ A.d, ∀ M slots, Small A.size j M →
    (A.innerNode M slots).bind (A.erasedContext g i) ∼[A.budget, e]
      (A.innerNode (A.eraseUnused g (slots g) M) slots).bind (A.erasedContext g i) :=
  ⟨_, fun A g i le M e program =>
    ((exchange_at_puncture.choose_spec A.secureGenerator g _ _
      (traces_alike.choose_spec A (A.slot e g) (M g) (A.eraseUnused g (e g) M g) fun _ => (ite_eq_right fun h => h.2 rfl).symm)
      (by small) (by small) (by small) (by small)).bind
        (feasible_fromTraces.choose_spec A g i le M e program)).congr (A.eq_fromTraces (fun _ _ => rfl) i e)
      (A.eq_fromTraces (fun _ ne => funext fun _ => funext fun _ => ite_eq_right fun h => ne h.1) i e)⟩

/-- **Lemma 11.7.** The ancestors of a node may omit the unused labels at any one address of the node's layer. -/
theorem context_alike_erased : ∃ e, ∀ (A : Setting), ∀ i ≤ A.d, ∀ g : A.Address, left g = bin _ i → ∀ x,
    A.context i x ∼[A.budget, e] A.erasedContext g i x :=
  ⟨_, fun A i le g layer => Alike.countdown (n := i) (by small) fun i' above x => .fix (ρ := unif A.SimulationCoins) fun c =>
    have untouched : A.simulatedSlots i' c x.2.1 x.2.2 g = x.2.2 g := ite_eq_right fun eq => A.layer_ne above le (eq.symm.trans layer)
    (erase_below_erased.choose_spec A g i' (above.le.trans le) (A.simulatedMessages i' c (A.labelsOf x.1))
      (A.simulatedSlots i' c x.2.1 x.2.2) (by small)).congr rfl (by rw [untouched])⟩

/-- At one address of its own layer, a node may change the messages under the unused labels in any way. -/
theorem unused_messages_hidden : ∃ e, ∀ (A : Setting), ∀ i ≤ A.d, ∀ g : A.Address, left g = bin _ i → ∀ M M' slots,
    Small A.size j M → Small A.size k M' → A.eraseUnused g (slots g) M = A.eraseUnused g (slots g) M' →
      A.view i M slots ∼[A.budget, e] A.view i M' slots :=
  ⟨_, fun A i le g layer M M' e program program' same =>
    calc A.view i M e
      _ ∼[A.budget, _] (A.innerNode M e).bind (A.erasedContext g i) := .fix (context_alike_erased.choose_spec A i le g layer)
      _ ∼[A.budget, _] (A.innerNode (A.eraseUnused g (e g) M) e).bind (A.erasedContext g i) :=
        erase_below_erased.choose_spec A g i le M e program
      _ ∼[A.budget, _] (A.innerNode M' e).bind (A.erasedContext g i) :=
        (erase_below_erased.choose_spec A g i le M' e program').symm.congr (by rw [same]) rfl
      _ ∼[A.budget, _] A.view i M' e := .symm (.fix (context_alike_erased.choose_spec A i le g layer))⟩

end Setting
end PathHiding
