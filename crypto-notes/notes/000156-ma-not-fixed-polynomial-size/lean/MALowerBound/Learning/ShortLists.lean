import MALowerBound.Census
import MALowerBound.Descriptions
import MALowerBound.Learning.Parameters
import MALowerBound.Prediction
import Shared.Algebra.Codes.SmallBias

/-!
# The algorithm that predicts one value (Corollary 7.3)

We apply the prediction lemma to the values of a function at `T = 2 S + 1` points. The candidates are the descriptions
of length `S`, and a spare value is stretched into an equation by the powering construction. Each list is compiled with
one query to NP for each element of the field.
-/

noncomputable section

namespace MALowerBound

open Complexity Finset Prediction

variable {𝔽 : BinaryFields} {A O : Lang}

/-! ## The powering construction -/

/-- The `h + 1` bits of `σ` from the position `start` on, as an element of a smaller field. -/
def part {κ : ℕ} (h start : ℕ) (σ : 𝔽 κ) : 𝔽 h :=
  𝔽.bits.symm fun i => if inside : start + i < κ + 1 then 𝔽.bits σ ⟨start + i, inside⟩ else false

/-- Split `σ` into two halves `a` and `b`. The bit number `t` of the result is the first bit of `a ^ t * b`. -/
def stretch {κ : ℕ} (h S : ℕ) (σ : 𝔽 κ) (t : Fin S) : ZMod 2 :=
  if 𝔽.bits (part h 0 σ ^ t.val * part h (h + 1) σ) ⟨0, h.succ_pos⟩ then 1 else 0

theorem bijective_halves (h : ℕ) : Function.Bijective fun σ : 𝔽 (2 * h + 1) => (part h 0 σ, part h (h + 1) σ) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun σ σ' eq => 𝔽.bits.injective (funext fun i => ?_), ?_⟩
  · have agree (start : ℕ) (same : part h start σ = part h start σ') (le : start ≤ i) (lt : i - start < h + 1) :
        𝔽.bits σ i = 𝔽.bits σ' i := by
      simpa only [Nat.add_sub_cancel' le, dite_eq_left i.2] using congrFun (𝔽.bits.symm.injective same) ⟨i - start, lt⟩
    rcases lt_or_ge i.val (h + 1) with low | high
    exacts [agree 0 (Prod.mk.inj eq).1 (Nat.zero_le _) low, agree _ (Prod.mk.inj eq).2 high (by omega)]
  · simp only [Fintype.card_prod, BinaryFields.card_eq]
    ring

/-- **Fact 6.2.** On a field of `q` elements, the powering construction has bias at most `S / √q`. -/
theorem smallBias_stretch {κ h : ℕ} (S : ℕ) (even : κ = 2 * h + 1) :
    (law (stretch h S : 𝔽 κ → _)).SmallBias (S / 2 ^ (h + 1)) := by
  subst even
  let _ := ZMod.algebra (𝔽 h) 2
  let first : 𝔽 h →ₗ[ZMod 2] ZMod 2 := AddMonoidHom.toZModLinearMap 2 <| .mk' (fun a => if 𝔽.bits a 0 then 1 else 0)
    fun a b => by rw [𝔽.bits_add]; cases 𝔽.bits a 0 <;> cases 𝔽.bits b 0 <;> decide
  have nonzero : first ≠ 0 := fun zero => by simpa [first] using LinearMap.congr_fun zero (𝔽.bits.symm fun _ => true)
  rw [show law (stretch h S) = _ from law_comp (law_bijective (bijective_halves h)) (SmallBias.powering first S)]
  refine fun y hy => (SmallBias.smallBias_powering nonzero S y hy).trans ?_
  rw [BinaryFields.card_eq]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ## The lists -/

variable (𝔽) in
/-- The points at which the learner evaluates polynomials. -/
abbrev Point (π : Parameters) : Type := Fin π.M → 𝔽 π.κ

variable {π : Parameters}

/-- The values of the candidate `τ` at the first `S + 1` points of the batch `x`. -/
def candidateValues (A : Lang) (π : Parameters) (x : Place π.S → Point 𝔽 π) (τ : Fin π.S → ZMod 2)
    (i : Fin (π.S + 1)) : 𝔽 π.κ :=
  described A (List.ofFn fun t => decide (τ t = 1)) (x (.inl i))

/-- The list `P_j` or `Q_j` of the prediction lemma for the place `s`. -/
def fullList (A : Lang) (π : Parameters) (x : Place π.S → Point 𝔽 π) (a : Place π.S → 𝔽 π.κ) (s : Place π.S) :
    Finset (𝔽 π.κ) :=
  list (stretch π.h π.S) (candidateValues A π x) a s

/-- A list is given up if it has more than `T √q` entries. -/
def ifShort (π : Parameters) (L : Finset (𝔽 π.κ)) : Finset (𝔽 π.κ) := if #L ≤ π.T * (2 ^ π.h * 2) then L else ∅

/-- The algorithm List. Given a batch of points `x` and the values `a` there, it lists candidates for the value in the
place `s`. -/
def shortList (A : Lang) (π : Parameters) (x : Place π.S → Point 𝔽 π) (a : Place π.S → 𝔽 π.κ) (s : Place π.S) :
    Finset (𝔽 π.κ) :=
  ifShort π (fullList A π x a s)

theorem card_shortList_le (x : Place π.S → Point 𝔽 π) (a : Place π.S → 𝔽 π.κ) (s : Place π.S) :
    #(shortList A π x a s) ≤ π.T * 2 ^ (π.h + 1) := by
  rw [shortList, ifShort]
  split_ifs with short
  exacts [short, Nat.zero_le _]

/-- The algorithm does not look at the value that it predicts. -/
theorem shortList_congr (x : Place π.S → Point 𝔽 π) {a a' : Place π.S → 𝔽 π.κ} {s : Place π.S}
    (h : ∀ s' ≠ s, a s' = a' s') : shortList A π x a s = shortList A π x a' s := congrArg _ (list_congr h)

/-- **Corollary 7.3(b).** If `f` has a description of length `S`, then in every batch one of its values is predicted. -/
theorem exists_mem_shortList {f : Point 𝔽 π → 𝔽 π.κ} (hf : HasDescription A π.S f) (x : Place π.S → Point 𝔽 π) :
    ∃ s, f (x s) ∈ shortList A π x (fun s => f (x s)) s := by
  obtain ⟨τ, length, rfl⟩ := hf
  have bits : (List.ofFn fun t : Fin π.S => decide ((if τ[t.val] then 1 else 0 : ZMod 2) = 1)) = τ :=
    List.ext_getElem (by simp [length]) (by simp)
  have keep {σ} {L : Finset (𝔽 π.κ)} (mem : σ ∈ L) (short : #L ≤ (π.S + 1) * 2 ^ (π.h + 1)) : σ ∈ ifShort π L := by
    rwa [ifShort, ← pow_succ, ite_eq_left (short.trans (Nat.mul_le_mul_right _ (by unfold Parameters.T; omega)))]
  rcases prediction_lemma (G := stretch π.h π.S) (Γ := candidateValues A π x) (a := fun s => described A τ (x s))
    (smallBias_stretch (h := π.h) π.S (by rw [Parameters.κ])) (by positivity)
    ⟨_, fun i => congrArg (described A · _) bits⟩ (Nat.two_pow_pos (π.h + 1)) with ⟨j, mem, short⟩ | ⟨j, mem, short⟩
  · exact ⟨.inl j, keep mem (short.trans (Nat.le_mul_of_pos_left _ π.S.succ_pos))⟩
  · refine ⟨.inr j, keep mem (Nat.cast_le.1 (short.trans_eq ?_))⟩
    rw [BinaryFields.card_eq, π.card_eq_sq]
    push_cast
    field_simp

/-! ## The queries -/

variable {α : Type} {e : α → Tree} {π : α → Parameters} {x : ∀ a, Place (π a).S → Point 𝔽 (π a)}
  {v : ∀ a, Place (π a).S → 𝔽 (π a).κ}

@[ptime] theorem ptime_form {j : ∀ a, Fin (π a).S} {σ : ∀ a, 𝔽 (π a).κ} {τ : ∀ a, Fin (π a).S → ZMod 2}
    (hπ : PTime e π) (hj : PTime e j) (hσ : PTime e σ) (hτ : PTime e τ) :
    PTime e fun a => form (stretch (π a).h (π a).S) (j a) (σ a) (τ a) := by
  unfold form stretch part
  ptime

/-- Whether some candidate passes an easy test is a question in NP. -/
theorem exists_candidate_in_NP (hA : A ∈ PWith {O}) (hπ : PTime e π) (hx : PTime e x) (hv : PTime e v) {j : α → ℕ}
    (hj : PTime e j) (test : ∀ a, (Fin (π a).S → ZMod 2) → (Fin ((π a).S + 1) → 𝔽 (π a).κ) → Prop)
    (easy : PDec (ext (ext e fun a => Fin (π a).S → ZMod 2) fun p => Fin ((π p.1).S + 1) → 𝔽 (π p.1).κ)
      fun p => test p.1.1 p.1.2 p.2) :
    PIn e (fun a => ∃ τ, IsCandidate (stretch (π a).h (π a).S) (candidateValues A (π a) (x a)) (v a) (j a) τ ∧
      test a τ (candidateValues A (π a) (x a) τ)) (NPWith O) := by
  have values : PTimeWith O (ext e fun a => Fin (π a).S → ZMod 2) fun p => candidateValues A (π p.1) (x p.1) p.2 :=
    PTimeWith.table (by ptime) (ptimeWith_described hA (by ptime) (by ptime) (by ptime) (by ptime))
  exact PIn.exists_bounded <| values.test
    (fun p u => IsCandidate (stretch (π p.1).h (π p.1).S) (fun _ => u) (v p.1) (j p.1) p.2 ∧ test p.1 p.2 u)
    (.and (by unfold IsCandidate; ptime) easy)

variable {σ : ∀ a, 𝔽 (π a).κ}

/-- A witness shows that a symbol is on the list for a matched value. -/
theorem listed_in_NP (hA : A ∈ PWith {O}) (hπ : PTime e π) (hx : PTime e x) (hv : PTime e v) (hσ : PTime e σ)
    {j : ∀ a, Fin ((π a).S + 1)} (hj : PTime e j) :
    PIn e (fun a => σ a ∈ fullList A (π a) (x a) (v a) (.inl (j a))) (NPWith O) := by
  simp only [fullList, mem_list, IsListed]
  exact exists_candidate_in_NP hA hπ hx hv hj.finVal (fun a _ u => u (j a) = σ a) (by ptime)

/-- A witness shows that a symbol is not on the list for a spare value. -/
theorem unlisted_in_NP (hA : A ∈ PWith {O}) (hπ : PTime e π) (hx : PTime e x) (hv : PTime e v) (hσ : PTime e σ)
    {j : ∀ a, Fin (π a).S} (hj : PTime e j) :
    PIn e (fun a => σ a ∉ fullList A (π a) (x a) (v a) (.inr (j a))) (NPWith O) := by
  simp only [fullList, mem_list, IsListed, not_not]
  exact exists_candidate_in_NP (j := fun a => j a + 1) hA hπ hx hv (by ptime)
    (fun a τ _ => form (stretch (π a).h (π a).S) (j a) (σ a) τ = 0) (by ptime)

/-- A set is compiled by asking about each element of the field. -/
theorem byCensus_of_mem {L : ∀ a, Finset (𝔽 (π a).κ)} (hπ : PTime e π)
    (mem : ByCensus O (ext e fun a => 𝔽 (π a).κ) fun p => decide (p.2 ∈ L p.1)) : ByCensus O e L :=
  (ByCensus.filter (r := fun a σ => σ ∈ L a) (s := fun _ => univ) (by ptime) mem).congr fun _ => by ext; simp

/-- **Corollary 7.3(a).** The list is computed in polynomial time with nonadaptive queries to NP. -/
theorem byCensus_shortList (hA : A ∈ PWith {O}) (hπ : PTime e π) (hx : PTime e x) (hv : PTime e v)
    {s : ∀ a, Place (π a).S} (hs : PTime e s) : ByCensus O e fun a => shortList A (π a) (x a) (v a) (s a) := by
  have matched : ByCensus O e fun a j => fullList A (π a) (x a) (v a) (.inl j) :=
    .table (by ptime) <| byCensus_of_mem hπ.weaken <| .ask <|
      listed_in_NP hA hπ.weaken.weaken hx.weaken.weaken hv.weaken.weaken .var PTime.var.weaken
  have spare : ByCensus O e fun a j => fullList A (π a) (x a) (v a) (.inr j) :=
    .table (by ptime) <| byCensus_of_mem hπ.weaken <| .ask_not <|
      unlisted_in_NP hA hπ.weaken.weaken hx.weaken.weaken hv.weaken.weaken .var PTime.var.weaken
  refine ((matched.pair spare).apply (fun a L => ifShort (π a) ((s a).elim L.1 L.2)) (by unfold ifShort; ptime)).congr
    fun a => ?_
  cases s a <;> rfl

end MALowerBound
