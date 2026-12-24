import Shared.Complexity.Computability.PartrecTrees

/-!
# Turing machines compute exactly the functions that are computable in Mathlib's sense

Mathlib defines computability by partial recursive functions on the numbers of the elements (`Primcodable`), and a Turing
machine is given their codes (`Coded`). The two notions agree as soon as the code of an element can be computed from its
number, which is the class `ComputablyCoded`. So a theorem can be stated with Mathlib's `Computable`, `ComputablePred`,
`REPred` and `≤₀`, and proved with the tactic `computable`.

This file has the instances for numbers, finite types, pairs, sums, options, lists, tuples and matrices. PartrecTypes has
those for ℚ, finite sets and square matrices of any size, treats inputs that have no numbering, and ends with examples.
-/

noncomputable section

namespace Complexity

/-- The code of an element can be computed from its number. The number is then found from the code by search. -/
class ComputablyCoded (α : Type) [Coded α] [Primcodable α] : Prop where
  computable_enc : Computable (enc : α → Tree)

open ComputablyCoded

variable {α β γ : Type} [Coded α] [Primcodable α] [ComputablyCoded α] [Coded β] [Primcodable β] [ComputablyCoded β]
  [Coded γ] [Primcodable γ] {f : α → β} {p : α → Prop} {q : β → Prop}

instance (priority := low) [Finite γ] : ComputablyCoded γ := ⟨(Primrec.dom_finite _).to_comp⟩

/-! ## Functions, decidable sets and reductions -/

theorem computableFrom_iff_ctime {ι : Type*} {x : ι → α} {y : ι → β} :
    ComputableFrom x y ↔ CTime (fun i => enc (x i)) y :=
  ⟨fun h => ctree_iff_computableFrom.2
      (((computable_enc.computableFrom_of_injective enc_injective x).trans h).trans (computable_enc.computableFrom y)),
    fun h => ((computable_enc.computableFrom x).trans (ctree_iff_computableFrom.1 h)).trans
      (computable_enc.computableFrom_of_injective enc_injective y)⟩

theorem computable_iff_turingComputable : Computable f ↔ TuringComputable f :=
  computableFrom_id.symm.trans (computableFrom_iff_ctime.trans computable_iff_ctime.symm)

protected theorem TuringComputable.computable (h : TuringComputable f) : Computable f := computable_iff_turingComputable.2 h

theorem _root_.Computable.turingComputable (h : Computable f) : TuringComputable f := computable_iff_turingComputable.1 h

theorem computablePred_iff_isDecidable : ComputablePred p ↔ IsDecidable {a | p a} := by
  classical
  exact computablePred_iff_computable_decide.trans computable_iff_turingComputable

/-- A Turing machine that decides a set in a subtype decides it under a promise. -/
theorem computablePredOn_iff_isDecidable {S : Set α} : ComputablePredOn S p ↔ IsDecidable {a : S | p a} :=
  computableFrom_iff_ctime.trans (computable_iff_ctime (α := S)).symm

theorem manyOneReducible_iff_manyOneReduces : p ≤₀ q ↔ {a | p a} ≤ₘ {b | q b} :=
  exists_congr fun _ => and_congr_left' computable_iff_turingComputable

/-! ## Computably coded types -/

namespace ComputablyCoded

/-- A type whose elements have the code and the number of their images under `φ`. This is the instance for a structure
that is coded (by `Coded.comap`) and numbered (by `Primcodable.ofEquiv`) as the tuple of its fields. -/
theorem comap (φ : γ → β) (code : ∀ c, enc c = enc (φ c) := by exact fun _ => rfl)
    (number : ∀ c, Encodable.encode c = Encodable.encode (φ c) := by exact fun _ => rfl) : ComputablyCoded γ :=
  ⟨(computable_enc.comp (Computable.encode_iff.1 (Computable.encode.of_eq number))).of_eq fun c => (code c).symm⟩

/-- It suffices that a Turing machine recovers each element from data that are computable in Mathlib's sense. -/
theorem of_ctime {φ : γ → β} (hφ : Computable φ) (back : CTime (fun c => enc (φ c)) fun c => c) : ComputablyCoded γ :=
  ⟨computableFrom_id.1 (((computable_enc.comp hφ).computableFrom id).trans (ctree_iff_computableFrom.1 back))⟩

theorem of_leftInverse {φ : γ → β} (hφ : Computable φ) (ψ : β → γ) (hψ : TuringComputable ψ) (inv : ∀ c, ψ (φ c) = c) :
    ComputablyCoded γ := of_ctime hφ ((hψ.ctime.along φ .self).congr fun c => (inv c).symm)

instance : ComputablyCoded Tree := ⟨.id⟩

private theorem primrec_enc_nat : Primrec (enc : ℕ → Tree) :=
  (Primrec.nat_rec₁ Tree.nil (Tree.primrec_node.comp (.const .nil) .snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (Tree.node .nil) ih

instance : ComputablyCoded ℕ := ⟨primrec_enc_nat.to_comp⟩

instance : ComputablyCoded ℤ :=
  of_leftInverse Computable.encode (fun n : ℕ => if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ))
    (by computable) fun
    | .ofNat n => by rw [show @Encodable.encode ℤ Primcodable.toEncodable (.ofNat n) = 2 * n from rfl]; simp
    | .negSucc n => by rw [show @Encodable.encode ℤ Primcodable.toEncodable (.negSucc n) = 2 * n + 1 from rfl]; grind

instance : ComputablyCoded (α × β) :=
  ⟨Tree.primrec_node.to_comp.comp (computable_enc.comp .fst) (computable_enc.comp .snd)⟩

instance : ComputablyCoded (Option α) :=
  ⟨(Computable.option_casesOn .id (.const Tree.nil)
    (Tree.primrec_node.to_comp.comp (computable_enc.comp .snd) (.const .nil)).to₂).of_eq (by rintro (_ | _) <;> rfl)⟩

instance : ComputablyCoded (α ⊕ β) :=
  ⟨(Computable.sumCasesOn .id (Tree.primrec_node.to_comp.comp (.const .nil) (computable_enc.comp .snd)).to₂
    (Tree.primrec_node.to_comp.comp (.const (.node .nil .nil)) (computable_enc.comp .snd)).to₂).of_eq
      (by rintro (_ | _) <;> rfl)⟩

instance : ComputablyCoded (List α) := by
  have : ComputablyCoded (List ℕ) := ⟨Primrec.to_comp <| (Primrec.list_foldr .id (.const Tree.nil)
    (Tree.primrec_node.comp (primrec_enc_nat.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂).of_eq fun l => by
      induction l with
      | nil => rfl
      | cons n l ih => exact congrArg (Tree.node (enc n)) ih⟩
  obtain ⟨d, hd, inv⟩ : ∃ d : ℕ → Option α, TuringComputable d ∧ ∀ a, d (Encodable.encode a) = some a :=
    ⟨_, Computable.decode.turingComputable, Encodable.encodek⟩
  exact of_leftInverse (Primrec.list_map .id (Primrec.encode.comp .snd).to₂).to_comp
    (fun l : List ℕ => l.filterMap fun n => d n) (by computable) fun l => by simp [inv]

instance {n : ℕ} : ComputablyCoded (Fin n → α) := by
  have entries (l : List (Fin n)) : Computable fun v : Fin n → α => enc (l.map fun i => (⟨i, v i⟩ : Σ _ : Fin n, α)) := by
    induction l with
    | nil => exact .const Tree.nil
    | cons i l ih =>
      exact Tree.primrec_node.to_comp.comp
        (Tree.primrec_node.to_comp.comp (.const (enc i)) (computable_enc.comp (Computable.fin_app.comp .id (.const i)))) ih
  exact ⟨entries (allOf (Fin n))⟩

instance {m n : ℕ} : ComputablyCoded (Matrix (Fin m) (Fin n) α) := comap fun A i j => A i j

end ComputablyCoded

/-! ## Enumerable sets -/

theorem rePred_iff_isEnumerable : REPred p ↔ IsEnumerable {a | p a} := by
  classical
  rw [isEnumerable_iff]
  constructor
  · intro h
    obtain ⟨s, hs, stages⟩ := Partrec.exists_stages h
    have := hs.to_comp.turingComputable
    exact ⟨{x | s x = some ()}, by computable, fun a => by simpa using stages a ()⟩
  · rintro ⟨D, hD, h⟩
    have test : Computable₂ fun a n => bif decide ((a, n) ∈ D) then some () else none :=
      (Computable.cond (TuringComputable.computable hD) (.const _) (.const _)).to₂
    refine (Partrec.rfindOpt test).dom_re.of_eq fun a => Iff.trans ?_ (h a).symm
    simp [Nat.rfindOpt_dom, Bool.cond_decide]

end Complexity
