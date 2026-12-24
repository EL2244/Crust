import Shared.Complexity.Definitions.Partrec
import Shared.Complexity.Computability.Rules

/-!
# On trees, the calculus computes what partial recursive functions compute

A term is a partial recursive function, by induction on the term. Conversely, the calculus has primitive recursion and
unbounded search, and by Kleene's normal form one search on top of a primitive recursive function is all that is needed.
-/

noncomputable section

namespace Complexity

/-! ## Partial recursive functions -/

section
variable {ι κ α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] {x : ι → α} {y : ι → β} {z : ι → γ}
  {f : α → β}

open Nat.Partrec.Code in
/-- Kleene's normal form: `s (a, k)` is the value of `F a`, if that has been found by the stage `k`. -/
theorem _root_.Partrec.exists_stages {F : α →. β} (h : Partrec F) :
    ∃ s : α × ℕ → Option β, Primrec s ∧ ∀ a b, b ∈ F a ↔ ∃ k, s (a, k) = some b := by
  obtain ⟨c, hc⟩ := exists_code.1 h
  refine ⟨fun p => (evaln p.2 c (Encodable.encode p.1)).bind Encodable.decode,
    .option_bind (primrec_evaln.comp ((Primrec.snd.pair (.const c)).pair (Primrec.encode.comp .fst)))
      (Primrec.decode.comp .snd).to₂, fun a b => ?_⟩
  have run (n : ℕ) : (∃ k, evaln k c (Encodable.encode a) = some n) ↔ ∃ b ∈ F a, Encodable.encode b = n :=
    evaln_complete.symm.trans (by simp [hc])
  simp only [Option.bind_eq_some_iff]
  rw [exists_comm]
  simp [run]

theorem _root_.Computable.computableFrom (h : Computable f) (x : ι → α) : ComputableFrom x fun i => f (x i) :=
  ⟨_, h.partrec, fun _ => Part.mem_some _⟩

theorem ComputableFrom.trans : ComputableFrom x y → ComputableFrom y z → ComputableFrom x z
  | ⟨_, hF, h⟩, ⟨_, hG, h'⟩ => ⟨_, hF.bind (hG.comp .snd).to₂, fun i => Part.mem_bind (h i) (h' i)⟩

theorem ComputableFrom.comp (h : ComputableFrom x y) (φ : κ → ι) : ComputableFrom (fun k => x (φ k)) fun k => y (φ k) :=
  h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

theorem computableFrom_id : ComputableFrom id f ↔ Computable f :=
  ⟨fun ⟨_, hF, h⟩ => hF.of_eq_tot h, fun h => h.computableFrom id⟩

/-- The argument of an injective computable function is found from its value, by search. -/
theorem _root_.Computable.computableFrom_of_injective (h : Computable f) (inj : f.Injective) (x : ι → α) :
    ComputableFrom (fun i => f (x i)) x := by
  classical
  let test (b : β) (n : ℕ) : Option α := (Encodable.decode n).bind fun a => bif decide (f a = b) then some a else none
  have passes (a a' : α) (n : ℕ) : a' ∈ test (f a) n ↔ Encodable.decode n = some a ∧ a = a' := by
    simp [test, Option.bind_eq_some_iff, inj.eq_iff]
    grind
  have htest : Computable₂ test := Computable.option_bind (Computable.decode.comp .snd)
    (Computable.cond (Primrec.eq.decide.to_comp.comp (h.comp .snd) (Computable.fst.comp .fst))
      (Computable.option_some.comp .snd) (.const none)).to₂
  refine ⟨_, Partrec.rfindOpt htest, fun i => ?_⟩
  have halts := Nat.rfindOpt_dom.2 ⟨_, _, (passes (x i) _ _).2 ⟨Encodable.encodek _, rfl⟩⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem halts)
  exact ⟨halts, ((passes ..).1 hn).2.symm⟩

theorem ComputablePredOn.mono {S T : Set α} {p : α → Prop} (h : ComputablePredOn T p) (sub : S ⊆ T) :
    ComputablePredOn S p := ComputableFrom.comp h (Set.inclusion sub)

/-- Without a promise, this is Mathlib's notion of a decidable predicate. -/
theorem computablePredOn_univ {p : α → Prop} : ComputablePredOn Set.univ p ↔ ComputablePred p := by
  classical
  exact ⟨fun h => ⟨_, computableFrom_id.1 (ComputableFrom.comp h fun a => ⟨a, trivial⟩)⟩,
    fun h => h.decide.computableFrom _⟩

theorem _root_.ComputablePred.computablePredOn {p : α → Prop} (h : ComputablePred p) (S : Set α) :
    ComputablePredOn S p := (computablePredOn_univ.2 h).mono S.subset_univ

end

/-! ## Turing machines compute the primitive recursive functions on numbers -/

section
variable {ι : Type*} {e : ι → Tree} {m n : ι → ℕ}

@[computable] theorem CTime.natPair (hm : CTime e m) (hn : CTime e n) : CTime e fun i => Nat.pair (m i) (n i) := by
  unfold Nat.pair
  computable

@[computable] theorem CTime.natUnpair (hn : CTime e n) : CTime e fun i => (n i).unpair := by
  simp only [Nat.unpair]
  computable

end

theorem _root_.Nat.Primrec.turingComputable {f : ℕ → ℕ} (h : Nat.Primrec f) : TuringComputable f := by
  induction h with
  | zero | left | right => computable
  | succ => exact show TuringComputable fun n : ℕ => n + 1 by computable
  | pair _ _ hf hg => computable
  | comp _ _ hf hg => exact hf.comp hg
  | @prec f g _ _ hf hg =>
    exact (TuringComputable.nat_rec (F := fun z n => Nat.rec (motive := fun _ => ℕ) (f z) (fun k y => g (z.pair (k.pair y))) n)
      (fun z k y => g (z.pair (k.pair y))) (fun _ _ => rfl) hf (by computable)).comp (g := fun n : ℕ => n.unpair)
      (by computable)

/-! ## Numbering the trees -/

namespace Tree

/-- The number of a tree, in a numbering without gaps. -/
def number : Tree → ℕ
  | nil => 0
  | node l r => Nat.pair l.number r.number + 1

/-- The tree with a given number. -/
def ofNumber : ℕ → Tree
  | 0 => nil
  | n + 1 => node (ofNumber n.unpair.1) (ofNumber n.unpair.2)
decreasing_by exacts [Nat.lt_succ_of_le n.unpair_left_le, Nat.lt_succ_of_le n.unpair_right_le]

@[simp] theorem ofNumber_number (x : Tree) : ofNumber x.number = x := by induction x <;> simp [number, ofNumber, *]

@[simp] theorem number_ofNumber (n : ℕ) : (ofNumber n).number = n := by fun_induction ofNumber n <;> simp [number, *]

instance : Primcodable Tree := .ofEquiv ℕ ⟨number, ofNumber, ofNumber_number, number_ofNumber⟩

theorem primrec_ofNumber : Primrec ofNumber := Primrec.encode_iff.1 (Primrec.id.of_eq fun n => (number_ofNumber n).symm)

theorem primrec_node : Primrec₂ node := Primrec.encode_iff.1 (Primrec.succ.comp (Primrec.encode (α := Tree × Tree)))

theorem primrec_fst : Primrec fst :=
  (primrec_ofNumber.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.pred.comp (g := number) .encode)))).of_eq <| by
    rintro (_ | _) <;> simp [number, fst, ofNumber]

theorem primrec_snd : Primrec snd :=
  (primrec_ofNumber.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.pred.comp (g := number) .encode)))).of_eq <| by
    rintro (_ | _) <;> simp [number, snd, ofNumber]

theorem turingComputable_number : TuringComputable number := by
  have left : TuringComputable fst := CTime.computable (CTree.fst CTree.self)
  have right : TuringComputable snd := CTime.computable (CTree.snd CTree.self)
  exact .of_rec (fun x => if x = nil then [] else [x.fst, x.snd])
    (fun x l => if x = nil then 0 else Nat.pair (l.getD 0 0) (l.getD 1 0) + 1) size
    (by rintro (_ | _) <;> simp [fst, snd, size]) (by rintro (_ | _) <;> rfl) (by computable) (by computable)

theorem turingComputable_ofNumber : TuringComputable ofNumber := by
  have join : TuringComputable fun p : Tree × Tree => node p.1 p.2 := CTime.computable CTree.self
  exact .of_rec (fun n => if n = 0 then [] else [(n - 1).unpair.1, (n - 1).unpair.2])
    (fun n l => if n = 0 then nil else node (l.getD 0 nil) (l.getD 1 nil)) id
    (by rintro (_ | n) <;> simp [Nat.unpair_left_le, Nat.unpair_right_le]) (by rintro (_ | _) <;> simp [ofNumber])
    (by computable) (by computable)

end Tree

/-! ## The two directions -/

/-- What a term computes is computed by a partial recursive function. -/
theorem Term.exists_partrec (t : Term) : ∃ F : Tree →. Tree, Partrec F ∧ ∀ x y s, Eval t x y s → y ∈ F x := by
  have isNil : Computable fun p : Tree × Tree => decide (p.2 = .nil) := Primrec.eq.decide.to_comp.comp .snd (.const _)
  induction t with
  | id => exact ⟨_, Computable.id.partrec, by rintro _ _ _ ⟨⟩; exact Part.mem_some _⟩
  | nil => exact ⟨_, (Computable.const Tree.nil).partrec, by rintro _ _ _ ⟨⟩; exact Part.mem_some _⟩
  | fst => exact ⟨_, Tree.primrec_fst.to_comp.partrec, by rintro _ _ _ ⟨⟩; exact Part.mem_some _⟩
  | snd => exact ⟨_, Tree.primrec_snd.to_comp.partrec, by rintro _ _ _ ⟨⟩; exact Part.mem_some _⟩
  | pair f g hf hg =>
    obtain ⟨F, hF, hf⟩ := hf
    obtain ⟨G, hG, hg⟩ := hg
    refine ⟨fun x => (F x).bind fun y => (G x).map y.node,
      hF.bind ((hG.comp .fst).map (Tree.primrec_node.to_comp.comp (Computable.snd.comp .fst) .snd).to₂).to₂,
      fun _ _ _ ev => ?_⟩
    cases ev with
    | pair h h' => exact Part.mem_bind (hf _ _ _ h) (Part.mem_map _ (hg _ _ _ h'))
  | comp f g hf hg =>
    obtain ⟨F, hF, hf⟩ := hf
    obtain ⟨G, hG, hg⟩ := hg
    refine ⟨fun x => (G x).bind F, hG.bind (hF.comp .snd).to₂, fun _ _ _ ev => ?_⟩
    cases ev with
    | comp h h' => exact Part.mem_bind (hg _ _ _ h) (hf _ _ _ h')
  | ite c f g hc hf hg =>
    obtain ⟨C, hC, hc⟩ := hc
    obtain ⟨F, hF, hf⟩ := hf
    obtain ⟨G, hG, hg⟩ := hg
    refine ⟨fun x => (C x).bind fun b => bif decide (b = .nil) then G x else F x,
      hC.bind (Partrec.cond isNil (hG.comp .fst) (hF.comp .fst)).to₂, fun _ _ _ ev => ?_⟩
    cases ev with
    | yes h ne h' => exact Part.mem_bind (hc _ _ _ h) (by simpa [ne] using hf _ _ _ h')
    | no h h' => exact Part.mem_bind (hc _ _ _ h) (hg _ _ _ h')
  | loop c f hc hf =>
    obtain ⟨C, hC, hc⟩ := hc
    obtain ⟨F, hF, hf⟩ := hf
    refine ⟨PFun.fix fun x => (C x).bind fun b => bif decide (b = .nil) then .some (.inl x) else (F x).map .inr,
      Partrec.fix (hC.bind (Partrec.cond isNil (Computable.sumInl.comp .fst).partrec
        ((hF.comp .fst).map (Computable.sumInr.comp .snd).to₂)).to₂), fun x y s ev => ?_⟩
    generalize eq : Term.loop c f = t at ev
    induction ev with
    | done h =>
      cases eq
      exact PFun.fix_stop (Part.mem_bind (hc _ _ _ h) (Part.mem_some _))
    | again h ne h' _ _ _ rest =>
      cases eq
      exact PFun.mem_fix_iff.2 (.inr ⟨_, Part.mem_bind (hc _ _ _ h)
        (by rw [decide_eq_false ne]; exact Part.mem_map _ (hf _ _ _ h')), rest rfl⟩)
    | _ => cases eq

/-- **The calculus and the partial recursive functions have the same power.** -/
theorem ctree_iff_computableFrom {ι : Type*} {e g : ι → Tree} : CTree e g ↔ ComputableFrom e g := by
  constructor
  · rintro ⟨t, ev⟩
    obtain ⟨F, hF, h⟩ := t.exists_partrec
    exact ⟨F, hF, fun i => h _ _ _ (ev i).choose_spec⟩
  · rintro ⟨F, hF, mem⟩
    obtain ⟨s, hs, stages⟩ := hF.exists_stages
    obtain ⟨S, hS, eq⟩ : ∃ S : Tree × ℕ → ℕ, TuringComputable S ∧ ∀ p, S p = Encodable.encode (s p) :=
      ⟨_, (Primrec.nat_iff.1 (Primrec.encode.comp (hs.comp (((Tree.primrec_ofNumber.comp .fst).pair .snd).comp
        .unpair)))).turingComputable.comp (g := fun p : Tree × ℕ => Nat.pair p.1.number p.2)
          (by computable [Tree.turingComputable_number]), by simp⟩
    have ex (i : ι) : ∃ k, S (e i, k) ≠ 0 := ((stages ..).1 (mem i)).imp fun k h => by simp [eq, h]
    have input : CTime e fun i => e i := CTree.self
    have search : CTime e fun i => Tree.ofNumber (S (e i, Nat.find (ex i)) - 1) := by
      computable [Tree.turingComputable_ofNumber]
    have right (i : ι) (k : ℕ) : S (e i, k) ≠ 0 → g i = Tree.ofNumber (S (e i, k) - 1) := by
      rw [eq]
      cases h : s (e i, k) with
      | none => exact fun ne => absurd rfl ne
      | some y => exact fun _ => (Part.mem_unique (mem i) ((stages ..).2 ⟨k, h⟩)).trans y.ofNumber_number.symm
    exact CTree.congr search fun i => right i _ (Nat.find_spec (ex i))

end Complexity
