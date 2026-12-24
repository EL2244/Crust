import AnyHardCode.Advice.Algorithms.Generators
import AnyHardCode.Advice.Algorithms.SelfReduction
import AnyHardCode.Advice.Groups.Basic
import AnyHardCode.Advice.QuasiPolynomial
import AnyHardCode.LargeField.Solver.Tables
import Shared.Complexity.PolyTime.Circuit.GateAdvice
import Shared.Complexity.PolyTime.Search.Numbering

/-! # String isomorphism as a subroutine

Babai's algorithm is given to us as circuits that decide string isomorphism. We hand them to our machines as advice. With them, a
machine finds all elements of a group that take one set to another, in any action on few points. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv Finset PermGroups Shared

/-! ## The advice -/

/-- A group of permutations of `n` points, and two strings of `n` bits. -/
abbrev TwoStrings : Type := Σ n, Subgroup (Perm (Fin n)) × Str n × Str n

/-- Some element of the group takes one string to the other. -/
def TwoStrings.Isomorphic : TwoStrings → Prop | ⟨_, G, s, t⟩ => ∃ g ∈ G, t ∘ g = s

/-- The parameters contain circuits that decide string isomorphism on up to `N` points. -/
def HasStringIso {α : Type} (e : α → Tree) (N : α → ℕ) : Prop :=
  PDec (ext e fun a => {q : TwoStrings // q.1 ≤ N a}) fun p => p.2.1.Isomorphic

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {N N' : α → ℕ}

theorem HasStringIso.pull (h : HasStringIso e N) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    HasStringIso e' fun a => N (φ a) :=
  PDec.pull h _ (hφ.ext_map fun a => {q : TwoStrings // q.1 ≤ N a})

theorem HasStringIso.mono (h : HasStringIso e N) (le : ∀ a, N' a ≤ N a) : HasStringIso e N' :=
  PDec.pull h (fun p : Σ a, {q : TwoStrings // q.1 ≤ N' a} => ⟨p.1, p.2.1, p.2.2.trans (le p.1)⟩) .self

/-- For `n` points we take the circuit for `n²` generators. -/
private theorem exists_advice_at (babai : BabaiForStrings) : ∃ advice : ℕ → Tree, QuasiPolyBounded (fun n => (advice n).size) ∧
    PDec (ext advice fun n => Subgroup (Perm (Fin n)) × Str n × Str n) TwoStrings.Isomorphic := by
  obtain ⟨c, circuits⟩ := babai
  have sizes := PTree.self (e := fun n : ℕ => enc (n, quasiPoly c (n + n ^ 2 + 4)))
  have length : PTime _ fun n : ℕ => n := sizes.fst
  obtain ⟨advice, extend, ⟨k, short⟩, run⟩ := exists_advice (fun n => circuits n (n ^ 2)) (PTime.pbound sizes.snd)
    (.prod (.arrow (.fin (length.powConst 2)) (ColoredGraph.pspace_perm length)) (.prod (.cube length) (.cube length)))
    (.const Bool)
  refine ⟨advice, .mono (g := fun n => ((enc n).size + (enc (quasiPoly c (n + n ^ 2 + 4))).size + 1 + 1) ^ k)
    (by simp only [size_enc_nat]; fun_prop) short, ?_⟩
  replace length : PTime advice fun n => n := extend.fst
  have answer := run.pull (e' := ext advice _) (fun q : TwoStrings => ⟨q.1, fun j => nthGenerator q.2.1 j, q.2.2⟩)
    (ptree_ext.node (show PTime _ fun q : TwoStrings => (fun j : Fin (q.1 ^ 2) => nthGenerator q.2.1 j, q.2.2) by polytime))
  refine (PDec.eq answer (.const true)).congr fun ⟨n, G, s, t⟩ => ?_
  simp [TwoStrings.Isomorphic, generated_nthGenerator G (k := n ^ 2) (by simpa using log_card_le G)]

/-- By Babai's theorem, advice of quasi-polynomial length is enough. -/
theorem exists_stringIso (babai : BabaiForStrings) :
    ∃ advice : ℕ → Tree, QuasiPolyBounded (fun N => (advice N).size) ∧ HasStringIso advice fun N => N := by
  obtain ⟨advice, ⟨c, short⟩, decides⟩ := exists_advice_at babai
  let all (N : ℕ) := (List.range (N + 1)).map advice
  refine ⟨fun N => enc (all N), .mono (g := fun N => (N + 1) * (2 ^ (Nat.log 2 N ^ c + c) + 1) + 1) (by fun_prop) fun N => ?_, ?_⟩
  · simpa [all] using size_enc_list_le (l := all N) (k := 2 ^ (Nat.log 2 N ^ c + c)) <| List.forall_mem_map.2 fun n mem =>
      (short n).trans (by gcongr; exact Nat.le_of_lt_succ (List.mem_range.1 mem))
  · let Question := Σ N, {q : TwoStrings // q.1 ≤ N}
    have input := PTree.self (e := fun p : Question => .node (enc (all p.1)) (enc p.2))
    have select : PTime _ fun p : Question => advice p.2.1.1 :=
      (PTime.getD (l := fun p : Question => all p.1) (n := (·.2.1.1)) input.fst input.snd.fst (.const Complexity.Tree.nil)).congr
        fun p => by simp [all, Nat.lt_succ_of_le p.2.2]
    exact decides.pull (fun p : Question => p.2.1) (PTree.node select input.snd.snd)

/-! ## Using it -/

variable {V Z : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [∀ a, Coded (Z a)]
  [∀ a, MulAction (Perm (V a)) (Z a)] {H : ∀ a, Subgroup (Perm (V a))} {C : ∀ a, Set (Perm (V a))} {s t : ∀ a, V a → F2}
  {Δ θ θ' : ∀ a, Finset (Z a)}

/-- The points may have any names. -/
private theorem pdec_exists_in_group (h : HasStringIso e N) (few : ∀ a, Fintype.card (V a) ≤ N a) (hH : PTime e H)
    (hs : PTime e s) (ht : PTime e t) : PDec e fun a => ∃ g ∈ H a, t a ∘ g = s a := by
  have points := hH.coeSubgroup.points
  obtain ⟨φ, number, name⟩ := points.exists_equivFin
  let G (a) := (H a).map (φ a).permCongrHom.toMonoidHom
  have group : PTime e G := .of_coeSubgroup (.permCongrCoset (φ := φ) number hH.coeSubgroup fun _ => isCoset_coe _)
  have numbered : PDec e fun a => ∃ g ∈ G a, (t a ∘ (φ a).symm) ∘ g = s a ∘ (φ a).symm :=
    PDec.pull h (fun a => ⟨a, ⟨_, G a, s a ∘ (φ a).symm, t a ∘ (φ a).symm⟩, few a⟩) <| PTree.self.node <|
      (PTime.fintypeCard points).pair <| group.pair <| show PTime e fun a => (s a ∘ (φ a).symm, t a ∘ (φ a).symm) by polytime
  exact numbered.congr fun a => by simp [G, funext_iff, (φ a).surjective.forall]

/-- A coset may take the place of the group. -/
private theorem pdec_exists_in_coset (h : HasStringIso e N) (few : ∀ a, Fintype.card (V a) ≤ N a) (coset : ∀ a, IsCoset (C a))
    (hC : PTime e C) (hs : PTime e s) (ht : PTime e t) : PDec e fun a => ∃ g ∈ C a, t a ∘ g = s a := by
  have points := hC.points
  have shifted := pdec_exists_in_group (t := fun a => t a ∘ pick (C a)) h few hC.groupOf hs (by polytime)
  refine ((PDec.cosetNonempty hC).and shifted).congr fun a => ⟨fun ⟨g, mem, maps⟩ => ?_, fun ⟨nonempty, g, mem, maps⟩ => ?_⟩
  · exact ⟨⟨g, mem⟩, _, inv_mul_mem_groupOf (pick_mem ⟨g, mem⟩) mem, by simpa [Function.comp_def] using maps⟩
  · exact ⟨_, (coset a).mul_mem (pick_mem nonempty) mem, maps⟩

/-- The elements of `H` that take the subset `θ` of `Δ` to the subset `θ'`. -/
def matching {G Z : Type} [Group G] [MulAction G Z] (H : Subgroup G) (Δ θ θ' : Finset Z) : Set G :=
  {g | g ∈ H ∧ ∀ p ∈ Δ, g • p ∈ θ' ↔ p ∈ θ}

theorem isCoset_matching {G Z : Type} [Group G] [MulAction G Z] {H : Subgroup G} {Δ θ θ' : Finset Z} (invariant : Invariant H Δ) :
    IsCoset (matching H Δ θ θ') := by
  intro a ha b hb c hc
  refine ⟨isCoset_coe H ha.1 hb.1 hc.1, fun p mem => ?_⟩
  have stays := invariant _ (H.inv_mem hb.1) _ (invariant c hc.1 p mem)
  rw [mul_smul, mul_smul, ha.2 _ stays, ← hb.2 _ stays, smul_inv_smul, hc.2 p mem]

/-- Whether a coset inside `H` has such an element is a question about the permutations that it induces on `Δ`. -/
private theorem pdec_meets (h : HasStringIso e N) (act : PAct e V Z) (hC : PTime e C) (hΔ : PTime e Δ) (hθ : PTime e θ)
    (hθ' : PTime e θ') (invariant : ∀ a, Invariant (H a) (Δ a)) (few : ∀ a, #(Δ a) ≤ N a) (coset : ∀ a, IsCoset (C a))
    (inside : ∀ a, C a ⊆ H a) : PDec e fun a => (C a ∩ matching (H a) (Δ a) (θ a) (θ' a)).Nonempty := by
  classical
  have points := Listed.coeFinset hΔ
  refine (pdec_exists_in_coset (s := fun a (p : Δ a) => if p.1 ∈ θ a then 1 else 0) (t := fun a p => if p.1 ∈ θ' a then 1 else 0)
    h (by simpa) (fun a => (coset a).image ((invariant a).isCosetHom (inside a)))
    (.image_restrictTo act hC hΔ coset invariant inside) (by polytime) (by polytime)).congr fun a => ?_
  rw [Set.exists_mem_image]
  refine exists_congr fun g => and_congr_right fun mem => (and_iff_right (inside a mem)).trans ?_
  simp only [funext_iff, Function.comp_apply, restrictTo_apply (invariant a g (inside a mem)), Subtype.forall]
  exact forall₂_congr fun p _ => by split_ifs <;> simp [*]

/-- **All isomorphisms between two subsets are computed in polynomial time,** given the advice. -/
theorem HasStringIso.ptime_matching (h : HasStringIso e N) (act : PAct e V Z) (hH : PTime e H) (hΔ : PTime e Δ) (hθ : PTime e θ)
    (hθ' : PTime e θ') (invariant : ∀ a, Invariant (H a) (Δ a)) (few : ∀ a, #(Δ a) ≤ N a) :
    PTime e fun a => matching (H a) (Δ a) (θ a) (θ' a) :=
  ptime_of_meets hH.coeSubgroup (fun _ => isCoset_coe _) (fun a => isCoset_matching (invariant a)) (fun _ _ => And.left) <|
    pdec_meets (h.pull _ ptree_ext) (act.pull _ ptree_ext) PTime.var.subtypeVal hΔ.weaken hθ.weaken hθ'.weaken (invariant ·.1)
      (few ·.1) (·.2.2.1) (·.2.2.2)

end AnyHardCode.Advice
