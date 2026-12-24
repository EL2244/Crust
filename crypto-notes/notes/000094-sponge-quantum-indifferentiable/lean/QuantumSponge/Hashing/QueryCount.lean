import QuantumSponge.Hashing.Decoding
import QuantumSponge.Parties.Queries
import Shared.Quantum.Algorithms.Oracles

/-! # The hash queries of the growing simulator

A value of f consists of hidden bits and of bits from one block of one hash. So each query to f is one hash query. -/

noncomputable section
namespace QuantumSponge.Scheme
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {Φ Z M Ω G Msg A : Type} {b : ℕ} (C : Scheme Φ Z M Ω G Msg b) [Finite M] [DecidableEq Msg]

/-- The requests that end with a block read from a path of length at most `L`. -/
def requests (L : ℕ) : Finset (Msg × ℕ) :=
  (C.pathsUpTo L).biUnion fun p => (C.owner p).elim ∅ fun x => {(x.1, x.2 * C.rate x.1 + C.rate x.1)}

theorem cost_requests (L : ℕ) : C.mode.cost (C.requests L) ≤ L := Finset.sup_le fun u hu => by
  obtain ⟨p, hp, hu⟩ := mem_biUnion.1 hu
  rcases owner : C.owner p with _ | ⟨m, j⟩ <;> rw [owner] at hu
  · simp at hu
  obtain rfl := mem_singleton.1 hu
  obtain ⟨valid, rfl⟩ := C.owner_eq_some.1 owner
  have pos := C.rate_pos m valid.pos
  have div : (j * C.rate m + C.rate m - 1) / C.rate m = j := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  simpa only [div] using (C.mem_pathsUpTo.1 hp).1

/-- The oracle of call `L - 1`. -/
abbrev access (L : ℕ) (H : Hash Msg) : Op (Unit ⊕ HashRegister (C.requests L)) := either 1 (hashQuery C.length H (C.requests L))

theorem serves {L : ℕ} (y : C.pathsUpTo L → Word b) : (C.upTo L).Serves (C.access L) (C.oracleOn · y) 1 := by
  intro B _ _ _ p v affine
  have shift (c : B) : IsUnitary (basisMap (· + c : B → B)) := isIsometry_basisMap (add_left_injective c)
  by_cases hp : p ∈ C.pathsUpTo L
  swap
  · exact (queryImplements_unused _ (shift (v C.iv)) 1).congr fun H => by rw [Setting.extend, dite_eq_right hp]
  simp only [Setting.extend, dite_eq_left hp, oracleOn]
  generalize y ⟨p, hp⟩ = hidden
  rcases owner : C.owner p with _ | ⟨m, j⟩
  · exact (queryImplements_unused _ (shift (v hidden)) 1).congr fun H => by
      rw [show C.value H p hidden = hidden from funext fun i => by simp [value, hashBit, owner]]
  have mem : (m, j * C.rate m + C.rate m) ∈ C.requests L := mem_biUnion.2 ⟨p, hp, by simp [owner]⟩
  have room : j * C.rate m + C.rate m ≤ (C.requests L).sup Prod.snd := le_sup (f := Prod.snd) mem
  let read (response : Word ((C.requests L).sup Prod.snd)) : Word b := fun i =>
    if h : i < C.rate m ∧ (j * C.rate m + i : ℕ) < C.length m then response ⟨j * C.rate m + i, by have := h.1; omega⟩ else hidden i
  have both : Affine fun x => v (read x) := affine.comp fun _ _ _ => funext fun i => by
    simp only [read, Pi.add_apply, Pi.sub_apply]
    split_ifs
    exacts [rfl, (add_sub_cancel_right _ _).symm]
  have linear := QueryImplements.representation (fun (H : Hash Msg) (u : C.requests L) (i : Fin ((C.requests L).sup Prod.snd)) =>
      if i.val < u.val.2 ∧ i.val < C.length u.val.1 then H (u.val.1, i) else 0) ⟨_, mem⟩
    (ρ := fun x => basisMap (· + (v (read x) - v (read 0)) : B → B)) (fun _ => shift _) fun x x' => by
      rw [basisMap_mul_basisMap, show v (read (x + x')) = _ by simpa only [sub_zero] using both x x' 0]
      exact congrArg basisMap (funext fun a => by simp only [Function.comp]; abel)
  refine ((linear.const_mul (shift (v (read 0)))).substitute (queryImplements_either_one _)).congr fun H => ?_
  rw [basisMap_mul_basisMap]
  refine congrArg basisMap (funext fun a => ?_)
  simp only [Function.comp, add_assoc, sub_add_cancel]
  refine congrArg (a + v ·) (funext fun i => ?_)
  simp only [read, value, hashBit, owner, Option.bind_some]
  by_cases h : i < C.rate m ∧ (j * C.rate m + i : ℕ) < C.length m
  · rw [dite_eq_left h, ite_eq_left h, ite_eq_left ⟨Nat.add_lt_add_left h.1 _, h.2⟩]; rfl
  · rw [dite_eq_right h, ite_eq_right h]; rfl

/-- There are no inverse queries, and an input depends only on the inner part of the state. -/
structure IgnoresOuter : Prop where
  forward : ∀ z, ∃ x, C.prim.point z = .inl x
  input : ∀ s s' g, C.input (C.setInner s g) = C.input (C.setInner s' g)

variable {C} in
omit [DecidableEq Msg] in
theorem IgnoresOuter.routeOf_eq (h : C.IgnoresOuter) {L : ℕ} (z : Z) (f f' : C.pathsUpTo L → Word b) :
    (C.upTo L).routeOf z f = (C.upTo L).routeOf z f' := by
  obtain ⟨x, forward⟩ := h.forward z
  refine funext fun μ => Option.ext fun edge => ?_
  simp only [Setting.routeOf, Iteration.route_eq_some, forward, Iteration.Follows]
  refine exists_congr fun p => and_congr_right' (and_congr_right' (and_congr_left fun mem => ?_))
  by_cases root : p = []
  · simp only [Iteration.stateAt, ite_eq_left root]
  · simp only [Iteration.stateAt, ite_eq_right root, ite_eq_right ((C.upTo L).parent_not_terminal mem)]
    rw [h.input _ ((C.upTo L).extend C.iv f' p)]

variable [AddCommGroup A] {shown : Word b → A}

omit [DecidableEq Msg] in
theorem affineAnswers (affine : Affine shown) (L : ℕ) : (C.upTo L).AffineAnswers shown := fun z edge p g => by
  have reply : Affine (C.reply C.prim.back z edge) := by cases z; exacts [fun _ _ _ => rfl, C.affine_input edge.2]
  refine affine.comp (reply.comp fun x y w => ?_)
  simp only [Iteration.stateAt]
  split_ifs
  exacts [(add_sub_cancel_right _ _).symm, rfl, C.affine_setInner g x y w]

variable [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype A] [DecidableEq A]
  [Fintype Z] [DecidableEq Z]

theorem usesQueries_of_decoded {t n : ℕ} (h : ∀ y : C.pathsUpTo (t + 1) → Word b,
      QueryImplements (C.access (t + 1)) (fun H => Reading.query ((C.upTo (t + 1)).reading shown (C.oracleOn H y))) n) :
    UsesQueries (C.access (t + 1)) (C.call shown · t) n := by
  have complete {s : ℕ} (le : s ≤ t + 1) (ψ : Ket ((Z × A) × C.Memory s)) :
      ∑ y : C.pathsUpTo (t + 1) → Word b, normSq ((1 : Op (Z × A)) ⊗ₖ C.decode y s *ᵥ ψ) = normSq ψ := by
    rw [normSq_eq_sum_fst ψ, sum_congr rfl fun y _ => normSq_eq_sum_fst ((1 : Op (Z × A)) ⊗ₖ C.decode y s *ᵥ ψ), sum_comm]
    simp only [one_kronecker_mulVec]
    exact sum_congr rfl fun q _ => C.sum_normSq_decode le _
  exact usesQueries_of_queryImplements (queryImplements_of_measurement h _ _ (complete t.le_succ) (complete le_rfl)
    fun H y => C.decode_call H y shown t.lt_succ_self)

theorem three_queries (affine : Affine shown) (t : ℕ) : UsesQueries (C.access (t + 1)) (C.call shown · t) 3 :=
  C.usesQueries_of_decoded fun y => (C.serves y).three_queries (C.affineAnswers affine _) ZModModule.add_self

theorem one_query (affine : Affine shown) (h : C.IgnoresOuter) (t : ℕ) : UsesQueries (C.access (t + 1)) (C.call shown · t) 1 :=
  C.usesQueries_of_decoded fun y => (C.serves y).one_query (C.affineAnswers affine _) fun z f => h.routeOf_eq z f 0

@[reducible] def simulator [Nonempty Φ] {n : ℕ} (uses : ∀ t, UsesQueries (C.access (t + 1)) (C.call shown · t) n) :
    Simulator (Z × A) C.length where
  toParty := C.party shown
  queries _ := n
  requests t := C.requests (t + 1)
  usesQueries := uses

end QuantumSponge.Scheme
