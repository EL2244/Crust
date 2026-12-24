import TractableCSP.Iteration
import TractableCSP.Multisorted
import TractableCSP.PGroups
import TractableCSP.AffineCase.Permutations
import TractableCSP.AffineCase.Terms

/-!
# The affine case (Section 10)

Let S be p-affine, and suppose that every term that is invertible on S is invertible on every domain. Then the maps
x ↦ m(x, a, b), where m defines x - y + z on S, permute each domain and take a to b. They lie in a p-group, because in S we
can divide by any other prime. We satisfy the constraints one at a time, with permutations that preserve the earlier ones.
Finding these is a problem of subgroup constraints in p-groups.

The group on a domain is here the group of all its *translations*, which contains the group that the paper generates.
-/

noncomputable section
namespace TractableCSP
open Finset Function Classical
variable {ℓ d r p : ℕ} {S : Type} [Alg ℓ S]

namespace AffineCase
variable {A X : Type} [Alg ℓ A] [Finite A]

/-- **Lemma 10.2.** A list of terms that defines the identity on the tuples over S is injective on the tuples over A. -/
theorem list_injective [Finite X] (invertible : Invertibility S A) {Ψ : X → Term ℓ X}
    (identity : ∀ i (x : X → S), (Ψ i).realize x = x i) {x y : X → A}
    (same : ∀ i, (Ψ i).realize x = (Ψ i).realize y) : x = y := by
  have := Fintype.ofFinite X
  -- Induction on a set of positions outside which x and y agree.
  obtain ⟨T, others⟩ : ∃ T : Finset X, ∀ i ∉ T, x i = y i := ⟨univ, by simp⟩
  induction T using Finset.cons_induction generalizing Ψ x y with
  | empty => exact funext fun i => others i (by simp)
  | cons j T _ ih =>
    -- The list Θ that replaces the entry j by Ψ j is a permutation, and its inverse is an iterate Θ' of it.
    let Θ := update Term.var j (Ψ j)
    have realize_Θ {B : Type} [Alg ℓ B] (x : X → B) : realizeList Θ x = update x j ((Ψ j).realize x) :=
      funext fun i => by by_cases h : i = j <;> simp [realizeList, Θ, h]
    have permutes : Injective (realizeList Θ : (X → A) → _) := fun x y equal => by
      rw [realize_Θ, realize_Θ] at equal
      have hy : update x j (y j) = y := by simpa using congrArg (update · j (y j)) equal
      have hj : x j = y j := injective_of_projection invertible (identity j) x (by simpa [hy] using congrFun equal j)
      rw [← hy, ← hj, update_eq_self]
    let Θ' := iterateList Θ ((Nat.card (X → A)).factorial - 1)
    have inverse (x : X → A) (i : X) : (Θ' i).realize (realizeList Θ x) = x i := by
      rw [realize_iterateList, ← iterate_factorial_eq, iterate_factorial_of_injective le_rfl permutes]
    -- Apply the induction hypothesis to Ψ ∘ Θ' and to the tuples Θ(x) and Θ(y), which also agree at j.
    refine permutes (ih (Ψ := fun i => (Ψ i).subst Θ') (fun i x => ?_) (fun i => ?_) fun i hi => ?_)
    · rw [Term.realize_subst, identity, realize_iterateList, iterate_fixed (by rw [realize_Θ, identity, update_eq_self])]
    · simp only [Term.realize_subst, inverse, same]
    · by_cases h : i = j
      · simp [realize_Θ, h, same]
      · simp [realize_Θ, h, others i (by simp [h, hi])]

variable [AddCommGroup S]

/-- The term m defines x - y + z on S, and satisfies m(y, y, z) = z on A. -/
structure IsMaltsev (m : Term ℓ (Fin 3)) (S A : Type) [Alg ℓ S] [AddCommGroup S] [Alg ℓ A] : Prop where
  difference : ∀ x y z : S, m.realize ![x, y, z] = x - y + z
  cancels : ∀ y z : A, m.realize ![y, y, z] = z

/-- **Lemma 10.1.** One such term serves all the domains. -/
theorem exists_maltsev (affine : IsAffine p S) (d : ℕ) : ∃ m : Term ℓ (Fin 3),
    ∀ (A : Type) [Alg ℓ A] [Finite A], Nat.card A ≤ d → Invertibility S A → IsMaltsev m S A := by
  obtain ⟨m₀, difference⟩ := affine.difference
  -- The map g(z) = m₀(y, y, z) is the identity on S, so it permutes every domain. Put m(x, y, z) = m₀(x, y, g⁻¹(z)).
  let g : Term ℓ (Option (Fin 3)) := apply₃ m₀ (.var (some 1)) (.var (some 1)) (.var none)
  have identity (c : Fin 3 → S) : g.unary c = id := funext fun z => by simp [g, Term.unary, difference]
  let inverse : Term ℓ (Fin 3) := (g.iterate (d.factorial - 1)).relabel (·.getD 2)
  have realize_inverse {B : Type} [Alg ℓ B] (x : Fin 3 → B) : inverse.realize x = (g.unary x)^[d.factorial - 1] (x 2) := by
    rw [← Term.unary_iterate, Term.realize_relabel]
    exact congrArg (g.iterate _).realize (funext fun i => by cases i <;> rfl)
  refine ⟨apply₃ m₀ (.var 0) (.var 1) inverse, fun A _ _ small invertible => ⟨fun x y z => ?_, fun y z => ?_⟩⟩
  · simp [difference, realize_inverse, identity]
  · have order := iterate_factorial_of_injective small (invertible _ g (fun c => identity c ▸ injective_id) ![y, y, z]) z
    rw [← Nat.sub_add_cancel d.factorial_pos, iterate_succ_apply', Term.unary, realize_apply₃] at order
    rw [realize_apply₃, realize_inverse]
    exact order

variable {m : Term ℓ (Fin 3)}

/-- **Lemma 10.3.** Let the positions form a group K whose order is prime to p. Then some term is the mean on S, and is
invariant on A under the shifts of its arguments. In the paper, K is cyclic of prime order. -/
theorem exists_cyclic (affine : IsAffine p S) (invertible : Invertibility S A) (maltsev : IsMaltsev m S A)
    (K : Type) [Group K] [Finite K] (coprime : (Nat.card K).Coprime p) :
    ∃ c : Term ℓ K, (∀ x : K → S, Nat.card K • c.realize x = ∑ᶠ i, x i) ∧
      ∀ (x : K → A) (g : K), c.realize (fun i => x (i * g)) = c.realize x := by
  have := Fintype.ofFinite K
  obtain ⟨c₀, n₀, mean⟩ := exists_mean affine (1 : K) (Nat.card_eq_fintype_card (α := K) ▸ coprime)
  -- Φ is the list of shifts of the mean, and E is an iterate of Φ with E ∘ E = E on A.
  let Φ (g : K) : Term ℓ K := c₀.relabel (· * g)
  let n := (Nat.card (K → A)).factorial
  let E := iterateList Φ n
  have mean_on_S (x : K → S) (i : K) : (E i).realize x = n₀ • ∑ j, x j := by
    have constant : realizeList Φ x = fun _ => n₀ • ∑ j, x j := funext fun i => by
      simp only [realizeList, Φ, Term.realize_relabel, comp_def, mean]
      exact congrArg _ (Equiv.sum_comp (Equiv.mulRight i) x)
    rw [realize_iterateList, ← Nat.sub_add_cancel (n := n) (Nat.factorial_pos _), iterate_succ_apply, constant,
      iterate_fixed (funext fun _ => Term.realize_const ..)]
  have equal_on_S (x : K → S) (i : K) : (E i).realize x = (E 1).realize x := (mean_on_S x i).trans (mean_on_S x 1).symm
  refine ⟨E 1, fun x => ?_, fun x g => ?_⟩
  · have idempotent := (mean fun _ => ∑ j, x j).symm.trans (c₀.realize_const _)
    rwa [mean_on_S, finsum_eq_sum_of_fintype, smul_comm, Nat.card_eq_fintype_card, ← card_univ, ← sum_const]
  let y := (realizeList Φ)^[n] x
  have fixed (i : K) : (E i).realize y = y i := by rw [realize_iterateList, iterate_factorial_idem le_rfl]
  -- The terms m(xᵢ, Eᵢ(x), E₁(x)) define the identity on S, but take the same values on y as on a constant tuple.
  have constant : y = fun _ => y 1 := list_injective invertible (Ψ := fun i => apply₃ m (.var i) (E i) (E 1))
    (fun i x => by simp [maltsev.difference, equal_on_S x i]) fun i => by simp [fixed, maltsev.cancels]
  -- So y is constant, and E commutes with the shifts.
  have commutes : Function.Commute (realizeList Φ) fun (x : K → A) i => x (i * g) := fun x =>
    funext fun i => by simp [realizeList, Φ, comp_def, mul_assoc]
  rw [realize_iterateList, realize_iterateList]
  exact (congrFun (commutes.iterate_left n x) 1).trans (congrFun constant _)

/-! ## The group of translations -/

variable (S) in
/-- A translation of A is a map x ↦ t(x, c), where the term t is a translation in x on S. The elements of A serve as the
names of the other variables. -/
def IsTranslation (g : A → A) : Prop :=
  ∃ t : Term ℓ (Option A), t.unary id = g ∧ ∀ c : A → S, ∃ s, ∀ x, t.unary c x = x + s

theorem IsTranslation.injective {g : A → A} (translation : IsTranslation S g) (invertible : Invertibility S A) :
    Injective g := by
  obtain ⟨t, rfl, shifts⟩ := translation
  refine invertible A t (fun c x y => ?_) id
  obtain ⟨s, shift⟩ := shifts c
  simp [shift]

omit [Finite A] in
/-- The operation w takes translations to a translation, because on S it is linear and idempotent. -/
theorem closed_translations (affine : IsAffine p S) : Closed {g : A → A | IsTranslation S g} := fun g translation => by
  choose t defines shifts using translation
  refine ⟨.app t, funext fun x => congrArg w (funext fun i => congrFun (defines i) x), fun c => ?_⟩
  choose s shift using fun i => shifts i c
  exact ⟨w s, fun x => (congrArg w (funext fun i => shift i x)).trans (by rw [affine.linear, w_const])⟩

variable (S A) in
/-- The group of the translations of A. -/
def translations : Subgroup (Equiv.Perm A) := finiteSubgroup
  { carrier := {g | IsTranslation S g}
    one_mem' := ⟨.var none, rfl, fun _ => ⟨0, fun x => (add_zero x).symm⟩⟩
    mul_mem' := fun ⟨t, defines, shifts⟩ ⟨t', defines', shifts'⟩ => ⟨t.comp t', by simp [defines, defines'], fun c =>
      let ⟨s, shift⟩ := shifts c
      let ⟨s', shift'⟩ := shifts' c
      ⟨s' + s, fun x => by simp [shift, shift', add_assoc]⟩⟩ }

/-- It contains the maps x ↦ m(x, a, b). -/
theorem exists_translation (invertible : Invertibility S A) (maltsev : IsMaltsev m S A) (a b : A) :
    ∃ g : translations S A, ∀ x, g.1 x = m.realize ![x, a, b] := by
  have translation : IsTranslation S fun x => m.realize ![x, a, b] :=
    ⟨apply₃ m (.var none) (.var (some a)) (.var (some b)), funext fun x => by simp [Term.unary],
      fun c => ⟨-c a + c b, fun x => by simp [Term.unary, maltsev.difference, sub_eq_add_neg, add_assoc]⟩⟩
  exact ⟨⟨.ofBijective _ (Finite.injective_iff_bijective.1 (translation.injective invertible)), translation⟩, fun _ => rfl⟩

/-- **Lemma 10.4.** The translations form a p-group. -/
theorem isPGroup_translations (affine : IsAffine p S) (invertible : Invertibility S A) (maltsev : IsMaltsev m S A) :
    IsPGroup p (translations S A) := by
  refine isPGroup_of_orders fun g prime => by_contra fun other => ?_
  obtain ⟨c, -, cyclic⟩ := exists_cyclic affine invertible maltsev (Subgroup.zpowers g)
    (by rwa [Nat.card_zpowers, Nat.coprime_primes prime affine.prime])
  -- The map x ↦ c(x, g(x), g²(x), …) is a translation, so it is injective. But it has the same value at g(x) and at x.
  have average : IsTranslation S (c.realize fun i : Subgroup.zpowers g => ⇑i.1.1) :=
    (closed_translations affine).realize c fun i => i.1.2
  have identity : g = 1 := Subtype.ext <| Equiv.ext fun x => average.injective invertible <| by
    rw [Term.realize_apply, Term.realize_apply]
    exact cyclic (fun i => i.1.1 x) ⟨g, Subgroup.mem_zpowers g⟩
  exact prime.ne_one (by rw [identity, orderOf_one])

variable {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)] [Finite V] [∀ v, Finite (A v)]

open Pointwise in
/-- For each of the constraints in a set, the subgroup of the permutations that preserve it. -/
def stabilizers (I : Multisorted r A) (P : ∀ v, Subgroup (Equiv.Perm (A v))) (earlier : Finset I.Con) :
    PGroups.SubgroupConstraints r fun v => P v where
  Con := earlier
  scope c := I.scope c
  rel c := MulAction.stabilizer (∀ v, P v) (I.rel c)
  scope_le c := I.scope_le c
  depends c _ _ agree := by
    simp only [MulAction.mem_stabilizer_set' (Set.toFinite _)]
    exact fun preserves x mem => I.depends c (fun v hv => by simp [agree v hv]) (preserves mem)

theorem mem_stabilizers {I : Multisorted r A} {P : ∀ v, Subgroup (Equiv.Perm (A v))} {earlier : Finset I.Con}
    {c : earlier} {g : ∀ v, P v} :
    g ∈ (stabilizers I P earlier).rel c ↔ ∀ x ∈ I.rel c, (fun v => (g v).1 (x v)) ∈ I.rel c :=
  MulAction.mem_stabilizer_set' (Set.toFinite _)

end AffineCase
open AffineCase

/-- **Proposition 5.9.** If every term that is invertible on the p-affine algebra S is invertible on every domain, then a
stable family of level K gives a solution. -/
theorem affine_case {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)] [AddCommGroup S] [Finite V] [∀ v, Finite (A v)]
    (arity : 2 ≤ r) (small : ∀ v, Nat.card (A v) ≤ d) (affine : IsAffine p S) (small_prime : p ≤ d)
    (invertible : ∀ v, Invertibility S (A v)) {I : Multisorted r A} {Z : Family A}
    (family : StableFor d (groupLevel d r) I Z) : I.Solvable := by
  have := Fintype.ofFinite I.Con
  have := Fact.mk affine.prime
  obtain ⟨m, maltsev⟩ := exists_maltsev affine d
  replace maltsev v := maltsev (A v) (small v) (invertible v)
  let P v := translations S (A v)
  have pGroup v : IsPGroup p (P v) := isPGroup_translations affine (invertible v) (maltsev v)
  have order v : Nat.card (P v) ≤ 2 ^ d :=
    (card_le_two_pow affine.prime (pGroup v)).trans (Nat.pow_le_pow_right two_pos (small v))
  -- Satisfy the constraints one at a time.
  suffices ∀ earlier : Finset I.Con, ∃ a, ∀ c ∈ earlier, a ∈ I.rel c from
    (this univ).imp fun _ solves c => solves c (mem_univ c)
  intro earlier
  induction earlier using Finset.cons_induction with
  | empty => exact ⟨family.stable.nonempty.some, by simp⟩
  | cons new earlier _ ih =>
    obtain ⟨a, solves⟩ := ih
    -- The permutation γ(y) takes a to y, and preserves every constraint that both of them satisfy.
    choose γ value using fun v => exists_translation (invertible v) (maltsev v) (a v)
    have depends (U : Finset V) (x y : ∀ v, A v) (agree : Agree U x y) :
        Agree (A := fun v => P v) U (fun v => γ v (x v)) fun v => γ v (y v) := fun v hv => congrArg (γ v) (agree v hv)
    -- Fix a tuple z of the new constraint by a table ν modulo p. Then γ(ν) fixes γ(z), and its mistakes cancel.
    obtain ⟨z, hz⟩ := family.stable.exists_tuple ((I.scope_le new).trans
      (Nat.le_mul_of_pos_right r (pow_pos (Nat.mul_pos (Nat.two_pow_pos d) (by omega)) _)))
    obtain ⟨ν, fixes, supported⟩ := family.stable.extendable _ z hz p affine.prime small_prime
    replace fixes := Set.image_singleton ▸ fixes.map (depends _)
    have cancel : (stabilizers I P earlier).CancelIn (ν.map fun y v => γ v (y v)) (groupLevel d r) := by
      refine fun c U scope size => ((supported U size).map (depends U)).mono ?_
      rintro _ ⟨y, hy, rfl⟩
      refine mem_stabilizers.2 fun x hx => ?_
      have mem : m.realize ![x, a, y] ∈ I.rel c.1 := (I.closed c.1).realize m fun i => by
        fin_cases i
        exacts [hx, solves c.1 c.2, family.satisfies c.1 (family.stable.restrict scope hy)]
      refine I.depends c.1 (fun v _ => ?_) mem
      rw [Term.realize_apply, value]
      exact congrArg m.realize (funext fun i => by fin_cases i <;> rfl)
    -- So γ(z) extends to an element g that preserves the earlier constraints, and g(a) agrees with z on the new one.
    obtain ⟨g, preserves, agree⟩ := PGroups.extends_to_solution pGroup order arity cancel (I.scope_le new)
      (fixes.count_eq_one.trans_ne one_ne_zero)
    refine ⟨fun v => (g v).1 (a v), (forall_mem_cons ..).2
      ⟨?_, fun c hc => mem_stabilizers.1 (preserves ⟨c, hc⟩) a (solves c hc)⟩⟩
    exact I.depends new (fun v hv => by simp only [agree v hv, value, (maltsev v).cancels]) (family.satisfies new hz)

end TractableCSP
