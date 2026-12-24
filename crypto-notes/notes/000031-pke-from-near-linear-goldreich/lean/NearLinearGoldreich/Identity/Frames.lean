import NearLinearGoldreich.Identity.FiveFactors
import NearLinearGoldreich.Identity.Sorting

/-! # A product of five factors is again a factor (Lemma 13.5)

A frame is a way of writing the address as k parts and a rest. Its space number i consists of the functions that ignore
part i, with coefficients of low degree. Sorting by the digest of `FiveFactors` gives a frame with one more part, only one
bit longer, whose new space contains every product of five old factors, up to cylinder intersections. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {A : Type} {L : Layout} {u Q d Λ W a s i e e' : ℕ} {g g' : A × L.Row → F2}

/-- There are k parts of a bits, a rest of m bits, and some coefficients. All depend only on the first t short blocks. -/
structure Frame (A : Type) (L : Layout) : Type 1 where
  (k a m t : ℕ)
  part : A × L.Row → ℕ → V a
  rest : A × L.Row → V m
  Index : Type
  [finite : Fintype Index]
  coefficients : A × L.Row → Index → F2
  early : Early t 0 fun ω => (part ω, rest ω, coefficients ω)

attribute [instance] Frame.finite

namespace Frame
variable (F : Frame A L)

def length : ℕ := F.k * F.a + F.m

/-- The row, and the address without part i. If there is no part i yet, then only the row. -/
def sees (i : ℕ) (ω : A × L.Row) : L.Row × (i < F.k → V F.m × ({j // j < F.k ∧ j ≠ i} → V F.a)) :=
  (ω.2, fun _ => (F.rest ω, fun j => F.part ω j.1))

/-- The functions that ignore part i, with coefficients of degree e. -/
def space (i e : ℕ) : Submodule F2 (A × L.Row → F2) := NormalForm.Poly e (bitsOf F.coefficients) * Via (F.sees i)

theorem sees_eq {ω ω' : A × L.Row} : F.sees i ω = F.sees i ω' ↔
    ω.2 = ω'.2 ∧ (i < F.k → F.rest ω = F.rest ω' ∧ ∀ j < F.k, j ≠ i → F.part ω j = F.part ω' j) := by
  refine ⟨fun h => ⟨congrArg Prod.fst h, fun hi => ?_⟩,
    fun h => Prod.ext h.1 (funext fun hi => Prod.ext (h.2 hi).1 (funext fun j => (h.2 hi).2 j.1 j.2.1 j.2.2))⟩
  have same := Prod.mk.inj (congrFun (congrArg Prod.snd h) hi)
  exact ⟨same.1, fun j hj ne => congrFun same.2 ⟨j, hj, ne⟩⟩

variable {F}

theorem mem_space (h : g ∈ Via (F.sees i)) : g ∈ F.space i e := one_mul g ▸ Submodule.mul_mem_mul (Poly.one_mem ..) h

theorem one_mem_space : 1 ∈ F.space i e := mem_space fun _ _ _ => rfl

theorem space_mono (h : g ∈ F.space i e) (le : e ≤ e') : g ∈ F.space i e' := mul_le_mul' (Poly.mono le le_rfl) le_rfl h

theorem mul_mem_space (h : g ∈ F.space i e) (h' : g' ∈ F.space i e') : g * g' ∈ F.space i (e + e') := by
  have := Submodule.mul_mem_mul h h'
  rw [space, space, mul_mul_mul_comm] at this
  exact mul_le_mul' (Poly.mul_le _) (Via.mul_le le_rfl le_rfl) this

/-- F' has one more part than F. Its last space contains all products of five members of the spaces of F, up to 2^Λ
cylinder intersections. -/
structure Extends (F' F : Frame A L) (ρ Λ : ℕ) : Prop where
  count : F'.k = F.k + 1
  keeps : ∀ i e, F.space i e ≤ F'.space i e
  products : ∀ (i : Fin 5 → ℕ) (e : ℕ) (g : Fin 5 → A × L.Row → F2), (∀ j, g j ∈ F.space (i j) e) →
    ∃ v ∈ F'.space F.k (5 * e + ρ), ∃ c, (Cyl withoutShort).At Λ c ∧ ∏ j, g j = v + c

/-- **Lemma 13.5.** Every frame has an extension, with parts that are shorter by a factor 16 W. -/
theorem exists_extension (F : Frame A L) (tools : Tools L u W Q d Λ) (hk : 0 < F.k) (hQ : 0 < Q) (hf : L.f ≤ a) (ha : Q ^ 4 ≤ a)
    (long : 16 * W * a ≤ F.a) (rate : 15 * (F.k * W) ≤ Q) (le : F.length ≤ d) (room : F.t + 2 * u + F.k ^ 5 * W * Q ^ 4 ≤ s)
    (hs : s ≤ L.T) : ∃ F' : Frame A L, F'.Extends F (Q ^ 6 * L.f) (Λ + 1) ∧ F'.a = a ∧ F'.t = s ∧ F'.length ≤ F.length + 1 ∧
      Fintype.card F'.Index ≤ Fintype.card F.Index + F.k ^ 5 * W * d := by
  -- Each part gives away five pieces of b bits, keeps a bits, and leaves what remains to the rest.
  obtain ⟨b, hb⟩ : ∃ b, b = W * (3 * a) := ⟨_, rfl⟩
  have small : 3 * a ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) tools.loss)
  have cuts : 5 * b + a ≤ F.a := by rw [mul_left_comm] at hb; rw [mul_assoc] at long; omega
  have total : F.k * F.a = 5 * (F.k * b) + F.k * a + F.k * (F.a - (5 * b + a)) := by
    rw [mul_left_comm 5, ← mul_add, ← mul_add, Nat.add_sub_cancel' cuts]
  have := Nat.le_mul_of_pos_left b hk
  obtain ⟨piece, left, whole⟩ := exists_cut _ (card_pair (card_words 5 b) (card_strings a)) (id : V F.a → V F.a)
  let x (ω : A × L.Row) (j : Fin 5) (i : Fin F.k) : V b := (piece (F.part ω i)).1 j
  have early (ω ω') (h : upTo F.t 0 ω = upTo F.t 0 ω') : F.part ω = F.part ω' ∧ F.rest ω = F.rest ω' ∧
    F.coefficients ω = F.coefficients ω' := by simpa only [Prod.mk.injEq] using F.early h
  obtain ⟨I, _, new, ζ, few, early_new, early_ζ, products⟩ := digest_for_five_factors tools hk hQ hf ha hb rate
    (by unfold length at le; omega) room hs (x := x) (U := bitsOf F.coefficients)
    (z := fun ω => (fun i : Fin F.k => (piece (F.part ω i)).2, fun i : Fin F.k => left (F.part ω i), F.rest ω))
    (fun ω ω' h => by simp only [x, (early ω ω' h).1]) (fun ω ω' h => by simp only [(early ω ω' h).1, (early ω ω' h).2.1])
    ((bitsOf_le_via _).trans (Via.le_via fun ω ω' h => (early ω ω' h).2.2))
  -- Sorted by their digest, the pieces become a new part, which the digest ignores, and one more string for the rest.
  have sorting (π : (Fin 5 → Fin F.k → V b) → V (5 * (F.k * b) - a)) : ∃ χ : _ → V (5 * (F.k * b) - a + 1) × V a,
      Function.Injective χ ∧ ∀ α β, (χ α).1 = (χ β).1 → π α = π β := by
    have name : (Fin 5 → Fin F.k → V b) ≃ V (5 * (F.k * b) - a + a) := Fintype.equivOfCardEq (by
      rw [card_strings, Fintype.card_pi_const, card_words, ← pow_mul]; congr 1; omega)
    obtain ⟨χ, inj, det⟩ := exists_sorting fun α => π (name.symm α)
    exact ⟨fun α => χ (name α), inj.comp name.injective, fun α β h => by simpa using det _ _ h⟩
  choose χ inj det using sorting
  obtain ⟨code, hcode⟩ := exists_code _ (card_pair (card_strings (5 * (F.k * b) - a + 1))
    (card_pair (card_words F.k (F.a - (5 * b + a))) (card_strings F.m))).le
  let F' : Frame A L := {
    k := F.k + 1, a, m := _, t := s, Index := F.Index ⊕ I
    part := fun ω i => if i = F.k then (χ (ζ ω.2) (x ω)).2 else (piece (F.part ω i)).2
    rest := fun ω => code ((χ (ζ ω.2) (x ω)).1, fun i => left (F.part ω i), F.rest ω)
    coefficients := fun ω => Sum.elim (F.coefficients ω) (new ω)
    early := fun ω ω' h => by
      obtain ⟨h₁, h₂, h₃⟩ := early ω ω' (Early.mono (g := upTo F.t 0) (s := s) .rfl (by omega) le_rfl h)
      simp only [x, h₁, h₂, h₃, early_new h, early_ζ h] }
  have old : bitsOf F.coefficients ≤ bitsOf F'.coefficients := bitsOf_le fun i => bit_mem_bitsOf F'.coefficients (.inl i)
  have fresh : bitsOf new ≤ bitsOf F'.coefficients := bitsOf_le fun i => bit_mem_bitsOf F'.coefficients (.inr i)
  have kept (ω) {j} (hj : j < F.k) : F'.part ω j = (piece (F.part ω j)).2 := ite_eq_right hj.ne
  have last (ω) : F'.part ω F.k = (χ (ζ ω.2) (x ω)).2 := ite_eq_left rfl
  refine ⟨F', ⟨rfl, fun i e => mul_le_mul' (Poly.mono le_rfl old) (Via.le_via fun ω ω' h => ?_), fun i e g hg => ?_⟩, rfl, rfl, ?_, ?_⟩
  · obtain ⟨row, h⟩ := F'.sees_eq.1 h
    refine F.sees_eq.2 ⟨row, fun hi => ?_⟩
    obtain ⟨rest, parts⟩ := h (Nat.lt_succ_of_lt hi)
    have rest := hcode rest
    simp only [Prod.mk.injEq] at rest
    have same : χ (ζ ω.2) (x ω) = χ (ζ ω'.2) (x ω') :=
      Prod.ext rest.1 ((last ω).symm.trans ((parts F.k (Nat.lt_succ_self _) hi.ne').trans (last ω')))
    rw [row] at same
    exact ⟨rest.2.2, fun j hj ne => whole _ _ (Prod.ext (funext fun n => congrFun (congrFun (inj _ same) n) ⟨j, hj⟩)
      ((kept ω hj).symm.trans ((parts j (Nat.lt_succ_of_lt hj) ne).trans (kept ω' hj)))) (congrFun rest.2.1 ⟨j, hj⟩)⟩
  · obtain ⟨v, hv, eq⟩ := products (fun j => ⟨i j % F.k, Nat.mod_lt _ hk⟩) e g fun j =>
      mul_le_mul' le_rfl (Via.le_via (v := F.sees (i j)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        obtain ⟨pieces, ⟨keeps, leaves, rest⟩, row⟩ := h
        exact F.sees_eq.2 ⟨row, fun hi => ⟨rest, fun n hn ne => whole _ _ (Prod.ext (funext fun j' =>
          without_eq.1 (congrFun pieces j') ⟨n, hn⟩ fun e => ne ((congrArg Fin.val e).trans (Nat.mod_eq_of_lt hi)))
            (congrFun keeps ⟨n, hn⟩)) (congrFun leaves ⟨n, hn⟩)⟩⟩) (hg j)
    refine ⟨v, mul_le_mul' (Poly.mono le_rfl (sup_le old fresh)) (Via.le_via fun ω ω' h => ?_) hv, eq⟩
    obtain ⟨row, h⟩ := F'.sees_eq.1 h
    obtain ⟨rest, parts⟩ := h (Nat.lt_succ_self _)
    have rest := hcode rest
    simp only [Prod.mk.injEq] at rest ⊢
    refine ⟨?_, ⟨funext fun j => (kept ω j.2).symm.trans ((parts j (Nat.lt_succ_of_lt j.2) j.2.ne).trans (kept ω' j.2)), rest.2⟩, row⟩
    have same := rest.1
    rw [row] at same ⊢
    exact det _ _ _ same
  · show (F.k + 1) * a + (5 * (F.k * b) - a + 1 + (F.k * (F.a - (5 * b + a)) + F.m)) ≤ F.k * F.a + F.m + 1
    rw [add_one_mul]
    omega
  · exact Fintype.card_sum.trans_le (Nat.add_le_add_left few _)

end Frame

end NearLinearGoldreich.Shortening
