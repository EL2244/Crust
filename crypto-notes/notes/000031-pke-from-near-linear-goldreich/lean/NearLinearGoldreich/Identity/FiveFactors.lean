import NearLinearGoldreich.Identity.Product
import NearLinearGoldreich.Identity.FreshBlocks

/-! # One digest for five factors (Lemma 13.5, first half)

There are k parts of the address, and each is cut into five pieces. A product of five factors, each of which ignores a
whole part, is reduced to shorter lists by Lemma 13.1: the j-th factor uses the j-th piece of its part. The lists for all
choices of the five parts then get one digest by Lemma 13.2. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {A α : Type} {L : Layout} {u Q d Λ W k a b t s : ℕ}

/-- The tools are available for strings of up to d bits. A product of five factors loses a factor W in the number of
ignored bits, and one use of a tool leaves 2^Λ cylinder intersections. -/
structure Tools (L : Layout) (u W Q d Λ : ℕ) : Prop where
  pos : 0 < u
  loss : (3 * u + 1) ^ 5 ≤ W
  referee : ∀ l, 0 < l → l ≤ d → HasReferee u l
  digest : ∀ m m', m ≤ d → m + m / Q + Q ^ 4 ≤ m' → HasDigest Q L.f m m'
  low : ∀ {A : Type} {g : A × L.Row → F2}, g ∈ Low A L (Q ^ 4) → (Cyl withoutShort).At Λ g
  few : W ≤ 2 ^ Λ

/-- Lemma 13.1 on fresh blocks, for all choices of five parts at once. -/
theorem lists_for_five_factors (tools : Tools L u W Q d Λ) {l n : ℕ} (hl : 0 < l) (hf : L.f ≤ l) (long : W * l ≤ b) (le : b ≤ d)
    (short : 5 * (k * b) ≤ n + l) (room : t + 2 * u ≤ L.T) {x : A × L.Row → Fin 5 → Fin k → V b} {z : A × L.Row → α}
    {U : Submodule F2 (A × L.Row → F2)} (hx : Early t 0 x) (hz : Early t 0 z) (hU : U ≤ Via (upTo t 0)) :
    ∃ (J : Type) (_ : Fintype J) (list : L.Row → (Fin 5 → Fin k → V b) → J → V n), Fintype.card J ≤ k ^ 5 * W ∧
      (Early (t + 2 * u) 0 fun ω : A × L.Row => list ω.2) ∧ ∀ (i : Fin 5 → Fin k) (e : ℕ) (g : Fin 5 → A × L.Row → F2),
        (∀ j, g j ∈ NormalForm.Poly e U * Via fun ω => (fun j' => without (i j) (x ω j'), z ω, ω.2)) →
        ∃ v ∈ ⨆ a, NormalForm.Poly (5 * e) U * Via fun ω => (list ω.2 (x ω) a, z ω, ω.2), ∃ c, (Cyl withoutShort).At Λ c ∧ ∏ j, g j = v + c := by
  obtain ⟨team, O, other, early, all, player⟩ := exists_short_team A (Fin u ⊕ Fin u) (t := t) (s := t + 2 * u) 0 (by simp; omega) room
  let blocks (y : L.Row) : Team u L.f := (fun j => team y (.inl j), fun j => team y (.inr j))
  let S : Setting (A × L.Row) ((Fin 5 → Fin k → V b) × Team u L.f) :=
    { vars := fun ω => (x ω, blocks ω.2), further := fun ω => (z ω, other ω.2), U }
  have players : S.HasPlayers withoutShort := by
    constructor <;> intro j
    · obtain ⟨i, -, knows⟩ := player (.inl j)
      refine ⟨i, hU.trans (Via.le_via fun ω ω' h => (knows ω ω' h).1), fun ω ω' h => ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := knows ω ω' h
      exact ⟨Prod.ext (hx h₁) (Prod.ext (without_eq.2 fun j' ne => h₃ _ (by simpa using ne)) (funext fun j' => h₃ _ (by simp))),
        Prod.ext (hz h₁) h₂⟩
    · obtain ⟨i, -, knows⟩ := player (.inr j)
      refine ⟨i, hU.trans (Via.le_via fun ω ω' h => (knows ω ω' h).1), fun ω ω' h => ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := knows ω ω' h
      exact ⟨Prod.ext (hx h₁) (Prod.ext (funext fun j' => h₃ _ (by simp)) (without_eq.2 fun j' ne => h₃ _ (by simpa using ne))),
        Prod.ext (hz h₁) h₂⟩
  have count : (2 * u + 1) ^ (3 + 2) ≤ W := (Nat.pow_le_pow_left (by omega) 5).trans tools.loss
  choose J _ list few eq using fun i : Fin 5 → Fin k => few_factors (n := n) (t := 3) players
    (fun l pos h => tools.referee l pos (h.trans le)) tools.pos hl hf le_rfl (fun x j => x j (i j)) (fun x j => without (i j) (x j))
    ((Nat.mul_le_mul_right _ tools.loss).trans long)
    (Fits.pi (n := k * b - b) fun j => Fits.without (i j) fun p : (Fin 5 → Fin k → V b) × Team u L.f => p.1 j)
    (by have := Nat.le_mul_of_pos_left b (i 0).pos; omega)
  refine ⟨Σ i, J i, inferInstance, fun y x a => list a.1 a.2 (x, blocks y), ?_, fun ω ω' h => by simp only [blocks, early h],
    fun i e g hg => ?_⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_card_nsmul univ _ W fun i _ => (few i).trans count
  obtain ⟨v, hv, c, hc, eq⟩ := eq i e g fun j => mul_le_mul' le_rfl (Via.le_via (v := fun ω => (fun j' => without (i j) (x ω j'), z ω, ω.2))
    fun ω ω' h => by
      simp only [S, blocks, Prod.mk.injEq] at h ⊢
      obtain ⟨⟨chosen, rest, first, second⟩, same, others⟩ := h
      refine ⟨funext fun j' => without_eq.2 fun i' ne => ?_, same, all _ _ (funext (Sum.rec (congrFun first) (congrFun second))) others⟩
      by_cases hi : i' = i j'
      · exact hi ▸ without_eq.1 chosen j' fun e => ne (e ▸ hi)
      · exact without_eq.1 (congrFun rest j') i' hi) (hg j)
  refine ⟨v, ?_, c, hc.mono (count.trans tools.few), eq⟩
  suffices le : (⨆ j, S.View (5 * e) fun p => (list i j p, p.2)) ≤
    ⨆ a : Σ i, J i, NormalForm.Poly (5 * e) U * Via fun ω => (list a.1 a.2 (x ω, blocks ω.2), z ω, ω.2) from le hv
  refine iSup_le fun j => le_iSup_of_le ⟨i, j⟩ (mul_le_mul' le_rfl (Via.le_via fun ω ω' h => ?_))
  simp only [S, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1, by rw [h.2.2]⟩, h.2.1, by rw [h.2.2]⟩

/-- One digest, a bits shorter than the k parts together, serves all products of five factors. The price is a few more
coefficients. -/
theorem digest_for_five_factors (tools : Tools L u W Q d Λ) (hk : 0 < k) (hQ : 0 < Q) (hf : L.f ≤ a) (ha : Q ^ 4 ≤ a)
    (hb : b = W * (3 * a)) (rate : 15 * (k * W) ≤ Q) (le : 5 * (k * b) ≤ d) (room : t + 2 * u + k ^ 5 * W * Q ^ 4 ≤ s) (hs : s ≤ L.T)
    {x : A × L.Row → Fin 5 → Fin k → V b} {z : A × L.Row → α} {U : Submodule F2 (A × L.Row → F2)} (hx : Early t 0 x) (hz : Early t 0 z)
    (hU : U ≤ Via (upTo t 0)) :
    ∃ (I : Type) (_ : Fintype I) (new : A × L.Row → I → F2) (ζ : L.Row → (Fin 5 → Fin k → V b) → V (5 * (k * b) - a)),
      Fintype.card I ≤ k ^ 5 * W * d ∧ Early s 0 new ∧ (Early s 0 fun ω : A × L.Row => ζ ω.2) ∧
      ∀ (i : Fin 5 → Fin k) (e : ℕ) (g : Fin 5 → A × L.Row → F2),
        (∀ j, g j ∈ NormalForm.Poly e U * Via fun ω => (fun j' => without (i j) (x ω j'), z ω, ω.2)) →
        ∃ v ∈ NormalForm.Poly (5 * e + Q ^ 6 * L.f) (U ⊔ bitsOf new) * Via fun ω => (ζ ω.2 (x ω), z ω, ω.2),
          ∃ c, (Cyl withoutShort).At (Λ + 1) c ∧ ∏ j, g j = v + c := by
  have pos : 0 < a := (Nat.pow_pos hQ).trans_le ha
  have piece := Nat.le_mul_of_pos_left b hk
  have saving : 3 * a ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) tools.loss)
  -- The lists save 3a bits, and their digest gives back at most 2a.
  obtain ⟨J, _, list, few, early, reduce⟩ := lists_for_five_factors tools (l := 3 * a) (n := 5 * (k * b) - 3 * a) (by omega) (by omega)
    hb.ge (by omega) (by omega) (by omega) hx hz hU
  have excess : (5 * (k * b) - 3 * a) / Q ≤ a := Nat.div_le_of_le_mul ((Nat.sub_le ..).trans
    (le_trans (le_of_eq (by rw [hb]; ring)) (Nat.mul_le_mul_right a rate)))
  have lists : Early (t + 2 * u) 0 fun ω => list ω.2 (x ω) := fun ω ω' h => by
    simp only [early h, hx.mono (Nat.le_add_right t (2 * u)) le_rfl h]
  obtain ⟨ζ, early', stands⟩ := digest_on_fresh_blocks (tools.digest (5 * (k * b) - 3 * a) (5 * (k * b) - a) (by omega) (by omega))
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _).trans room) hs lists (hz.mono (Nat.le_add_right ..) le_rfl)
  refine ⟨J × Fin _, inferInstance, fun ω i => list ω.2 (x ω) i.1 i.2, fun y x => ζ y (list y x),
    by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul few (by omega),
    fun ω ω' h => by simp only [lists.mono (s := s) (by omega) le_rfl h],
    fun ω ω' h => by simp only [early' h, early.mono (s := s) (by omega) le_rfl h], fun i e g hg => ?_⟩
  obtain ⟨v, hv, c, hc, eq⟩ := reduce i e g hg
  have le : (⨆ j, NormalForm.Poly (5 * e) U * Via fun ω => (list ω.2 (x ω) j, z ω, ω.2)) ≤
      NormalForm.Poly (5 * e + Q ^ 6 * L.f) (U ⊔ bitsOf fun ω (i : J × Fin _) => list ω.2 (x ω) i.1 i.2) *
        Via (fun ω => (ζ ω.2 (list ω.2 (x ω)), z ω, ω.2)) ⊔ Low A L (Q ^ 4) := iSup_le fun j =>
    (stands _ (Via.poly_le (fun g hg => Early.mono (hU hg) (Nat.le_add_right ..) le_rfl) _) j).trans (sup_le_sup (mul_le_mul'
      ((mul_le_mul' (Poly.mono le_rfl le_sup_left) (Poly.mono le_rfl (le_sup_of_le_right (bitsOf_le fun i =>
        bit_mem_bitsOf (fun ω (i : J × Fin _) => list ω.2 (x ω) i.1 i.2) (j, i))))).trans (Poly.mul_le _)) le_rfl) le_rfl)
  obtain ⟨v', hv', r, hr, rfl⟩ := Submodule.mem_sup.1 (le hv)
  exact ⟨v', hv', r + c, (Cyl _).add (tools.low hr) hc, by rw [eq, add_assoc]⟩

end NearLinearGoldreich.Shortening
