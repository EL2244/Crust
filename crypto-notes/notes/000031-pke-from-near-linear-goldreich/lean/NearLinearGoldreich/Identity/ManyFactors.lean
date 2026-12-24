import NearLinearGoldreich.Identity.Protocol
import NearLinearGoldreich.Identity.Parameters
import ThreeXors.ThinTables.Tables.BlindTables

/-! # One digest for many factors (Lemma 13.6)

The sets that the factors ignore form a frame. We extend it five times, run the protocol, and remove the coefficients. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.Keys Pke.NormalForm

variable {A I K : Type} [Fintype I] [Fintype K] {L : Layout} {B d a : ℕ} {E : K → Finset I}

/-- Disjoint sets of address bits form a frame. -/
theorem exists_frame (L : Layout) (disjoint : Pairwise fun l l' => Disjoint (E l) (E l')) (long : ∀ l, a ≤ #(E l)) :
    ∃ (F : Frame (I → F2) L) (i : K → ℕ), F.k = Fintype.card K ∧ F.a = a ∧ F.t = 0 ∧ F.length = Fintype.card I ∧
      Fintype.card F.Index = 0 ∧ ∀ l (h : L.Row → Table I), (∀ y, h y ∈ Bl (E l)) → (fun ω => h ω.2 ω.1) ∈ Via (F.sees (i l)) := by
  classical
  choose D sub card using fun l => exists_subset_card_eq (long l)
  have total : #(univ.biUnion D) = Fintype.card K * a := by
    rw [card_biUnion fun l _ l' _ ne => (disjoint ne).mono (sub l) (sub l')]
    simp [card]
  have read {n : ℕ} (S : Finset I) (h : #S = n) : ∃ c : (I → F2) → V n, ∀ x x', c x = c x' → ∀ i ∈ S, x i = x' i :=
    let ⟨code, inj⟩ := exists_code (n := n) (S → F2) (by simp [h])
    ⟨fun x => code fun i => x i, fun x x' e i hi => congrFun (inj e) ⟨i, hi⟩⟩
  choose part hpart using fun l => read (D l) (card l)
  obtain ⟨rest, hrest⟩ := read (univ.biUnion D)ᶜ rfl
  let n := Fintype.equivFin K
  let F : Frame (I → F2) L := {
    k := Fintype.card K, a, m := _, t := 0, Index := Fin 0
    part := fun ω j => if h : j < Fintype.card K then part (n.symm ⟨j, h⟩) ω.1 else 0
    rest := fun ω => rest ω.1
    coefficients := fun _ => 0
    early := fun ω ω' h => by simp only [(upTo_eq.1 h).1] }
  refine ⟨F, fun l => n l, rfl, rfl, rfl, ?_, Fintype.card_fin 0, fun l h blind ω ω' e => ?_⟩
  · show Fintype.card K * a + #(univ.biUnion D)ᶜ = _
    rw [card_compl, ← total, Nat.add_sub_cancel' (card_le_univ _)]
  obtain ⟨row, e⟩ := F.sees_eq.1 e
  obtain ⟨rests, parts⟩ := e (n l).2
  show h ω.2 ω.1 = h ω'.2 ω'.1
  rw [row]
  refine blind _ _ _ fun c hc => ?_
  by_cases inside : ∃ l', c ∈ D l'
  · obtain ⟨l', hl'⟩ := inside
    have same := parts (n l') (n l').2 fun e => hc (n.injective (Fin.ext e) ▸ sub l' hl')
    exact hpart l' _ _ (by simpa [F] using same) c hl'
  · exact hrest _ _ rests c (by simpa using inside)

/-- The sizes of a frame after q extensions, when j more are to come. -/
structure Frame.After (F : Frame A L) (B d W q j : ℕ) : Prop where
  pos : 0 < F.k
  parts : F.k ≤ B + q
  bits : F.a = (16 * W) ^ j * (5 * (d / B ^ 2))
  length : F.length ≤ d + B + q
  blocks : F.t ≤ q * B ^ 20
  coefficients : Fintype.card F.Index ≤ q * (B ^ 7 * (2 * d))

theorem Frame.After.next {F : Frame A L} {u W q j : ℕ} (h : F.After B d W q (j + 1)) (P : Large L B d)
    (tools : Tools L u W (B ^ 3) (2 * d) (B ^ 14)) (loss : W ≤ B) (lt : q < 5) :
    ∃ F' : Frame A L, F'.Extends F ((B ^ 3) ^ 6 * L.f) (B ^ 14 + 1) ∧ F'.After B d W (q + 1) j := by
  obtain ⟨pos, parts, bits, length, blocks, coefficients⟩ := h
  have large := P.large
  have self (i : ℕ) (h : i ≠ 0 := by omega) : B ≤ B ^ i := Nat.le_self_pow h B
  have hu : 3 * u + 1 ≤ W := (Nat.le_self_pow (by omega) _).trans tools.loss
  have least : d / B ^ 2 ≤ (16 * W) ^ j * (5 * (d / B ^ 2)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have lists : F.k ^ 5 * W ≤ B ^ 7 := calc
    _ ≤ (2 * B) ^ 5 * B := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 5) loss
    _ = 32 * B ^ 6 := by ring
    _ ≤ _ := by have := absorb_pow large 6 7; omega
  have teams : F.k ^ 5 * W * (B ^ 3) ^ 4 ≤ B ^ 19 := (Nat.mul_le_mul_right _ lists).trans_eq (by ring)
  have rate : F.k * W ≤ 2 * B ^ 2 := (Nat.mul_le_mul (show F.k ≤ 2 * B by omega) loss).trans_eq (by ring)
  obtain ⟨F', next, bits', blocks', length', coefficients'⟩ := F.exists_extension tools (a := (16 * W) ^ j * (5 * (d / B ^ 2)))
    (s := (q + 1) * B ^ 20) pos (Nat.pow_pos (by omega))
    ((((Nat.le_mul_of_pos_right _ P.pos').trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))).trans P.saving).trans least)
    (le_trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)) (P.pow_le.trans least))
    (by rw [bits, pow_succ' (16 * W), mul_assoc (16 * W) ((16 * W) ^ j)]) (by have := absorb_pow large 2 3; omega)
    (by have := P.pow_le.trans (Nat.div_le_self ..); have := absorb_pow large 37 38; have := self 37; omega)
    (by have := absorb_pow large 19 20; have := self 19; rw [add_one_mul]; omega)
    (le_trans ((Nat.mul_le_mul_right _ (by omega)).trans (absorb_pow large 20 40)) P.short)
  have count := next.count
  have := Nat.mul_le_mul_right (2 * d) lists
  exact ⟨F', next, by omega, by omega, bits', by omega, blocks'.le, by rw [add_one_mul]; omega⟩

/-- **Lemma 13.6.** A product of up to B factors that ignore disjoint sets of d/B bits is one lookup, at a digest that is
shorter by 3d/B² bits, plus a simple function. -/
theorem many_factors (P : Large L B d) (short : Fintype.card I ≤ d + B) (few : Fintype.card K ≤ B)
    (disjoint : Pairwise fun l l' => Disjoint (E l) (E l')) (long : ∀ l, d ≤ B * #(E l)) :
    ∃ ζ : (I → F2) × L.Row → V (d - 3 * (d / B ^ 2)), Early (5 * B ^ 20) (B ^ 36 * L.f) ζ ∧
      ∀ h : K → L.Row → Table I, (∀ l y, h l y ∈ Bl (E l)) → ∃ v ∈ Via (fun ω => (ζ ω, ω.2)) ⊔ Lin (I → F2) L,
        ∃ c, (Cyl withoutShort).At (B ^ 31) c ∧ (∏ l, fun ω : (I → F2) × L.Row => h l ω.2 ω.1) = v + c := by
  have large := P.large
  rcases isEmpty_or_nonempty K with _ | _
  · exact ⟨fun _ => 0, fun _ _ _ => rfl, fun h _ => ⟨1, Submodule.mem_sup_left fun _ _ _ => rfl, 0, Filtration.zero _, by simp⟩⟩
  obtain ⟨u, W, tools, loss⟩ := P.tools
  have hW : W ≤ B := by have := Nat.le_self_pow (show 5 ≠ 0 by omega) (16 * W); omega
  -- Step 1: five changes of variables.
  obtain ⟨F₀, i, parts, bits, blocks, length, none, ignores⟩ := exists_frame L disjoint (a := (16 * W) ^ 5 * (5 * (d / B ^ 2))) fun l => by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ loss).trans (Nat.le_of_mul_le_mul_left (le_trans ?_ (long l)) (by omega))
    rw [← mul_assoc, ← sq]
    exact Nat.mul_div_le ..
  have s₀ : F₀.After B d W 0 5 := ⟨parts ▸ Fintype.card_pos, by omega, bits, by omega, by omega, by omega⟩
  obtain ⟨F₁, e₁, s₁⟩ := s₀.next (j := 4) P tools hW (by omega)
  obtain ⟨F₂, e₂, s₂⟩ := s₁.next (j := 3) P tools hW (by omega)
  obtain ⟨F₃, e₃, s₃⟩ := s₂.next (j := 2) P tools hW (by omega)
  obtain ⟨F₄, e₄, s₄⟩ := s₃.next (j := 1) P tools hW (by omega)
  obtain ⟨F₅, e₅, s₅⟩ := s₄.next (j := 0) P tools hW (by omega)
  replace s₅ : F₅.After B d W 5 0 := s₅
  -- Step 4: the digest is the last frame without its last part, together with a short digest for the coefficients.
  have early (ω ω') (h : upTo F₅.t 0 ω = upTo F₅.t 0 ω') : F₅.part ω = F₅.part ω' ∧ F₅.rest ω = F₅.rest ω' ∧
    F₅.coefficients ω = F₅.coefficients ω' := by simpa only [Prod.mk.injEq] using F₅.early h
  let z (ω) := (fun j : Fin F₄.k => F₅.part ω j, F₅.rest ω)
  have hz : Early F₅.t 0 z := fun ω ω' h => by simp only [z, (early ω ω' h).1, (early ω ω' h).2.1]
  have hp : Early F₅.t 0 F₅.coefficients := fun ω ω' h => (early ω ω' h).2.2
  obtain ⟨ζ, hζ, removed⟩ := coefficients_on_fresh_blocks (s' := B ^ 36 * L.f) (P.coefficients (Fintype.card F₅.Index) (B ^ 35 * L.f)
    (s₅.coefficients.trans (by have := absorb large 7 9 d; rw [mul_left_comm (B ^ 7)]; omega))) (le_of_eq (by ring))
    (le_trans (by have := absorb large 36 40 L.f; omega) P.long) hp hz
  obtain ⟨code, inj⟩ := exists_code (n := d - 3 * (d / B ^ 2)) _ ((card_pair (card_strings (B ^ 35 * L.f * B * L.f'))
    (card_pair (card_words F₄.k F₅.a) (card_strings F₅.m))).trans_le (Nat.pow_le_pow_right two_pos (by
      have length := s₅.length
      have bits := s₅.bits
      have := (absorb large 36 38 (L.f * L.f')).trans P.saving
      have := (absorb_pow large 1 38).trans P.pow_le
      rw [Frame.length, e₅.count, add_one_mul] at length
      rw [show B ^ 35 * L.f * B * L.f' = B ^ 36 * (L.f * L.f') by ring]
      rw [pow_zero, one_mul] at bits
      rw [pow_one] at this
      omega)))
  refine ⟨fun ω => code (ζ ω.2 (F₅.coefficients ω), z ω), fun ω ω' h => ?_, fun h blind => ?_⟩
  · simp only [hζ.mono s₅.blocks le_rfl h, hp.mono s₅.blocks (Nat.zero_le _) h, hz.mono s₅.blocks (Nat.zero_le _) h]
  -- Steps 2 and 3: the protocol.
  obtain ⟨v, hv, c, hc, eq⟩ := product_in_last_space e₁ e₂ e₃ e₄ e₅ (by omega) few fun l => ignores l (h l) (blind l)
  have degree : (5 * B ^ 16 + 6) * ((B ^ 3) ^ 6 * L.f) ≤ B ^ 35 * L.f := calc
    _ = 5 * (B ^ 34 * L.f) + 6 * (B ^ 18 * L.f) := by ring
    _ ≤ _ := by have := absorb large 34 35 L.f; have := absorb large 18 35 L.f; omega
  have count : B ^ 16 * (B ^ 14 + 1 + 2) + 1 ≤ B ^ 31 := calc
    _ = B ^ 30 + 3 * B ^ 16 + 1 := by ring
    _ ≤ _ := by have := absorb_pow large 30 31; have := absorb_pow large 16 31; have := Nat.pow_pos (n := 16) (show 0 < B by omega); omega
  have last : Via (F₅.sees F₄.k) ≤ Via fun ω => (z ω, ω.2) := Via.le_via fun ω ω' h => by
    simp only [z, Prod.mk.injEq] at h
    exact F₅.sees_eq.2 ⟨h.2, fun _ => ⟨h.1.2, fun j hj ne => congrFun h.1.1 ⟨j, by have := e₅.count; omega⟩⟩⟩
  have coded : Via (fun ω => (ζ ω.2 (F₅.coefficients ω), z ω, ω.2)) ≤ Via fun ω => (code (ζ ω.2 (F₅.coefficients ω), z ω), ω.2) :=
    Via.le_via fun ω ω' h => have e := Prod.mk.inj (inj (Prod.mk.inj h).1); Prod.ext e.1 (Prod.ext e.2 (Prod.mk.inj h).2)
  exact ⟨v, sup_le_sup coded le_rfl (removed (mul_le_mul' (Poly.mono degree le_rfl) last hv)), c, (Cyl _).mono hc count, eq⟩

end NearLinearGoldreich.Shortening
