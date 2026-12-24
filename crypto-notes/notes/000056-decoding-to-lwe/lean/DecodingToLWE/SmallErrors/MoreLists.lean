import DecodingToLWE.SmallErrors.ManySamples
import DecodingToLWE.SmallErrors.Statement
import DecodingToLWE.Tools.MakeRegular
import DecodingToLWE.Translation.RegularSecrets

/-! # The dimension and the weight of the secret (Step 5 of Proposition 11.1)

Cut every list into short ones, and add empty lists. Each of these holds at most one chosen entry, so Lemma 7.2 makes the secret
regular again. In this way the secret gets any length and weight that leave enough room. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical
local prefix:max "#" => Fintype.card

/-- The entries of the old lists are dealt out to `w` new lists, at most `b` to each. Entry 0 of a new list is chosen if none of
its other entries is. Some of the equations without errors may be dropped. -/
theorem split_lists [Subroutines] {Q w b K a : ℕ} [NeZero Q] {M l l' I V : Type} [Fintype M] [Fintype l] [Fintype l'] [Fintype I]
    [Fintype V] [Nonempty V] {ζ : Law (M → ZMod Q)} (h : ProgramHard (regularEquations I V l ζ).adv (K ^ (a + 30))) (pos : 0 < b)
    (enough : #I * (#V / b + 1) ≤ w) (fewer : #l' ≤ #l) (two : 2 ≤ K) (hQ : Q ≤ K) (hM : #M ≤ K) (hl : #l' ≤ K) (hw : w ≤ K)
    (hb : b ≤ K) : ProgramHard (regularEquations (Fin w) (Fin (b + 1)) l' ζ).adv (K ^ a) := by
  obtain ⟨kept⟩ := Function.Embedding.nonempty_of_card_le fewer
  obtain ⟨list⟩ := Function.Embedding.nonempty_of_card_le (α := I × Fin (#V / b + 1)) (β := Fin w) (by simpa using enough)
  obtain ⟨cut⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin (#V / b + 1) × Fin b)
    (by simpa [mul_comm] using (Nat.lt_mul_div_succ #V pos).le)
  let drop : (M ⊕ l → ZMod Q) →+ (M ⊕ l' → ZMod Q) := AddMonoidHom.mk' (· ∘ Sum.map id kept) fun _ _ => rfl
  have errors (e : M → ZMod Q) : drop (Sum.elim e 0) = Sum.elim e 0 := funext fun i => by cases i <;> rfl
  let slot (p : I × V) : Fin w × Fin (b + 1) := (list (p.1, (cut p.2).1), (cut p.2).2.succ)
  have injective : Function.Injective slot := fun p q e =>
    have ⟨sameList, samePlace⟩ := Prod.mk.inj e
    have ⟨oldList, piece⟩ := Prod.mk.inj (list.injective sameList)
    Prod.ext oldList (cut.injective (Prod.ext piece (Fin.succ_inj.1 samePlace)))
  have atMostOne (x : I → V) (p q : I × V) (hp : regularVector x p = 1) (hq : regularVector x q = 1)
      (e : (slot p).1 = (slot q).1) : p = q := regularVector_unique x hp hq (Prod.mk.inj (list.injective e)).1
  have reduction := make_regular_noisy (gates (K ^ (a + 30))) _ _ _ _ _ drop slot (oneFromEach I V) (2 * (#M + #l') + 1)
    (Function.injective_id.sumMap kept.injective).surjective_comp_right injective
    ((Fn.id.reindex (r := Sum.map id kept)).le (by cost)) (Gates.addsVec _ Q (by poly) (by cost))
    (Gates.group _ (by poly) (by omega)) (Always.map fun x _ => ⟨(hasOnes_regularVector x).1, atMostOne x⟩)
    (fun _ => .inl ⟨0, fun ⟨_, e⟩ => Fin.succ_ne_zero _ (Prod.mk.inj e).2⟩) ζ (Sum.elim · 0)
  simp only [errors] at reduction
  exact h.tight reduction (by positivity) (by poly)

/-- With the errors `s.errors`, LWE is `K`-hard in every dimension `n` and for every weight `w` that are large enough. -/
def Sizes.LWEIsHard (𝒜 : Attackers) (s : Sizes) (K : ℕ) : Prop :=
  ∀ n m w l : ℕ, n ≤ K → m ≤ K → s.k * s.z ^ 3 ≤ n → 2 * s.z ≤ w → 2 * w ≤ n → l ≤ s.k →
    𝒜.DecisionHard (regularLWEWith (q := s.Q) (s.errors.map Nat.cast) n m w l) K (1 / K)

/-- **Step 5.** Here we also pass from programs to circuits. -/
theorem any_dimension {𝒜 : Attackers}
    (h : letI := 𝒜.subroutines; Asymptotically fun s K => ∀ m ≤ K, ProgramHard (withManySamples s m).adv K) :
    Asymptotically (Sizes.LWEIsHard 𝒜) := by
  letI := 𝒜.subroutines
  refine Asymptotically.step h (2 * 2000 + 30) fun s K below hard n m w l hn hm long many few hl => ?_
  have w_pos : 0 < w := by have := s.z_pos; omega
  obtain ⟨b, b_pos, length⟩ : ∃ b > 0, n / w = b + 1 :=
    have : 2 ≤ n / w := (Nat.le_div_iff_mul_le w_pos).2 few
    ⟨n / w - 1, by omega, by omega⟩
  have fits : w * (b + 1) ≤ n := length ▸ Nat.mul_div_le n w
  have full : n < w * (b + 1 + 1) := length ▸ Nat.lt_mul_div_succ n w_pos
  -- The old entries fill at most half of the new lists.
  have half : 2 * (s.z * (s.listLength / b)) ≤ w := Nat.le_of_mul_le_mul_right (c := b) (by
    have pieces : s.listLength / b * b ≤ 3 * s.k * s.z := Nat.div_mul_le_self _ _
    generalize s.listLength / b = p at pieces ⊢
    clear length
    linarith [Nat.mul_le_mul_left s.z pieces, Nat.mul_le_mul_left s.k (s.absorb 18 2 3), Nat.le_mul_of_pos_right w b_pos]) b_pos
  have hb : b ≤ K := by have := Nat.div_le_self n w; omega
  have hl' := hl.trans below.k
  have two := below.two
  have lists := split_lists (a := 2 * 2000) (w := w) (l' := Fin l) (hard m (by poly)) b_pos
    (by rw [Fintype.card_fin, Fintype.card_fin, mul_add]; omega) (by simpa only [Fintype.card_fin] using hl) two below.Q
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) (by omega) hb
  rw [pow_mul] at lists
  have square : K ≤ K ^ 2 := by poly
  exact Attackers.Indist.mono
    (Attackers.decisionHard_regular (V := Fin (b + 1)) (χ := (iid (s.errors.map Nat.cast) (Fin m)).map (Sum.elim · 0)) (.zmod s.Q)
      w_pos (by rwa [Fintype.card_fin]) (two.trans square) (below.Q.trans square) (by poly) (hn.trans square) lists)
    square (one_div_nat_le (by omega) square)

end DecodingToLWE.Lines
