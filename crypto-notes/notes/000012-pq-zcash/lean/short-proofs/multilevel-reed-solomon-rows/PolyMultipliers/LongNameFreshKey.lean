import PolyMultipliers.OracleProofDefinitions
import PolyMultipliers.LongNames
/-! Long names: the fresh key hashes the first name. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K L W M R Ch Uu Ky Ξ Y Y' St O Msg Wit Q : Type} [Field B] [Field K] [Field L]
  [Algebra B K] [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Uu] [Fintype Ky]
  [Fintype Ξ] [Fintype Q] {Dom : Finset B} {s N As k r : ℕ}

theorem long_sound_name [Fintype R] {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]}
    {Dom' : Finset B} {ℳ ℳ' d d' Θ kt At : ℕ} {ε εh εk εp : ℝ≥0}
    {name : Uu → Resp K M s N → Resp B R 1 kt} {hash : Ky → Resp B R 1 kt → Y}
    {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L} {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : Solver k r Dom W M) (hN : N ≤ As) (hd : 0 < d) (hd' : 0 < d')
    (h₁ : FewLive Off z N As k r ℳ ε) (hh : KeepsRank K name d εh) (hk : KeepsRank B hash d' εk)
    (hp : KeepsRank K name' 1 εp) (hA : kt ≤ At) (hℳ : pack Dom' At kt ≤ ℳ')
    (hΘ : As - 1 ≤ Θ) (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st)
      ((π st).bind fun o => .send Msg fun m => .done (fin o m))) :
    (longLevel' Off Dom' (ε + ℳ.choose (d + 1) * εh) z name (ℳ'.choose (d' + 1) * εk) hash
      ((⌊(((#Dom' - kt + 1) / (At - kt + 1) : ℝ)) ^ (d' - 1)⌋₊ *
        ⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊).choose 2 * εp) name' π).RBR fun p =>
      ∀ f, p.1.Valid fin Θ f → At ≤ #(p.2 f.1) →
        ∃ w ∈ Rd (A.fracs p.1.U (p.1.state fin f).S), Rel p.1.st w := by
  rintro ⟨⟨U₀, hU⟩, U⟩
  refine ⟨fun c => ¬ (ForAllResponses N As U₀ U (z c.1) (CommonDenom k r U) ∧ ∀ y,
    finrank K (vectorSpan K {g ∈ live N As U₀ U (z c.1) | name c.2 g = y}) < d), ?_, fun c hc Ut => ?_⟩
  · refine (Pr_prod_le (Bad := fun χ => ¬ (ForAllResponses N As U₀ U (z χ) (CommonDenom k r U) ∧
      (live N As U₀ U (z χ)).encard ≤ ℳ)) (q := ℳ.choose (d + 1) * εh) zero_le_one (by positivity)
      (fun _ _ => Pr_le_one _) fun χ hχ => le_trans ?_
        (names_flat hd εh.2 hh (not_not.1 hχ).2)).trans ?_
    · apply Pr_mono
      exact fun u hu => by_contra fun h => hu ⟨(not_not.1 hχ).1, fun y => not_le.1 fun e => h ⟨y, e⟩⟩
    · push_cast
      linarith [h₁ U₀ hU U]
  obtain ⟨h2, h3⟩ := not_not.1 hc
  let Ns : Set (Resp B R 1 kt) := live kt At Ut (0 : Empty → R → Dom' → B) 0
  have hNs : Ns.encard ≤ ℳ' := (live_le hA).trans (Nat.cast_le.2 hℳ)
  have fit : ∀ v : Resp B R 1 kt, At ≤ #{x : Dom' | ∀ a i, ev (v a i).1 x = Ut a i x} → v ∈ Ns :=
    fun v h => h.trans (card_le_card fun x hx => mem_agree.2 fun a i => by
      simpa using (mem_filter.1 hx).2 a i)
  refine ⟨_, (names_flat hd' εk.2 hk hNs).trans_eq (by simp), fun κ hκ y => ?_⟩
  let G : Set (Resp K M s N) :=
    {g ∈ live N As U₀ U (z c.1) | name c.2 g ∈ Ns ∧ hash κ (name c.2 g) = y}
  have hG := encard_fibres (A := G) (name c.2) (flat_count hA (Set.sep_subset Ns fun v => hash κ v = y)
    (not_le.1 fun e => hκ ⟨y, e⟩)) (fun g hg => hg.2) fun v => by
      refine le_trans (Set.encard_le_encard ?_) (flat_count hN (Set.sep_subset _ _) (h3 v))
      exact fun g hg => ⟨hg.1.1, hg.2⟩
  refine ⟨_, (names_separate εp.2 hp hG).trans_eq (by simp), fun ξ hξ y' st =>
    (Proto.rbr_bind _ _).2 ?_⟩
  have hl : ∀ o (f : Resp K M s N × Msg), Stage.Valid ⟨st, U₀, U, z c.1,
      fun g => hash κ (name c.2 g) = y ∧ name' ξ g = y', o⟩ fin Θ f → f.1 ∈ live N As U₀ U (z c.1) :=
    fun o f ⟨_, T, a, b⟩ => le_trans (by omega) (card_le_card fun x hx => (b.2 x hx).1)
  by_cases hg : ∃ g ∈ G, name' ξ g = y' ∧
    ¬ ∃ w ∈ Rd (A.fracs U (agree U₀ U (z c.1) fun a c => g a c)), Rel st w
  swap
  · refine Proto.rbr_of_forall (fun o => ?_) _
    exact fun f hf ht => by_contra fun hw => hg ⟨f.1, ⟨hl o f hf, fit _ ht, hf.1.1⟩, hf.1.2, hw⟩
  obtain ⟨g, g1, g2, g3⟩ := hg
  have hF := A.spec _ _ (h2 _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl g1.1)
  refine ((Proto.rbr_bind _ _).1 (hπ st _ hF.isFr g3)).mono fun o ho => ?_
  rintro ⟨g', m⟩ hf ht
  obtain rfl : g' = g := not_not.1 hξ ⟨hl o _ hf, fit _ ht, hf.1.1⟩ g1 (hf.1.2.trans g2.symm)
  obtain ⟨T, t1, t2⟩ := State.few_of_fracs (p := ⟨st, U, _, fin o m⟩) hF (ho m)
  obtain ⟨-, T', a, b⟩ := hf
  exact absurd ((card_le_card (coe_subset.1 (t2 _ b))).trans t1) (not_le.2 a)
end PolyMultLevels
