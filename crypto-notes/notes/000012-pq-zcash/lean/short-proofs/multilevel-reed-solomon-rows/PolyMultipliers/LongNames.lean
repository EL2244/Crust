import PolyMultipliers.NamedLevels
/-! Long names: the first name goes into a small oracle. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels

lemma encard_fibres {α β : Type} {A : Set α} {Y : Set β} (f : α → β) {a b : ℕ} (hY : Y.encard ≤ a)
    (hf : ∀ g ∈ A, f g ∈ Y) (hb : ∀ y, {g ∈ A | f g = y}.encard ≤ b) : A.encard ≤ (a * b : ℕ) := by
  refine encard_le_of_finsets fun G hG => ?_
  have h1 : #(G.image f) ≤ a := by
    have := (Set.encard_le_encard (s := ↑(G.image f)) fun y hy => by
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hy
      exact hf g (hG hg)).trans hY
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at this
  refine (card_le_mul_card_image (f := f) G b fun y _ => ?_).trans
    ((Nat.mul_le_mul_left b h1).trans_eq (mul_comm _ _))
  have h2 : (↑({g ∈ G | f g = y} : Finset α) : Set α) ⊆ {g ∈ A | f g = y} := fun g hg =>
    ⟨hG (mem_filter.1 hg).1, (mem_filter.1 hg).2⟩
  have := (Set.encard_le_encard h2).trans (hb y)
  rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at this

variable {B K L W M R Ch Uu Ky Ξ Y Y' St O Msg Wit Q : Type} [Field B] [Field K] [Field L]
  [Algebra B K] [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Uu] [Fintype Ky]
  [Fintype Ξ] [Fintype Q] {Dom : Finset B} {s N As k r : ℕ}

lemma names_fit {Dom' : Finset B} {kt At : ℕ} (h : kt ≤ At) (Ut : R → Dom' → B) :
    {y : R → degreeLT B kt | At ≤ #{x : Dom' | ∀ i, ev (y i).1 x = Ut i x}}.encard ≤ pack Dom' At kt := by
  refine encard_le_pack (fun y : R → degreeLT B kt => {x : Dom' | ∀ i, ev (y i).1 x = Ut i x}) h
    (fun _ h => h) fun y _ y' _ hc => ?_
  funext i
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_ev (deg_lt_mono (deg_sub_lt
    (mem_degreeLT.1 (y i).2) (mem_degreeLT.1 (y' i).2)) hc) fun x hx => ?_))
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hx
  rw [ev_sub, hx.1 i, hx.2 i, sub_self]

theorem long_sound {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]} {Dom' : Finset B}
    {ℳ ℳ' d Θ kt At : ℕ} {ε εh εk εp : ℝ≥0} {name : Uu → Resp K M s N → R → degreeLT B kt}
    {name₂ : Ky → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L} {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : Solver k r Dom W M) (hN : N ≤ As) (hd : 0 < d) (h₁ : FewLive Off z N As k r ℳ ε)
    (hh : KeepsRank K name d εh) (hk : KeepsRank K name₂ d εk) (hp : KeepsRank K name' 1 εp)
    (hA : kt ≤ At) (hℳ : pack Dom' At kt * ⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊ ≤ ℳ')
    (hΘ : As - 1 ≤ Θ) (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st)
      ((π st).bind fun o => .send Msg fun m => .done (fin o m))) :
    (longLevel Off Dom' (ε + ℳ.choose (d + 1) * εh) z name (ℳ'.choose (d + 1) * εk) name₂
      (⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * εp) name' π).RBR fun p =>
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
  let G : Set (Resp K M s N) :=
    {g ∈ live N As U₀ U (z c.1) | At ≤ #{x : Dom' | ∀ i, ev (name c.2 g i).1 x = Ut i x}}
  have hG : G.encard ≤ ℳ' := by
    refine (encard_fibres (name c.2) (names_fit hA Ut) (fun g hg => hg.2) fun y => ?_).trans
      (Nat.cast_le.2 hℳ)
    refine le_trans (Set.encard_le_encard ?_) (flat_count hN (Set.sep_subset _ _) (h3 y))
    exact fun g hg => ⟨hg.1.1, hg.2⟩
  refine ⟨_, (names_flat hd εk.2 hk hG).trans_eq (by simp), fun κ hκ y => ?_⟩
  have h4 : {g ∈ G | name₂ κ g = y} ⊆ live N As U₀ U (z c.1) := fun g hg => hg.1.1
  refine ⟨_, (names_separate εp.2 hp (flat_count hN h4 (not_le.1 fun e => hκ ⟨y, e⟩))).trans_eq
    (by simp), fun ξ hξ y' st => (Proto.rbr_bind _ _).2 ?_⟩
  have hl : ∀ o (f : Resp K M s N × Msg), Stage.Valid ⟨st, U₀, U, z c.1,
      fun g => name₂ κ g = y ∧ name' ξ g = y', o⟩ fin Θ f → f.1 ∈ live N As U₀ U (z c.1) :=
    fun o f ⟨_, T, a, b⟩ => le_trans (by omega) (card_le_card fun x hx => (b.2 x hx).1)
  by_cases hg : ∃ g ∈ G, (name₂ κ g = y ∧ name' ξ g = y') ∧
    ¬ ∃ w ∈ Rd (A.fracs U (agree U₀ U (z c.1) fun a c => g a c)), Rel st w
  swap
  · refine Proto.rbr_of_forall (fun o => ?_) _
    exact fun f hf ht => by_contra fun hw => hg ⟨f.1, ⟨hl o f hf, ht⟩, hf.1, hw⟩
  obtain ⟨g, g1, g2, g3⟩ := hg
  have hF := A.spec _ _ (h2 _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl g1.1)
  refine ((Proto.rbr_bind _ _).1 (hπ st _ hF.isFr g3)).mono fun o ho => ?_
  rintro ⟨g', m⟩ hf ht
  obtain rfl : g' = g := not_not.1 hξ ⟨⟨hl o _ hf, ht⟩, hf.1.1⟩ ⟨g1, g2.1⟩ (hf.1.2.trans g2.2.symm)
  obtain ⟨T, t1, t2⟩ := State.few_of_fracs (p := ⟨st, U, _, fin o m⟩) hF (ho m)
  obtain ⟨-, T', a, b⟩ := hf
  exact absurd ((card_le_card (coe_subset.1 (t2 _ b))).trans t1) (not_le.2 a)

theorem keepsRank_rows {V : Type} [AddCommGroup V] [Module K V] {name : Uu → V → Y} {d : ℕ} {ε : ℝ}
    (h : KeepsRank K name d ε) {enc : Y → Y'} (he : enc.Injective) :
    KeepsRank K (fun u g => enc (name u g)) d ε :=
  fun g₀ g hg => (Pr_mono fun _ hu a => he (hu a)).trans (h g₀ g hg)

theorem long_points {Dom' : Finset B} {Θ At : ℕ} {εq εq' : ℝ} {pts : Q → Set Dom} {pts' : Q → Set Dom'}
    (hq : LastRound pts Θ εq) (hq' : LastRound pts' (At - 1) εq')
    {p : Stage St K W M O Dom s N × (Resp K M s N → Finset Dom')} {fin : O → Msg → Final (W × M) L}
    {f : Resp K M s N × Msg} (h : ¬ (p.1.Valid fin Θ f ∧ At ≤ #(p.2 f.1))) :
    Pr (fun q => (p.1.named f.1 ∧ (p.1.state fin f).accepts (pts q)) ∧ pts' q ⊆ p.2 f.1) ≤
      max εq εq' := by
  rcases not_and_or.1 h with h | h
  · exact (Pr_mono fun _ h => h.1).trans ((invalid_points hq h).trans (le_max_left _ _))
  · exact (Pr_mono fun _ h => h.2).trans ((hq' _ (by omega)).trans (le_max_right _ _))

theorem long_tables {F J : Type} [Field F] [Fintype F] [Algebra B F] [Fintype J] {Dom' : Finset B}
    {l n H Θ At : ℕ} {εq εq' : ℝ≥0} {pts : Q → Set Dom} {pts' : Q → Set Dom'}
    (hq : LastRound pts Θ εq) (hq' : LastRound pts' (At - 1) εq')
    (p : Stage St K W M O Dom s N × (Resp K M s N → Finset Dom')) (fin : O → Msg → Final (W × M) L)
    (read : Table B J H → Resp K M s N × Msg) (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      (p.1.named (read f).1 ∧ (p.1.state fin (read f)).accepts (pts q)) ∧ pts' q ⊆ p.2 (read f).1) :
    S1 (fun f => p.1.Valid fin Θ (read f) ∧ At ≤ #(p.2 (read f).1)) (handDown (max εq εq') w v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} :=
  handDown_tables idx w v fun f hf =>
    (Pr_mono (h f)).trans ((long_points hq hq' hf).trans_eq (NNReal.coe_max _ _).symm)
end PolyMultLevels
