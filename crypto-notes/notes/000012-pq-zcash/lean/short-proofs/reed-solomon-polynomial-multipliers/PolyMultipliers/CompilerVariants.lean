import PolyMultipliers.CompilerVariantDefinitions
import PolyMultipliers.CompilerFacts
import PolyMultipliers.MainStatementBridges
/-! Two variants through the compiler, candidate columns and several provers, and block layouts for any `ν` and `κ`. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
variable {B K L W M Ch Q O St Wit : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s N k r As Θ : ℕ} {ε₁ εq : ℝ≥0}
  {z : Ch → Fin s → W → K[X]} {pts : Q → Set Dom}

lemma cand_tail {Col : Type} {row : Col → W → M → B} {fit : Dom → Finset Col} {S : Finset Dom}
    (hS : ∀ x, x ∈ S ↔ (fit x).Nonempty) (h3 : As ≤ #S → ∃ φ : W → M → RatFunc B, ∀ σ : Dom → Col,
      (∀ x ∈ S, σ x ∈ fit x) → CommonDenom k r (fun i c x => row (σ x) i c) S ∧
        ∀ D (P : W → M → B[X]), (∀ i, Frac k r S (fun c x => row (σ x) i c) D (P i)) →
          ∀ i c, φ i c = rat (P i c) / rat D)
    {π : Proto (Final (W × M) L)} {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    {st : St} (hπ : SoundForFractions k r Θ Rd (Rel st) π) (hq : LastRound pts (max (As - 1) Θ) εq)
    {pick : Finset Col → Col} (hpick : ∀ T, T.Nonempty → pick T ∈ T) (A : Solver k r Dom W M) :
    π.RBR fun o => (Proto.coin εq Q fun q => .send (Dom → Col) fun τ => .done ⟨st, o.ok ∧
      ∀ x ∈ pts q, τ x ∈ fit x ∧ ∀ E ∈ o.eqs, atPoint E x (fun i => row (τ x) i.1 i.2) = 0,
      Rd (A.fracs (fun i c x => row (pick (fit x)) i c) S)⟩).Knowledge Rel := by
  by_cases hw : ∃ w ∈ Rd (A.fracs (fun i c x => row (pick (fit x)) i c) S), Rel st w
  · refine Proto.rbr_of_forall (fun o => Proto.rbr_coin_of_forall fun q τ => ?_) _
    exact fun _ => hw
  by_cases hc : As ≤ #S
  swap
  · refine Proto.rbr_of_forall (fun o => ⟨_, hq S (by omega), fun q hb τ => ?_⟩) _
    exact fun ha => (hb fun x hx => (hS x).2 ⟨_, (ha.2 x hx).1⟩).elim
  obtain ⟨φ, hφ⟩ := h3 hc
  have key : ∀ σ : Dom → Col, (∀ x ∈ S, σ x ∈ fit x) → Frac k r S
      (fun (i : W × M) x => row (σ x) i.1 i.2) (A.D (fun i c x => row (σ x) i c) S)
      (A.P (fun i c x => row (σ x) i c) S) ∧
      A.fracs (fun i c x => row (σ x) i c) S = fun i => φ i.1 i.2 := fun σ hσ => by
    obtain ⟨a, b⟩ := hφ σ hσ
    have hF := A.spec _ S a
    exact ⟨hF, funext fun i => (b _ (fun i c => A.P _ S (i, c)) (fun i =>
      ⟨hF.ne, hF.degD, fun c => hF.degP (i, c), fun c => hF.eq (i, c)⟩) i.1 i.2).symm⟩
  have h0 := key (fun x => pick (fit x)) fun x hx => hpick _ ((hS x).1 hx)
  refine (hπ _ h0.1.isFr hw).mono fun o ho => ?_
  rcases ho with ho | ⟨E, hE, hwt, hne⟩
  · refine Proto.rbr_coin_of_forall fun q τ => ?_
    exact fun ha => (ho ha.1).elim
  have : ∀ x, ∃ v, (x ∈ S → v ∈ fit x) ∧ ((∃ v ∈ fit x, atPoint E x (fun i => row v i.1 i.2) = 0) →
      atPoint E x (fun i => row v i.1 i.2) = 0) := fun x => by
    by_cases h : ∃ v ∈ fit x, atPoint E x (fun i => row v i.1 i.2) = 0
    · obtain ⟨v, a, b⟩ := h
      exact ⟨v, fun _ => a, fun _ => b⟩
    · exact ⟨_, fun hx => hpick _ ((hS x).1 hx), fun q => (h q).elim⟩
  choose σ s1 s2 using this
  have h5 := key σ s1
  have h6 : atFracs E (A.fracs (fun i c x => row (σ x) i c) S) ≠ 0 := by
    rw [h5.2, ← h0.2]; exact hne
  refine ⟨_, hq _ ((zeros_le_wt h5.1 h6).trans (hwt.trans (le_max_right _ _))), fun q hb τ => ?_⟩
  exact fun ha => (hb fun x hx => mem_filter.2 ⟨(hS x).2 ⟨_, (ha.2 x hx).1⟩,
    s2 x ⟨_, (ha.2 x hx).1, (ha.2 x hx).2 E hE⟩⟩).elim

lemma choices_cnt {Col : Type} {cand : Dom → Finset Col} {n' j : ℕ} (h : ∑ x, #(cand x) ≤ n') {c : ℝ}
    (hc : (n' / #Dom) ^ j * (#Dom).choose j ≤ c ∨ n'.choose j ≤ c) : choices cand j ≤ c := by
  obtain ⟨a, b⟩ := choices_le cand j
  generalize ∑ x, #(cand x) = n at h a b
  refine hc.elim (a.trans ?_).trans (Nat.cast_le.2 (b.trans (Nat.choose_le_choose _ h))).trans
  gcongr

theorem cand_knowledge [Nonempty W] [Nonempty M] {Γ Col : Type} [Fintype Γ] {e κ n' : ℕ}
    {Xb : Fin e → K[X]} {cls : Fin e → Γ} (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ) (hX : IsBasis Xb) (hz : ∀ χ a i, (z χ a i).degree < e)
    {p : ℕ → ℝ} (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (short : e ≤ r → off = 0 ∧ IsCoprimeSplitting Xb cls ∧
      (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j'))
    (hb : IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ As) {cnt : ℕ → ℝ}
    (hcnt : ∀ j, (n' / #Dom) ^ j * (#Dom).choose j ≤ cnt j ∨ n'.choose j ≤ cnt j)
    (h₁ : eps1c cnt As k e r p ≤ ε₁) {π : Ch → St → Proto (Final (W × M) L)}
    {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (hπ : ∀ χ st, SoundForFractions k r Θ Rd (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) {pick : Finset Col → Col}
    (hpick : ∀ T, T.Nonempty → pick T ∈ T) (A : Solver k r Dom W M) :
    (compileCand off row n' ε₁ z (k + e - 1) π εq pts pick fun U S => Rd (A.fracs U S)).Knowledge Rel := by
  intro cand
  have h0 := (candidates cand.1 off row (fun j => choices_cnt cand.2 (hcnt j)) hk he hκ hX hz hp hr hA
    short hb).trans h₁
  refine ⟨_, h0, fun χ hχ g st => ?_⟩
  have h3 := not_not.1 hχ (fun a c => g a c) fun a c => mem_degreeLT.1 (g a c).2
  have h4 : ∀ (σ : Dom → Col) x, σ x ∈ fitting off row cand.1 (z χ) (fun a c => g a c) x →
      σ x ∈ cand.1 x ∧ x ∈ agree (fun a c x => off (σ x) a c) (fun i c x => row (σ x) i c) (z χ)
        fun a c => g a c := fun σ x h => by simpa [fitting, agree] using h
  rw [Proto.rbr_bind]
  refine cand_tail (by simp) (fun hc => ?_) (hπ χ st) hq hpick A
  obtain ⟨φ, hφ⟩ := h3 _ hc
  exact ⟨φ, fun σ hσ => hφ σ (fun x hx => (h4 σ x (hσ x hx)).1) fun x hx => (h4 σ x (hσ x hx)).2⟩

theorem Proto.rbr_scale {good : M → O → Prop} {π : Proto O} (h : ∀ j, π.RBR (good j)) :
    (π.scale (Fintype.card M)).RBR fun o => ∀ j, good j o := by
  induction π with
  | done o => exact h
  | send _ _ ih => exact fun m => ih m fun j => h j m
  | coin ε Ch next ih =>
    choose bad b1 b2 using h
    refine ⟨fun c => ∃ j, bad j c, ?_, fun c hc => ih c fun j => b2 j c fun q => hc ⟨j, q⟩⟩
    simpa using Pr_union univ _ fun j _ => b1 j

theorem each_any {π : Ch → St → Proto O} {fin : M → O → Final (W × Unit) L}
    {ext : M → (W → Unit → Dom → B) → Finset Dom → Option Wit} {Rel : M → St → Wit → Prop}
    (h : ∀ j, (compile Set.univ ε₁ z N (fun χ st => (π χ st).bind fun o => .done (fin j o)) εq pts
      (ext j)).Knowledge (Rel j)) (J : St → Finset M) :
    ((compileEach (Fintype.card M * ε₁) z N π fin εq pts ext).RBR fun out => ∀ j, j ∈ J (out j).st →
      (∀ j' ∈ J (out j).st, (out j').accept) → ∃ w ∈ (out j).extracted, Rel j (out j).st w) ∧
    ((compileEach ε₁ z N π fin εq pts ext).scale (Fintype.card M)).RBR
      fun out => ∀ j, (out j).accept → ∃ w ∈ (out j).extracted, Rel j (out j).st w := by
  have key : ∀ j, (compileEach ε₁ z N π fin εq pts ext).RBR
      fun out => (out j).accept → ∃ w ∈ (out j).extracted, Rel j (out j).st w := fun j U => by
    obtain ⟨bad, b1, b2⟩ := h j (⟨fun a _ => U.1 a j, trivial⟩, fun i _ => U.2 i j)
    refine ⟨bad, b1, fun χ hχ g st => (Proto.rbr_bind _ _).2 ?_⟩
    have := (Proto.rbr_bind (π χ st) _).1 ((Proto.rbr_bind _ _).1 ((Proto.rbr_bind _ _).1
      (b2 χ hχ (fun a _ => g a j) st)))
    exact this
  refine ⟨fun U => ?_, Proto.rbr_scale key⟩
  choose bad b1 b2 using fun j => key j U
  refine ⟨fun χ => ∃ j, bad j χ, by simpa using Pr_union univ _ fun j _ => b1 j, fun χ hχ g st => ?_⟩
  rw [Proto.rbr_bind]
  by_cases hw : ∀ j ∈ J st, ∃ w ∈ ext j (fun i _ => U.2 i j) (agree (fun a (_ : Unit) => U.1 a j)
    (fun i _ => U.2 i j) (z χ) fun a _ => g a j), Rel j st w
  · refine Proto.rbr_of_forall (fun o => Proto.rbr_coin_of_forall fun q => ?_) _
    exact fun j hj _ => hw j hj
  · obtain ⟨j, hj⟩ := not_forall.1 hw
    rw [Classical.not_imp] at hj
    refine ((Proto.rbr_bind _ _).1 (b2 j χ (fun q => hχ ⟨j, q⟩) g st)).mono fun o ⟨bq, c1, c2⟩ =>
      ⟨bq, c1, fun q hq => ?_⟩
    exact fun _ _ ha => (hj.2 (c2 q hq (ha j hj.1))).elim

theorem each_dropout {π : Ch → St → Proto O} {fin : M → O → Final (W × Unit) L}
    {Rd : M → (W × Unit → RatFunc B) → Option Wit} {Rel : M → St → Wit → Prop}
    (A : Solver k r Dom W Unit)
    (h₁ : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε₁) (hπ : ∀ j χ st,
      SoundForFractions k r Θ (Rd j) (Rel j st) ((π χ st).bind fun o => .done (fin j o)))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    ((compileEach ε₁ z N π fin εq pts fun j U S => Rd j (A.fracs U S)).scale (Fintype.card M)).RBR
      fun out => ∀ j, (out j).accept → ∃ w ∈ (out j).extracted, Rel j (out j).st w :=
  (each_any (fun j => compile_knowledge' A h₁ (hπ j) hq) fun _ => ∅).2

theorem direct_joint {π : Ch → St → Proto O} {y : O → W × Unit → L} {Adm : O → Set L[X]}
    {ext : (W → Unit → Dom → B) → Finset Dom → Option Wit} {Rel : St → Wit → Prop} (j : M)
    (h : (compile Set.univ ε₁ z N (fun χ st => direct (π χ st) y Adm k) εq pts ext).Knowledge Rel) :
    (compile Set.univ ε₁ z N (fun χ st => ((π χ st).bind fun o => .send (M → degreeLT L k) fun h =>
      .done (o, h)).bind fun o => .done ⟨(o.2 j).1 ∈ Adm o.1, {linEq (o.2 j) fun i => C (y o.1 i)}⟩)
      εq pts ext).Knowledge Rel := by
  intro U
  obtain ⟨bad, b1, b2⟩ := h U
  refine ⟨bad, b1, fun χ hχ g st => ?_⟩
  have := (Proto.rbr_bind (π χ st) _).1 ((Proto.rbr_bind _ _).1 ((Proto.rbr_bind _ _).1 (b2 χ hχ g st)))
  refine (Proto.rbr_bind _ _).2 ((Proto.rbr_bind _ _).2 ((Proto.rbr_bind _ _).2
    ((Proto.rbr_bind (π χ st) _).2 (this.mono fun o ho => ?_))))
  exact fun h : M → degreeLT L k => ho (h j)

theorem cand_complete {Col : Type} {off : Col → Fin s → M → K} {row : Col → W → M → B}
    {n' e : ℕ} {π : Ch → St → Proto (Final (W × M) L)} {pick : Finset Col → Col}
    {ext : (W → M → Dom → B) → Finset Dom → Option Wit} (hz : ∀ χ a i, (z χ a i).natDegree ≤ e)
    (hN : k + e ≤ N) {cand : Dom → Finset Col} (hc : ∑ x, #(cand x) ≤ n') {τ : Dom → Col}
    (hτ : ∀ x, τ x ∈ cand x) (f₀ : Fin s → M → K[X]) (h₀ : ∀ a c, (f₀ a c).degree < N)
    (f : W × M → B[X]) (hf : ∀ i, (f i).degree < k) (e₀ : ∀ x a c, off (τ x) a c = ev (f₀ a c) x)
    (e₁ : ∀ x i c, row (τ x) i c = ev (f (i, c)) x) (st : St) (hπ : ∀ χ, (π χ st).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (compileCand off row n' ε₁ z N π εq pts pick ext).Complete fun o => o.st = st ∧ o.accept := by
  refine ⟨⟨cand, hc⟩, fun χ => ⟨fun a c => ⟨f₀ a c + ∑ i, z χ a i * (f (i, c)).map (algebraMap B K),
    mem_degreeLT.2 (deg_add_lt (h₀ a c) (deg_sum_lt _ fun i _ => deg_mul_lt (hz χ a i)
      (by rw [degree_map]; exact hf _) hN))⟩, st, (Proto.complete_bind _ _).2
    ((hπ χ).mono fun o ho q => ⟨τ, rfl, ho.1, fun x _ => ⟨?_, fun E hE => ?_⟩⟩)⟩⟩
  · simp [fitting, hτ, e₀, e₁, ev_sum, ev_map]
  · simpa only [e₁] using ho.2 E hE x

lemma common_prod {U : W → M → Dom → B} {S : Finset Dom}
    (h : ∀ j, CommonDenom k r (fun i (_ : Unit) => U i j) S) :
    CommonDenom k (Fintype.card M * r) U S := by
  choose D P h using h
  have hd : ∀ (i : W) (J : Finset M), (∏ j ∈ J, D j).natDegree ≤ #J * r := fun i J =>
    (natDegree_prod_le _ _).trans (sum_le_card_nsmul _ _ _ fun j _ => (h j i).degD)
  refine ⟨∏ j, D j, fun i => ⟨fun c => (∏ j ∈ univ.erase c, D j) * P c i (),
    prod_ne_zero_iff.2 fun j _ => (h j i).ne, hd i _, fun c => deg_mul_lt (hd i _) ((h c i).degP ()) ?_,
    fun c x hx => ?_⟩⟩
  · rw [← card_univ, ← card_erase_add_one (mem_univ c), add_one_mul]; omega
  · rw [← prod_erase_mul _ _ (mem_univ c), ev_mul, ev_mul, mul_assoc, (h c i).eq () x hx]

theorem product_knowledge {ε : ℝ≥0} {π : ∀ J : Finset M, St → Proto (Final (W × J) L)}
    {Rd : ∀ J : Finset M, (W × J → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : ∀ J : Finset M, Solver k (#J * r) Dom W J)
    (h₁ : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε)
    (hπ : ∀ J st, SoundForFractions k (#J * r) Θ (Rd J) (Rel st) (π J st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (compileSubset (Fintype.card M * ε) z N π εq pts fun J U S => Rd J ((A J).fracs U S)).Knowledge Rel := by
  refine fun U => ⟨_, (first_round_each h₁ U.1 U.2).trans_eq (by simp), fun χ hχ J => respond_fracs (A J)
    (le_max_left _ _) hq (fun g hg S hS hA => ?_) fun st φ hφ =>
      (hπ J st).mono (le_max_right _ _) φ (fracList_isFr hφ)⟩
  rw [← Fintype.card_coe]
  refine common_prod fun j => not_not.1 (not_exists.1 hχ j.1) (fun a _ => g a j) (fun a _ => hg a j) S
    (fun x hx => ?_) hA
  have := hS hx
  simp only [agree, mem_filter, mem_univ, true_and] at this ⊢
  exact fun a _ => this a j

variable {Γ Blk : Type} [Fintype Blk] {e κ ν : ℕ} {Y : Finset K} {Xb : Fin e → K[X]} {cls : Fin e → Γ}
  {p : ℝ}

theorem bound_cover {I : Blk → Type} [∀ l, Fintype (I l)] (hY : Y.Nonempty) (γ : ∀ l, Gen K (I l))
    (pos : ∀ l, I l → (Fin s × Fin e) × W) {η : Blk → ℕ → ℝ} (h0 : ∀ l d, 0 ≤ η l d)
    (hη : ∀ l d, (γ l).Eta Y d (η l d)) (hp : 0 ≤ p)
    (h : ∀ g : Fin ν → Γ, (∀ c, #{ι | g ι = c} ≤ κ * #{j | cls j = c}) → ∃ asg : Fin s × Fin ν → Blk,
      (∀ q, Covers (pos (asg q)) cls q.1 (g q.2)) ∧ ∏ l, η l (Nat.card {q // asg q = l}) ≤ p) :
    SpreadBound B (fun χ : ∀ l, (γ l).Coins Y => mult Xb (∑ l, place (pos l) ((γ l).vec (χ l))))
      Xb cls κ ν p :=
  ⟨hp, fun _ L ⟨_, g, hψ, hq, hL⟩ v => let ⟨asg, a, b⟩ := h g hq
    (cover_coin_bound (actL K L) hY γ pos hψ hL asg a _ (fun _ => h0 _ _) (fun _ => hη _ _) v).trans b⟩

theorem bound_blocks_any (hY : Y.Nonempty) (blk : Fin s × Fin e → Blk)
    (hb : ∀ a j j', cls j = cls j' → blk (a, j) = blk (a, j')) (γ : ∀ l, Gen K (Block blk l × W))
    {η : Blk → ℕ → ℝ} (h0 : ∀ l d, 0 ≤ η l d) (hη : ∀ l d, (γ l).Eta Y d (η l d)) (hp : 0 ≤ p)
    (h : ∀ d : Blk → ℕ, ∑ l, d l = s * ν → (∀ l, d l ≤ κ * Nat.card (Block blk l)) →
      ∏ l, η l (d l) ≤ p) :
    SpreadBound B (fun χ : ∀ l, (γ l).Coins Y => mult Xb (coeffs γ χ)) Xb cls κ ν p := by
  refine (bound_cover hY γ (fun l x => (x.1.1, x.2)) h0 hη hp fun g hq => ?_).of_equiv (Equiv.refl _)
    (fun χ => congrArg (mult Xb) ?_) le_rfl
  · obtain ⟨σ, hσ, hg⟩ := quota_inj hq
    refine ⟨fun q => blk (q.1, (σ q.2).1), fun q j i hj =>
      ⟨(⟨(q.1, j), hb _ _ _ (hj.trans (hg _).symm)⟩, i), rfl⟩, h _ ?_ fun l => ?_⟩
    · rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _), Nat.card_prod, Nat.card_fin,
        Nat.card_fin]
    · refine (Nat.card_le_card_of_injective (β := Fin κ × Block blk l)
        (fun q => ((σ q.1.2).2, ⟨_, q.2⟩)) fun x y e => ?_).trans_eq (by rw [Nat.card_prod, Nat.card_fin])
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      exact Subtype.ext (Prod.ext e.2.1 (hσ (Prod.ext e.2.2 e.1)))
  · funext q i
    rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single (blk q) _ (by simp), place,
      sum_eq_single (⟨q, rfl⟩, i) _ (by simp)]
    · rfl
    · rintro ⟨⟨q', _⟩, i'⟩ hx hne
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact absurd rfl hne
    · refine fun l _ hl => sum_eq_zero ?_
      rintro ⟨⟨q', rfl⟩, i'⟩ hx
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact absurd rfl hl

theorem bound_projected (hY : Y.Nonempty) (γ : Fin e → Gen K (Fin s × W)) {η : ℝ} (h0 : 0 ≤ η)
    (hη : ∀ j, (γ j).Eta Y s η) : SpreadBound B (fun χ : ∀ j, (γ j).Coins Y =>
      mult Xb fun q i => (γ q.2).vec (χ q.2) (q.1, i)) Xb id 1 ν (η ^ ν) := by
  refine ⟨pow_nonneg h0 _, fun R L ⟨ψ, g, hψ, hq, hL⟩ v => ?_⟩
  have := cover_coin_bound (actL K L) hY γ (fun l x => ((x.1, l), x.2)) hψ hL (fun q => g q.2)
    (fun q j i hj => ⟨(q.1, i), by rw [show g q.2 = j from hj.symm]⟩)
    (fun l => η ^ #{ι | g ι = l}) (fun _ => pow_nonneg h0 _) (fun l => by
      rw [Nat.card_congr (β := Fin s × {ι // g ι = l}) ⟨fun q => (q.1.1, ⟨q.1.2, q.2⟩),
        fun q => ⟨(q.1, q.2.1), q.2.2⟩, fun _ => rfl, fun _ => rfl⟩, Nat.card_prod, Nat.card_fin,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : #{ι | g ι = l} ≤ 1 := by convert hq l; simp [filter_eq']
      generalize #{ι | g ι = l} = d at this
      interval_cases d
      · simpa using eta_zero hY 0
      · simpa using hη l) v
  rw [prod_pow_eq_pow_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, card_fin] at this
  refine (Pr_le_equiv (Equiv.refl _) fun χ h a => ?_).trans this
  refine (congrArg (fun c => act L (mult Xb c a)) ?_).trans (h a)
  funext ⟨a, j⟩ i
  simp [place, sum_filter, Fintype.sum_prod_type, ite_and]

theorem bound_field_powers [Fintype K] {F : Type} [Field F] [Fintype F] [Algebra K F] {w : ℕ}
    {pr : F →ₗ[K] Fin s × Fin e → K} (hpr : Function.Surjective pr) :
    SpreadBound B (fun χ : F × F => mult Xb fun q (i : Fin w) => pr (χ.1 * χ.2 ^ (i : ℕ)) q) Xb cls κ ν
      ((1 / Fintype.card K) ^ (s * ν) + (w - 1 : ℕ) / Fintype.card F) := by
  have : Nonempty (univ : Finset F) := ⟨⟨0, mem_univ _⟩⟩
  have h := bound_field (B := B) (Xb := Xb) (cls := cls) (ς := κ) (ν := ν) (by positivity)
    (delta_powers (Al := univ) w) hpr
  let Φ : F × F ≃ (Gen.powers w (univ : Finset F)).Coins univ :=
    ⟨fun χ => (⟨χ.2, mem_univ _⟩, fun _ => ⟨χ.1, mem_univ _⟩), fun χ => (χ.2 (), χ.1),
      fun _ => rfl, fun _ => rfl⟩
  rw [card_univ] at h
  refine SpreadBound.of_equiv Φ h (fun χ => ?_) le_rfl
  congr
  funext q i
  simp [Φ, Gen.vec, Matrix.mulVec, dotProduct, mul_comm]
end PolyMultLevels
