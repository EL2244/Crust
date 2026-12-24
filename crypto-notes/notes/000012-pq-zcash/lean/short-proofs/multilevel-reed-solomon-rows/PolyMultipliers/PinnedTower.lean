import PolyMultipliers.PolynomialRowPins
import PolyMultipliers.Projection
/-! The tower of pinned folds and pins. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {F V Cl Xs T Pt O P Cells : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [AddCommGroup Cl] [Module F Cl] [Fintype Xs] [Fintype Pt]

lemma fold_cons {R : ℕ} (α : F) (η : Fin R → F) (f : (Fin (R + 1) → Bool) → V) :
    ∑ b, eqw η b • ((fun b => f (Fin.cons false b)) +
      α • (fun b => f (Fin.cons true b) - f (Fin.cons false b)) : (Fin R → Bool) → V) b =
      ∑ b, eqw (Fin.cons α η) b • f b := by
  rw [sum_eqw_cons]
  refine sum_congr rfl fun b _ => congrArg _ ?_
  simp only [Pi.add_apply, Pi.smul_apply]
  module

lemma zip_rounds (pt : ℕ → T → F) (ε : ℝ≥0) : ∀ (R : ℕ) (W : Xs → (Fin R → Bool) → Cl) (v : T → F)
    (w : (Fin R → Bool) → Dual F V) (c : F) (g₁ : _ → Prop) (g₂ : _ → Prop),
    (moved V pt ε R W v).RBR g₁ → (cubeRounds R w c).RBR g₂ → (foldRounds pt ε R w c v).RBR fun o =>
      g₁ (fun f _ => ∑ b, eqw o.1.1 b • f b, fun x _ => ∑ b, eqw o.1.1 b • W x b, o.2) ∧ g₂ o.1
  | 0, W, v, w, c, g₁, g₂, h₁, h₂ => by
    refine ⟨?_, h₂⟩
    have e : ∀ {A : Type} [AddCommGroup A] [Module F A] (f : (Fin 0 → Bool) → A),
        (fun _ : Fin 0 → Bool => ∑ b, eqw (![] : Fin 0 → F) b • f b) = f := fun f =>
      _root_.funext fun a => by simp [eqw, Fintype.sum_subsingleton _ a, - univ_unique]
    have h : g₁ (fun f => f, fun x => W x, v) := h₁
    rw [← _root_.funext fun f : (Fin 0 → Bool) → V => e f, ← _root_.funext fun x => e (W x)] at h
    exact h
  | R + 1, W, v, w, c, g₁, g₂, h₁, h₂ => fun m => by
    obtain ⟨bad, b1, b2⟩ := h₁ m.1
    obtain ⟨bad', c1, c2⟩ := h₂ m.2
    refine ⟨_, (Pr_or_le bad bad').trans (add_le_add b1 c1), fun α hα => (Proto.rbr_bind _ _).2
      ((zip_rounds pt ε R _ _ _ _ _ _ ((Proto.rbr_bind _ _).1 (b2 α fun h => hα (Or.inl h)))
        ((Proto.rbr_bind _ _).1 (c2 α fun h => hα (Or.inr h)))).mono fun o ho => ⟨?_, ho.2⟩)⟩
    have := ho.1
    simp only [Proto.RBR, fold_cons] at this
    exact this

theorem tower_folds {A A₁ j₁ j₂ τ R : ℕ} (col : Xs → V →ₗ[F] Cl) (val : Pt → ((Fin R → Bool) → V) → F)
    (val' : Pt → ((Fin 0 → Bool) → V) → F) (pt : ℕ → Pt → F) {ε₁ ε : ℝ≥0}
    (W : Xs → (Fin R → Bool) → Cl)
    (hΛ : (Proto.coin ε₁ (Fin τ → Pt) fun χ => .send (Fin τ → F) fun v =>
      (moved V (fun R t => pt R (χ t)) ε R W v).bind fun o => .done
        (Set.InjOn (fun f t => val (χ t) f) {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}} ∧
        ∀ g, (∀ t, val' (χ t) g = o.2.2 t) → A₁ + R * j₂ ≤ #{x | (col x).compLeft _ g = o.2.1 x} →
          ∃ f, (∀ t, val (χ t) f = v t) ∧ g = o.1 f ∧
            #{x | (col x).compLeft _ g = o.2.1 x ∧ ¬ (col x).compLeft _ f = W x} ≤ R * j₂)).RBR id)
    {π₀ : (Fin τ → Pt) → (Fin τ → F) → Proto O} {ω : O → (Fin R → Bool) → Dual F V} {cl : O → F}
    {Rel : O → ((Fin R → Bool) → V) → Prop}
    (h₀ : ∀ χ v f, (π₀ χ v).RBR fun o => ∑ b, ω o b (f b) = cl o → Rel o f)
    {next : (Fin τ → Pt) → ((Fin R → F) × Dual F V × F) × (Fin τ → F) → Proto P}
    {valid : (Fin R → F) → P → Cells → Prop} {S : (Fin R → F) → P → Cells → Finset Xs}
    (hA : A₁ + R * j₂ + j₁ ≤ A)
    (h₁ : ∀ χ o, (next χ o).RBR fun p => ∀ G, valid o.1.1 p G → A ≤ #(S o.1.1 p G) ∧
      ∃ g : V, o.1.2.1 g = o.1.2.2 ∧ (∀ t, val' (χ t) (fun _ => g) = o.2 t) ∧
        #{x ∈ S o.1.1 p G | col x g ≠ ∑ b, eqw o.1.1 b • W x b} ≤ j₁) :
    ∃ wit : (Fin τ → Pt) → (Fin τ → F) → (Fin R → Bool) → V,
      (Proto.coin ε₁ (Fin τ → Pt) fun χ => .send (Fin τ → F) fun v => (π₀ χ v).bind fun o₀ =>
        (foldRounds (fun R t => pt R (χ t)) ε R (ω o₀) (cl o₀) v).bind fun o =>
        (next χ o).bind fun p => .done ((χ, v, o₀), o.1.1, p)).RBR fun q =>
        ∀ G, valid q.2.1 q.2.2 G → Rel q.1.2.2 (wit q.1.1 q.1.2.1) ∧
          #{x ∈ S q.2.1 q.2.2 G | col x (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b) ≠ ∑ b, eqw q.2.1 b • W x b} ≤ j₁ ∧
          #{x | col x (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b) = ∑ b, eqw q.2.1 b • W x b ∧
            (col x).compLeft _ (wit q.1.1 q.1.2.1) ≠ W x} ≤ R * j₂ := by
  have hw : ∀ (χ : Fin τ → Pt) (v : Fin τ → F), ∃ f₀ : (Fin R → Bool) → V, ∀ f,
      (∀ t, val (χ t) f = v t) ∧ A₁ ≤ #{x | (col x).compLeft _ f = W x} →
      (∀ t, val (χ t) f₀ = v t) ∧ A₁ ≤ #{x | (col x).compLeft _ f₀ = W x} := fun χ v => by
    by_cases h : ∃ f : (Fin R → Bool) → V,
      (∀ t, val (χ t) f = v t) ∧ A₁ ≤ #{x | (col x).compLeft _ f = W x}
    · exact h.imp fun _ h _ _ => h
    · exact ⟨0, fun f hf => (h ⟨f, hf⟩).elim⟩
  choose wit hw using hw
  obtain ⟨bad, b1, b2⟩ := hΛ
  refine ⟨wit, bad, b1, fun χ hχ v => (Proto.rbr_bind _ _).2 ?_⟩
  have h2 := (Proto.rbr_bind _ _).1 (b2 χ hχ v)
  have h3 : (π₀ χ v).RBR fun o₀ => (cubeRounds R (ω o₀) (cl o₀)).RBR fun o =>
      o.2.1 (∑ b, eqw o.1 b • wit χ v b) = o.2.2 → Rel o₀ (wit χ v) := by
    refine (h₀ χ v (wit χ v)).mono fun o ho => ?_
    by_cases hr : Rel o (wit χ v)
    · exact Proto.rbr_of_forall (fun _ _ => hr) _
    · exact (cube_sound _ _ _ _ (mt ho hr)).mono fun _ h e => (h e).elim
  refine h3.mono fun o₀ h4 => (Proto.rbr_bind _ _).2 ((zip_rounds _ ε R W v _ _ _ _ h2 h4).mono ?_)
  rintro o ⟨⟨hi, hc⟩, h5⟩
  refine (Proto.rbr_bind _ _).2 ((h₁ χ o).mono fun p hp G hG => ?_)
  obtain ⟨a1, g, a2, a3, a4⟩ := hp G hG
  dsimp only at hc hG ⊢
  have fit : ∀ x, ((col x).compLeft (Fin 0 → Bool) (fun _ => g) = fun _ => ∑ b, eqw o.1.1 b • W x b) ↔
      col x g = ∑ b, eqw o.1.1 b • W x b := fun x =>
    ⟨fun h => congrFun h ![], fun h => _root_.funext fun _ => h⟩
  have c1 : #(S o.1.1 p G) ≤ #{x | (col x).compLeft (Fin 0 → Bool) (fun _ => g) =
      fun _ => ∑ b, eqw o.1.1 b • W x b} + j₁ := by
    refine le_trans ((card_le_card fun x hx => ?_).trans (card_union_le _ _)) (Nat.add_le_add_left a4 _)
    simp only [mem_union, mem_filter, mem_univ, true_and, fit]
    exact or_iff_not_imp_left.2 fun h => ⟨hx, h⟩
  have c2 := Nat.le_of_add_le_add_right ((hA.trans a1).trans c1)
  obtain ⟨f, f1, f2, f3⟩ := hc (fun _ => g) a3 c2
  have c3 : A₁ ≤ #{x | (col x).compLeft _ f = W x} := by
    refine Nat.le_of_add_le_add_right (c2.trans (le_trans ((card_le_card fun x hx => ?_).trans
      (card_union_le _ _)) (Nat.add_le_add_left f3 _)))
    simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
    exact or_iff_not_imp_left.2 fun h => ⟨hx, h⟩
  obtain rfl : f = wit χ v := hi c3 (hw χ v f ⟨f1, c3⟩).2
    (_root_.funext fun t => (f1 t).trans ((hw χ v f ⟨f1, c3⟩).1 t).symm)
  obtain rfl : g = ∑ b, eqw o.1.1 b • wit χ v b := congrFun f2 ![]
  refine ⟨h5 a2, a4, le_trans (card_le_card fun x hx => ?_) f3⟩
  simp only [mem_filter, mem_univ, true_and, fit] at hx ⊢
  exact hx

theorem tower_pins {B I O' : Type} [Field B] [Fintype B] [Algebra B F] [Fintype I] {Dom : Finset B}
    {μ H c e τ' N₁ l R A A₁ ℒ j₁ j₂ j₃ τ : ℕ} (σ : Split B B I μ) (θ : Basis (Fin c) B F)
    {cells : degreeLT F (μ * H) →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    (hk : μ * H ≤ A₁) (hℒ : pack Dom A₁ (μ * H) ≤ ℒ) (hℒ' : 0 < ℒ) (hR : 0 < R) (h₂ : 0 < j₂)
    (h₃ : 0 < j₃) (h₃' : j₃ ≤ Fintype.card F) {η₁ η₂ : ℝ}
    (hη₁ : η₁ = (Fintype.card F * ℒ / j₃) ^ 3 * ((R + l : ℕ) / Fintype.card F) ^ τ)
    (hη₂ : η₂ = ∑ i ∈ range R, η₁ ^ ((i + 1 : ℕ) : ℝ)⁻¹) {ε₁ ε : ℝ≥0} (hε₁ : η₁ + η₂ ≤ ε₁)
    (hε : (#Dom / j₂ + j₃) / Fintype.card F + η₂ ≤ ε) (W : Dom → (Fin R → Bool) → F)
    {π₀ : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → Proto O}
    {ω : O → (Fin R → Bool) → Dual F (degreeLT F (μ * H))}
    {cl : O → F} {Rel : O → ((Fin R → Bool) → degreeLT F (μ * H)) → Prop}
    (h₀ : ∀ χ v f, (π₀ χ v).RBR fun o => ∑ b, ω o b (f b) = cl o → Rel o f)
    (hA : A₁ + R * j₂ + j₁ ≤ A) {Z : Finset F} {ε₂ ε₃ ε₄ : ℝ≥0} {Adm : O' → Set F[X]}
    {π : (Fin τ → (Fin R → F) × (Fin l → F)) →
      ((Fin R → F) × Dual F (degreeLT F (μ * H)) × F) × (Fin τ → F) → Proto O'}
    {Φ : O' → F → B[X] → F} {Mu : F → Fin c → B[X]} :
    let U := fun (ξ : Fin R → F) a x => θ.repr (∑ b, eqw ξ b • W x b) a
    let ψ := fun p : Proj B F O' c e τ' => lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
    (∀ χ o, ∃ wit : (Fin τ' → F) → (Fin c → Fin τ' → F) → Table B (Fin c × I) H,
      (projection B c e τ' H Z ε₂ (π χ o) ε₃ ε₄).RBR fun p =>
        ∀ G, Survives (U o.1.1) N₁ A p.χ p.υ (ψ p) G → p.h ∈ Adm p.out → Φ p.out p.ζ G = p.h.eval p.ζ →
          (∀ g : degreeLT F (μ * H), g.1 = σ.word θ (wit p.χ p.υ) →
            o.1.2.1 g = o.1.2.2 ∧ ∀ t, tableExt cells ![] (χ t).2 (fun _ => g) = o.2 t) ∧
          #{x ∈ passing univ (U o.1.1) (ψ p) G |
            ∃ a, ev (σ.asm fun u => wit p.χ p.υ (a, u)) x ≠ U o.1.1 a x} ≤ j₁) →
    ∃ wit : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → (Fin R → Bool) → degreeLT F (μ * H),
      (Proto.coin ε₁ (Fin τ → (Fin R → F) × (Fin l → F)) fun χ => .send (Fin τ → F) fun v =>
        (π₀ χ v).bind fun o₀ =>
        (foldRounds (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0) ε R (ω o₀) (cl o₀)
          v).bind fun o =>
        (projection B c e τ' H Z ε₂ (π χ o) ε₃ ε₄).bind fun p => .done ((χ, v, o₀), o.1.1, p)).RBR
        fun q => ∀ G, Survives (U q.2.1) N₁ A q.2.2.χ q.2.2.υ (ψ q.2.2) G → q.2.2.h ∈ Adm q.2.2.out →
          Φ q.2.2.out q.2.2.ζ G = q.2.2.h.eval q.2.2.ζ → Rel q.1.2.2 (wit q.1.1 q.1.2.1) ∧
          #{x ∈ passing univ (U q.2.1) (ψ q.2.2) G |
            ev (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b).1 x ≠ ∑ b, eqw q.2.1 b • W x b} ≤ j₁ ∧
          #{x : Dom | ev (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b).1 x = ∑ b, eqw q.2.1 b • W x b ∧
            ∃ b, ev (wit q.1.1 q.1.2.1 b).1 x ≠ W x b} ≤ R * j₂ := by
  intro U ψ h₁
  let col : Dom → degreeLT F (μ * H) →ₗ[F] F := fun x =>
    { toFun := fun g => ev g.1 x, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
  have hcol : ∀ x g, col x g = ev g.1 x := fun _ _ => rfl
  have e1 : ∀ {R : ℕ} (f : (Fin R → Bool) → degreeLT F (μ * H)) (W : Dom → (Fin R → Bool) → F) x,
      (col x).compLeft _ f = W x ↔ x ∈ fitSet f W := fun f W x => by
    simp only [fitSet, mem_filter, mem_univ, true_and]
    exact funext_iff
  obtain ⟨wit, h⟩ := tower_folds col (fun p => tableExt cells p.1 p.2) (fun p => tableExt cells ![] p.2)
    (fun i (p : (Fin R → F) × (Fin l → F)) => if h : i < R then p.1 (Fin.rev ⟨i, h⟩) else 0) W (by
      simpa only [e1, ← mem_sdiff, filter_univ_mem] using
        pinned_rs hc hk hℒ hℒ' hR h₂ h₃ h₃' hη₁ hη₂ hε₁ hε W) h₀ (Cells := B[X])
    (next := fun χ o => projection B c e τ' H Z ε₂ (π χ o) ε₃ ε₄)
    (valid := fun ξ p G => Survives (U ξ) N₁ A p.χ p.υ (ψ p) G ∧ p.h ∈ Adm p.out ∧
      Φ p.out p.ζ G = p.h.eval p.ζ) (S := fun ξ p G => passing univ (U ξ) (ψ p) G) hA fun χ o => by
    obtain ⟨wit, h⟩ := h₁ χ o
    refine h.mono fun p hp G hG => ?_
    obtain ⟨a, b⟩ := hp G hG.1 hG.2.1 hG.2.2
    have hd : σ.word θ (wit p.χ p.υ) ∈ degreeLT F (μ * H) := mem_degreeLT.2 (deg_sum_lt _ fun i _ =>
      deg_mul_lt (d := 0) (by simp) (by
        rw [degree_map]; exact σ.asm_deg fun u => mem_degreeLT.1 (wit p.χ p.υ (i, u)).2) le_rfl)
    refine ⟨hG.1.2.2, ⟨_, hd⟩, (a ⟨_, hd⟩ rfl).1, (a ⟨_, hd⟩ rfl).2,
      le_trans (card_le_card fun x hx => ?_) b⟩
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, by_contra fun hn => hx.2 ?_⟩
    push Not at hn
    rw [hcol, ← θ.sum_repr (∑ b, eqw o.1.1 b • W x b)]
    simp only [Split.word, ev_sum, ev_mul, ev_C, ev_map, hn, U]
    exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  refine ⟨wit, h.mono fun q hq G a b c => ⟨(hq G ⟨a, b, c⟩).1, (hq G ⟨a, b, c⟩).2.1,
    le_trans (card_le_card fun x hx => ?_) (hq G ⟨a, b, c⟩).2.2⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨h1, i, hi⟩ := hx
  exact ⟨h1, fun e => hi ((hcol x _).symm.trans (congrFun e i))⟩

theorem tower_full {B I O' : Type} [Field B] [Fintype B] [Algebra B F] [Fintype I] {Dom : Finset B}
    {μ H c e τ' N₁ l R A A₁ ℒ j₁ j₂ j₃ τ : ℕ} (σ : Split B B I μ) (θ : Basis (Fin c) B F)
    {cells : degreeLT F (μ * H) →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    (hk : μ * H ≤ A₁) (hℒ : pack Dom A₁ (μ * H) ≤ ℒ) (hℒ' : 0 < ℒ) (hR : 0 < R) (h₂ : 0 < j₂)
    (h₃ : 0 < j₃) (h₃' : j₃ ≤ Fintype.card F) {η₁ η₂ : ℝ}
    (hη₁ : η₁ = (Fintype.card F * ℒ / j₃) ^ 3 * ((R + l : ℕ) / Fintype.card F) ^ τ)
    (hη₂ : η₂ = ∑ i ∈ range R, η₁ ^ ((i + 1 : ℕ) : ℝ)⁻¹) {ε₁ ε : ℝ≥0} (hε₁ : η₁ + η₂ ≤ ε₁)
    (hε : (#Dom / j₂ + j₃) / Fintype.card F + η₂ ≤ ε) (W : Dom → (Fin R → Bool) → F)
    {π₀ : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → Proto O}
    {ω : O → (Fin R → Bool) → Dual F (degreeLT F (μ * H))}
    {cl : O → F} {Rel : O → ((Fin R → Bool) → degreeLT F (μ * H)) → Prop}
    (h₀ : ∀ χ v f, (π₀ χ v).RBR fun o => ∑ b, ω o b (f b) = cl o → Rel o f)
    (hA : A₁ + R * j₂ + j₁ ≤ A) {Z : Finset F} {ε₂ ε₃ ε₄ : ℝ≥0} {Adm : O' → Set F[X]}
    {π : (Fin τ → (Fin R → F) × (Fin l → F)) →
      ((Fin R → F) × Dual F (degreeLT F (μ * H)) × F) × (Fin τ → F) → Proto O'}
    {Φ : O' → F → B[X] → F} {Mu : F → Fin c → B[X]} {y : O' → Fin c × I → F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (s1 : ∀ χ o, S1 (fun f : Table B (Fin c × I) H => ∀ g : degreeLT F (μ * H), g.1 = σ.word θ f →
      o.1.2.1 g = o.1.2.2 ∧ ∀ t, tableExt cells ![] (χ t).2 (fun _ => g) = o.2 t) (π χ o) y Adm)
    (s2 : ∀ χ o, S2 B (π χ o) y) {δ ℒ₁ ℒ₂ : ℕ} {εz εζ : ℝ} (hδ : δ = c * μ) (hN₁ : N₁ = μ * H + δ + e - 1)
    (hM : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ))
    (h2 : 2 ≤ c) (he : c ≤ e) (hej : e ≤ j₁ + 1)
    (hj : ((#Dom).choose e * (1 / Fintype.card B) ^ e / (j₁ + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ A) (hℒ₁ : pack Dom A N₁ ≤ ℒ₁) (hA' : μ * H + δ + 2 * (c - 1) ≤ A - j₁)
    (hℒ₂ : pack Dom (A - j₁) (μ * H + δ + 2 * (c - 1)) ≤ ℒ₂) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₂ : ((N₁ + c * (δ + e) : ℕ) / #Z : ℝ) ^ τ' * ((#Z * ℒ₂) ^ 2 + (ℒ₁ / εz) ^ (c + 1) / εζ) ≤ ε₂)
    (hε₃ : εζ + (H + 2 * c - 2 + c * τ' : ℕ) / #Z ≤ ε₃) (hε₄ : εz + 2 / Fintype.card F ≤ ε₄) :
    let U := fun (ξ : Fin R → F) a x => θ.repr (∑ b, eqw ξ b • W x b) a
    let ψ := fun p : Proj B F O' c e τ' => lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
    ∃ wit : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → (Fin R → Bool) → degreeLT F (μ * H),
      (Proto.coin ε₁ (Fin τ → (Fin R → F) × (Fin l → F)) fun χ => .send (Fin τ → F) fun v =>
        (π₀ χ v).bind fun o₀ =>
        (foldRounds (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0) ε R (ω o₀) (cl o₀)
          v).bind fun o =>
        (projection B c e τ' H Z ε₂ (π χ o) ε₃ ε₄).bind fun p => .done ((χ, v, o₀), o.1.1, p)).RBR
        fun q => ∀ G, Survives (U q.2.1) N₁ A q.2.2.χ q.2.2.υ (ψ q.2.2) G → q.2.2.h ∈ Adm q.2.2.out →
          Φ q.2.2.out q.2.2.ζ G = q.2.2.h.eval q.2.2.ζ → Rel q.1.2.2 (wit q.1.1 q.1.2.1) ∧
          #{x ∈ passing univ (U q.2.1) (ψ q.2.2) G |
            ev (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b).1 x ≠ ∑ b, eqw q.2.1 b • W x b} ≤ j₁ ∧
          #{x : Dom | ev (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b).1 x = ∑ b, eqw q.2.1 b • W x b ∧
            ∃ b, ev (wit q.1.1 q.1.2.1 b).1 x ≠ W x b} ≤ R * j₂ :=
  tower_pins σ θ hc hk hℒ hℒ' hR h₂ h₃ h₃' hη₁ hη₂ hε₁ hε W h₀ hA fun χ o =>
    projection_sound σ _ hZ (s1 χ o) (s2 χ o) (by rw [finrank_eq_card_basis θ, Fintype.card_fin]) hδ hN₁
      hM h2 he hej hj hN hℒ₁ hA' hℒ₂ hz hζ hε₂ hε₃ hε₄

theorem word_claims {B I : Type} [Field B] [Algebra B F] [Fintype I] {μ H w : ℕ} (σ : Split B B I μ)
    (θ : Fin w → F) (l : Dual F (degreeLT F (μ * H))) : ∃ ω : I → Dual F F[X],
      ∀ (f : Table B (Fin w × I) H) (g : degreeLT F (μ * H)), g.1 = σ.word θ f →
        l g = ∑ u, ω u (fold θ fun a => (f (a, u) : B[X])) := by
  obtain ⟨l', hl⟩ := LinearMap.exists_extend l
  refine ⟨fun u => l' ∘ₗ LinearMap.mulLeft F ((σ.b u : B[X]).map (algebraMap B F)) ∘ₗ
    (aeval (σ.sg.map (algebraMap B F))).toLinearMap, fun f g e => ?_⟩
  rw [← hl]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, e, ← map_sum l']
  congr 1
  simp only [Split.word, Split.asm, fold, Polynomial.map_sum, Polynomial.map_mul, mul_sum,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
    ← comp_eq_aeval, map_comp]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tower_claims {B : Type} [Field B] [Algebra B F] {μ H w l n : ℕ}
    (σ : Split B B (Fin n → Bool) μ) {θ : Fin w → F} (hθ : LinearIndependent B θ)
    (ℓ : (Fin l → Bool) → Dual F (degreeLT F (μ * H))) (v : (Fin l → Bool) → F)
    {ω : (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]}
    (hω : ∀ c (f : Table B (Fin w × (Fin n → Bool)) H) (g : degreeLT F (μ * H)), g.1 = σ.word θ f →
      ℓ c g = ∑ u, ω c u (fold θ fun a => (f (a, u) : B[X])))
    {Claims : degreeLT F (μ * H) → Prop} (h : ∀ g, (∀ c, ℓ c g = v c) → Claims g) :
    S1 (fun f : Table B (Fin w × (Fin n → Bool)) H => ∀ g, g.1 = σ.word θ f → Claims g)
      (handDown 0 (fun _ : Unit => ω) fun _ => v) (fun o j => θ j.1 * eqw o.1 j.2)
      (fun o => {h | o.2.1 h = o.2.2}) ∧
    S2 B (handDown 0 (fun _ : Unit => ω) fun _ => v)
      fun o (j : Fin w × (Fin n → Bool)) => θ j.1 * eqw o.1 j.2 :=
  ⟨fun f hf => (projection_rounds hθ ω v).1 f fun hc => hf fun g e => h g fun c =>
    (hω c f g e).trans (hc c), (projection_rounds (H := H) hθ ω v).2⟩

theorem tower_decode {B J : Type} [Field B] [Algebra B F] [Fintype J] {Dom : Finset B} {k j : ℕ}
    {S : Finset Dom} (hS : k + 2 * j ≤ #S) {W : Dom → J → F} {f f' : J → degreeLT F k}
    (h : #{x ∈ S | ∃ b, ev (f b).1 x ≠ W x b} ≤ j) (h' : #{x ∈ S | ∃ b, ev (f' b).1 x ≠ W x b} ≤ j) :
    f = f' := by
  funext b
  have c := le_card_sdiff ({x ∈ S | ∃ b, ev (f b).1 x ≠ W x b} ∪ {x ∈ S | ∃ b, ev (f' b).1 x ≠ W x b}) S
  have d := (card_union_le _ _).trans (add_le_add h h')
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_ev (deg_lt_mono (deg_sub_lt (mem_degreeLT.1 (f b).2)
    (mem_degreeLT.1 (f' b).2)) (le_trans (by omega) c)) fun x hx => ?_))
  simp only [mem_sdiff, mem_union, mem_filter, not_or, not_and, not_exists, not_not] at hx
  rw [ev_sub, hx.2.1 hx.1 b, hx.2.2 hx.1 b, sub_self]

theorem tower_descend {B : Type} [Field B] [Algebra B F] {Dom : Finset B} {k : ℕ} {S : Finset Dom}
    (hS : k ≤ #S) {f : F[X]} (hf : f.degree < k) {U : Dom → B}
    (h : ∀ x ∈ S, ev f x = algebraMap B F (U x)) :
    ∃ f' : B[X], f'.degree < k ∧ f = f'.map (algebraMap B F) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap B F)
    (LinearMap.ker_eq_bot.2 (algebraMap B F).injective)
  obtain ⟨f', a, b⟩ := exists_coeff_map (Dom := Dom) g hf
  refine ⟨f', a, sub_eq_zero.1 (eq_zero_of_ev (S := S) (deg_lt_mono (deg_sub_lt hf
    (by rwa [degree_map])) hS) fun x hx => ?_)⟩
  rw [ev_sub, ev_map, b, h x hx, show g (algebraMap B F (U x)) = U x from LinearMap.congr_fun hg _,
    sub_self]

theorem tower_merge {Q : Type} [Fintype Q] {l R : ℕ} {εq : ℝ≥0}
    (w : Q → (Fin l → Bool) → (Fin R → Bool) → Dual F V) (v : Q → (Fin l → Bool) → F)
    (f : (Fin R → Bool) → V) (h : Pr (fun q => ∀ a, ∑ b, w q a b (f b) = v q a) ≤ εq) :
    (Proto.coin (εq + l / Fintype.card F) (Q × (Fin l → F)) .done).RBR fun c =>
      ∑ b, (∑ a, eqw c.2 a • w c.1 a b) (f b) ≠ ∑ a, eqw c.2 a * v c.1 a := by
  obtain ⟨bad, b1, b2⟩ := handDown_sound (n := 0) (V := (Fin R → Bool) → V)
    (fun q a _ => ∑ b, w q a b ∘ₗ LinearMap.proj b) v (fun _ => f) (by simpa using h)
  refine ⟨bad, b1, fun c hc e => b2 c hc (Eq.trans ?_ e)⟩
  simp only [eqw, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, univ_eq_empty,
    prod_empty, univ_unique, sum_singleton, one_smul, LinearMap.proj_apply, smul_sum]
  exact sum_comm
end PolyMultLevels
