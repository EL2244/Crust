import Extraction.SixRoundNode
import Statements
/-! The leaf condition for the seven-round protocol: a leaf type that runs the seven rounds has bad sets, cov and Dec. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
theorem unif_pr {α β : Type} [Fintype α] [Fintype β] {μ : Law α} {c : α → β} (u : Unif μ c) (E : β → Prop) :
    μ.P (fun ρ => E (c ρ)) = ClaimLayer.Pr E := by
  have := u fun b => ¬ E b
  simp only [not_not] at this
  rw [this, ClaimLayer.Pr]
/-- P holds off density e, and fails here. -/
def off {β : Type} [Fintype β] (e : ℝ) (P : β → Prop) (b : β) : Prop := ClaimLayer.Off e P ∧ ¬ P b

section levels
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [Fintype B] [Fintype K] [Fintype W] [Fintype V] [Fintype J] [Fintype I] [Fintype V']
  [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
  (x : ClaimLayer.First B K W L G V s dd) (y : ClaimLayer.Layout F B J μ k₀) (n : ClaimLayer.Inner F K W J I V' dl)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → ClaimLayer.Coin7 St Pt t) (p e : ℕ) (ε : ℕ → ℝ)
  (U : B → W → B)
/-- If the accepted last coins are dense, Dec finds a witness from any columns u on 𝒜 among which the agreeing
columns of U outnumber the rest by Δ. -/
def G7 (c : ClaimLayer.Pre B V s n 𝓘) : Prop := ε 6 < ClaimLayer.Pr (ClaimLayer.Acc x y n τ 𝓘 iM pt draw c U univ) →
  ∀ (𝒜 : Finset B) (u : B → W → B), #𝒜 + ClaimLayer.Delta (μ * k₀) p e ≤ 2 * #{a ∈ univ.map pt | a ∈ 𝒜 ∧ u a = U a ∧
    ClaimLayer.Agr x y n τ 𝓘 iM c.o c.η (c.r₁, c.r₂, c.r₃) c.c c.z a (U a)} → n.Wit (ClaimLayer.Dec x y n τ 𝓘 iM pt p e c 𝒜 fun a => u a)
variable (o : ClaimLayer.Coin1 K V s) (η : ClaimLayer.Rg o.1) (l : V' → K) (P₁ : K[X]) (r₁ : {r // r ∉ n.D 0}) (P₂ : K[X])
  (r₂ : {r // r ∉ n.D 1}) (P₃ : K[X]) (r₃ : {r // r ∉ n.D 2}) (v v₀ : K[X]) (c : ClaimLayer.Coin6 F B K 𝓘 s)
def G6 : Prop := ∀ z, G7 x y n τ 𝓘 iM pt draw p e ε U ⟨o, η, l, P₁, r₁, P₂, r₂, P₃, r₃, v, v₀, c, z⟩
def G5 : Prop := ∀ v v₀, ClaimLayer.Off (ε 5) (G6 x y n τ 𝓘 iM pt draw p e ε U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀)
def G4 : Prop := ∀ P₃, ClaimLayer.Off (ε 4) (G5 x y n τ 𝓘 iM pt draw p e ε U o η l P₁ r₁ P₂ r₂ P₃)
def G3 : Prop := ∀ P₂, ClaimLayer.Off (ε 3) (G4 x y n τ 𝓘 iM pt draw p e ε U o η l P₁ r₁ P₂)
def G2 : Prop := ∀ P₁, ClaimLayer.Off (ε 2) (G3 x y n τ 𝓘 iM pt draw p e ε U o η l P₁)
def G1 : Prop := ∀ η, ClaimLayer.Off (ε 1) (G2 x y n τ 𝓘 iM pt draw p e ε U o η)
variable {x y n τ 𝓘 iM pt draw p e ε}
theorem knows_G {As : ℕ} (h : ClaimLayer.Knows x y n τ 𝓘 iM pt draw As p e fun i => ε (i - 1)) :
    ClaimLayer.Off (ε 0) (G1 x y n τ 𝓘 iM pt draw p e ε U) := ClaimLayer.Off.mono (h U) le_rfl fun o h η => by
  obtain ⟨w, h⟩ := h η
  refine ClaimLayer.Off.mono h le_rfl fun l h P₁ => ClaimLayer.Off.mono (h P₁) le_rfl fun r₁ h P₂ => ClaimLayer.Off.mono (h P₂) le_rfl
    fun r₂ h P₃ => ClaimLayer.Off.mono (h P₃) le_rfl fun r₃ h v v₀ => ?_
  obtain ⟨Y, h⟩ := h v v₀
  refine ClaimLayer.Off.mono h le_rfl fun c h z H 𝒜 u cnt => ?_
  obtain ⟨h1, -, h3, -⟩ := h z univ H
  set u' : B → W → B := fun a => if h : a ∈ 𝒜 then u a else 0 with hu
  have e1 : ∀ a ∈ 𝒜, u' a = u a := fun a ha => dif_pos ha
  set T := {a ∈ univ.map pt | a ∈ 𝒜 ∧ ClaimLayer.Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (u' a)} with hT
  have d := h3 T (filter_subset _ _) u' (fun a ha => (mem_filter.1 ha).2.2) (by
    have a1 := card_filter_add_card_filter_not (s := T) fun a => u' a = U a
    have a2 : #T ≤ #𝒜 := card_le_card fun a ha => (mem_filter.1 ha).2.1
    have a3 : #{a ∈ univ.map pt | a ∈ 𝒜 ∧ u a = U a ∧ ClaimLayer.Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a)} ≤
        #{a ∈ T | u' a = U a} := card_le_card fun a ha => by
      simp only [hT, mem_filter] at ha ⊢
      have := (e1 a ha.2.1).trans ha.2.2.1
      exact ⟨⟨ha.1, ha.2.1, this.symm ▸ ha.2.2.2⟩, this⟩
    simp only [ne_eq] at cnt ⊢
    omega)
  have e2 : (fun i => ClaimLayer.solve (μ * k₀) (p + (e - 1) + (#T - ClaimLayer.Delta (μ * k₀) p e) / 2) T fun a => u' a i) = w :=
    funext fun i => by
      obtain ⟨⟨D, P, s1⟩, s2⟩ := d i
      have ex : ∃ a : B[X] × B[X], ClaimLayer.Sol _ _ T (fun a => u' a i) a.1 a.2 := ⟨(D, P), s1⟩
      rw [ClaimLayer.solve, dif_pos ex]
      exact s2 _ _ ex.choose_spec
  rw [← e2] at h1
  exact h1
end levels

/-- A type runs the seven-round protocol: its data, and how challenges, messages and columns are read. The equations n may depend
on the header (the statement) and on the ports. -/
structure Seven (S : Car) (F B K : Type) [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] where
  (W L G V J I V' St Pt Ω : Type)
  [fW : Fintype W] [fL : Fintype L] [fV : Fintype V] [fJ : Fintype J] [fI : Fintype I] [fV' : Fintype V']
  [fSt : Fintype St] [fPt : Fintype Pt] [fΩ : Fintype Ω]
  (s dd dl μ k₀ t As p e : ℕ)
  x : ClaimLayer.First B K W L G V s dd
  y : ClaimLayer.Layout F B J μ k₀
  n : S.Hd → S.Port → ClaimLayer.Inner F K W J I V' dl
  τ : K →ₗ[B] B
  𝓘 : Finset W
  iM : W
  pt : St × Pt ↪ B
  draw : Ω → ClaimLayer.Coin7 St Pt t
  /-- the position of a point -/
  ix : B → ℕ
  col : S.Sym → W → B
  c1 : S.Chal → ClaimLayer.Coin1 K V s
  c2 : S.Chal → V' → K
  cr : ∀ hd q i, S.Chal → {r // r ∉ (n hd q).D i}
  c6 : S.Chal → ClaimLayer.Coin6 F B K 𝓘 s
  c7 : S.Chal → Ω
  (mη mP mv mv₀ : S.Msg → K[X])
  mz : S.Msg → B[X]
attribute [instance] Seven.fW Seven.fL Seven.fV Seven.fJ Seven.fI Seven.fV' Seven.fSt Seven.fPt Seven.fΩ

namespace Seven
variable {F B K : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] [Fintype B] [Fintype K]
section
variable {S : Car} (Z : Seven S F B K)
abbrev Rows := Z.W → Z.J → F[X]
def orc (f : ℕ → S.Sym) (a : B) : Z.W → B := Z.col (f (Z.ix a))
noncomputable def η (ρ : S.Chal) (m : S.Msg) : ClaimLayer.Rg (Z.c1 ρ).1 := AdjoinRoot.mk _ (Z.mη m)
noncomputable def pre (hd : S.Hd) (q : S.Port) (e0 e1 e2 e3 e4 e5 : S.Step) (m1 m2 m3 m4 m5 m6 : S.Msg) :
    ClaimLayer.Pre B Z.V Z.s (Z.n hd q) Z.𝓘 :=
  ⟨Z.c1 e0.ρ, Z.η e0.ρ m1, Z.c2 e1.ρ, Z.mP m2, Z.cr hd q 0 e2.ρ, Z.mP m3, Z.cr hd q 1 e3.ρ, Z.mP m4, Z.cr hd q 2 e4.ρ,
    Z.mv m5, Z.mv₀ m5, Z.c6 e5.ρ, Z.mz m6⟩
/-- The verifier: the checks on messages, and a last check at the opened points. -/
def acc (hd : S.Hd) (f : ℕ → S.Sym) : S.T → List S.Step → S.Chal → Prop
  | .next (.next (.next (.next (.next (.next (.first q _) m1) m2) m3) m4) m5) m6, [e5, e4, e3, e2, e1, e0] => fun ρ =>
    ClaimLayer.Acc Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM Z.pt Z.draw (Z.pre hd q e0 e1 e2 e3 e4 e5 m1 m2 m3 m4 m5 m6) (Z.orc f) univ (Z.c7 ρ)
  | _, _ => fun _ => False
noncomputable def pos (ρ : S.Chal) : Finset ℕ :=
  (Z.draw (Z.c7 ρ)).1.1.image fun a => Z.ix (Z.pt (a, (Z.draw (Z.c7 ρ)).2 a))
/-- The bad sets; rounds count from 0. -/
def bad (ε : ℕ → ℝ) (hd : S.Hd) (f : ℕ → S.Sym) : S.T → List S.Step → S.Chal → Prop
  | .first q _, [] => fun ρ => off (ε 0) (G1 Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM Z.pt Z.draw Z.p Z.e ε (Z.orc f)) (Z.c1 ρ)
  | .next (.first q _) m1, [e0] => fun ρ => off (ε 1) (G2 Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM Z.pt Z.draw Z.p Z.e ε (Z.orc f)
      _ (Z.η e0.ρ m1)) (Z.c2 ρ)
  | .next (.next (.first q _) m1) m2, [e1, e0] => fun ρ => off (ε 2) (G3 Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM Z.pt Z.draw
      Z.p Z.e ε (Z.orc f) _ (Z.η e0.ρ m1) (Z.c2 e1.ρ) (Z.mP m2)) (Z.cr hd q 0 ρ)
  | .next (.next (.next (.first q _) m1) m2) m3, [e2, e1, e0] => fun ρ => off (ε 3) (G4 Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM
      Z.pt Z.draw Z.p Z.e ε (Z.orc f) _ (Z.η e0.ρ m1) (Z.c2 e1.ρ) (Z.mP m2) (Z.cr hd q 0 e2.ρ) (Z.mP m3)) (Z.cr hd q 1 ρ)
  | .next (.next (.next (.next (.first q _) m1) m2) m3) m4, [e3, e2, e1, e0] => fun ρ => off (ε 4) (G5 Z.x Z.y (Z.n hd q)
      Z.τ Z.𝓘 Z.iM Z.pt Z.draw Z.p Z.e ε (Z.orc f) _ (Z.η e0.ρ m1) (Z.c2 e1.ρ) (Z.mP m2) (Z.cr hd q 0 e2.ρ) (Z.mP m3)
      (Z.cr hd q 1 e3.ρ) (Z.mP m4)) (Z.cr hd q 2 ρ)
  | .next (.next (.next (.next (.next (.first q _) m1) m2) m3) m4) m5, [e4, e3, e2, e1, e0] => fun ρ => off (ε 5)
      (G6 Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM Z.pt Z.draw Z.p Z.e ε (Z.orc f) _ (Z.η e0.ρ m1) (Z.c2 e1.ρ) (Z.mP m2)
      (Z.cr hd q 0 e2.ρ) (Z.mP m3) (Z.cr hd q 1 e3.ρ) (Z.mP m4) (Z.cr hd q 2 e4.ρ) (Z.mv m5) (Z.mv₀ m5)) (Z.c6 ρ)
  | _, _ => fun _ => False
/-- Dec: ClaimLayer.Dec (any solution of the linear system on the agreeing pairs, then pp) on the listed pairs. -/
noncomputable def dec (hd : S.Hd) (ps : List (ℕ × S.Sym)) : S.T → List S.Step → Z.Rows
  | .next (.next (.next (.next (.next (.next (.first q _) m1) m2) m3) m4) m5) m6, [e5, e4, e3, e2, e1, e0] =>
    ClaimLayer.Dec Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM Z.pt Z.p Z.e (Z.pre hd q e0 e1 e2 e3 e4 e5 m1 m2 m3 m4 m5 m6)
      {a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1)} fun a => Z.orc (Six.look ps) a
  | _, _ => 0
/-- Parsed coins are uniform. -/
def Coins (law : ℕ → Law S.Chal) : Prop := Unif (law 0) Z.c1 ∧ Unif (law 1) Z.c2 ∧
  (∀ hd q, Unif (law 2) (Z.cr hd q 0) ∧ Unif (law 3) (Z.cr hd q 1) ∧ Unif (law 4) (Z.cr hd q 2)) ∧
  Unif (law 5) Z.c6 ∧ Unif (law 6) Z.c7
/-- The soundness conclusion of the seven-round protocol at errors ε (rounds from 0), and a bound on the last error. -/
structure Sound (ε : ℕ → ℝ) : Prop where
  knows : ∀ hd q, ClaimLayer.Knows Z.x Z.y (Z.n hd q) Z.τ Z.𝓘 Z.iM Z.pt Z.draw Z.As Z.p Z.e fun i => ε (i - 1)
  last : ∃ fac, 0 ≤ fac ∧ ClaimLayer.Near Z.draw fac ∧ fac * ClaimLayer.eps7 (Fintype.card (Z.St × Z.Pt)) Z.As Z.t ≤ ε 6
  ε0 : ∀ i, 0 ≤ ε i
theorem acc_local {hd f f' τ l ρ} (h : ∀ p ∈ Z.pos ρ, f p = f' p) (a : Z.acc hd f τ l ρ) : Z.acc hd f' τ l ρ := by
  unfold acc at a ⊢
  split at a
  · exact ⟨a.1, fun b hb => by
      have := a.2 b hb
      simp only [orc] at this ⊢
      rwa [h _ (mem_image_of_mem _ hb)] at this⟩
  · exact a.elim
end
variable {S : Sys} (Z : Seven S.toCar F B K) (id : S.Ty)
/-- Type id is a leaf that runs Z. EQ: solutions of the equations give witnesses. -/
structure Leaf (wit : S.Hd → Z.Rows → S.Wit) : Prop where
  sound : Z.Sound (S.ε id)
  last : S.last id = 6
  coins : Z.Coins (S.law id)
  bad : ∀ (p : S.Pre) c R, p.id = id → S.B p c R = Z.bad (S.ε id) p.hd p.f p.τ p.past
  V : ∀ (p : S.Pre) nv ρ, p.id = id → S.V p nv ρ → Z.acc p.hd p.f p.τ p.past ρ
  ix : Set.InjOn Z.ix (univ.map Z.pt : Finset B)
  pos : S.pos id = Z.pos
  v : S.v id ≤ Z.As ∧ ClaimLayer.Delta (Z.μ * Z.k₀) Z.p Z.e + 2 * S.e id ≤ S.v id
  Dec : ∀ hd τ l cl ps, S.Dec id hd τ l cl ps = wit hd (Z.dec hd ps τ l)
  EQ : ∀ hd q w, (Z.n hd q).Wit w → S.Rel id hd q (wit hd w)
variable {Z id} {wit} (h : Z.Leaf id wit)
include h
theorem small (p : S.Pre) (c R) (e : p.id = id) : (S.law p.id p.past.length).P (S.B p c R) ≤ S.ε p.id p.past.length := by
  rw [h.bad p c R e, e]
  obtain ⟨u1, u2, u3, u6, -⟩ := h.coins
  have e0 := h.sound.ε0
  generalize p.τ = τ, p.past = l
  unfold bad; split
  exacts [(unif_pr u1 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)), (unif_pr u2 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)),
    (unif_pr (u3 _ _).1 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)), (unif_pr (u3 _ _).2.1 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)),
    (unif_pr (u3 _ _).2.2 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)), (unif_pr u6 _).trans_le (ClaimLayer.LayerProofs.Pr_guard (e0 _)),
    (Law.P_false _).trans_le (e0 _)]
theorem cov (A : Finset ℕ) (hA : #A < S.v id) :
    (S.law id (S.last id)).P (fun ρ => S.pos id ρ ⊆ A) ≤ S.ε id (S.last id) := by
  obtain ⟨fac, f0, nr, le⟩ := h.sound.last
  rw [h.last, h.pos]
  refine (Law.P_mono _ fun ρ s => ?_).trans ((unif_pr h.coins.2.2.2.2 fun ω => ClaimLayer.Opens Z.pt (Z.draw ω) (Z.ix · ∈ A)).trans_le
    ((ClaimLayer.strata_cover _ _ f0 nr _).trans (le_trans ?_ le)))
  · exact fun a ha => s (mem_image_of_mem _ ha)
  · have : #{a ∈ univ.map Z.pt | Z.ix a ∈ A} ≤ Z.As - 1 := (card_le_card_of_injOn Z.ix (fun a ha => (mem_filter.mp ha).2)
      (h.ix.mono (filter_subset _ _))).trans (by have := h.v.1; omega)
    unfold ClaimLayer.eps7
    gcongr
    convert this
/-- The leaf condition for any v, e with Δ + 2e ≤ v ≤ As. -/
theorem hasL (r : S.Rec) (b f c) (e : r.id = id)
    (nb : S.NoBad r b f c [] (S.last r.id)) (big : S.ε r.id (S.last r.id) <
      (S.law r.id (S.last r.id)).P (fun ρ => ∃ nv, S.V (r.pre (b.τ (S.last r.id)) f (S.last r.id)) nv ρ))
    (ps : List (ℕ × S.Sym)) (nd : (ps.map (·.1)).Nodup) (len : ps.length = S.v r.id)
    (few : ps.countP (fun x => ¬ S.Clean (r.pre (b.τ (S.last r.id)) f (S.last r.id)) x) ≤ S.e r.id) :
    S.Rel r.id r.hd b.y (S.Dec r.id r.hd (b.τ (S.last r.id)) (r.past (S.last r.id)) (r.st (S.last r.id)).cl ps) := by
  subst e
  rw [h.last] at nb big few ⊢
  have nb' : ∀ i < 6, ¬ Z.bad (S.ε r.id) r.hd f (b.τ i) (r.past i) (r.st i).ρ :=
    fun i hi z => nb i hi ((h.bad (r.pre (b.τ i) f i) c [] rfl).symm ▸ z)
  have n0 := nb' 0 (by omega); have n1 := nb' 1 (by omega); have n2 := nb' 2 (by omega)
  have n3 := nb' 3 (by omega); have n4 := nb' 4 (by omega); have n5 := nb' 5 (by omega)
  simp only [Body.τ, Rec.past, bad] at n0 n1 n2 n3 n4 n5
  have k : ∀ {β : Type} [Fintype β] {e : ℝ} {L : β → Prop} {x}, ¬ off e L x → ClaimLayer.Off e L → L x :=
    fun n a => not_not.mp fun l => n ⟨a, l⟩
  have g0 := k n0 (knows_G (Z.orc f) (h.sound.knows r.hd b.y))
  have g : G7 Z.x Z.y (Z.n r.hd b.y) Z.τ Z.𝓘 Z.iM Z.pt Z.draw Z.p Z.e (S.ε r.id) (Z.orc f)
      (Z.pre r.hd b.y (r.st 0) (r.st 1) (r.st 2) (r.st 3) (r.st 4) (r.st 5) (b.m 1) (b.m 2) (b.m 3) (b.m 4) (b.m 5) (b.m 6)) :=
    k n5 (k n4 (k n3 (k n2 (k n1 (g0 _) _) _) _) _ _) (Z.mz (b.m 6))
  clear g0 n0 n1 n2 n3 n4 n5 nb nb' k
  have V : ∀ nv ρ, S.V (r.pre (b.τ 6) f 6) nv ρ → ClaimLayer.Acc Z.x Z.y (Z.n r.hd b.y) Z.τ Z.𝓘 Z.iM Z.pt Z.draw
      (Z.pre r.hd b.y (r.st 0) (r.st 1) (r.st 2) (r.st 3) (r.st 4) (r.st 5) (b.m 1) (b.m 2) (b.m 3) (b.m 4) (b.m 5) (b.m 6))
      (Z.orc f) univ (Z.c7 ρ) := fun nv ρ v => by
    simpa only [Rec.pre, Body.τ, Rec.past, acc] using h.V _ nv ρ rfl v
  rw [h.Dec]
  simp only [Body.τ, Rec.past, dec]
  have big' := big.trans_le (Law.P_mono _ fun ρ v => v.elim fun nv v => V nv ρ v)
  rw [unif_pr h.coins.2.2.2.2] at big'
  have g' := g big' {a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1)} (Z.orc (Six.look ps))
  refine h.EQ _ _ _ (g' ?_)
  clear g g' big big'
  have c1 : #{a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1)} ≤ ps.length := (card_le_card_of_injOn Z.ix
    (fun p hp => List.mem_toFinset.mpr (mem_filter.mp hp).2) (h.ix.mono (filter_subset _ _))).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map _))
  have c3 := List.length_eq_countP_add_countP (l := ps) fun x => S.Clean (r.pre (b.τ 6) f 6) x
  simp only [decide_eq_true_eq] at c3
  have := h.v
  refine le_trans (b := 2 * ps.countP (S.Clean (r.pre (b.τ 6) f 6))) (by omega) (Nat.mul_le_mul_left _ ?_)
  rw [List.countP_eq_length_filter, ← List.length_map (·.1), ← List.toFinset_card_of_nodup
    (nd.sublist (List.filter_sublist.map _))]
  refine (card_le_card fun n hn => ?_).trans (card_image_le (f := Z.ix))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨e, nv, ρ, v, m⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨a, ha, hq⟩ := mem_image.mp ((congrFun h.pos ρ).le m)
  have mx := (List.mem_filter.mp hx).1
  have ex : ∃ s, (x.1, s) ∈ ps := ⟨x.2, mx⟩
  refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ _),
    hq ▸ List.mem_map_of_mem (f := (·.1)) mx⟩, ?_, ((V nv ρ v).2 a ha).2⟩, hq⟩
  rw [orc, orc, hq, Six.look, dif_pos ex, (Prod.mk.inj (List.inj_on_of_nodup_map nd ex.choose_spec mx rfl)).2]
  exact congrArg _ e
end Seven

/-- Z has the sizes of row r; the three sum rounds have errors at most ε 2, ε 3, ε 4. -/
structure Seven.At {F B K : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] {S : Car}
    (Z : Seven S F B K) (r : ClaimLayer.Row) (ε : ℕ → ℝ) : Prop where
  sizes : Z.s = r.s ∧ Z.dd = r.dd ∧ Z.dl = 8 ∧ Z.μ = r.μ ∧ Z.k₀ = r.k₀ ∧ Z.t = r.t ∧ Z.As = r.As ∧ Z.p = 15 ∧ Z.e = 34
  τ : Z.τ ≠ 0
  ℓ : Fintype.card (Z.St × Z.Pt) = r.ℓ
  near : ClaimLayer.Near Z.draw (1 + 1 / 2 ^ r.fb)
  err : ClaimLayer.bits r.b1 ≤ ε 0 ∧ 1 / 2 ^ 125 ≤ ε 1 ∧ ClaimLayer.bits r.b6 ≤ ε 5 ∧ ClaimLayer.bits r.b7 ≤ ε 6
  sum : ∀ hd q (i : Fin 3), ((Z.n hd q).dg i : ℝ) / (2 ^ 128 - #((Z.n hd q).D i)) ≤ ε (i + 2)
  ε0 : ∀ i, 0 ≤ ε i
/-- The soundness theorem of the seven-round protocol at a certified row gives Sound. -/
theorem Seven.At.sound {F B K : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K]
    [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] {S : Car} {Z : Seven S F B K} {r ε} (h : Z.At r ε)
    (hr : r.Holds) (hF : Fintype.card F = 2) (hB : Fintype.card B = 2 ^ 16) (hK : Fintype.card K = 2 ^ 128) : Z.Sound ε := by
  obtain ⟨W, L, G, V, J, I, V', St, Pt, Ω, s, dd, dl, μ, k₀, t, As, p, e, x, y, n, τ, 𝓘, iM, pt, draw⟩ := Z
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h.sizes
  obtain ⟨a, b, c, d⟩ := h.err
  exact ⟨fun hd q => ClaimLayer.LayerProofs.knows_mono (ClaimLayer.modulus_row_knowledge_b16 r hr hF hB hK x y (n hd q) h.τ 𝓘 iM pt h.ℓ draw h.near)
    a b (h.sum hd q 0) (h.sum hd q 1) (h.sum hd q 2) c d, ⟨_, by positivity, h.near, h.ℓ ▸ hr.e7.trans d⟩, h.ε0⟩
/-- The largest e of the leaf condition at a row. -/
def eRow (r : ClaimLayer.Row) : ℕ := (r.As - ClaimLayer.Delta (r.μ * r.k₀) 15 34) / 2
/-- The rows of rowsMain hold; (v, e) of the leaf condition, and w-hat = 1 + v/(e+1) is at most 7.55, 8.64, 7.54, 8.91. -/
theorem rowsMain_L : (∀ r ∈ ClaimLayer.rowsMain, r.Holds) ∧
    ClaimLayer.rowsMain.map (fun r => (r.As, eRow r)) = [(9493, 1450), (17685, 2314), (9495, 1451), (17475, 2209)] ∧
    List.Forall₂ (fun (r : ClaimLayer.Row) (w : ℝ) => 1 + (r.As : ℝ) / (eRow r + 1) ≤ w) ClaimLayer.rowsMain [7.55, 8.64, 7.54, 8.91] := by
  refine ⟨fun r h => ClaimLayer.rows_hold r (by simp [h]), by decide, ?_⟩
  simp only [ClaimLayer.rowsMain, eRow, ClaimLayer.Delta, List.forall₂_cons, List.Forall₂.nil]
  norm_num
end LoggedLedger
