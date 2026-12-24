import Join.ApprovalEndToEnd
import Join.PartWeightFormulas
import Join.AlgebraicChecks
import Join.VanishingPolynomial
import Join.WitnessFreeSimulator
/-! One object: the template on Cantor points, a family of circuits, raw coins; Sound, rows, completeness, hiding. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

abbrev Fr (B : Type) [Field B] [Algebra (ZMod 2) B] := Fin (finrank (ZMod 2) B)
/-- The specified choices at row r: gates on om 0.., cells om 0..k-1, columns om off.., U_b on om bo.., bytes two a
cell (Cs wire cells, Sp spare cells, Gs spare gates), trace classes cs. -/
structure Plan (E B L Gc Gs Cs Sp A : Type) [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra B L] [Algebra E B]
    [Fintype E] [Fintype B] [Fintype L] [AddCommGroup A] [Fintype A] (r : Row) where
  hE : Fintype.card E = 256
  hB : Fintype.card B = 2 ^ 16
  hL : Fintype.card L = 2 ^ 128
  om : ℕ → B
  can : Cantor om (2 ^ 16)
  (ka nb bo nr off w : ℕ)
  sz : r.k = 2 ^ ka ∧ 2 ^ ka * nb ≤ r.n ∧ r.n ≤ 2 ^ 16 ∧ bo + nb ≤ 2 ^ 16 ∧ 2 ^ ka ≤ off ∧ off + r.S * r.P ≤ 2 ^ 16 ∧
    2 * r.s ≤ 2 ^ 16 ∧ r.l ≤ r.S ∧ r.tb ≤ 128
  eg : (Gc ⊕ Gs) ⊕ Fin (8 * r.s) ≃ Fin (2 ^ ka * nb)
  cell : Fin nr × Fin (2 ^ ka) ≃ (Cs ⊕ Sp) ⊕ (Cl (Fin 2) (Fr B) × Fin (8 * r.s)) ⊕ Fin nb × Fin (2 ^ ka)
  ew : Rw (Fin nr) (Fin 8) ≃ Fin w
  κ : Basis (Fin 8) B L
  je : Fin 2 → Fr B
  hj : ∀ j, (je j).1 = 8 * j
  θ : B
  c : E
  hθ : c * Algebra.trace E B θ = 1
  tag : B →+ A
  sec : A → B
  hs : ∀ a, tag (sec a) = a
  ω : L
  hω : Algebra.trace B L ω = 1
  cs : Fin r.s ↪ A
  c0 : ∀ σ, cs σ ≠ 0
  hA : Fintype.card A = 2 ^ r.tb

theorem rank_two {E B : Type} [Field E] [Field B] [Algebra E B] [Fintype E] [Fintype B] (hE : Fintype.card E = 256)
    (hB : Fintype.card B = 2 ^ 16) : finrank E B = 2 := Nat.pow_right_injective (show 2 ≤ 256 by omega) (by
  simpa [hB, hE] using (Module.card_eq_pow_finrank (K := E) (V := B)).symm)
theorem rank_16 {B : Type} [Field B] [Algebra (ZMod 2) B] [Fintype B] (hB : Fintype.card B = 2 ^ 16) :
    finrank (ZMod 2) B = 16 := Nat.pow_right_injective le_rfl (by
  simpa [hB] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := B)).symm)
theorem Pr_left {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) : Pr (fun z : α × β => E z.1) = Pr E := by
  rw [← Pr_equiv (Equiv.prodComm β α), Pr_prod]
  show (∑ _a : β, Pr E) / _ = _
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_pos.ne')]
theorem Pr_right {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) : Pr (fun z : α × β => E z.2) = Pr E :=
  (Pr_equiv (Equiv.prodComm α β) fun z => E z.1).trans (Pr_left E)
theorem Pr_inst {α : Type} (i i' : Fintype α) (E : α → Prop) : @Pr α i E = @Pr α i' E := by rw [Subsingleton.elim i i']

namespace Plan
variable {E B L Gc Gs Cs Sp A : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {r : Row} [NeZero r.S] [NeZero r.P]
  (p : Plan E B L Gc Gs Cs Sp A r) {m : ℕ}
def emb (o n : ℕ) (h : o + n ≤ 2 ^ 16) : Fin n ↪ B := ⟨fun i => p.om (i + o), fun i j e =>
  Fin.ext (Nat.add_right_cancel (p.can.inj _ (by omega) _ (by omega) e))⟩
abbrev LayT (m : ℕ) := Lay B L (Fin p.nr) (Fin (2 ^ p.ka)) (Fin r.s) (Fr B) (Fin 2) (Gc ⊕ Gs) (Fin (8 * r.s)) (Cs ⊕ Sp)
  (Fin p.nb × Fin (2 ^ p.ka)) m
/-- The template. -/
noncomputable def Y0 (m : ℕ) : p.LayT m :=
  ⟨frob _ B L, p.je, p.cell, p.eg.toEmbedding.trans (p.emb 0 _ (by have := p.sz; omega)), 0, 0, 0, 0, 0, 0,
    fun z => nov B z.2 * (Lagrange.basis univ (p.emb p.bo p.nb p.sz.2.2.2.1) z.1).comp (nov B (2 ^ p.ka)),
    fun σ => cls L p.tag (p.cs σ)⟩
theorem gates_card : Fintype.card ((Gc ⊕ Gs) ⊕ Fin (8 * r.s)) = 2 ^ p.ka * p.nb :=
  (Fintype.card_congr p.eg).trans (Fintype.card_fin _)
theorem ok0 : (p.Y0 m).OK :=
  have f8 : finrank B L = 8 := (finrank_eq_card_basis p.κ).trans (Fintype.card_fin 8)
  Lay.ok_of _ (e := 2) f8 p.tag p.c0 p.cs.injective (fun _ => rfl) (by simp [f8]) (by
    have := spans_Q (p.emb p.bo p.nb p.sz.2.2.2.1) p.ka
    rw [Fintype.card_fin] at this
    rw [p.gates_card]
    simp only [Y0]
    convert this)
/-- The bytes of the wires: two a cell. -/
noncomputable def by' : (Cs ⊕ Sp → B) → Cs × Bool → E := bytes (p.c • Algebra.trace E B) (fun z => Sum.inl z.1)
  fun z => if z.2 then 1 else p.θ + algebraMap E B (Algebra.trace E B p.θ)
noncomputable def pack (v : Cs × Bool → E) (sp : Sp → B) : Cs ⊕ Sp → B :=
  Sum.elim (fun i => algebraMap E B (v (i, false)) + algebraMap E B (v (i, true)) * p.θ) sp
theorem by_pack (v sp) : p.by' (p.pack v sp) = v := pack_onto (rank_two p.hE p.hB) p.hθ v sp
theorem ex (Z : Circ E L (Cs × Bool) Gc m) : ∃ Y : p.LayT m,
    ∀ w, ((p.Y0 m).at (fun (_ _ : Unit) => Y) () ()).Rel w ↔ Z.Holds (p.by' w) := by
  have : CharP E 2 := (algebraMap E B).charP (algebraMap E B).injective 2
  have hθ : p.θ ∉ Set.range (algebraMap E B) := fun ⟨e, h⟩ => by
    have := p.hθ
    rw [← h, Algebra.trace_algebraMap, rank_two p.hE p.hB, two_nsmul, CharTwo.add_self_eq_zero, mul_zero] at this
    exact zero_ne_one this
  obtain ⟨co, kx, kc, cc, h⟩ := lay_of_circ p.hE hθ Z (p.Y0 m) rfl _ _
    (fun t => beta_trace p.hE (rank_two p.hE p.hB) _ p.hj p.c t) _ _
  exact ⟨{ p.Y0 m with co := co, kx := Sum.elim kx 0, kb := 0, kc := Sum.elim kc 0, cc := cc, c0 := Z.c0 }, h⟩

def x : Fin (2 ^ p.ka) ↪ B := p.emb 0 _ (by have := p.sz; omega)
def pt : Fin r.S × Fin r.P ↪ B := finProdFinEquiv.toEmbedding.trans (p.emb p.off _ p.sz.2.2.2.2.2.1)
def ν : Fin (2 * r.s - 1) ↪ L := (p.emb 0 _ (by have := p.sz; omega)).trans ⟨algebraMap B L, (algebraMap B L).injective⟩
def ι (r : Row) : Fin r.s ↪ Fin (2 * r.s - 1) := Fin.castLEEmb (by omega)
def o : Fin r.s ↪ L := (ι r).trans p.ν
noncomputable def ix : B → ℕ := Function.extend p.pt (fun z => finProdFinEquiv z) 0
theorem ix_pt (z) : p.ix (p.pt z) = finProdFinEquiv z := p.pt.injective.extend_apply _ _ z
theorem ix_ok : Set.InjOn p.ix (univ.map p.pt : Finset B) ∧ ∀ z, p.ix (p.pt z) < r.S * r.P :=
  ⟨fun a ha b hb e => by
    obtain ⟨y, -, rfl⟩ := mem_map.1 ha
    obtain ⟨z, -, rfl⟩ := mem_map.1 hb
    rw [ix_pt, ix_pt] at e
    rw [finProdFinEquiv.injective (Fin.ext e)], fun z => p.ix_pt z ▸ (finProdFinEquiv z).2⟩
theorem off_cells (ω z) : p.pt z ≠ p.x ω := fun e => by
  have := p.sz; have := ω.2; have := (finProdFinEquiv z).2
  have := p.can.inj (finProdFinEquiv z + p.off) (by omega) (ω + 0) (by omega) e
  omega

/-- Raw coins: symbols of Γ and words r'; (θ, ε, ζ, ξ); words X_i of 32 bits and T_i below a P. -/
abbrev Raw1 := (Fin (r.η + p.w - 1) → B) × (Fin r.s → L)
abbrev Raw3 (r : Row) (a : ℕ) := (Fin r.l → Fin (2 ^ 32)) × (Fin r.l → Fin (a * r.P))
variable (a : ℕ) [NeZero a]
noncomputable def draw : Raw3 r a → Coin7 (Fin r.S) (Fin r.P) r.l := Draw.spec Draw.shift p.sz.2.2.2.2.2.2.2.1 Fin.modNat 0
/-- The errors ε are met: round 1 by the row's count, round 2 by max(2, 2s - 2)/2^128, round 3 by cov of the draw. -/
def Errs (ε : ℕ → ℝ) : Prop := (∃ l1, Row.One { r with lam := l1 } ∧ 1 / 2 ^ l1 ≤ ε 0) ∧
  ((max 2 (2 * r.s - 2) : ℕ) : ℝ) / (2 ^ 128 : ℕ) ≤ ε 1 ∧ Cov p.pt (p.draw a) r.A (ε 2) ∧ ∀ i, 0 ≤ ε i
theorem Errs.mono {ε ε'} (h : p.Errs a ε) (le : ∀ i, ε i ≤ ε' i) : p.Errs a ε' :=
  ⟨h.1.imp fun _ h => ⟨h.1, h.2.trans (le 0)⟩, h.2.1.trans (le 1), fun G g => (h.2.2.1 G g).trans (le 2),
    fun i => (h.2.2.2 i).trans (le i)⟩
variable {Hd Port Msg Sym Chal : Type} (Yf : Hd → Port → p.LayT m) (Z : Hd → Port → Circ E L (Cs × Bool) Gc m)
noncomputable def lay (hd : Hd) (q : Port) : p.LayT m := (p.Y0 m).at Yf hd q
theorem ok (hd q) : (p.lay Yf hd q).OK := let h := p.ok0 (m := m); ⟨h.deg, h.onto, h.ext, h.pads, h.apart⟩
/-- The coefficients Yf lay the circuits Z: by choice (pick), or by the specified closed forms (closed). -/
def Lays : Prop := ∀ hd q w, (p.lay Yf hd q).Rel w ↔ (Z hd q).Holds (p.by' w)
noncomputable def pick (hd : Hd) (q : Port) : p.LayT m := (p.ex (Z hd q)).choose
section forms
variable {Tm : Type} [Fintype Tm] (la : ℕ → E) (wt : Hd → Fin m → Tm → L) (f0 : Hd → Tm → E) (fa : Tm → Cs × Bool → E)
  (c : Port → Fin m → L)
noncomputable def forms (hd : Hd) (q : Port) : Forms E B L (Fr B) (Cs × Bool) (Cs ⊕ Sp) Tm m :=
  ⟨finCongr (rank_16 p.hB), algebraMap E B p.c, p.θ, la, fun z => .inl z.1,
    fun z => if z.2 then 1 else p.θ + algebraMap E B (Algebra.trace E B p.θ), wt hd, f0 hd, fa, c q⟩
noncomputable def closed (hd : Hd) (q : Port) : p.LayT m := (p.forms la wt f0 fa c hd q).lay (Z hd q) (p.Y0 m)
theorem lays_closed [IsScalarTower E B L] (lin : ∀ hd q v, (Z hd q).Lin.symm v = ∑ j ∈ range 8, la j * v ^ 2 ^ j)
    (c0 : ∀ hd q i, (Z hd q).c0 i = ∑ t, f0 hd t • wt hd i t - c q i)
    (ca : ∀ hd q i v, (Z hd q).ca i v = ∑ t, fa t v • wt hd i t) : p.Lays (p.closed Z la wt f0 fa c) Z := fun hd q =>
  Forms.OK.rel (F := p.forms la wt f0 fa c hd q) ⟨fun j t => (frob_pow (ZMod 2) B j t).trans (by rw [ZMod.card]; rfl), p.hj,
    fun t => by
      rw [LinearMap.smul_apply, smul_eq_mul, map_mul, FiniteField.algebraMap_trace_eq_sum_pow, rank_two p.hE p.hB,
        Nat.card_eq_fintype_card, p.hE]
      simp [sum_range_succ, forms], p.hθ, lin hd q, c0 hd q, ca hd q⟩ p.hE
end forms
variable (col : Sym → Col B (Fin r.η) (Fin p.nr) (Fin 8)) (w1 : Chal → p.Raw1) (w2 : Chal → Coin2 L (Fin r.s) (Fr B) (Fin 2))
  (w3 : Chal → Raw3 r a) (mR : Msg → Fin r.η → B[X]) (my : Hd → Port → Chal → Msg → Cl (Fin 2) (Fr B) × Fin r.s → L)
  (mT : Hd → Port → Chal → Msg → Tail L (Fin r.s)) (mW : Hd → Port → Chal → Msg → Chal → Msg → Fin 8 → B[X])
noncomputable def three : Three Hd Port Msg Sym Chal B L :=
  (p.Y0 m).three Yf r p.κ p.x (nov B (2 ^ p.ka)) p.o (.refl _) p.ew p.pt (p.draw a) p.ix col
    (fun ρ => ((w1 ρ).1, adj p.tag p.cs p.sec p.hs p.ω p.hω (w1 ρ).2)) w2 w3 mR my mT mW
theorem sound (hm : m ≤ r.m) {ε : ℕ → ℝ} (h : p.Errs a ε) : (p.three a Yf col w1 w2 w3 mR my mT mW).Sound ε := by
  obtain ⟨⟨l1, h1, e0⟩, e1, cv, ε0⟩ := h
  have hR : ∀ σ, 2 ^ (128 - r.tb) ≤ #(cls L p.tag (p.cs σ)) := fun σ => by
    have := cls_card (L := L) p.tag (fun a => ⟨_, p.hs a⟩) (p.cs σ)
    rw [p.hA, p.hL, ← Nat.sub_add_cancel p.sz.2.2.2.2.2.2.2.2, pow_add] at this
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) this).ge
  refine ⟨fun hd q => (p.lay Yf hd q).knows p.κ p.o (.refl _) p.ew p.pt (p.draw a) p.x.injective
    ((nov_monic _).2.trans (Fintype.card_fin _).symm).le (by rw [Fintype.card_fin, ← p.sz.1]; exact Nat.lt_succ_self _)
    (p.ok Yf hd q).deg (le_trans ?_ e0) (by rwa [Fintype.card_fin, p.hL]) (ε0 2) cv, cv, ε0⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, p.hB]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (r.prod_le _ (Fintype.card_fin _) hR
    (p.gates_card.trans_le p.sz.2.1) hm) (by unfold Lam; positivity)) _) h1.le
/-- The field rows: decoded symbols give bytes that satisfy the circuit. -/
theorem rows {Z} (hY : p.Lays Yf Z) (hd q t) (h : ((p.three a Yf col w1 w2 w3 mR my mT mW).n hd q).Wit t) :
    (Z hd q).Holds (p.by' ((p.Y0 m).wires t)) := (hY hd q _).1 ((p.lay Yf hd q).rel_of_wit h)
/-- Uniform raw words give uniform coins (pr: the probability of any law on Chal). -/
theorem coins {pr : ℕ → (Chal → Prop) → ℝ} (u1 : ∀ Ev, pr 0 (fun ρ => Ev (w1 ρ)) = Pr Ev)
    (u2 : ∀ Ev, pr 1 (fun ρ => Ev (w2 ρ)) = Pr Ev) (u3 : ∀ Ev, pr 2 (fun ρ => Ev (w3 ρ)) = Pr Ev) :
    let T := p.three a Yf col w1 w2 w3 mR my mT mW
    (∀ Ev, pr 0 (fun ρ => Ev (T.c1 ρ)) = Pr Ev) ∧ (∀ Ev, pr 1 (fun ρ => Ev (T.c2 ρ)) = Pr Ev) ∧
      ∀ Ev, pr 2 (fun ρ => Ev (T.c3 ρ)) = Pr Ev :=
  ⟨fun Ev => (u1 fun z => Ev (z.1, adj p.tag p.cs p.sec p.hs p.ω p.hω z.2)).trans ((Pr_inst _ _ _).trans
    ((coins1_unif (G := Fin (r.η + p.w - 1) → B) p.tag p.cs p.sec p.hs p.ω p.hω Ev).trans (Pr_inst _ _ _))),
    fun Ev => (u2 Ev).trans (Pr_inst _ _ _), u3⟩
theorem deg_eq (h0 : 0 < r.l) : r.d + 1 = Fintype.card (Fin (2 ^ p.ka)) + r.l := by
  rw [Fintype.card_fin, ← p.sz.1, Row.d]; omega
theorem M_deg : (nov B (2 ^ p.ka)).natDegree = Fintype.card (Fin (2 ^ p.ka)) := (nov_monic _).2.trans (Fintype.card_fin _).symm
variable {Yf Z} (hY : p.Lays Yf Z) {hd : Hd} {q : Port} {v : Cs × Bool → E} (hv : (Z hd q).Holds v)
include hY hv
theorem laid (sp) : (p.lay Yf hd q).Rel (p.pack v sp) := (hY hd q _).2 ((p.by_pack v sp).symm ▸ hv)
/-- Completeness: an honest tape passes on its own table, for all coins. -/
theorem complete (sp g ρ θ ω) {z} (hz : z ∈ Tapes (p.lay Yf hd q).inner p.x (nov B (2 ^ p.ka)) r.d
      (Lay.fill (p.ok Yf hd q) (p.laid hY hv sp))) :
    let T := p.three a Yf col w1 w2 w3 mR my mT mW
    let c := (view (T.n hd q) T.κ T.x T.M T.Γ (Lay.fill (p.ok Yf hd q) (p.laid hY hv sp)) g ρ (T.dl θ) ∅ z).1
    AccT (T.n hd q) T.κ T.x T.M T.Γ T.d T.pt T.draw (T.chk hd q ρ c.y ((p.lay Yf hd q).tail p.o ρ c.y) θ) c
      (fun b => (fun h => (z.2.1 h).eval b, fun i => (z.2.2 i).eval b)) univ ω :=
  Lay.sim_passes (Y := p.lay Yf hd q) p.o (ApprovalProof.complete _ p.κ (hankel (.refl _) p.ew) _ g ρ _ (opened p.pt (p.draw a ω))
    p.x.injective p.M_deg.le hz) _ fun _ => rfl
/-- Zero knowledge: spare cells by any law, tapes uniform; what is shown has the law of Sim, which reads (hd, q) and coins. -/
theorem hides (h0 : 0 < r.l) (μ : TapeTheorems.Law (Sp → B)) (sh g ρ δ ω) (f : _ → ℝ) :
    ∃ ne : ∀ sp, (Tapes (p.lay Yf hd q).inner p.x (nov B (2 ^ p.ka)) r.d (Lay.fill (p.ok Yf hd q) (p.laid hY hv sp))).Nonempty,
      μ.E (fun sp => unifE (tapes_finite _ _) (ne sp) fun z => f ((p.lay Yf hd q).shown p.o sh (view (p.lay Yf hd q).inner p.κ
        p.x (nov B (2 ^ p.ka)) (hankel (.refl (Fin r.η)) p.ew) (Lay.fill (p.ok Yf hd q) (p.laid hY hv sp)) g ρ δ
        (opened p.pt (p.draw a ω)) z))) = (p.lay Yf hd q).sim p.κ (nov B (2 ^ p.ka)) (hankel (.refl _) p.ew) r.d p.x.injective
        g ρ δ (opened p.pt (p.draw a ω)) fun u => f ((p.lay Yf hd q).shown p.o sh u) :=
  Lay.wires_any_law p.κ _ (p.ok Yf hd q) p.x.injective p.pt p.off_cells (p.deg_eq h0) p.M_deg (nov_monic _).1.ne_zero μ _ (p.laid hY hv)
    p.o sh g ρ δ _ f
omit hY hv

/-- One challenge type for all rounds, messages and columns read as they stand. -/
abbrev Raw := p.Raw1 × Coin2 L (Fin r.s) (Fr B) (Fin 2) × Raw3 r a
abbrev Words (B L : Type) [Field B] [Field L] [Algebra (ZMod 2) B] (r : Row) :=
  (Fin r.η → B[X]) × (Cl (Fin 2) (Fr B) × Fin r.s → L) × Tail L (Fin r.s) × (Fin 8 → B[X])
instance : Nonempty (Raw3 r a) := ⟨0, fun _ => ⟨0, Nat.mul_pos (NeZero.pos a) (NeZero.pos r.P)⟩⟩
variable (Yf)
noncomputable def obj : Three Hd Port (Words B L r) (Col B (Fin r.η) (Fin p.nr) (Fin 8)) (p.Raw a) B L :=
  p.three a Yf id (·.1) (·.2.1) (·.2.2) (·.1) (fun _ _ _ u => u.2.1) (fun _ _ _ u => u.2.2.1) fun _ _ _ _ _ u => u.2.2.2
theorem obj_coins : let μ := TapeTheorems.Law.uniform (p.Raw a); let T := p.obj a Yf
    (∀ Ev, μ.P (fun ρ => Ev (T.c1 ρ)) = Pr Ev) ∧ (∀ Ev, μ.P (fun ρ => Ev (T.c2 ρ)) = Pr Ev) ∧
      ∀ Ev, μ.P (fun ρ => Ev (T.c3 ρ)) = Pr Ev :=
  p.coins a Yf _ _ _ _ _ _ _ _ (pr := fun _ => (TapeTheorems.Law.uniform (p.Raw a)).P) (fun Ev => (uniform_P _).trans (Pr_left Ev))
    (fun Ev => (uniform_P _).trans ((Pr_right fun z : _ × Raw3 r a => Ev z.1).trans (Pr_left Ev)))
    fun Ev => (uniform_P _).trans ((Pr_right fun z : _ × Raw3 r a => Ev z.2).trans (Pr_right Ev))
/-- The type whose messages are the wire vectors; it accepts iff the four tests hold. -/
noncomputable def wire (kq : Hd → Port → Cl (Fin 2) (Fr B) → (Gc ⊕ Gs) ⊕ Fin (8 * r.s) → B)
    (cq : Hd → Port → Fin m → Fr B → L) :
    Three Hd Port (Msgs B L (Fin r.η) (Cl (Fin 2) (Fr B) × Fin r.s) (Fin r.s) (Fin (2 * r.s - 1))) Sym Chal B L :=
  p.three a Yf col w1 w2 w3 (fun b e => nv (r.d + 1) (b.R · e)) (fun hd q ρ b => b.y - (p.lay Yf hd q).shift (kq hd q) (cq hd q)
    (adj p.tag p.cs p.sec p.hs p.ω p.hω (w1 ρ).2)) (fun _ _ _ b => Lay.ptail p.ν b)
    fun _ _ _ _ _ b u => nv (r.d + 2 ^ p.ka + 1) fun i => p.κ.repr (b.V i) u
theorem wire_check {kq cq} {c : Hd → Port → Fin m → L} (sp : ∀ hd q, (p.lay Yf hd q).Split (kq hd q) (cq hd q) (c hd q))
    (hd q ρ0 ρ1 ρ f m1 m2) : let T := p.wire a Yf col w1 w2 w3 kq cq
    (p.lay Yf hd q).Check p.κ p.ν (ι r) p.pt p.x (hankel (.refl _) p.ew) (2 ^ p.ka) r.d (kq hd q) (cq hd q) (c hd q)
      (T.c1 ρ0).1 (T.c1 ρ0).2 (w2 ρ1) { m1 with V := m2.V } (T.orc f) (p.draw a (w3 ρ)) ↔
    AccT (T.n hd q) T.κ T.x T.M T.Γ T.d T.pt T.draw (T.ok hd q ρ0 ρ1 m1) (T.pre hd q ρ0 ρ1 m1 m2) (T.orc f) univ (T.c3 ρ) :=
  (p.Y0 m).three_check p.κ p.ν (ι r) p.pt p.can (by have := p.sz; omega) (.refl _) (by simp) Yf r (.refl _) p.ew (p.draw a)
    p.ix col _ w2 w3 sp hd q ρ0 ρ1 ρ f m1 m2
end Plan

/-- The approval's family: the gates of Z, the matrix μ from the header, c from the port. -/
noncomputable def Circ.link {E L V Gc K K' O Hd Port : Type} {m : ℕ} [Field E] [Field L] [Algebra E L] [Fintype V]
    [Fintype Gc] [Fintype O] {Z : Circ E L V Gc m} (P : Z.Block K (Fin m)) (F : Z.Block K' O) (μ : Hd → Fin m → O → L)
    (c : Port → Fin m → L) (hd : Hd) (q : Port) : Circ E L V Gc m :=
  { Z with c0 := (Circ.claims_exist P F (c q) (μ hd)).choose, ca := (Circ.claims_exist P F (c q) (μ hd)).choose_spec.choose }
theorem Circ.link_iff {E L V Gc K K' O Hd Port : Type} {m : ℕ} [Field E] [Field L] [Algebra E L] [Fintype V]
    [Fintype Gc] [Fintype O] {Z : Circ E L V Gc m} {rk} (o : Z.Ord rk) (P : Z.Block K (Fin m)) (F : Z.Block K' O)
    (μ : Hd → Fin m → O → L) (c : Port → Fin m → L) (hd : Hd) (q : Port) :
    (∀ v, (Circ.link P F μ c hd q).Holds v → c q = P.fn (v ∘ P.key) + full (μ hd) (F.fn (v ∘ F.key))) ∧
    (Disjoint P.A F.A → ∀ k z, c q = P.fn k + full (μ hd) (F.fn z) →
      ∃ v, (Circ.link P F μ c hd q).Holds v ∧ v ∘ P.key = k ∧ v ∘ F.key = z) :=
  have cl := (Circ.claims_exist P F (c q) (μ hd)).choose_spec.choose_spec
  ⟨fun _ h => Circ.rows_imply o P F (full (μ hd)) (c q) cl h, Circ.rows_of o P F (full (μ hd)) (c q) cl⟩

instance : NeZero rowP.S := ⟨by decide⟩
instance : NeZero rowP.P := ⟨by decide⟩
/-- rowF, rowP and their kin: 64 strata of 16, k = 32, s = 4. -/
def Row.Std (r : Row) : Prop := r.S = 64 ∧ r.P = 16 ∧ r.k = 32 ∧ r.s = 4 ∧ r.n = 4096 ∧ r.tb = 3 ∧ r.l ≤ 64
theorem std_rows : rowF.Std ∧ rowP.Std := by unfold Row.Std; decide
/-- A plan exists at such a row for any sizes that fill nr rows of 32 cells and nb blocks of 32 gates. -/
theorem plan_row {E B L Gc Gs Cs Sp : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra B L] [Algebra E B]
    [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] {r : Row} (hr : r.Std)
    (hE : Fintype.card E = 256) (hB : Fintype.card B = 2 ^ 16) (hL : Fintype.card L = 2 ^ 128) {nb nr : ℕ} (h1 : nb ≤ 128)
    (hg : Fintype.card Gc + Fintype.card Gs + 32 = 32 * nb)
    (hc : nr * 32 = Fintype.card Cs + Fintype.card Sp + (1088 + nb * 32)) :
    ∃ p : Plan E B L Gc Gs Cs Sp (Fin 3 → ZMod 2) r, (p.ka, p.nb, p.bo, p.nr, p.off, p.w) = (5, nb, 128, nr, 32, nr + 16) := by
  obtain ⟨S, P, l, k, η, s, n, m, tb, fb, lam⟩ := r
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl⟩ := hr
  have f16 := rank_16 hB
  have f8 : finrank B L = 8 := by
    have := Module.card_eq_pow_finrank (K := B) (V := L)
    rw [hB, hL, ← pow_mul] at this
    have := Nat.pow_right_injective le_rfl this
    omega
  have ht : 3 ≤ 16 := by omega
  let tag : B →ₗ[ZMod 2] Fin 3 → ZMod 2 :=
    (LinearMap.funLeft _ _ (Fin.castLE ht)).comp (finBasisOfFinrankEq _ B f16).equivFun.toLinearMap
  choose sec hs using (LinearMap.funLeft_surjective_of_injective (ZMod 2) (ZMod 2) _ (Fin.castLE_injective ht)).comp
    (finBasisOfFinrankEq _ B f16).equivFun.surjective
  obtain ⟨cs⟩ : Nonempty (Fin 4 ↪ {a : Fin 3 → ZMod 2 // a ≠ 0}) := Function.Embedding.nonempty_of_card_le (by simp)
  obtain ⟨om, can⟩ := exists_cantor hB
  obtain ⟨θ, hθ⟩ := Algebra.trace_surjective E B 1
  obtain ⟨ω, hω⟩ := Algebra.trace_surjective B L 1
  have eg : (Gc ⊕ Gs) ⊕ Fin (8 * 4) ≃ Fin (2 ^ 5 * nb) := Fintype.equivOfCardEq (by simp [hg])
  have cell : Fin nr × Fin (2 ^ 5) ≃ (Cs ⊕ Sp) ⊕ (Cl (Fin 2) (Fr B) × Fin (8 * 4)) ⊕ Fin nb × Fin (2 ^ 5) :=
    Fintype.equivOfCardEq (by simp [f16, hc])
  exact ⟨⟨hE, hB, hL, om, can, 5, nb, 128, nr, 32, nr + 16, by simp only at hl ⊢; omega, eg, cell,
    Fintype.equivOfCardEq (by simp), finBasisOfFinrankEq B L f8, fun j => ⟨8 * j, by omega⟩, fun _ => rfl, θ, 1,
    by rw [hθ, one_mul], tag.toAddMonoidHom, sec, hs, ω, hω, cs.trans (.subtype _), fun σ => (cs σ).2, by simp⟩, rfl⟩
noncomputable def epsP (i : ℕ) : ℝ := if i = 0 then 1 / 2 ^ 133 else if i = 1 then 6 / 2 ^ 128 else 9 / 2 ^ 129
section
variable {E B L Gc Gs Cs Sp A : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A]
theorem Plan.errs_P (p : Plan E B L Gc Gs Cs Sp A rowP) : p.Errs 4096 epsP :=
  ⟨⟨133, rowP_errs.1.1, le_rfl⟩, show ((6 : ℕ) : ℝ) / (2 ^ 128 : ℕ) ≤ 6 / 2 ^ 128 by norm_num, cov_rowP p.pt,
    fun i => by unfold epsP; positivity⟩
end
end LoggedLedger.ApprovalProof
