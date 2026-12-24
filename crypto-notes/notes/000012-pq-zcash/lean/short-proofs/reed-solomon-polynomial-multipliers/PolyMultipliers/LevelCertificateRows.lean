import PolyMultipliers.MergedLevelChecks
import PolyMultipliers.SingleRootArgument
/-! Rows of the certificate that are instances of the theorem on the last level, and its
non-interactive form. -/
open Polynomial Finset Module
open scoped NNReal
namespace PolyMultLevels
deriving instance DecidableEq for Points

/-- The row `x` has the form of a last level with `μ = 2^l` and `t` strata of size `m`: `|K| = 2^64`,
powers, `A ≥ k + 3r`, dual form with `c = 3`, and a merging coin counted with at least `t/|F|`. -/
def Shape.IsLevel (x : Shape) (l H m t : ℕ) : Prop :=
  x.Q = 2 ^ 64 ∧ x.e = x.r + 1 ∧ x.s = 1 ∧ x.law = .powers ∧ x.clause = .large ∧ x.half = false ∧
  x.inner = .poly (2 ^ 64) 1 3 (2 ^ l) H (3 * 2 ^ l - 1) 0 (2 ^ 192 - 2 ^ 128) ∧
  x.pts = .strata [(m, t)] ∧ 0 < x.last.add.2 ∧ t * x.last.add.2 ≤ x.last.add.1 * 2 ^ 192

instance (x : Shape) (l H m t : ℕ) : Decidable (x.IsLevel l H m t) := by
  unfold Shape.IsLevel; infer_instance

def Shape.isLevel (x : Shape) : Bool := match x.inner, x.pts with
  | .poly _ _ _ μ H _ _ _, .strata [(m, t)] => x.IsLevel μ.log2 H m t
  | _, _ => false

lemma Shape.isLevel_spec {x : Shape} (h : x.isLevel) : ∃ l H m t, x.IsLevel l H m t := by
  unfold isLevel at h
  split at h
  · exact ⟨_, _, _, _, of_decide_eq_true h⟩
  · cases h

theorem Level.row {K F Pos O St Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    [Fintype K] [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)
    (hK : Fintype.card K = 2 ^ 64) (h3 : finrank K F = 3) {past : Proto St} {π : St → Proto O}
    {cl : St → O → Claim F Λ.w Λ.l}
    {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
    {Rel : St → Wit → Prop} (hc : (Λ.inClear past π cl ext).Knowledge Rel)
    {later : St → Λ.View O → Proto Prop}
    (hl : ∀ a p, p.Short → ¬ p.merged (cl a p.o) → (later a p).RBR Not)
    (Off : Set (Dom → K)) (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H)
    {x : Shape} (hx : x.Holds) {m : ℕ} (h : x.IsLevel Λ.l Λ.H m Λ.t)
    (e : (Λ.b, Λ.w, Λ.r, #Dom) = (64, x.w, x.r, x.n)) (hm : ∀ q, #(Λ.str q) = m) :
    ∃ ε₁ εζ εq : ℝ≥0, Below (ε₁ * x.first.mul.val) x.first.target ∧
      Below (εζ * x.second.mul.val) x.second.target ∧ Below (εq * x.last.mul.val) x.last.target ∧
      (Λ.concreteLevel past π cl ext Off ε₁ εζ εq later A pr).Knowledge Rel := by
  obtain ⟨hQ, he, hs, h1, h2, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨⟨⟨a1, -, -, a2⟩, -, -, a3, -, -, -, -, -, ⟨-, a4⟩, -, -, -, -, a5, -⟩, -, b1, b2, b3⟩ := hx
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  rw [h5] at a4
  have hk := a4.2.2.1
  have v0 : ∀ a : Fr, 0 ≤ a.val := fun a => by unfold Fr.val; positivity
  refine ⟨⟨_, add_nonneg (by unfold epsLong bin Fr.val; positivity) (v0 _)⟩, ⟨_, add_nonneg (v0 _) (v0 _)⟩,
    ⟨_, add_nonneg (by rw [Points.q_eq]; exact v0 _) (v0 _)⟩, b1, b2, b3, Λ.knowledge h3 (As := x.As)
    (e2 ▸ a3) (Nat.pos_of_mul_pos_left (hk ▸ a1)) (by have := a5 h2; omega)
    (le_add_of_le_of_nonneg (le_of_eq ?_) (v0 _)) (le_add_of_le_of_nonneg (le_of_eq ?_) (v0 _))
    (add_le_add (le_of_eq ?_) ?_) hc hl Off A pr⟩
  · simp [epsLong, Shape.η, Shape.c, Fr.val, he, hs, h1, hQ, hk, e1, e2, e3, e4, mul_comm]
    norm_num
  · simp only [Shape.zeta, h5, Fr.val, hK, e3]
    norm_num
  · simp only [Shape.Θ, Shape.wt, h4, h5, h6, Points.q, hk, hm, e3,
      show ∀ a b : ℕ, max a b - 1 = max (a - 1) (b - 1) by omega]
    simp
  · rw [Fr.val, hK, div_le_div_iff₀ (by positivity) (by exact_mod_cast h7)]
    exact_mod_cast h8

open scoped Classical
lemma IOP.Count.rbr {Tr Word : Type} {idx : Tr → ℕ} {G : Tr × List Word → Prop} {π : IOP Tr} :
    ∀ {Us : List Word}, π.Count idx Us.length → (π.full Us).RBR G →
      (π.full Us).RBR fun p => p.2.length = idx p.1 ∧ G p := by
  induction π with
  | done tr => exact fun h g => ⟨h, g⟩
  | send _ _ ih => exact fun h g m => ih m (h m) (g m)
  | coin b _ _ _ ih =>
    cases b
    · exact fun h ⟨bad, b1, b2⟩ => ⟨bad, b1, fun c hc => ih c (h c) (b2 c hc)⟩
    · exact fun h g U => let ⟨bad, b1, b2⟩ := g U
        ⟨bad, b1, fun c hc => ih c (by simpa using h c) (b2 c hc)⟩

theorem Level.program {K F Pos O Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    [Fintype F] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)
    {Pa O' Col At Lab Ext Str Inp : Type} [Fintype Lab] [Fintype Ext]
    [Fintype Inp] [Inhabited Col] {past : IOP Pa} {idx : Pa → ℕ} (hidx : past.Count idx 0)
    {π : Pa → Proto O} {cl : Pa → (ℕ → At → Col) → O → Claim F Λ.w Λ.l}
    {later : Pa → Λ.View O → Proto O'} {fin : Pa → (ℕ → At → Col) → Λ.View O → O' → Prop}
    {ext : Pa × List (At → Col) → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
    {Rel : Pa × List (At → Col) → Wit → Prop} {Off : Set (Dom → K)} {ε₁ εζ εq : ℝ≥0}
    {A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit} {pr : Projection K Λ.H}
    (h : (Λ.concreteLevel (past.full []) (fun a => π a.1) (fun a => cl a.1 (a.2.getD · default)) ext Off
      ε₁ εζ εq (fun a p => (later a.1 {p with U₀ := 0, U := 0}).bind fun o' =>
        .done (fin a.1 (a.2.getD · default) p o')) A pr).Knowledge Rel)
    (off : Col → K) (row : Col → Fin Λ.w → K) (hOff : ∀ cols : Dom → Col, off ∘ cols ∈ Off)
    (pos : Dom → At) (fmt : (Λ.iop past π ε₁ εζ εq later).clear.Format Str (Lab × Ext)) {ε : ℝ}
    (hε : 0 ≤ ε) (hg : Proto.Ground ε _ fmt) (root : Str → Lab) (path : At → List Bool)
    (tag : Inp → Query Col Lab Str) (reads : Pa × Λ.View O × O' → List (ℕ × At)) {n : ℕ}
    (adv : Alg Inp (Lab × Ext) (Argument _ Str Col Lab At)) :
    let view := fun (tr : Pa × Λ.View O × O') (U : ℕ → At → Col) => {tr.2.1 with
      U₀ := fun x => off (U (idx tr.1) (pos x)), U := fun i x => row (U (idx tr.1) (pos x)) i}
    let old := fun (a : Pa) (U : ℕ → At → Col) j => if j < idx a then U j else default
    let acc := fun tr U => (view tr U).clear (cl tr.1 (old tr.1 U) tr.2.1.o) ∧
      fin tr.1 (old tr.1 U) (view tr U) tr.2.2
    let game := adv.bind (verify root ⟨_, fmt, []⟩ tag path reads acc)
    (∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U') →
    game.prog.Bound n → Pr (fun H : Inp → Lab × Ext => ∃ roots tr, game.out H = some (roots, tr) ∧
      let Us := roots.map (descent (game.prog.run tag H []) path)
      ¬ ∃ w ∈ ext (tr.1, Us.dropLast) ((view tr (Us.getD · default)).array A pr),
        Rel (tr.1, Us.dropLast) w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  intro view old acc game loc hb
  have h0 := IOP.Count.rbr (Us := []) hidx ((Proto.rbr_bind _ _).1 h)
  refine program_knowledge (π := Λ.iop past π ε₁ εζ εq later) (acc := acc) (good := fun tr Us =>
    ∃ w ∈ ext (tr.1, Us.dropLast) ((view tr (Us.getD · default)).array A pr),
      Rel (tr.1, Us.dropLast) w) loc ?_ fmt hε hg root path tag adv hb
  rw [Level.iop, rbr_last]
  refine h0.mono ?_
  rintro ⟨a, Us⟩ ⟨h1, h2⟩ U
  replace h1 : Us.length = idx a := h1
  have e1 : (Us ++ [U]).getD (idx a) default = U := by rw [← h1]; simp
  have e2 : old a ((Us ++ [U]).getD · default) = (Us.getD · default) := funext fun j => by
    simp only [old, ← h1]
    split_ifs with hj
    · exact List.getD_append _ _ _ _ hj
    · exact (List.getD_eq_default _ _ (not_lt.1 hj)).symm
  have := (Proto.rbr_bind _ _).1 h2 (⟨_, hOff fun x => U (pos x)⟩, fun i x => row (U (pos x)) i)
  obtain ⟨bad, b1, b2⟩ := this
  refine ⟨bad, b1, fun ans hb => (Proto.rbr_bind _ _).2 fun g => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 (b2 ans hb g)).mono fun o ho h => ?_)⟩
  obtain ⟨bad, b1, b2⟩ := ho h
  refine ⟨bad, b1, fun ζ hb g₂ => ?_⟩
  obtain ⟨bad, b1, b2⟩ := b2 ζ hb g₂
  refine ⟨bad, b1, fun c hb => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    ((Proto.rbr_bind _ _).1 (b2 c hb))).mono fun o' ho => ?_)⟩
  simp only [Proto.RBR, acc, view, e1, e2, List.dropLast_concat] at ho ⊢
  exact ho
end PolyMultLevels
