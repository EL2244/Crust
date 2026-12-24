import RowLevels.TowerSoundness
import RowLevels.TopStageCompleteness
import RowLevels.TowerControl
/-!
# The block proof's last level, and soundness of a stack of levels

These statements serve notes/short-proofs/flat-block-proof.md.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds
open PolyMultLevels FoldTowerTests
/-- The 45 listed last levels: each round errs at most 2^(-134) or 2^(-133) after grinding. -/
theorem last_levels_hold : ∀ x ∈ lastLevels, x.Holds := BlockRowProofs.last_levels_hold

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
/-- At s = 1, with cap pr_0, packed, one set, on any set of found columns. -/
theorem last_names (L : Last B F) (Dom : Finset B) (U : B → Fin L.w → F) {ℓ As r r₀ : ℕ} {ε' ε'' : ℝ}
    {j : ℕ → ℕ} (hn : #Dom ≤ ℓ) (hℓ : ℓ ≤ Fintype.card B) (h2 : 2 ≤ L.c) (hw : 0 < L.w) (hA : L.d + 1 + r ≤ As)
    (h' : 0 < ε') (h1 : ε' ≤ 1) (h'' : 0 < ε'') (hj : ∀ ν ∈ ProjQuotientTest.costs L.d As r, ν + 2 ≤ j ν ∧ L.d + j ν ≤ As) :
    let Q := Fintype.card B
    let q : ℝ := Fintype.card F
    L.Names Dom U As r r₀ (ProjQuotientTest.epsLongG Q ℓ L.d 1 As r ε' ε'' (ProjQuotientTest.w0 Q ℓ 1)
      (fun db => ProjQuotientTest.Eone L.p L.c #L.Z db (L.w / q)) j fun ν =>
        min (ProjQuotientTest.sp1 Q ν (ProjQuotientTest.Eone L.p L.c #L.Z (j ν - 2) ((L.w - 1 : ℕ) / q)))
          (ProjQuotientTest.spFine Q L.p (2 * L.c ^ 2 - 2 * L.c) (j ν) ν (ProjQuotientTest.Eone L.p L.c #L.Z (j ν) (L.w / q))))
      (ProjQuotientTest.epsG Q ℓ L.d 1 As r r₀ L.c ε' ε'') := by
  apply BlockRowProofs.last_names <;> assumption

/-- **Last levels** (r_0 = 3, m = 13), in trace form, with the decoder clause on any k + 2m points. -/
theorem last_level_test (L : Last B F) (Dom : Finset B) (U : B → Fin L.w → F) {ℓ As r r₀ m : ℕ} {ε₁ εγ : ℝ}
    (hn : #Dom ≤ ℓ) (h2 : 2 ≤ L.c) (hm : r₀ ≤ m) (hA : L.d + 1 + r ≤ As) (hA' : L.d + 1 + 2 * m ≤ As)
    (h : L.Names Dom U As r r₀ ε₁ εγ) :
    ∃ bad : L.short.Coins → Prop, Pr bad ≤ ε₁ ∧ ∀ s, ¬ bad s → ∀ v, ∃ φs : Option (ProjQuotientTest.Vec B L.W),
      (∀ φ ∈ φs, ProjQuotientTest.IsFrac φ) ∧ ∀ (ρ : Fin L.w → F) (y : (Fin L.ν → Bool) → F) (h : F[X]), h.degree < L.H →
      ∃ bad : L.Z → Prop, Pr bad ≤ (L.H - 1 + r₀ : ℕ) / #L.Z ∧ ∀ ζ, ¬ bad ζ → ∀ v',
      ∃ bad : (Fin L.p → F) × (Fin L.μ → F) → Prop, Pr bad ≤ εγ + ProjQuotientTest.wt (Fintype.card B) ℓ 1 0 (m + 1) ∧
      ∀ γ, ¬ bad γ → ∑ u, y u * v' u = h.eval ζ.1 → ∀ g : B[X], g.degree < L.d →
      ∀ S ⊆ Dom, As ≤ #S → (∀ x ∈ S, L.Pass U s v ρ ζ v' γ g x) →
      ∃ φ ∈ φs, ProjQuotientTest.nrm L.d φ ≤ r₀ ∧ h = ∑ u, y u • ∑ r, ρ r • L.pp φ r u ∧ (∃ χ, L.Solves U m S χ) ∧
        ∀ T ⊆ S, L.d + 1 + 2 * m ≤ #T → ∀ χ, L.Solves U m T χ → ∀ i, χ.1 * φ.2 i = φ.1 * χ.2 i :=
  BlockRowProofs.last_level_test L Dom U hn h2 hm hA hA' h

/-- Honest rows pass the last test at every point. -/
theorem last_complete (L : Last B F) (h2 : 2 ≤ L.c) (f : L.W × (Fin L.ν → Bool) → B[X])
    (hf : ∀ j, (f j).degree < L.H) (s : L.short.Coins) (ρ : Fin L.w → F) (ζ : L.Z) (γ) :
    let row := fun r (x : F) => ∑ a, L.θ a * aeval x (L.σ.asm fun u => f ((r, a), u))
    ∃ g : B[X], g.degree < L.d ∧ ∀ x, L.Pass (fun x r => row r (algebraMap B F x)) s
      (fun i => ∑ r : Fin L.w, (s i).2 ^ (r : ℕ) * row r (s i).1) ρ ζ
      (fun u => ∑ r, ρ r * ∑ a, L.θ a * aeval ζ.1 (f ((r, a), u))) γ g x :=
  BlockRowProofs.last_complete L h2 f hf s ρ ζ γ

/-- The last stage accepts honest rows after a true claim. -/
theorem last_stage_complete (L : Last B F) (h2 : 2 ≤ L.c) (Dom₀ : Finset B) (As m : ℕ) (ε₁ εζ εγ εq : ℝ≥0)
    {Q : Type} [Fintype Q] {t : ℕ} (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ Dom₀)
    (f : L.W × (Fin L.ν → Bool) → B[X]) (hf : ∀ j, (f j).degree < L.H) (cl : Proto (Prop × Dual F (L.Words → F) × F))
    (hcl : cl.Complete fun c => c.1 ∧
      c.2.1 (L.words (∑ r, Pi.single (L.idx r) fun u => PolyMultLevels.fold L.θ fun a => f ((r, a), u))) = c.2.2) :
    (L.stage Dom₀ As m ε₁ εζ εγ εq pts cl).Complete fun o => o.1 :=
  BlockRowProofs.last_stage_complete L h2 Dom₀ As m ε₁ εζ εγ εq pts hp f hf cl hcl

/-- Last levels exist (with level_exists). -/
theorem last_exists (l : Lvl B F) (hZ : l.Z.Nonempty) {R w : ℕ} (hw : w ≤ 2 ^ R) (p : ℕ) :
    ∃ L : Last B F, L.R = R ∧ L.ν = l.ν ∧ L.H = l.H ∧ L.d + 1 = l.c.k ∧ L.w = w ∧ L.p = p ∧ L.c = finrank B F ∧
      L.Z = l.Z ∧ ∀ j g, L.ent j g = g.coeff j :=
  BlockRowProofs.last_exists l hZ hw p

/-- A listed last level meets the hypotheses of last_level_test. -/
theorem last_row {x : TRow} (hx : x.Holds) (hB : Fintype.card B = 2 ^ 32) (L : Last B F) (hc : L.c = 4)
    (hd : L.d = x.ρ.d) (hw : L.w = x.w) (hp : L.p = x.p) (hZ : 2 ^ 128 - 2 ^ 65 ≤ #L.Z) (Dom : Finset B)
    (hn : #Dom ≤ x.ρ.n) (U : B → Fin L.w → F) :
    L.d + 1 + x.ρ.r ≤ x.ρ.A ∧ L.d + 1 + 2 * 13 ≤ x.ρ.A ∧
      L.Names Dom U x.ρ.A x.ρ.r 3 (ProjQuotientTest.dy x.ρ.t₁) (ProjQuotientTest.dy x.ρ.tγ) :=
  BlockRowProofs.last_row hx hB L hc hd hw hp hZ Dom hn U

/-- A listed last level is a tower of height one, at its listed errors. -/
theorem tower_row {x : TRow} (hx : x.Holds) (hB : Fintype.card B = 2 ^ 32) (h4 : finrank B F = 4)
    (Dom₀ : Finset B) (hn : #Dom₀ = x.ρ.n) (h1 : 1 ≤ x.ρ.d) (hk : x.ρ.d + 1 < x.ρ.n) {Q : Type} [Fintype Q]
    (pts : Q → Fin x.t → B) {εq : ℝ≥0} (hq : ∀ T : Finset B, #T < x.ρ.A → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq) :
    ∃ L : Last B F, L.ν = x.ν ∧ L.H = x.H ∧ L.w = x.w ∧ L.p = x.p ∧ 2 ^ 128 - 2 ^ 64 ≤ #L.Z ∧
      Tower B F _ (L.stage Dom₀ x.ρ.A 13 (2 ^ 10 / 2 ^ x.lam) ((L.H - 1 + 3 : ℕ) / #L.Z) (2 ^ 10 / 2 ^ x.lam) εq pts) :=
  BlockRowProofs.tower_row hx hB h4 Dom₀ hn h1 hk pts hq

/-- The last level with any claim inserted after its samples. -/
theorem last_sound (L : Last B F) (Dom₀ : Finset B) {As r r₀ m t : ℕ} {ε₁ εγ εγ' εq : ℝ≥0} {Q : Type} [Fintype Q]
    (pts : Q → Fin t → B) (h2 : 2 ≤ L.c) (hm : r₀ ≤ m) (hA : L.d + 1 + r ≤ As) (hA' : L.d + 1 + 2 * m ≤ As)
    (h : ∀ D ⊆ Dom₀, ∀ U, L.Names D U As r r₀ ε₁ εγ) (hγ : εγ + ProjQuotientTest.wt (Fintype.card B) #Dom₀ 1 0 (m + 1) ≤ εγ')
    (hq : ∀ T : Finset B, #T < As → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq) :
    (L.stage Dom₀ As m ε₁ ((L.H - 1 + r₀ : ℕ) / #L.Z) εγ' εq pts).Sound :=
  BlockRowProofs.last_sound L Dom₀ pts h2 hm hA hA' h hγ hq

/-- Soundness passes down a stack of folding levels of any height. -/
theorem tower_sound {X : Type} {s : Stage F X} (h : Tower B F X s) : s.Sound :=
  BlockRowProofs.tower_sound h

/-- With the switch at level 0 (E = GF(2)): acceptance gives the tied table, and the claim before the switch holds on its bits. -/
theorem tower_claim {X E J : Type} [Fintype X] [Field E] [Algebra E F] [Fintype E] [Fintype J] {s : Stage F X}
    (h : Tower B F X s) {m : ℕ} (hm : finrank E F = 2 ^ m) (e : Basis J E F) (es : J → F)
    (hes : ∀ j j', Algebra.trace E F (es j * e j') = if j' = j then 1 else 0) (Ψ : J → X → F) (v : F) :
    (s ((switch m (Fintype.card E) (firstW (Fintype.card E) (finrank E F) es Ψ) v).bind fun c =>
      .done (True, c))).RBR fun o => o.1 → ∃ φ, o.2 φ ∧ ∑ j, ∑ x, Ψ j x * algebraMap E F (e.repr (φ x) j) = v :=
  BlockRowProofs.tower_claim h hm e es hes Ψ v
end BlockRowFolds
#print axioms BlockRowFolds.last_levels_hold
#print axioms BlockRowFolds.last_names
#print axioms BlockRowFolds.last_level_test
#print axioms BlockRowFolds.last_complete
#print axioms BlockRowFolds.last_exists
#print axioms BlockRowFolds.last_row
#print axioms BlockRowFolds.last_sound
#print axioms BlockRowFolds.tower_sound
#print axioms BlockRowFolds.tower_claim
#print axioms BlockRowFolds.last_stage_complete
#print axioms BlockRowFolds.tower_row
