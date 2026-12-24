import RowLevels.TopLevelPassTest
import RowLevels.DescentStep
/-! The tower. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma cube_or {V : Type} [AddCommGroup V] [Module F V] (n : ℕ) (w : (Fin n → Bool) → Dual F V) (v : F)
    (f : (Fin n → Bool) → V) :
    (cubeRounds n w v).RBR fun o => o.2.1 (∑ b, eqw o.1 b • f b) = o.2.2 → ∑ b, w b (f b) = v := by
  by_cases h : ∑ b, w b (f b) = v
  · exact Proto.rbr_of_forall (fun _ _ => h) _
  · exact (cube_sound n w v f h).mono fun o ho e => (ho e).elim

lemma claim_or {X : Type} {cl : Proto (Prop × Dual F (X → F) × F)} {Good : (X → F) → Prop}
    (h : ∀ φ, ¬ Good φ → cl.RBR fun c => c.1 → c.2.1 φ ≠ c.2.2) (φ) :
    cl.RBR fun c => c.1 → c.2.1 φ = c.2.2 → Good φ := by
  by_cases g : Good φ
  · exact Proto.rbr_of_forall (fun _ _ _ => g) _
  · exact (h φ g).mono fun c hc a b => (hc a b).elim

theorem last_sound (L : Last B F) (Dom₀ : Finset B) {As r r₀ m t : ℕ} {ε₁ εγ εγ' εq : ℝ≥0} {Q : Type} [Fintype Q]
    (pts : Q → Fin t → B) (h2 : 2 ≤ L.c) (hm : r₀ ≤ m) (hA : L.d + 1 + r ≤ As) (hA' : L.d + 1 + 2 * m ≤ As)
    (h : ∀ D ⊆ Dom₀, ∀ U, L.Names D U As r r₀ ε₁ εγ) (hγ : εγ + ProjQuotientTest.wt (Fintype.card B) #Dom₀ 1 0 (m + 1) ≤ εγ')
    (hq : ∀ T : Finset B, #T < As → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq) :
    (L.stage Dom₀ As m ε₁ ((L.H - 1 + r₀ : ℕ) / #L.Z) εγ' εq pts).Sound := by
  intro cl Good hcl U
  obtain ⟨b1, p1, g1⟩ := last_level_test L U.1.1 U.2 (card_le_card U.1.2) h2 hm hA hA' (h _ U.1.2 U.2)
  refine ⟨b1, p1, fun s hs v => ?_⟩
  obtain ⟨φs, f1, f2⟩ := g1 s hs v
  set φ := φs.getD 0 with hφ
  refine (Proto.rbr_bind _ _).2 ((claim_or hcl (L.words (L.tab φ))).mono fun c hc =>
    (Proto.rbr_bind _ _).2 ((cube_or _ _ _ (L.tab φ)).mono fun o ho =>
    (Proto.rbr_bind _ _).2 ((cube_or _ _ _ (∑ b, eqw o.1 b • L.tab φ b)).mono fun o' ho' h => ?_)))
  obtain ⟨b2, p2, g2⟩ := f2 (fun r => eqw o.1 (L.idx r)) (eqw o'.1) h (mem_degreeLT.1 h.2)
  refine ⟨b2, p2.trans_eq (by rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]), fun ζ hζ v' => ?_⟩
  obtain ⟨b3, p3, g3⟩ := g2 ζ hζ v'
  refine ⟨b3, p3.trans hγ, fun γ hγ g => ?_⟩
  set S := {x ∈ U.1.1 | L.Pass U.2 s v (fun r => eqw o.1 (L.idx r)) ζ v' γ g x}
  by_cases hS : As ≤ #S
  swap
  · exact ⟨_, hq S (not_le.1 hS), fun q hq a => (hq a.2.2.2).elim⟩
  refine Proto.rbr_coin_of_forall fun q a => ?_
  obtain ⟨φ', a1, -, a2, ⟨χ, a3⟩, a4⟩ := g3 γ hγ a.2.2.1 g (mem_degreeLT.1 g.2) S (filter_subset _ _) hS
    fun x hx => (mem_filter.1 hx).2
  obtain rfl : φ = φ' := by rw [hφ, Option.mem_def.1 a1]; rfl
  refine ⟨_, ⟨hS, φ, χ, f1 φ a1, rfl, a3, a4 S Subset.rfl (hA'.trans hS) χ a3⟩, hc a.1 ?_⟩
  simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, univ_sum_single] at ho ho'
  refine ho (ho' (Eq.trans (congrArg _ ?_) a.2.1))
  rw [a2]
  refine sum_congr rfl fun u _ => congrArg _ ?_
  simp only [Last.tab, Finset.sum_apply, smul_sum, Pi.smul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => by
    rw [sum_eq_single (L.idx r) (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]

theorem tower_sound {X : Type} {s : Stage F X} (h : Tower B F X s) : s.Sound := by
  induction h with
  | last L Dom₀ pts h2 hm hA hA' h hγ hq => exact last_sound L Dom₀ pts h2 hm hA hA' h hγ hq
  | @inner l Ξ Q J X _ _ _ _ τ r t m nZ As a j j₁ D κ ε' ε'' εq z hκ h0 hZ h' h'' h pts hq hm e es hes bas hb up _ ih =>
    intro cl Good hcl U
    obtain ⟨b1, p1, g1⟩ := level_claim (l.on U.1) z hκ (card_le_card U.1.2.1) h0 hZ h' h'' h fun x => U.2 x.1
    refine ⟨b1, p1, fun ξ hξ v => ?_⟩
    obtain ⟨one, g2⟩ := g1 ξ hξ v.1 v.2
    obtain ⟨φ, hφ⟩ : ∃ φ, ∀ φ' ∈ (l.on U.1).Lam0 a (fun x => U.2 x.1) (z ξ) v.1 v.2, φ' = φ := by
      rcases one.eq_empty_or_singleton with e | ⟨φ, e⟩
      · exact ⟨0, by simp [e]⟩
      · exact ⟨φ, by simp [e]⟩
    refine (Proto.rbr_bind _ _).2 ((claim_or hcl (words φ)).mono fun c hc =>
      (Proto.rbr_bind _ _).2 ((g2 _ c.2.2).mono fun o ho => (Proto.rbr_bind _ _).2 ((ih _ (fun T =>
        o.2.Eqs (readG e bas T) ∧ As ≤ #(o.2.pass (fun x => foldAll l.c.lag o.1 (U.2 x.1)) (readG e bas T)))
        fun T hT => (Proto.rbr_bind _ _).2
          (hand_on (l := l.on U.1) o.2 (fun x => foldAll l.c.lag o.1 (U.2 x)) pts hq hm e es hes bas hb T hT)).mono
        fun w hw acc => ?_)))
    obtain ⟨T, -, t1, t2⟩ := hw acc.2.2
    obtain ⟨φ', a1, -, a2⟩ := ho acc.2.1 _ t1 t2
    obtain rfl := hφ φ' a1
    exact ⟨_, ⟨φ', one.eq_singleton_of_mem a1, rfl⟩, hc acc.1 a2⟩

theorem tower_claim {X E J : Type} [Fintype X] [Field E] [Algebra E F] [Fintype E] [Fintype J] {s : Stage F X}
    (h : Tower B F X s) {m : ℕ} (hm : finrank E F = 2 ^ m) (e : Basis J E F) (es : J → F)
    (hes : ∀ j j', Algebra.trace E F (es j * e j') = if j' = j then 1 else 0) (Ψ : J → X → F) (v : F) :
    (s ((switch m (Fintype.card E) (firstW (Fintype.card E) (finrank E F) es Ψ) v).bind fun c =>
      .done (True, c))).RBR fun o => o.1 → ∃ φ, o.2 φ ∧ ∑ j, ∑ x, Ψ j x * algebraMap E F (e.repr (φ x) j) = v :=
  tower_sound h _ _ fun φ hφ => (Proto.rbr_bind _ _).2 ((switch_sound hm _ v φ fun e' => hφ (by
    rw [switch_identity e es hes Ψ fun j x => e.repr (φ x) j, e', hm]
    simp only [e.sum_repr])).mono fun _ h _ => h)
end BlockRowFolds.BlockRowProofs
