import LayoutProtocol.MaskHiding
import LayoutProtocol.TestTheorem
import LayoutProtocol.StrataCoverage
import LayoutProtocol.DrawFactor
import RowLevels.GeneralDefs
/-! Uniform views and small facts. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace RandModGeneral.GeneralFormProofs
open ClaimLayer
open PolyMultLevels (Split Table Realises S1 Proto)
open ClaimLayer.LayerProofs
variable {B₀ B K W L G V I O Ξ Ω : Type} [Field B₀] [Field B] [Field K] [Algebra B₀ B] [Algebra B₀ K]
  [Algebra B K] [IsScalarTower B₀ B K] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V] [Fintype I]
  [Fintype Ξ] [Fintype Ω] {s dd μ H As r j₀ β c k δ : ℕ}

theorem view_uniform_tests (x : First B K W L G V s dd) (hx : ∀ l, ∃ i, x.num i = (none, l)) (τ : K →ₗ[B] B) (l₀ : L)
    (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0) (o : Coin1 K V s) (π₀ : Fin s → K)
    (T : Finset B) (h1 : ∀ b ∈ T, (Mod o.1).eval (algebraMap B K b) ≠ 0) (h2 : CoprimeCoords x.κ τ κs o.1 π₀)
    (hk : 2 * s + #T ≤ k) (m : B[X]) (hm0 : m ≠ 0) (hm : ∀ b ∈ T, m.eval b ≠ 0) (a : W → B[X])
    (ha : ∀ i, (a i).natDegree ≤ m.natDegree) (hM : ∀ i l, x.num i = (none, l) → a i = if l = l₀ then m else 0)
    (f : W → B[X]) (hf : ∀ i, (f i).degree < k) :
    (∀ M : L → Fin k → B, Tests x o m a (piOf τ o.1 π₀) k T f
      (view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T (x.rows f M))) ∧
    ∀ v v', Tests x o m a (piOf τ o.1 π₀) k T f v → Tests x o m a (piOf τ o.1 π₀) k T f v' →
      Pr (fun M : L → Fin k → B => view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T (x.rows f M) = v) =
      Pr (fun M : L → Fin k → B => view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T (x.rows f M) = v') := by
  choose idx hidx using hx
  have inj : Function.Injective idx := fun a b h => by
    have := hidx a
    rw [h, hidx] at this
    exact (congrArg Prod.snd this).symm
  have cases : ∀ i, (∃ l, i = idx l) ∨ ∃ a l, x.num i = (some a, l) := fun i => by
    rcases h : x.num i with ⟨_ | a, l⟩
    · exact .inl ⟨l, x.num.injective (by rw [h, hidx])⟩
    · exact .inr ⟨a, l, rfl⟩
  have fr : ∀ a ∈ T, Free (AdjoinRoot.root (Mod o.1)) a := fun a h => (free_iff _ a).2 (h1 a h)
  refine ⟨fun M => ?_, fun v v' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => ?_⟩
  · obtain ⟨c1, c2⟩ := honest_agrees (t := AdjoinRoot.root (Mod o.1)) (ψ := x.ψ o) (m := m) (k := k) (x.rows f M)
      (fun i => by
        rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
        · simpa [First.rows, hidx] using pol_deg (M l)
        · simpa [First.rows, h] using hf i) le_rfl ha (piOf τ o.1 π₀)
    refine ⟨c1, ?_, fun b i h => ?_, fun b => c2 b (fr b b.2)⟩
    · simp only [view, zOf]
      rw [add_sub_right_comm, ← sum_sub_distrib]
      refine dvd_add (dvd_sum fun i _ => ?_) (dvd_mul_right _ _)
      rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
      · rw [hM _ l (hidx l), ← mul_sub]
        split_ifs <;> simp
      · simp [First.rows, h]
    · rcases cases i with ⟨l, rfl⟩ | ⟨c, l, h'⟩
      · simp [hidx] at h
      · simp [view, First.rows, h']
  obtain ⟨y0, hy0⟩ : m ∣ v'.2.1 - v.2.1 := by simpa using dvd_sub b2 a2
  have z0 : ∀ b, ∀ i ∉ Set.range idx, v'.2.2 b i - v.2.2 b i = 0 := fun b i hi => by
    rcases cases i with ⟨l, rfl⟩ | ⟨c, l, h⟩
    · simp at hi
    · rw [a3 b i (by simp [h]), b3 b i (by simp [h]), sub_self]
  obtain ⟨Δ, c1, c2, c3, c4⟩ := mask_rows_onto x.κ τ l₀ κs hκ o.1 π₀ h2 T fr hk (v'.1 - v.1)
    (fun b l => if h : b ∈ T then v'.2.2 ⟨b, h⟩ (idx l) - v.2.2 ⟨b, h⟩ (idx l) else 0) y0
    (deg_of_mul hm0 (hy0 ▸ deg_sub_lt b1 a1)) fun b hb => by
      refine mul_left_cancel₀ (hm b hb) ?_
      have s1 : ∑ i, (a i).eval b * (v'.2.2 ⟨b, hb⟩ i - v.2.2 ⟨b, hb⟩ i) =
          m.eval b * (v'.2.2 ⟨b, hb⟩ (idx l₀) - v.2.2 ⟨b, hb⟩ (idx l₀)) := by
        rw [← Fintype.sum_of_injective idx inj (fun l => if l = l₀ then
          m.eval b * (v'.2.2 ⟨b, hb⟩ (idx l) - v.2.2 ⟨b, hb⟩ (idx l)) else 0) _
          (fun i hi => by rw [z0 _ i hi, mul_zero]) fun l => by rw [hM _ l (hidx l)]; split_ifs <;> simp]
        simp
      have s2 : ∑ l, (v'.2.2 ⟨b, hb⟩ (idx l) - v.2.2 ⟨b, hb⟩ (idx l)) • algebraMap K (Rg o.1) (x.κ l) =
          ∑ i, (v'.2.2 ⟨b, hb⟩ i - v.2.2 ⟨b, hb⟩ i) • x.ψ o i :=
        Fintype.sum_of_injective idx inj _ _ (fun i hi => by rw [z0 _ i hi, zero_smul]) fun l => by
          simp [First.ψ, hidx]
      have s3 : qu (AdjoinRoot.root _) (fun l => algebraMap K (Rg o.1) (x.κ l)) (v'.1 - v.1) b
          (fun l => v'.2.2 ⟨b, hb⟩ (idx l) - v.2.2 ⟨b, hb⟩ (idx l)) =
          qu (AdjoinRoot.root _) (x.ψ o) v'.1 b (v'.2.2 ⟨b, hb⟩) - qu (AdjoinRoot.root _) (x.ψ o) v.1 b (v.2.2 ⟨b, hb⟩) := by
        simp only [qu, s2]
        simp only [sub_smul, sum_sub_distrib]
        ring
      simp only [dif_pos hb, s3, map_sub]
      simp only [mul_sub, sum_sub_distrib] at s1
      rw [← eval_mul, ← hy0, eval_sub, (a4 ⟨b, hb⟩).2, (b4 ⟨b, hb⟩).2]
      linear_combination s1
  choose d hd using fun l => pol_surj (c1 l)
  let e : W → B[X] := x.rows 0 d
  have e1 : ∀ l, e (idx l) = Δ l := fun l => by simp [e, First.rows, hidx, hd]
  have e0 : ∀ i ∉ Set.range idx, e i = 0 := fun i hi => by
    rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
    · simp at hi
    · simp [e, First.rows, h]
  have n1 : numer (x.ψ o) e = numer (fun l => algebraMap K (Rg o.1) (x.κ l)) Δ :=
    (Fintype.sum_of_injective idx inj _ _ (fun i hi => by simp [e0 i hi]) fun l => by
      simp [e1, First.ψ, hidx]).symm
  have n2 : ∑ i, a i * e i = m * Δ l₀ := by
    rw [← Fintype.sum_of_injective idx inj (fun l => if l = l₀ then m * Δ l else 0) _
      (fun i hi => by simp [e0 i hi]) fun l => by simp [e1, hM _ l (hidx l)]]
    simp
  have key : view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T e = v' - v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [view, Prod.fst_sub]
      rw [← c2, ← numer_eval, n1, numer_eval]
    · simp only [view, zOf, Xi_one, Prod.fst_sub, Prod.snd_sub] at c4 ⊢
      rw [n1, n2, hy0, ← mul_add, c4]
    · funext b i
      simp only [view, Prod.snd_sub, Pi.sub_apply]
      by_cases hi : i ∈ Set.range idx
      · obtain ⟨l, rfl⟩ := hi
        rw [e1, c3 b b.2, dif_pos b.2]
      · rw [e0 i hi, z0 b i hi, eval_zero]
  rw [← Pr_equiv (Equiv.addRight d) fun M : L → Fin k → B =>
    view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T (x.rows f M) = v']
  refine Pr_congr fun M => ?_
  have : x.rows f (Equiv.addRight d M) = x.rows f M + e := funext fun i => by
    rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
    · simp [e, First.rows, hidx, pol_add]
    · simp [e, First.rows, h]
  rw [this, view_add, key, add_sub, sub_eq_iff_eq_add, add_comm v', add_left_inj]

theorem root_in_domain (Dom : Finset B) :
    Pr (fun c : Fin s → K => ∃ b ∈ Dom, (Mod c).eval (algebraMap B K b) = 0) ≤ #Dom / Fintype.card K := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Pr_false fun c => by simp [ClaimLayer.Mod, pol]]; positivity
  refine (union_le Dom (fun (a : B) (c : Fin s → K) => X - C (algebraMap B K a) ∣ X ^ s + pol c)
    (c := fun _ => 1 / Fintype.card K) (fun a _ => ?_) fun c ⟨a, h, ha⟩ => ⟨a, h, dvd_iff_isRoot.2 ha⟩).trans_eq
      (by simp [div_eq_mul_inv])
  simpa using dvd_pr (s := s) (monic_X_sub_C (algebraMap B K a)) (by simpa) (X ^ s)

theorem one_equation {τ : K →ₗ[B] B} (h1 : τ 1 = 1) (z e m : B) (w : K) :
    (z = e + m * τ w ↔ ∃ h, τ h = 0 ∧ algebraMap B K (z - e) + h = m • w) ∧
      ∀ h h', algebraMap B K (z - e) + h = m • w → algebraMap B K (z - e) + h' = m • w → h = h' := by
  have t : ∀ b, τ (algebraMap B K b) = b := fun b => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  refine ⟨⟨fun h => ⟨m • w - algebraMap B K (z - e), by rw [map_sub τ, t, map_smul, h]; simp, by simp⟩,
    fun ⟨h, a, b⟩ => ?_⟩, fun h h' a b => add_left_cancel (a.trans b.symm)⟩
  have := congrArg τ b
  rw [map_add, t, a, map_smul, smul_eq_mul] at this
  linear_combination this

theorem coset_images {σ : B[X]} (hσ : ∀ a b, σ.eval (a + b) = σ.eval a + σ.eval b) (S : AddSubgroup B)
    (hS : ∀ a, σ.eval a = 0 → a ∈ S) (T : Finset B) (hT : ∀ a ∈ T, ∀ b ∈ T, a - b ∈ S → a = b) :
    Set.InjOn (fun a => σ.eval a) T := fun a ha b hb h => hT a ha b hb (hS _ (by
  have := hσ (a - b) b
  rw [sub_add_cancel] at this
  have h' : σ.eval a = σ.eval b := h
  linear_combination h' - this))

theorem cov_strata {St Pt : Type} [Fintype St] [Fintype Pt] {t : ℕ} (pt : St × Pt ↪ B) :
    Cov (univ.map pt) (fun c : Coin7 St Pt t => c.1.1.image fun a => pt (a, c.2 a)) As
      (eps7 (Fintype.card (St × Pt)) As t) := by
  refine ⟨fun c b hb => ?_, fun S hS => ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact mem_map_of_mem _ (mem_univ _)
  refine (Pr_mono (F := fun c => Opens pt (id c) (· ∈ S)) fun c h a ha =>
    h (mem_image_of_mem (fun a => pt (a, c.2 a)) ha)).trans
    ((strata_cover pt id zero_le_one near_id (· ∈ S)).trans ?_)
  rw [one_mul, eps7]
  gcongr
  exact Nat.le_sub_one_of_lt (lt_of_le_of_lt (card_le_card fun a ha => by simp only [mem_filter] at ha; exact ha.2) hS)
end RandModGeneral.GeneralFormProofs
