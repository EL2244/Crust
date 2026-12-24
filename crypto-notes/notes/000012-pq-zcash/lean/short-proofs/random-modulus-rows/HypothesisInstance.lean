import Statements
open Polynomial Finset Module ClaimLayer
open scoped Classical
namespace InstanceSpotChecks
variable {F B K L E Bx : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype L] [Fintype Bx] [Fintype E]
/-- The tape is never empty. -/
theorem tape {W G V J I V' N N' Sy : Type} [Fintype W] [Fintype V] [Fintype J] [Fintype I] [Fintype Sy] {s dd dl μ k₀ t' : ℕ}
    {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I V' N N' Sy Bx dl}
    (P : Plan x y a E t') : Nonempty P.Tape := by
  refine ⟨0, ?_⟩
  have z : (fun i : W => pol ((0 : W → Fin (μ * k₀) → B) i)) = 0 := by ext1 i; simp [pol]
  rw [z]
  constructor <;> simp [Layout.cmp, Arith.Ψ, Arith.w0Z, Arith.wide, Arith.row]
/-- One instance of all hypotheses at the first parameter row: a relation that some table fails, two witnesses
that differ at an entry of a cell, 40 points. -/
theorem hypotheses_instance [CharP B 2] (e : Basis E F B) (κ : Basis L B K) (ζ : Basis Bx F K) (l₀ : L)
    (hq : 2 * Fintype.card B < Fintype.card K) (h40 : 40 ≤ Fintype.card B) (hr : finrank F K = 128)
    (hg : 2 ≤ finrank B K) : ∃ (G : Type) (_ : Fintype G) (x : First B K (Option G × L) L G G 640 256)
      (y : Layout F B (E × Fin 4) 4 1624) (a : Arith K (Option G × L) (E × Fin 4) Unit Unit (Fin 2) Unit Unit Bx 8)
      (P : Plan x y a E 20) (n : Inner F K (Option G × L) (E × Fin 4) Unit Unit 8) (τ : K →ₗ[B] B)
      (o : Coin1 K G 640) (r : K × K × K) (c : Coin6 F B K ∅ 640) (T : Finset B) (f f' : Option G × L → B[X]),
      y.σ = X ^ 2 ^ 2 ∧ x.κ = κ ∧ (∀ i, x.num i = i) ∧ a.Gives n ∧ (∀ i, #(n.D i) = 3) ∧ (∃ w, ¬ n.Wit w) ∧
      (∃ κs, (∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) ∧ CoprimeCoords κ τ κs o.1 c.1.2.2) ∧
      (∀ i, co r i ∉ n.D i) ∧ NoRoot B o.1 ∧ Set.InjOn (fun z : B => aeval z y.σ) T ∧ #T = 40 ∧
      P.Holds n f ∧ P.Holds n f' ∧
      (∃ p ∈ a.cells, a.ent 0 (a.cellRow (y.pp f) p) ≠ a.ent 0 (a.cellRow (y.pp f') p)) ∧ ∀ l (Ev : _ → Prop),
      Pr (fun M : P.Tape => Ev (fullView x y n τ ∅ (none, l₀) o l r c T fun i => f i + pol (M.1 i))) =
      Pr (fun M : P.Tape => Ev (fullView x y n τ ∅ (none, l₀) o l r c T fun i => f' i + pol (M.1 i))) := by
  obtain ⟨G, iG, x, y, a, P, n, hσ, hκ, hx, hn, hD, hw, f, f', hf, hf', hp⟩ :=
    plan_exists (s := 640) (dd := 256) (dl := 8) (μ := 4) (k₀ := 1624) (t' := 20) e κ ζ (X ^ 2 ^ 2) (monic_X_pow _)
      (natDegree_X_pow _) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
  obtain ⟨τ, κs, o, r, c, h1, h2, h3, h4⟩ := coins_exist (F := F) (V := G) (s := 640) κ l₀ hq
    (∅ : Finset (Option G × L)) n.D fun i => by rw [hD]; omega
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := 40) (by simpa)
  refine ⟨G, iG, x, y, a, P, n, τ, o, r, c, T, f, f', hσ, hκ, hx, hn, hD, hw, ⟨κs, h1, h4⟩, h2, h3,
    by rw [hσ]; exact (points_exist (F := F) 2).injOn, hT, hf, hf', hp, fun l Ev => ?_⟩
  convert plain_coins_hiding P n hn (by norm_num) hg τ l₀ κs (hκ ▸ h1) ∅ (by simp) _ (hx _) o l r h2 c T (fun a _ => h3 a) (hκ ▸ h4)
    (by rw [hσ]; exact (points_exist (F := F) 2).injOn) (by omega) (by omega) (by omega) f f' hf hf' Ev
#print axioms tape
#print axioms hypotheses_instance
end InstanceSpotChecks
