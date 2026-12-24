import MaskedHiding.QuantumTreeTools
import MaskedHiding.SeededMaskHops
/-! hops of the seeded bound for quantum adversaries: mask, collision and lift -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law QAdv

theorem condLe_top {Ω : Type} {μ : Law Ω} {p : Ω → Prop} {P : ℝ} (h : μ.Pr p ≤ P) :
    CondLe μ (fun _ _ => True) p P := by
  intro φ φ0 m
  obtain ⟨ω0, -⟩ := μ.exists_w
  have e : φ = fun _ => φ ω0 := funext fun ω => m _ _ trivial
  rw [e, E_const]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (φ0 ω0))
  unfold Pr; rw [← E_mul']
  exact E_congr _ fun ω => by split_ifs <;> simp

theorem abs_E_subS {Ω : Type} (μ : Law Ω) (f g : Ω → ℝ) : |μ.E f - μ.E g| ≤ μ.E fun ω => |f ω - g ω| := by
  rw [← E_sub]; exact abs_E_le _ _

namespace QRom
variable {B Pt Val Rq Rc NS NF Wd In Dg Tag σ : Type} [Fintype B] [Finite Pt] [Finite Val] [Nonempty Val]
  [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag] [Finite In]
  (g : QRom B Pt Val Rq Rc NS NF Wd In Dg Tag)

def rom : Rom Pt Val Rq Rc NS NF Wd In Dg Tag := ⟨.done false, g.name, g.o, g.inp, g.dg, g.att⟩
def ix (H : Pt → Val) (q : Rq) : (NS ⊕ NF) × Wd × Dg := (g.name q, g.o q, g.dg H (g.inp q))

def mid : ℝ := (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).E fun H =>
  (unif ((NS ⊕ NF) × Wd × Dg → Tag → Val)).E fun Φ =>
    g.A.win (fun _ : Unit => Sum.elim H.1 H.2) (fun _ q => ret (g.att H.2 (g.inp q) (Φ (g.ix H.2 q)), ())) () g.ψ

theorem real_eq : g.real = (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).E fun H =>
    (unif ((NS ⊕ NF) × Wd × Dg → Tag → Val)).E fun Φ => (unif (NS ⊕ NF → Wd)).E fun κ =>
      g.A.win (fun _ : Unit => Sum.elim (Rom.G κ Φ H.1) H.2) (fun _ q => ret (g.att H.2 (g.inp q) fun t =>
        Rom.G κ Φ H.1 ((g.words κ q).1, (g.words κ q).2, g.dg H.2 (g.inp q), t), ())) () g.ψ := by
  rw [E_comm]
  simp only [E_comm (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))) (unif (NS ⊕ NF → Wd))]
  rw [E_comm (unif ((NS ⊕ NF) × Wd × Dg → Tag → Val))]
  refine E_congr _ fun κ => ?_
  simp only [E_unif_prod]
  exact (Rom.G_unif κ _).symm

theorem mask_hop (h1 : ‖g.ψ‖ = 1) {d T C N : ℕ} (b : g.A.Total d T C N) :
    |g.mid - g.real| ≤ 2 * √(d * (T * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹)))
      + (C + N) * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹) := by
  rw [real_eq]
  refine (abs_E_subS _ _ _).trans (E_le _ fun H => (abs_E_subS _ _ _).trans (E_le _ fun Φ => ?_))
  have := hiddenQ (unif (NS ⊕ NF → Wd)) (fun _ (_ : Unit) => Sum.elim H.1 H.2)
    (fun κ _ => Sum.elim (Rom.G κ Φ H.1) H.2) (fun _ _ q => g.att H.2 (g.inp q) (Φ (g.ix H.2 q)))
    (fun κ _ q => g.att H.2 (g.inp q) fun t =>
        Rom.G κ Φ H.1 ((g.words κ q).1, (g.words κ q).2, g.dg H.2 (g.inp q), t))
    (fun s _ => s) (fun s _ _ => s) (fun _ _ _ => True) (fun _ => True)
    ⟨fun _ _ _ _ _ => ⟨trivial, rfl⟩, fun _ _ _ _ _ _ => ⟨trivial, rfl⟩⟩ (fun _ _ n => (n trivial).elim)
    (P := Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹) (P' := Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹)
    (by positivity) (by positivity) (fun _ x _ => condLe_top ?_) (fun _ q _ => condLe_top ?_) g.A () g.ψ h1 (budFree _ _ _ _ _ _ _ _ _ b)
  · rw [E_const] at this; rw [add_mul]; exact this
  · cases x with
    | inl x => exact Rom.G_call Φ H.1 x
    | inr x => simp [Pr]; positivity
  · refine le_trans (Pr_mono _ fun κ _ h => ?_) (g.rom.G_req Φ H.1 q (g.dg H.2 (g.inp q)))
    intro e; apply h; exact congrArg _ e

def fresh : ℝ := (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).E fun H =>
  g.A.win (fun _ => Sum.elim H.1 H.2)
    (replay g.tri g.inp fun (_ : Unit) i => (unif (Tag → Val)).map fun d => (g.att H.2 i d, ())) ((), []) g.ψ

theorem col_hop : |g.mid - g.fresh| ≤ g.col := by
  refine (abs_E_subS _ _ _).trans (E_mono _ fun H => ?_)
  have := reindexQ (g.ix H.2) g.tri (fun q => g.att H.2 (g.inp q)) (Sum.elim H.1 H.2) g.A
    (fun q q' => g.name q = g.name q' ∧ g.o q = g.o q' ∧ g.inp q ≠ g.inp q' ∧
      g.dg H.2 (g.inp q) = g.dg H.2 (g.inp q')) (fun q' q n => ?_)
    (f := fun o => if o = true then 1 else 0) (fun o => by cases o <;> simp) g.ψ
  · rw [memo_replay g.tri g.inp (fun q q' e => congrArg (·.2.2) e)] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by congr!)))
    congr 2
    refine E_congr _ fun F => Eq.symm ?_
    unfold win
    refine val_sim (fun _ : List Rq => ()) (fun _ => True) (fun _ _ => ?_) (fun _ _ _ => ⟨?_, trivial⟩)
      (fun s q _ => ⟨?_, fun _ _ => trivial⟩) (fun _ _ _ => ?_) g.A [] g.ψ trivial
    · rfl
    · rfl
    · exact ext_E fun f => by simp
    · rfl
  · simp only [tri, ix, Prod.mk.injEq]
    refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, by tauto⟩, fun ⟨a, b, c⟩ => ⟨a, b, by rw [c]⟩⟩

theorem lift_hop (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val) (Sim : (Pt → Val) → σ → In → Law (Rc × σ))
    {d T C T' C' N : ℕ} {ε : ℝ} (h : TrueCoinQ B g.att s₀ rd Sim d T C T' C' N ε) (h1 : ‖g.ψ‖ = 1)
    (b : g.A.Total d T' C' N) (e : g.A.Early T C 0 0) : |g.fresh - g.ideal s₀ rd Sim| ≤ ε := by
  unfold fresh ideal
  rw [E_unif_prod, E_unif_prod]
  refine (abs_E_subS _ _ _).trans (E_le _ fun Hm => ?_)
  have x := strip_bud Hm g.tri g.inp T C g.A []
  have := h _ g.ψ h1 (x.1 _ _ _ _ _ _ le_rfl le_rfl b) (x.2 _ _ _ le_rfl e)
  simp only [← strip_win] at this
  exact this
end QRom
end MaskedHiding
