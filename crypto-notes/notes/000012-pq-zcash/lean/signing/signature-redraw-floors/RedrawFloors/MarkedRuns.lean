import RedrawFloors.ForgerCapability
/-! A scheme with marked runs: Acc and V are replaced by a good event and a subset of V. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

structure MS (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] extends Scheme X Y M R0 R SK PK S where
  Am : R0 → (X → Y) → M → S → (X → Y) → Prop
  Vm : R0 → (X → Y) → M → S → (X → Y) → Finset X
  gen : ∀ r0, toScheme.OfHist r0 [] fun f => (Am r0 f, Vm r0 f)
  loc : ∀ r0 f m s g g', (∀ x ∈ (Ver (toScheme.pk r0 f) m s).calls g, g' x = g x) →
    Am r0 f m s g' = Am r0 f m s g ∧ Vm r0 f m s g' = Vm r0 f m s g
  sub : ∀ r0 f m s g, Vm r0 f m s g ⊆ ((Ver (toScheme.pk r0 f) m s).calls g).toFinset

namespace MS
open Scheme
variable (sc : MS X Y M R0 R SK PK S)
def Acc (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) : Prop := sc.Am r0 f ρ.1 (sc.sg r0 f ρ g) g
def V (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) : Finset X := sc.Vm r0 f ρ.1 (sc.sg r0 f ρ g) g
def alpha : ℝ := sc.EW fun r0 f => sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f)
lemma V_sub (r0 f ρ g) : sc.V r0 f ρ g ⊆ sc.toScheme.V r0 f ρ g := sc.sub ..

lemma key_hist (r0 : R0) (l : List (M × R)) {f g : X → Y} (H : ∀ x ∈ sc.D r0 f l, g x = f x) :
    sc.sk r0 g = sc.sk r0 f ∧ sc.pk r0 g = sc.pk r0 f ∧ sc.Am r0 g = sc.Am r0 f ∧
      sc.Vm r0 g = sc.Vm r0 f := by
  have h0 := congrArg Prod.fst (sc.gen_hist r0 _ f g H)
  have h1 := (sc.gen r0).append sc.toScheme l f g (by simpa using H)
  simp only [Prod.mk.injEq] at h0 h1
  exact ⟨by simp [sk, h0], by simp [pk, h0], h1⟩

lemma all_hist (r0 : R0) (l : List (M × R)) {f g : X → Y} (H : ∀ x ∈ sc.D r0 f l, g x = f x) :
    sc.U r0 g l = sc.U r0 f l ∧ sc.rank r0 g l = sc.rank r0 f l ∧ sc.V r0 g = sc.V r0 f ∧
      sc.Acc r0 g = sc.Acc r0 f ∧ sc.EFresh r0 g l = sc.EFresh r0 f l := by
  obtain ⟨a1, a2, -, -, a5⟩ := sc.toScheme.all_hist r0 l H
  obtain ⟨b1, -, b3, b4⟩ := sc.key_hist r0 l H
  refine ⟨a1, a2, ?_, ?_, a5⟩
  · funext ρ u; simp only [V, sg, b1, b4]
  · funext ρ u; simp only [Acc, sg, b1, b3]

lemma head_hist (r0 : R0) (ρ : M × R) (l : List (M × R)) :
    sc.OfHist r0 (ρ :: l) fun f => (sc.sg r0 f ρ f, sc.V r0 f ρ f, sc.Acc r0 f ρ f) := fun f g H => by
  obtain ⟨b1, -, b3, b4⟩ := sc.key_hist r0 _ H
  have h1 : sc.sg r0 g ρ g = sc.sg r0 f ρ f := by
    simp only [sg, b1]
    exact ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).congr fun x hx => H x (by simp [D, Lst, hx])).1
  have h2 := sc.loc r0 f ρ.1 (sc.sg r0 f ρ f) f g fun x hx => H x (by
    simp only [sg] at hx; simp [D, Seen, Scheme.V, verT, hx])
  simp only [V, Acc, h1, b3, b4, h2]

/-- from a marked run whose V holds real values the forger can finish -/
def Fins (nr : Prop) (T : ℕ) (W : ℝ) : Prop :=
  ∀ r0 f m s g ms, (∀ x ∈ sc.D r0 f [], g x = f x) → sc.Am r0 f m s g → m ∉ ms →
    sc.Can nr T W (sc.pk r0 f) ms fun f2 => ∀ x ∈ sc.Vm r0 f m s g, f2 x = g x

lemma tryQ_ge {nr T W} (h : sc.Fins nr T W) (r0 f l) (B : Finset X) :
    (sc.EFresh r0 f l fun ρ g => ind (sc.Acc r0 f ρ g ∧ Disjoint (sc.V r0 f ρ g) B)) ≤
      sc.tryQ nr T W (sc.pk r0 f) (sc.sk r0 f) (restr (sc.D r0 f l) f) B := by
  refine Law.E_mono _ fun ρ => Law.E_mono _ fun f' => ind_mono fun H ms hm => ?_
  have e : over (restr (sc.D r0 f l) f) f' = sc.fresh r0 f l f' := over_restr _ _ _
  simp only [e, tryV, Q.run_bind, Q.run_traceV]
  refine (h r0 f _ _ _ ms (fun x hx => if_pos (by simpa using sc.D_sub r0 f [] l hx)) H.1 hm).mono
    le_rfl le_rfl fun f2 h2 x hx => h2 (x, _) (List.mem_map.2
      ⟨x, List.mem_toFinset.1 (sc.sub _ _ _ _ _ hx), rfl⟩) (disjoint_left.1 H.2 hx)
end MS
end PlainSigFloors
