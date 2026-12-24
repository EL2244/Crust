import OTThreshold.Background.Sources
import OTThreshold.Definitions.Protocols

/-! # Views that are less noisy than others

The paper compares two kinds of view by Shannon entropy (Lemma 14.2). Here they are compared by mean square, which needs no
logarithms. The comparison survives independent repetition and any protocol on the outputs, which is Step 3 of the proof of
Theorem 14.1 (ii). -/

noncomputable section
namespace OTThreshold
open Complexity

variable {V V' U U' H H' T X Y : Type} {μ : Law (V × H)} {ν : Law (U × H)}

def IsConcaveQuadratic (Q : ℝ → ℝ) : Prop := ∃ a b c : ℝ, 0 ≤ c ∧ ∀ t, Q t = a + b * t - c * t ^ 2

/-- Jensen's inequality. -/
theorem IsConcaveQuadratic.ex_le {Q : ℝ → ℝ} (h : IsConcaveQuadratic Q) (ρ : Law V) (f : V → ℝ) :
    (ρ.ex fun v => Q (f v)) ≤ Q (ρ.ex f) := by
  obtain ⟨a, b, c, nonneg, eq⟩ := h
  simp only [eq, Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul]
  linarith [mul_le_mul_of_nonneg_left (ρ.ex_sq_le f) nonneg]

/-- Under each law one sees the first component and the second is hidden. Whatever estimate `f` is made under `ν`, some
estimate `g` under `μ` earns at least as much, for every concave quadratic payoff that depends on the hidden value. -/
def LessNoisy (μ : Law (V × H)) (ν : Law (U × H)) : Prop :=
  ∀ f : U → ℝ, ∃ g : V → ℝ, ∀ Q : H → ℝ → ℝ, (∀ h, IsConcaveQuadratic (Q h)) →
    (ν.ex fun p => Q p.2 (f p.1)) ≤ μ.ex fun p => Q p.2 (g p.1)

namespace LessNoisy

theorem refl (μ : Law (V × H)) : LessNoisy μ μ := fun f => ⟨f, fun _ _ => le_rfl⟩

/-- Two independent samples are replaced one after the other. -/
theorem prod {μ' : Law (V' × H')} {ν' : Law (U' × H')} (h : LessNoisy μ ν) (h' : LessNoisy μ' ν') :
    LessNoisy ((μ.prod μ').map fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((ν.prod ν').map fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := fun f => by
  choose g' second using fun u => h' fun u' => f (u, u')
  choose g first using fun v' => h fun u => g' u v'
  refine ⟨fun v => g v.2 v.1, fun Q hQ => ?_⟩
  calc _ ≤ ν.ex fun p => μ'.ex fun p' => Q (p.2, p'.2) (g' p.1 p'.1) :=
        ν.ex_mono fun p => second p.1 (fun x => Q (p.2, x)) fun _ => hQ _
    _ = μ'.ex fun p' => ν.ex fun p => Q (p.2, p'.2) (g' p.1 p'.1) := Law.ex_comm ..
    _ ≤ μ'.ex fun p' => μ.ex fun p => Q (p.2, p'.2) (g p'.1 p.1) :=
        μ'.ex_mono fun p' => first p'.1 (fun x => Q (x, p'.2)) fun _ => hQ _
    _ = _ := Law.ex_comm ..

theorem iid (h : LessNoisy μ ν) (N : ℕ) :
    LessNoisy ((μ.iid (Fin N)).map fun p => (fun i => (p i).1, fun i => (p i).2))
      ((ν.iid (Fin N)).map fun p => (fun i => (p i).1, fun i => (p i).2)) := by
  induction N with
  | zero =>
    refine fun f => ⟨fun _ => f Fin.elim0, fun Q _ => ?_⟩
    have empty {α : Type} (x : Fin 0 → α) : x = Fin.elim0 := funext fun i => i.elim0
    refine (Law.ex_le_const _ (c := Q Fin.elim0 (f Fin.elim0)) fun p => ?_).trans (Law.const_le_ex _ fun p => ?_)
    · rw [empty p.1, empty p.2]
    · rw [empty p.2]
  | succ N ih =>
    have split {W : Type} (ρ : Law (W × H)) :
        ((ρ.iid (Fin (N + 1))).map fun p => (fun i => (p i).1, fun i => (p i).2)) = (ρ.prod (ρ.iid (Fin N))).map fun p =>
          (Fin.cons p.1.1 fun i => (p.2 i).1, Fin.cons p.1.2 fun i => (p.2 i).2) := by
      rw [Law.iid, Law.pi_finCons]
      exact Law.ext' fun φ => ρ.ex_congr fun _ => (ρ.iid (Fin N)).ex_congr fun _ => congrArg φ <|
        Prod.ext (funext (Fin.cases rfl fun _ => rfl)) (funext (Fin.cases rfl fun _ => rfl))
    rw [split, split]
    intro f
    obtain ⟨g, hg⟩ := h.prod ih fun u => f (Fin.cons u.1 u.2)
    exact ⟨fun v => g (v 0, Fin.tail v), fun Q hQ => hg (fun x => Q (Fin.cons x.1 x.2)) fun _ => hQ _⟩

theorem ex_hidden_le (h : LessNoisy μ ν) (φ : H → ℝ) : (ν.ex fun p => φ p.2) ≤ μ.ex fun p => φ p.2 :=
  let ⟨_, hg⟩ := h fun _ => 0
  hg (fun x _ => φ x) fun x => ⟨φ x, 0, 0, le_rfl, by simp⟩

/-- Let a secret bit and some side information be derived from the hidden value. The less noisy view is at least as good for
estimating the bit. -/
theorem adv₂_le [Finite H] (h : LessNoisy μ ν) (K : H → Law (T × F2)) :
    adv₂ (ν.bind fun p => (K p.2).map fun t => ((p.1, t.1), t.2)) ≤
      adv₂ (μ.bind fun p => (K p.2).map fun t => ((p.1, t.1), t.2)) := by
  classical
  have := Fintype.ofFinite H
  refine OTThreshold.adv₂_le fun f _ => ?_
  choose g hg using fun t => h fun u => f (u, t)
  refine le_trans ?_ (le_adv₂ _ fun v => g v.2 v.1)
  simp only [Law.ex_bind, Law.ex_map, Law.ex_sum, fun x => (K x).ex_eq_sum_of_subset
    (Finset.subset_biUnion_of_mem (fun x => (K x).support) (Finset.mem_univ x))]
  exact Finset.sum_le_sum fun t _ => hg t.1 (fun x s => (K x).mass t * (2 * bitSign t.2 * s - s ^ 2)) fun x =>
    ⟨0, (K x).mass t * (2 * bitSign t.2), (K x).mass t, (K x).mass_nonneg t, fun _ => by ring⟩

end LessNoisy

/-! ## Sources -/

/-- Each party's view is less noisy in `S` than in `S'`, as a source of information on the two outputs. -/
structure Source.RevealsMore (S S' : Source X Y) : Prop where
  alice : LessNoisy (S.views.map fun v => (v.1, S.outA v.1, S.outB v.2))
    (S'.views.map fun v => (v.1, S'.outA v.1, S'.outB v.2))
  bob : LessNoisy (S.views.map fun v => (v.2, S.outA v.1, S.outB v.2))
    (S'.views.map fun v => (v.2, S'.outA v.1, S'.outB v.2))

namespace Source.RevealsMore
variable {S S' : Source X Y}

theorem refl (S : Source X Y) : S.RevealsMore S := ⟨.refl _, .refl _⟩

theorem bothWays (h : S.RevealsMore S') : S.bothWays.RevealsMore S'.bothWays where
  alice f :=
    let ⟨g, hg⟩ := h.alice.prod h.bob f
    ⟨g, fun Q hQ => hg (fun x => Q ((x.1.1, x.2.2), (x.1.2, x.2.1))) fun _ => hQ _⟩
  bob f :=
    let ⟨g, hg⟩ := h.bob.prod h.alice f
    ⟨g, fun Q hQ => hg (fun x => Q ((x.1.1, x.2.2), (x.1.2, x.2.1))) fun _ => hQ _⟩

/-- A run of `π` on samples with the outputs `x`. -/
abbrev runOn (π : ProtocolWithInputs (List X) (List Y) Sent Received) {N : ℕ} (x : Fin N → X × Y) : Source Sent Received :=
  ⟨π.views (.ofFn fun i => (x i).1) (.ofFn fun i => (x i).2), π.outA, π.outB⟩

variable (h : S.RevealsMore S') (π : ProtocolWithInputs (List X) (List Y) Sent Received) (N : ℕ)
include h

theorem error_le : (π.onSamples N S').error ≤ (π.onSamples N S).error := by
  have le := (h.alice.iid N).ex_hidden_le fun x => (runOn π x).error
  simp only [Law.iid, Law.pi_map] at le
  exact le

variable [Finite X] [Finite Y]

theorem sender_le : adv₂ (π.onSamples N S').forSender ≤ adv₂ (π.onSamples N S).forSender := by
  have le := (h.alice.iid N).adv₂_le fun x => (runOn π x).forSender
  simp only [Law.iid, Law.pi_map] at le
  exact le

theorem receiver_le : adv₂ (π.onSamples N S').forReceiver ≤ adv₂ (π.onSamples N S).forReceiver := by
  have le := (adv₂_map_le _ fun v : (Fin N → S'.ViewB) × View (List Y) × F2 => ((v.1, v.2.1), v.2.2)).trans
    ((h.bob.iid N).adv₂_le fun x => (runOn π x).forReceiver)
  simp only [Law.iid, Law.pi_map] at le
  exact le.trans (adv₂_map_le (π.onSamples N S).forReceiver fun v => (v.1.1, v.1.2, v.2))

end Source.RevealsMore
end OTThreshold
