import VrfRefine.AsconRing.Proof.GamesMembers
import Vrf.Ring.Proof.Called
import Vrf.Ring.Proof.SharedAscon
/-! # Three families of random oracles, and their tables -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Function Vrf.Ring Vrf.Nizk Vrf.Ideal
open Vrf.Core hiding table
open scoped ENNReal
variable {A D Z C α : Type} {RA : A → Type} {V : Z → Type} {RC : C → Type}
theorem world_random [Fintype A] [Fintype D] [Nonempty D] (ν : (z : _) → PMF ((hashed .none A D).R z)) (h : ∀ a, ν (.inl a) = unif D)
    (p : Prog _ (hashed .none A D).R α) : (hashed .none A D).env.law p = (Env.random ν).law p := by
  let g₀ : (e : Empty) → Unit := fun _ => ()
  have a := Vrf.Math.fixed_aside (R := fun _ => Unit) g₀ ν (Vrf.Core.right p)
  rw [Vrf.Core.right, via_via, show (fun x => (call (R := Two (fun _ : Empty => Unit) (hashed .none A D).R) (.inr x)).via (Vrf.Math.fill g₀)) = call from
    funext fun x => via_call .., via_self] at a
  refine Eq.trans (Proof.law_table _ _ p) (Eq.trans (ext_mean fun φ => ?_) a)
  rw [fixed_still, mean_map, aside_whole _ ν (hashed .none A D).μ (hashed .none A D).g fun z F => ?_, mean_bind]
  · refine congrArg _ (funext fun ω => ?_)
    rw [lawWith_via, fixed_still, mean_map]
    congr 2; funext x u; exact (lawWith_call ..).symm
  · rcases z with a | e
    · have m (G) : mean (hashed .none A D).μ G = mean (unif (A → D)) fun f => G (f, ()) := by
        simp only [mean_bind', mean_pure', mean_pure]
      simp only [m, h]
      refine (mean_update (ι := A) a fun f => F ((hashed .none A D).g (f, ()))).trans ?_
      congr 1; funext v; congr 1; funext f; congr 1; funext z
      rcases z with b | e
      · by_cases j : b = a
        · subst j; simp
        · simp [j]
      · exact e.elim
    · exact e.elim
theorem hashes_random [Fintype A] [Fintype D] [Nonempty D] {K X M B Y : Type} [Fintype Y] [Nonempty Y] (S : Vrf.Ring.Scheme (hashed .none A D) K X M B)
    (ν : (z : _) → PMF (S.Hashes Y z)) (h₁ : ∀ a, ν (.inl (.inl (.inl a))) = unif D) (h₂ : ∀ z, ν (.inl (.inr z)) = S.ν z)
    (h₃ : ∀ a, ν (.inr a) = unif Y) (p : Prog _ (S.Hashes Y) α) : (S.hashes Y).law p = (Env.random ν).law p := by
  rw [Scheme.hashes, ← Proof.law_aside, Scheme.env, Vrf.Nizk.rom_law, world_random (fun z => ν (.inl (.inl z))) h₁, Proof.law_aside,
    Proof.law_random_two, Proof.law_aside, Proof.law_random_two]
  congr 2; funext z
  rcases z with (z | z) | a
  exacts [rfl, (h₂ z).symm, (h₃ a).symm]
def middle : (A ⊕ Z) ⊕ C → Z ⊕ A ⊕ C | .inl (.inl a) => .inr (.inl a) | .inl (.inr z) => .inl z | .inr c => .inr (.inr c)
def middleAns : (x : (A ⊕ Z) ⊕ C) → Two V (Two RA RC) (middle x) → Two (Two RA V) RC x
  | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
/-- The middle family first. -/
def arrange (x : (A ⊕ Z) ⊕ C) : Prog _ (Two V (Two RA RC)) (Two (Two RA V) RC x) := middleAns x <$> call (middle x)
theorem law_arrange (ν : (z : _) → PMF (Two (Two RA V) RC z)) (ν₀ : (z : Z) → PMF (V z)) (μ : (z : _) → PMF (Two RA RC z))
    (h₁ : ∀ a, ν (.inl (.inl a)) = μ (.inl a)) (h₂ : ∀ z, ν (.inl (.inr z)) = ν₀ z) (h₃ : ∀ c, ν (.inr c) = μ (.inr c))
    (p : Prog _ (Two (Two RA V) RC) α) : (Env.random ν).law p = (Env.random ν₀).law (aside μ (p.via arrange)) := by
  rw [Proof.law_aside, Proof.law_random_two]
  refine (Vrf.Apart.rename (e := middle) ?_ middleAns ?_ p).symm
  · rintro ((a | a) | a) ((b | b) | b) e <;> cases e <;> rfl
  · rintro ((a | a) | a)
    exacts [(PMF.map_id _).trans (h₁ a).symm, (PMF.map_id _).trans (h₂ a).symm, (PMF.map_id _).trans (h₃ a).symm]
def three (g : (z : Z) → V z) (s : (c : A ⊕ C) → Two RA RC c) : (x : (A ⊕ Z) ⊕ C) → Two (Two RA V) RC x
  | .inl (.inl a) => s (.inl a) | .inl (.inr z) => g z | .inr c => s (.inr c)
theorem fixed_arrange (g : (z : Z) → V z) (s : (c : A ⊕ C) → Two RA RC c) (p : Prog _ (Two (Two RA V) RC) α) :
    fixed s ((p.via arrange).via (Vrf.Math.fill g)) = fixed (three g s) p := by
  rw [Vrf.Math.fixed_fill]
  refine Vrf.Math.fixed_via _ _ _ (fun x => ?_) p
  rcases x with (a | a) | a <;> rfl
/-- A game on the code's calls against a game on the model, beside other oracles. -/
theorem pr_blocks {β : Blocks V} {ν₀ : (z : Z) → PMF (V z)} [∀ z, Countable (V z)] [∀ a, Countable (RA a)] [∀ c, Countable (RC c)]
    (h : β.Exact ν₀) (ν : (z : _) → PMF (Two (Two RA V) RC z)) (ν' : (z : _) → PMF (Two (Two RA β.Ans) RC z))
    (h₁ : ∀ a, ν' (.inl (.inl a)) = ν (.inl (.inl a))) (h₂ : ∀ z, ν (.inl (.inr z)) = ν₀ z) (h₂' : ∀ y, ν' (.inl (.inr y)) = unif _)
    (h₃ : ∀ c, ν' (.inr c) = ν (.inr c)) {p} {P : ((b : β.B) → β.E b) → _}
    (k : Keeps (fun b => unif (β.E b)) p P) {p' : Prog _ (Two (Two RA β.Ans) RC) Prop}
    (e : ∀ g s x, fixed (three (β.table g x) s) p' = fixed (three g s) (P x)) : (Env.random ν').Pr p' = (Env.random ν).Pr p := by
  let μ : (z : _) → PMF (Two RA RC z) := fun | .inl a => ν (.inl (.inl a)) | .inr c => ν (.inr c)
  have : ∀ c, Countable (Two RA RC c) := fun c => by cases c <;> infer_instance
  have s := Vrf.Math.steady_random μ
  have j (g x) : fixed (β.table g x) (aside μ (p'.via arrange)) True = fixed g (aside μ ((P x).via arrange)) True := by
    rw [Vrf.Math.fixed_aside, Vrf.Math.fixed_aside]
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (le_antisymm (s.pr_le fun s => ?_) (s.pr_le fun s => ?_)) <;>
      rw [fixed_arrange, fixed_arrange, e]
  have := Blocks.pr_le h (((k.via arrange).serve (keeps μ) fun _ => none).map Prod.fst) (p' := aside μ (p'.via arrange))
  rw [Env.Pr, Env.Pr, law_arrange ν' _ μ h₁ h₂' h₃, law_arrange ν ν₀ μ (fun _ => rfl) h₂ fun _ => rfl]
  exact le_antisymm (this.1 fun g x => (j g x).le) (this.2 fun g x => (j g x).ge)
theorem keeps_run {I J Q G β X : Type} {R : Q → Type} {RG : G → Type} {E : X → Type} {ξ : (b : X) → PMF (E b)}
    (c : Quantum.Code I R α J RG β) {p : I → Prog Q R α} {P : ((b : X) → E b) → I → Prog Q R α}
    (k : ∀ i, Keeps ξ (p i) (P · i)) (j : J) :
    Keeps ξ (c.run p j) fun x => c.run (P x) j := .before _ fun y => ((k y.1).serve c.host y.2).after _
theorem keeps_layer {I J Q G β X : Type} {R : Q → Type} {RG : G → Type} {E : X → Type} {ξ : (b : X) → PMF (E b)}
    (c : Layer I R α J RG β) {p : I → Prog Q R α} {P : ((b : X) → E b) → I → Prog Q R α}
    (k : ∀ i, Keeps ξ (p i) (P · i)) (j : J) :
    Keeps ξ (c.run p j) fun x => c.run (P x) j := ((keeps_run ⟨c.σ, c.first, c.host, c.last⟩ k j).serve (keeps c.ν) _).map Prod.fst
/-- An accepted output is an answer of the outer hash. -/
theorem hits_rare {W : Vrf.Ideal.World} {K X M B Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] {S : Vrf.Ring.Scheme W K X M B} (L : S.Listed)
    (T : X → Set Y) {p : ℝ} (h0 : 0 ≤ p) (hT : ∀ x, mass (unif Y) (T x) ≤ p) (O : Unit → Prog _ _ (L.vrf Y).Claim) {q : ℕ}
    (hq : (O ()).Calls second q) : (L.vrf Y).hits (S.hashes Y) T O ≤ (q + 1) * p := by
  have := rom_rare (E := S.env) (ν := fun _ : X × B => unif Y) (B := fun z y => y ∈ T z.1) h0 (fun z => by
      rw [mean_ind]; exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) h0).2 (hT z.1))
    (p := O () >>= fun c => (c, ·) <$> (L.vrf Y).check c) (n := q + 1) (A := fun r => ∃ y ∈ r.2, y ∈ T r.1.2.1)
    (hq.bind fun ⟨l, x, m, π⟩ => .map ?_).law fun e r hr ⟨y, hy, t⟩ => ?_
  · rw [Vrf.Nizk.rom_pr, Env.Pr, Proof.law_aside] at this
    simpa only [Vrf.Core.Ring.hits, Env.Pr, Scheme.hashes, _root_.map_bind, Functor.map_map, bind_pure_comp, Nat.cast_add, Nat.cast_one] using this
  · simp only [Vrf.Core.Ring.check]
    split
    · exact (calls_up _).bind_le (b := 1) (fun _ => (calls_up _).bind_le (b := 1) (fun _ => .ite (Prog.Calls.call_one _).map trivial) le_rfl) le_rfl
    · trivial
  · obtain ⟨⟨⟨l, x, m, π⟩, u⟩, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
    simp only [Vrf.Core.Ring.check] at hv
    split at hv
    · obtain ⟨_, -, hv⟩ := mem_lawWith_seq.1 hv
      obtain ⟨_, -, hv⟩ := mem_lawWith_seq.1 hv
      split at hv
      · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 hv
        erw [lawWith_call, romAns_inr] at ho
        obtain ⟨o', j, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
        cases hy
        exact ⟨_, _, (congrFun (mem_ro _ j).1 _).trans Proof.up_self, t⟩
      · cases mem_lawWith_pure.1 hv; cases hy
    · cases mem_lawWith_pure.1 hv; cases hy
end VrfRefine.AsconRing
