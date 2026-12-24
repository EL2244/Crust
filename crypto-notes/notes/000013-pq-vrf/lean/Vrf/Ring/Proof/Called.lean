import Vrf.Ring.Statement.Called
import Vrf.Ring.Proof.Final
import Vrf.Ring.Proof.BlocksHonest
/-! # The bounds of the Ascon ring VRF on the code's calls -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal Vrf.Nizk Vrf.Nizk.Digests
theorem home_zero {α : Type} {a b : α} {i : Decidable (a ≠ b)} {n} (e : a = b) : (decide (a ≠ b)).toNat ≤ n := by simp [e]
theorem unif_inst {A : Type} {i j : Fintype A} {a : Nonempty A} : @unif A i a = @unif A j a := by rw [Subsingleton.elim i j]
theorem lazy_new {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z k} {T : Tab V} (h : T z = none) :
    lazy (α := α) ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (Function.update T z (some v)) := by rw [lazy, h]
namespace Setup
variable (S : Setup) (ℓ : S.Lanes) (X M : Type)
theorem blocks_exact (u : S.Outputs ℓ X M) : (S.blocks ℓ X M u).Exact ((S.digests ℓ X M).law Pt.law) where
  plain b := by rcases b with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;>
    first | exact trivial | exact fun _ => trivial | exact fun _ _ => trivial
  own b := by rcases b with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;>
    first | exact trivial | exact ⟨home_zero rfl, fun _ => trivial⟩ | exact ⟨home_zero rfl, fun _ => ⟨home_zero rfl, fun _ => trivial⟩⟩
  cost b := by rcases b with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;>
    first | exact trivial | exact ⟨one_le_two, fun _ => trivial⟩ | exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  law b := by
    rcases b with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨h, i⟩ | _, _⟩
    iterate 15 exact (PMF.bind_pure _).trans unif_inst
    · refine Eq.trans ?_ ((unif_prod (α := Fin S.z.den) (β := S.G.Chal)).symm.trans unif_inst)
      refine congrArg₂ PMF.bind unif_inst (funext fun a => ?_)
      have : Function.update (fun y => (none : Option ((S.digests ℓ X M).Ans y))) (Hash.grind h i) (some a) (Hash.delta h i) = none :=
        Function.update_of_ne (by nofun) ..
      exact (lazy_new this).trans (congrArg₂ PMF.bind unif_inst rfl)
    · exact Eq.trans (show PMF.pure () = unif Unit by ext x; simp) (unif_inst (i := Unique.fintype (α := Unit)))
  reads g z := by rcases z with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
theorem ground_brief (s π) : Brief (S.ground X M s π) (S.nv X M) := by
  have H := (S.whole X M).small
  have l := le_nv (S.whole X M).S (S.whole X M).R
  refine (H.salt ..).bind_le (b := 2 * (S.whole X M).S.width + Fintype.card S.G.E + (2 * 0 + 5 + 1))
    (fun σ => (H.recover σ π).bind fun y => ?_) (by change _ + Fintype.card S.G.E + 2 * 0 + 8 ≤ _ at l; unfold Setup.nv; omega)
  rcases y with _ | ⟨f, q⟩
  · exact .pure _ _
  · exact (H.replay ..).bind fun _ => (brief_at _).map _
theorem ground_marked (s π) : (S.ground X M s π).Calls (S.digests ℓ X M).marked 2 := by
  have H := S.quiet_marked ℓ X M
  refine (Prog.Calls.call_one _).bind (b := 1) fun σ => (H.recover σ π).bind_le (b := 1) (fun y => ?_) le_rfl
  rcases y with _ | ⟨f, q⟩
  · trivial
  · refine Prog.Calls.bind (b := 0) ((Prog.Calls.call_one _).bind (b := 0) fun _ => (H.one _).bind (b := 0) fun _ =>
      (H.second ..).bind (b := 0) fun _ => (H.rounds ..).bind (b := 0) fun _ => (H.chi _).bind (b := 0) fun _ => H.third ..) fun h => ?_
    exact .map (.call_zero (marked_rest (δ := S.digests ℓ X M) ⟨.grind h _, by rintro ⟨_ | _, _⟩ <;> nofun⟩) 0)
theorem noDraw_run {Z : Type} {V : Z → Type} (δ : Digests V) (z) : NoDraw (δ.run z) := by
  induction z using δ.ι.cases with
  | h τ => rw [run_e]; exact noDraw_map _ (noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => noDraw_call _)
  | h' y => rw [run_rest]; exact noDraw_call _
theorem calls_twice {Z : Type} {V : Z → Type} (δ : Digests V) (τ) : (δ.twice τ).Calls (fun _ => true) (δ.k τ.1 * 1 + 1) := by
  unfold twice
  exact (Prog.Calls.each fun j => .call_one (Pt.inner (δ.parts τ.1 τ.2 j))).bind fun d => .call_one (Pt.outer τ.1 d)
variable [Fintype X] (W₀ : Ideal.World)
theorem tag_plain (s π) : NoDraw (S.tag ℓ X M W₀ s π) := noDraw_via (noDraw_run _) (S.ground_brief X M s π).1
theorem tag_calls (s π) : (S.tag ℓ X M W₀ s π).Calls (fun _ => true) (S.nv X M + 16) := by
  refine (Scheme.calls_sum (g := (S.digests ℓ X M).run) (t := fun _ => true) (a := 1) (b := 8) (fun z => ?_) (S.ground_brief X M s π).2
    (S.ground_marked ℓ X M s π)).mono (by omega)
  induction z using (S.digests ℓ X M).ι.cases with
  | h τ =>
    rw [run_e, marked_e]
    exact .map ((calls_twice _ τ).mono (by have := S.k_le ℓ X M τ.1; simp; omega))
  | h' y => rw [run_rest]; exact (Prog.Calls.call_one _).mono (by simp)
theorem countable (z : S.Hash ℓ X M) : Countable ((S.digests ℓ X M).Ans z) := inferInstance
instance (z) : Countable ((S.coded ℓ X M W₀).RZ z) := S.countable ℓ X M z
end Setup
theorem goalsGrow : GoalsGrow := fun _ _ _ _ =>
  ⟨fun _ _ _ _ _ _ m ⟨pk, h⟩ => ⟨pk, fun i => have ⟨o, a, b⟩ := h i; ⟨o, m a, b⟩⟩,
    fun _ _ _ _ _ _ _ m ⟨x, y, z, a, b, c, d, e, o, f, g⟩ => ⟨x, y, z, a, b, c, d, e, o, m f, g⟩⟩
theorem calledAnyKey : CalledAnyKey := fun S ℓ X M Y B _ _ _ W₀ u h β A o a hh q s n c fit => by
  intro C R A' N ε
  obtain ⟨h1, h2, h3, h4⟩ := recutAnyKey _ _ _ _ _ _ _ _ R _ _ β A (S.blocks_exact ℓ X M u) (S.tag_plain ℓ X M W₀)
  have := codedAnyKey S ℓ X M Y B W₀ h β A' o _ _ _ _ _ _ (h4 o _ _ _ _ _ _ fit)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at this
  exact ⟨h1.trans this.1, fun L => ⟨(h2 L).trans (this.2 L).1, fun Φ g => (h3 Φ g).trans ((this.2 L).2 Φ)⟩⟩
theorem calledHonest_of (H : AsconHides) : CalledHonest := fun S ℓ X M _ W₀ u h U o a hh v n hn => by
  intro C R nv stuck h'
  have ci : ∀ s, (R.inst s).prog.Calls o 2 := fun s => ⟨(Bool.toNat_le _).trans (by omega), fun _ => ⟨by
    have := Bool.toNat_le (o (.inl none)); have := Bool.toNat_le (o (.inl (some s.x))); omega, fun _ => trivial⟩⟩
  have k := codedHonest_of H S ℓ X M W₀ h U o (a + 2 * n) (2 * hh + (nv + 16) * n) v n hn
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at k
  refine ⟨fun A fit => ?_, fun Y _ _ A q hY fit => ?_⟩
  · obtain ⟨h1, -, h3⟩ := recutHonest _ _ _ _ _ Unit _ R _ _ U (S.blocks_exact ℓ X M u) (S.tag_plain ℓ X M W₀) fun _ _ _ => trivial
    exact h1 A ▸ k.1 _ ((h3 o 2 _ a hh v n ci (S.tag_calls ℓ X M W₀)).1 A fit)
  · obtain ⟨-, h2, h3⟩ := recutHonest _ _ _ _ _ Y _ R _ _ U (S.blocks_exact ℓ X M u) (S.tag_plain ℓ X M W₀) fun _ _ _ => trivial
    exact (h2 A).trans (k.2 Y _ q hY ((h3 o 2 _ a hh v n ci (S.tag_calls ℓ X M W₀)).2 A q fit))
theorem calledHonest : CalledHonest := calledHonest_of asconHides
end Vrf.Ring
