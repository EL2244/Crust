import Vrf.Ring.Proof.Com
/-! # Committing: the game can be won, and each premise on the mode is needed -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal
variable {W₀ : Ideal.World} {A B K : Type} [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K]


/-- Attackers on the mode. -/
abbrev Adv (W₀ : Ideal.World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] := ComProg W₀ A B (List ((A × B) × K))

theorem label_nil (i o : K →+ B) (ω : (ideal W₀ A B).Ω) (a : A) (v : B) : (tableLabeller i o).label ω [] a v = none :=
  dif_neg fun ⟨_, h, _⟩ => h.elim (fun h => nomatch h) fun h => nomatch h
theorem com_eq_one {W : Ideal.World} {V : Type} {F : Fn W K A V} (L : Labeller F) (p : ComAdv W K A V)
    (h : ∀ ω, ∀ r ∈ (lawWith (comRun L ω) p ([], fun _ => none)).support, Wins F ω r.1 r.2.2) : com L p = 1 := by
  rw [com_eq, mean_congr _ (g' := fun _ => 1) fun ω _ => 
    (mean_congr _ fun r hr => ind_pos (h ω r hr)).trans (mean_const _ _)]
  simp

/-- Presents a pair and guesses a key. -/
def guess (a : A) (v : B) (k : K) : Adv W₀ A B K := .ask (.inr (a, v)) fun _ => .ret [((a, v), k)]
theorem guess_budget (a : A) (v : B) (k : K) :
    (guess (W₀ := W₀) a v k).Calls countedOr 1 ∧ Leaves (·.length ≤ 1) (guess (W₀ := W₀) a v k) :=
  ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => le_rfl⟩
/-- A guess wins with chance one over the number of blocks, whatever the maps. -/
theorem guess_wins (i o : K →+ B) (a : A) (v : B) (k : K) :
    com (tableLabeller (W₀ := W₀) i o) (guess a v k) = 1 / Fintype.card B := by
  have one (x y : B) : mean (Ideal.World.perm B).μ (fun P => ind (P x = y)) = (Fintype.card B : ENNReal)⁻¹ := by
    rw [← perm_post_nil]
    refine ((Lazy.perm B).step (.inl x) [] valid_nil fun b _ => ind (b = y)).trans ?_
    simp only [mean_const, mean_ind_eq]
    rw [show allowed ([] : Entries Unit B) ((), .inl x) = Finset.univ by simp [allowed], unifOn_univ, unif_apply]
  rw [com_eq, mean_prod', mean_congr _ (g' := fun _ => (Fintype.card B : ENNReal)⁻¹) fun ω₀ _ => ?_]
  · simp
  rw [mean_prod]
  refine (mean_congr _ fun H _ => .trans (mean_congr _ fun P _ => ?_) (one (H a + i k) (v - o k))).trans (mean_const _ _)
  simp only [guess, lawWith, comRun, PMF.pure_bind, mean_pure]
  refine ind_congr ⟨fun ⟨c, hc, h, _⟩ => ?_, fun h => ⟨_, List.mem_singleton_self _, eq_sub_iff_add_eq.1 h, none, ?_, nofun⟩⟩
  · rw [List.mem_singleton.1 hc] at h; exact eq_sub_iff_add_eq.2 h
  · simpa [Labeller.present] using label_nil i o _ a v

/-- Presents a pair, then reads the permutation at the hashed point and solves for the key. -/
def forwards (a : A) (v : B) : Adv W₀ A B B := .ask (.inr (a, v)) fun _ => .ask (.inl (hashCall a)) fun h : B =>
  .ask (.inl (permCall h)) fun y : B => .ret [((a, v), v - y)]
theorem forwards_budget (a : A) (v : B) :
    (forwards (W₀ := W₀) a v).Calls countedOr 3 ∧ Leaves (·.length ≤ 1) (forwards (W₀ := W₀) a v) :=
  ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => le_rfl⟩
/-- "in" must be injective: with in = 0 the attacker wins for sure, though "out" has no kernel. -/
theorem in_zero_loses (a : A) (v : B) : com (tableLabeller (W₀ := W₀) 0 (.id B)) (forwards a v) = 1 :=
  com_eq_one _ _ fun ω r hr => by
    simp only [forwards, lawWith, comRun, PMF.pure_bind, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨_, List.mem_singleton_self _, by simp [mode, hashCall, permCall], none,
      by simpa [Labeller.present] using label_nil _ _ ω a v, nofun⟩

/-- Presents a pair, then reads the inverse at the value and solves for the key. -/
def backwards (a : A) (v : B) : Adv W₀ A B B := .ask (.inr (a, v)) fun _ => .ask (.inl (hashCall a)) fun h : B =>
  .ask (.inl (.inl (.inr (.inr v)))) fun x : B => .ret [((a, v), x - h)]
theorem backwards_budget (a : A) (v : B) :
    (backwards (W₀ := W₀) a v).Calls countedOr 3 ∧ Leaves (·.length ≤ 1) (backwards (W₀ := W₀) a v) :=
  ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => le_rfl⟩
/-- The bound must grow with the kernel of "out": with out = 0 the attacker wins for sure, though "in" is injective. -/
theorem out_zero_loses (a : A) (v : B) : com (tableLabeller (W₀ := W₀) (.id B) 0) (backwards a v) = 1 :=
  com_eq_one _ _ fun ω r hr => by
    simp only [backwards, lawWith, comRun, PMF.pure_bind, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨_, List.mem_singleton_self _, by simp [mode, hashCall], none,
      by simpa [Labeller.present] using label_nil _ _ ω a v, nofun⟩

/-- A value that ignores some key bits: with δ in both kernels, naming the keys 0 and δ beats every labeller. -/
theorem ignored_bit_loses (i o : K →+ B) {δ : K} (h : δ ≠ 0) (hi : i δ = 0) (ho : o δ = 0) (a : A)
    (L : Labeller (mode (W₀ := W₀) (A := A) i o)) : com L (collToCom (mode i o) (pure (some (a, 0, δ)))) = 1 := by
  refine le_antisymm (com_le_one _ _) (.trans (ge_of_eq ?_) (collLeCom _ _ _ _ _ L _))
  rw [coll, Ideal.World.pr_eq_mean, mean_congr _ (g' := fun _ => 1) fun ω _ => ?_]
  · simp
  · exact (mean_pure _ _).trans (ind_pos ⟨a, 0, δ, rfl, h.symm, by simp [mode, hi, ho]⟩)
/-- Such maps exist: both ignore the first of two key bits. -/
theorem ignored_bit_exists : ∃ (i o : ZMod 2 × ZMod 2 →+ ZMod 2) (δ : ZMod 2 × ZMod 2), δ ≠ 0 ∧ i δ = 0 ∧ o δ = 0 ∧ i ≠ 0 :=
  ⟨.snd _ _, .snd _ _, (1, 0), by decide, rfl, rfl, fun h => absurd (DFunLike.congr_fun h (0, 1)) (by decide)⟩
end Vrf.Ring.Witness
