import StatelessSigner.WholeInputParameters
/-! Sign and Vf read H only at addresses in range and on messages of fitting length. -/
open Finset BigOperators
namespace HashSigs.Par
variable {Γ Val Out Y : Type} {π : Par Γ Val Out Y} {h h' : Addr Γ → List Val → Out} (σ : Raw Γ Val)
  (e : ∀ T x, π.ok T → x.length = (π.kids T).length → h' T x = h T x)
include e
theorem walk_eq {l α i} (h1 : l < π.L) (h2 : α < 2 ^ π.cum (l + 1)) (h3 : i < π.v) (p) (hp : p ≤ π.w) (z) :
    π.walk h' l α i p z = π.walk h l α i p z ∧ π.walkT h' l α i p z = π.walkT h l α i p z := by
  induction p generalizing z with
  | zero => exact ⟨rfl, rfl⟩
  | succ p ih =>
    simp only [walk, walkT, e (.chain l α i p) [z] ⟨h1, h2, h3, hp⟩ rfl, ih (by omega), and_self]
theorem climb_eq (ad : ℕ → ℕ → Addr Γ) (path x o) (n : ℕ) (hk : ∀ j β, (π.kids (ad (j + 1) β)).length = 2)
    (hok : ∀ j ≤ n, π.ok (ad j (x / 2 ^ j))) :
    π.climb h' ad path x o n = π.climb h ad path x o n ∧ π.climbT h' ad path x o n = π.climbT h ad path x o n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have ih := ih fun j hj => hok j (by omega)
    refine ⟨?_, ?_⟩
    · rw [climb, climb, ih.1, e _ _ (hok _ le_rfl) (by rw [hk, pair]; split_ifs <;> rfl)]
    · have := ih.2
      simp only [climbT, List.range_succ, List.map_append, List.map_cons, List.map_nil, ih.1] at this ⊢
      rw [this]
theorem layer_eq {l α} (h1 : l < π.L) (h2 : α < 2 ^ π.cum (l + 1)) (o) :
    π.yv h' σ l α o = π.yv h σ l α o ∧ π.layer h' σ l α o = π.layer h σ l α o ∧
      π.layerT h' σ l α o = π.layerT h σ l α o := by
  have y : π.yv h' σ l α o = π.yv h σ l α o := congrArg π.dig (e (.dg l α _) _ ⟨h1, h2⟩ rfl)
  have n : π.endsV h' σ l α o = π.endsV h σ l α o := by
    simp only [endsV, y]
    exact List.map_congr_left fun i hi => (walk_eq e h1 h2 (List.mem_range.1 hi) _ (π.digit_le _ _) _).1
  have m : π.leafM h' σ l α o = π.leafM h σ l α o := by
    rw [leafM, leafM, n, e (.leaf0 l α) _ ⟨h1, h2⟩ (by simp [kids, ends, endsV])]
  have hok : ∀ j ≤ π.hs l, π.ok (.node l j (α / 2 ^ j)) := fun j hj =>
    ⟨h1, hj, div_pow_lt (π.cum_succ l ▸ h2) hj⟩
  have z := e (.node l 0 α) (π.leafM h σ l α o) (by simpa using hok 0 (by omega))
    (by simp [kids, ends, endsV, leafM])
  have c := fun o => climb_eq e (.node l) (σ.path l) α o (π.hs l) (fun _ _ => rfl) hok
  refine ⟨y, by rw [layer, layer, m, z, (c _).1], ?_⟩
  rw [layerT, layerT, m, z, (c _).2, n, y, List.flatMap_congr fun i hi =>
    (walk_eq e h1 h2 (List.mem_range.1 hi) _ (π.digit_le _ _) _).2]
theorem up_eq (vk) (l) (h1 : l ≤ π.L) {α} (h2 : α < 2 ^ π.cum l) (o) :
    (π.up h' σ vk l α o ↔ π.up h σ vk l α o) ∧ π.upT h' σ l α o = π.upT h σ l α o := by
  induction l generalizing α o with
  | zero => exact ⟨Iff.rfl, rfl⟩
  | succ l ih =>
    have := fun o => ih (by omega) (α := α / 2 ^ π.hs l)
      (by simpa using div_pow_lt (π.cum_succ l ▸ h2) le_rfl) o
    simp only [up, upT, layer_eq σ e h1 h2 o, this, and_self]
theorem vfD_eq (vk D) : (π.vfD h' σ vk D ↔ π.vfD h σ vk D) ∧ π.trace h' σ D = π.trace h σ D := by
  have f : ∀ i < π.k, π.fleafO h' σ D i = π.fleafO h σ D i := fun i hi =>
    e (.fnode _ i 0 _) _ ⟨π.idx_lt D, hi, Nat.zero_le _, π.lf_lt D i⟩ rfl
  have c := fun i (hi : i < π.k) o => climb_eq e (.fnode (π.idx D) i) (σ.fp i) (π.lf D i) o π.a (fun _ _ => rfl)
    fun j hj => ⟨π.idx_lt D, hi, hj, by simpa using div_pow_lt (c := 0) (by simpa using π.lf_lt D i) hj⟩
  have r : π.froots h' σ D = π.froots h σ D := List.map_congr_left fun i hi => by
    rw [f i (List.mem_range.1 hi), (c i (List.mem_range.1 hi) _).1]
  have k := e (.fkey (π.idx D)) (π.froots h σ D) (π.idx_lt D) (by simp [kids, froots])
  have u := up_eq σ e vk π.L le_rfl (π.idx_lt D)
  refine ⟨by rw [vfD, vfD, r, k, (u _).1], ?_⟩
  rw [trace, trace, r, k, (u _).2, forsT, forsT, r, List.flatMap_congr fun i hi => by
    rw [f i (List.mem_range.1 hi), (c i (List.mem_range.1 hi) _).2]]
theorem tab_eq_ok (S) (T) (hT : π.ok T) : π.graph.tab h' S T = π.graph.tab h S T := by
  induction' hr : π.graph.rank T using Nat.strong_induction_on with r ih generalizing T
  rw [Graph.tab_eq, Graph.tab_eq _ h, e T (π.graph.msg _ S T) hT (List.length_map _)]; congr 1
  apply Graph.msg_congr
  rintro (c | c) hc
  · simp only [Graph.cell]; rw [ih _ (hr ▸ π.graph.rank_lt _ _ hc) c (π.ok_kids hT hc) rfl]
  · rfl
omit e
theorem scheme_eq {P R M : Type} [Inhabited Γ] [Inhabited Val] {H H' : P → Addr Γ → List Val → Out}
    (H8 : P → R → Out → M → Out)
    (e : ∀ p T x, π.ok T → x.length = (π.kids T).length → H' p T x = H p T x) :
    π.vkOf H' = π.vkOf H ∧ π.sign H' H8 = π.sign H H8 ∧ π.Vf H' H8 = π.Vf H H8 ∧ π.VfT H' H8 = π.VfT H H8 := by
  have v : π.vkOf H' = π.vkOf H := funext₂ fun p S => tab_eq_ok (e p) S _ π.ok_top
  refine ⟨v, ?_, ?_, ?_⟩
  · funext p S r m
    rw [sign, sign, v, signT_congr (fun T a _ => tab_eq_ok (e p) S T a) fun _ _ _ => rfl]
  · funext vk m σ; exact propext (vfD_eq _ (e _) _ _).1
  · funext vk m σ; exact (vfD_eq _ (e _) vk _).2
end HashSigs.Par
namespace HashSigs.ConcreteParams
/-- The hash H of the scheme at an address and a list of values. -/
def litH (H : By 32 × Wds 121 → By 32) (p : By 32) (T : Addr Word) (x : List (By 16)) : By 32 :=
  H (p, toW 121 (enc T (wm x)))
/-- Keys, signatures, verdicts and evaluations of the game are those of the literal H. -/
theorem game_literal (id path) (H : By 32 × Wds 121 → By 32) (H8 : By 32 → By 32 → By 32 → By 32 → By 32) :
    par.vkOf ((encB id path).H mk H) = par.vkOf (litH H) ∧
    par.sign ((encB id path).H mk H) H8 = par.sign (litH H) H8 ∧
    par.Vf ((encB id path).H mk H) H8 = par.Vf (litH H) H8 ∧
    par.VfT ((encB id path).H mk H) H8 = par.VfT (litH H) H8 :=
  Par.scheme_eq H8 fun p T _ a b => encB_H id path H p a (b ▸ kids_le T)
end HashSigs.ConcreteParams
