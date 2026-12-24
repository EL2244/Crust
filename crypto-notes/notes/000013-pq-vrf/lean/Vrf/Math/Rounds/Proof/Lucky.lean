import Vrf.Math.Rounds.Proof.Reveal
import Common.OracleGames.Proof.CountLaw
/-! # The mark is rare -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Nizk Function Finset
open scoped ENNReal
variable {G Z D α β : Type} {RG : G → Type} {V : Z → Type} {T T' : Table V} {ν : (z : Z) → PMF (V z)}

/-- A potential that the marked call number i raises by at most δ i. -/
theorem budget {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {Ψ : σ → ℝ≥0∞}
    {Inv : ℕ → σ → Prop} {δ : ℕ → ℝ≥0∞} {q : ℕ}
    (hi : ∀ x s i, Inv i s → ∀ r ∈ (h x s).support, Inv (i + (o x).toNat) r.2)
    (hh : ∀ x s i, i + (o x).toNat ≤ q → Inv i s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + (o x).toNat * δ i)
    {p : Prog Q R α} {n i : ℕ} (hp : Law.Calls o p n) (hq : i + n ≤ q) {s : σ} (hs : Inv i s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + ∑ j ∈ range n, δ (i + j) := by
  induction p generalizing s n i with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) hq hs)
  | ask x k ih =>
    have l := hp.1
    refine (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 r.1) (by omega) (hi x s i hs r hr)).trans ?_)
    rw [mean_add_const]
    refine (add_le_add_left (hh x s i (by omega) hs) _).trans (le_of_eq ?_)
    cases c : o x
    · simp
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [c] at l; omega⟩
      simp only [Bool.toNat_true, Nat.cast_one, one_mul, Nat.add_sub_cancel, sum_range_succ', add_zero]
      rw [add_assoc, add_comm (δ i)]; congr 2; exact sum_congr rfl fun j _ => by congr 1; omega

namespace Links
variable (Λ : Links V D)
/-- The known points that are not loose. -/
def tied (T : Table V) : Set Z := {z | T z ≠ none ∧ ¬ Λ.Loose z}
def tie (z : Z) : Bool := decide (¬ Λ.Loose z)
variable {Λ}
theorem tied_ro {z : Z} {r : V z × Table V} (hr : r ∈ (ro ν z T).support) :
    (Λ.tied r.2).encard ≤ (Λ.tied T).encard + (1 * (Λ.tie z).toNat : ℕ) := by
  have s : ∀ x ∈ Λ.tied r.2, x ≠ z → x ∈ Λ.tied T := fun x hx e => by
    have := hx.1; rw [(mem_ro ν hr).1, update_of_ne e] at this; exact ⟨this, hx.2⟩
  by_cases c : Λ.Loose z
  · exact le_add_right (Set.encard_le_encard fun x hx => s x hx fun e => hx.2 (e ▸ c))
  · refine (Set.encard_le_encard (t := insert z (Λ.tied T)) fun x hx => ?_).trans ((Set.encard_insert_le ..).trans ?_)
    · by_cases e : x = z
      · exact .inl e
      · exact .inr (s x hx e)
    · simp [tie, c]
theorem names_encard {k m : ℕ} (few : ∀ z, (Λ.names z).card ≤ k) {S : Set Z} (hS : S.encard ≤ m) :
    {d | ∃ x ∈ S, d ∈ Λ.names x}.encard ≤ (k * m : ℕ) := by
  have hf : S.Finite := Set.finite_of_encard_le_coe hS
  have hc : hf.toFinset.card ≤ m := by rw [hf.encard_eq_coe_toFinset_card] at hS; exact_mod_cast hS
  have : {d | ∃ x ∈ S, d ∈ Λ.names x} = ↑(hf.toFinset.biUnion Λ.names) := by ext d; simp
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (card_biUnion_le_card_mul _ _ k fun x _ => few x).trans (by rw [mul_comm]; gcongr)
/-- n tied calls on a table with s tied points clash with chance at most (s + … + (s + n - 1)) γ. -/
theorem clash_run {γ : ℝ≥0∞} (hγ : ∀ z d, mean (ν z) (fun v => ind (Λ.head z v = some d)) ≤ γ) {p : Prog Z V α} {n s : ℕ}
    (hp : Law.Calls Λ.tie p n) (hs : (Λ.tied T).encard ≤ s) :
    mean (lawWith (ro ν) p T) (fun r => ind (Λ.Clash r.2)) ≤ ind (Λ.Clash T) + ∑ j ∈ range n, ((s + j : ℕ) : ℝ≥0∞) * γ := by
  have := budget (h := ro ν) (Ψ := fun T => ind (Λ.Clash T)) (Inv := fun i T => (Λ.tied T).encard ≤ (s + i : ℕ))
    (δ := fun i => ((s + i : ℕ) : ℝ≥0∞) * γ) (q := n) (fun x T i hT r hr => (tied_ro hr).trans ?_)
    (fun x T i _ hT => ?_) hp (i := 0) (by omega) hs
  · simpa using this
  · refine (add_le_add_left hT _).trans (le_of_eq ?_); push_cast; ring
  by_cases hq : Λ.Clash T
  · exact (mean_ind_le_one _ _).trans ((ind_pos hq).ge.trans le_self_add)
  rcases hx : T x with _ | w
  swap
  · rw [ro_some ν hx, mean_pure]; exact le_self_add
  rw [ro_none ν hx, mean_map]
  have hf : (Λ.tied T).Finite := Set.finite_of_encard_le_coe hT
  have hc : hf.toFinset.card ≤ s + i := by rw [hf.encard_eq_coe_toFinset_card] at hT; exact_mod_cast hT
  let hd : Z → Option D := fun y => (T y).bind (Λ.head y)
  have old : ∀ v y d, y ≠ x → Λ.Has (update T x (some v)) y d → Λ.Has T y d := fun v y d e ⟨w, a, b⟩ =>
    ⟨w, by rwa [update_of_ne e] at a, b⟩
  have key : ∀ v, Λ.Clash (update T x (some v)) → ∃ y ∈ hf.toFinset, ∃ d, hd y = some d ∧ Λ.head x v = some d := by
    have half : ∀ v y d, y ≠ x → Λ.Has (update T x (some v)) y d → Λ.Has (update T x (some v)) x d →
        ∃ y ∈ hf.toFinset, ∃ d, hd y = some d ∧ Λ.head x v = some d := fun v y d e a ⟨w, b1, b2⟩ => by
      obtain ⟨u, a1, a2⟩ := old v y d e a
      simp only [update_self, Option.some.injEq] at b1; subst b1
      exact ⟨y, hf.mem_toFinset.2 ⟨by simp [a1], fun l => by simp [l.2 u] at a2⟩, d, by simp [hd, a1, a2], b2⟩
    rintro v ⟨y, y', d, n, a, b⟩
    by_cases e : y = x
    · subst e; exact half v y' d n.symm b a
    by_cases e' : y' = x
    · subst e'; exact half v y d e a b
    exact (hq ⟨y, y', d, n, old v y d e a, old v y' d e' b⟩).elim
  by_cases c : Λ.Loose x
  · refine (mean_le _ fun v _ => (ind_neg fun n => ?_).le).trans zero_le
    obtain ⟨_, -, d, -, e⟩ := key v n; simp [c.2 v] at e
  refine le_add_left ((mean_ind_mono _ fun v _ => key v).trans ((mean_ind_exists_le _ _ _).trans ?_))
  refine (sum_le_sum (g := fun _ => γ) fun y _ => ?_).trans ?_
  · rcases hd y with _ | d
    · simp
    · simpa using hγ x d
  · simp only [sum_const, nsmul_eq_mul, tie, c, not_false_eq_true, decide_true, Bool.toNat_true, Nat.cast_one, one_mul]
    gcongr
end Links

namespace Game
variable {Γ : Game V D} (E : Env G RG)
theorem ready_reveal {z : Z} (closed : ∀ z, ∀ x ∈ Γ.cell z, Γ.cell x ⊆ Γ.cell z) (hT : Γ.Ready T)
    (h : T' ∈ (reveal ν (Γ.cell z) T).support) : Γ.Ready T' := fun x hx y hy => by
  obtain ⟨a, b, c⟩ := mem_reveal h
  by_cases m : x ∈ Γ.cell z
  · exact b y (closed z x m hy)
  · rw [c x m] at hx; exact a.ne_none (hT x hx y hy)
/-- An answer of the oracles in the game: the cell is revealed, and the point is read from the new table. -/
theorem env_inr {z : Z} (self : z ∈ Γ.cell z) (u : (Γ.env ν E).σ) {F : V z × (Γ.env ν E).σ → ℝ≥0∞} {F' : Table V → ℝ≥0∞}
    (h : ∀ T' ∈ (reveal ν (Γ.cell z) u.2.1).support, ∀ v, T' z = some v → F (v, u.1, T', u.2.2 ∨ Γ.Won T' ∨ Γ.Clash T') = F' T') :
    mean ((Γ.env ν E).answer (.inr z) u) F = mean (reveal ν (Γ.cell z) u.2.1) F' := by
  refine (mean_bind _ _ _).trans (mean_congr _ fun T' hT => ?_)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((mem_reveal hT).2.1 z self)
  exact (mean_map _ _ _).trans ((congrArg (mean · _) (ro_some ν hv)).trans ((mean_pure _ _).trans (h T' hT v hv)))
theorem mem_env_inr {z : Z} (self : z ∈ Γ.cell z) {u : (Γ.env ν E).σ} {r : V z × (Γ.env ν E).σ}
    (hr : r ∈ ((Γ.env ν E).answer (.inr z) u).support) : r.2.2.1 ∈ (reveal ν (Γ.cell z) u.2.1).support ∧
      r.2.2.1 z = some r.1 ∧ r.2.1 = u.1 ∧ r.2.2.2 = (u.2.2 ∨ Γ.Won r.2.2.1 ∨ Γ.Clash r.2.2.1) := by
  obtain ⟨T', hT, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((mem_reveal hT).2.1 z self)
  have hx' : x ∈ (PMF.pure (v, T')).support := ro_some ν hv ▸ hx
  cases (PMF.mem_support_pure_iff ..).1 hx'; exact ⟨hT, hv, rfl, rfl⟩
theorem run_same (p : World RG V α) (φ : α → ℝ≥0∞) (e : E.σ) (T : Table V) (m : Prop) :
    mean (lawWith (Γ.env ν E).answer p (e, T, m)) (fun r => φ r.1) =
      mean (lawWith (rom E ν).answer p (e, T)) fun r => φ r.1 := by
  induction p generalizing e T m with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind, ih]
  | ask c k ih =>
    rcases c with g | x
    · refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans (Eq.trans ?_ ((mean_bind _ _ _).trans (mean_rom_inl E g e T _)).symm))
      exact congrArg _ (funext fun r => ih r.1 r.2 T m)
    · rw [← idle_reveal E _ φ (Γ.cell x)]
      refine (mean_bind _ _ _).trans ((mean_bind _ _ _).trans (congrArg _ (funext fun T' => ?_)))
      refine (mean_map _ _ _).trans (Eq.trans ?_ ((mean_bind _ _ _).trans (mean_rom_inr E x e T' _)).symm)
      exact congrArg _ (funext fun r => ih r.1 e r.2 _)
theorem run_fst (p : World RG V α) : (Γ.run ν E p).map Prod.fst = (rom E ν).law p := ext_mean fun φ => by
  rw [Env.mean_law]
  simp only [run, mean_map, mean_bind]
  exact (mean_map _ _ _).trans ((congrArg _ (funext fun e => run_same E p φ e _ _)).trans
    (mean_map E.start (·, fun _ => none) fun s => mean (lawWith (rom E ν).answer p s) fun r => φ r.1).symm)

variable {ε γ : ℝ} {k c : ℕ}
/-- What holds after i calls. -/
structure Keeps (Γ : Game V D) (c i : ℕ) (T : Table V) (m : Prop) : Prop where
  (ready : Γ.Ready T) (mark : Γ.Won T ∨ Γ.Clash T → m) (size : (Γ.tied T).encard ≤ (c * i : ℕ))
theorem Ok.cell_calls (ok : Γ.Ok ν ε γ k c) (z : Z) : Law.Calls Γ.tie (read (V := V) (Γ.cell z)) c :=
  Law.calls_mono (calls_read _ _) (ok.small z)
theorem Ok.keeps (ok : Γ.Ok ν ε γ k c) (x : G ⊕ Z) (u : (Γ.env ν E).σ) (i : ℕ) (h : Keeps Γ c i u.2.1 u.2.2) :
    ∀ r ∈ ((Γ.env ν E).answer x u).support, Keeps Γ c (i + x.isRight.toNat) r.2.2.1 r.2.2.2 := fun r hr => by
  rcases x with g | z
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
  obtain ⟨a, -, -, b⟩ := mem_env_inr E (ok.self z) hr
  refine ⟨ready_reveal ok.closed h.ready a, fun w => b ▸ .inr w, ?_⟩
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 a
  refine e ▸ (lawWith_grows (h := ro ν) (μ := fun T => (Γ.tied T).encard) (k := 1) (fun _ _ _ hr => Links.tied_ro hr)
    (ok.cell_calls z) _ y hy).trans ((add_le_add_left h.size _).trans (le_of_eq ?_))
  simp [mul_add]
theorem Ok.step_at (ok : Γ.Ok ν ε γ k c) {q : ℕ} {e : ℝ} (x : G ⊕ Z) (u : (Γ.env ν E).σ) (i : ℕ) (hi : i + x.isRight.toNat ≤ q)
    (h : Keeps Γ c i u.2.1 u.2.2) (he : ∀ z, x = .inr z → ¬ Γ.Clash u.2.1 → ¬ Γ.Won u.2.1 → u.2.1 z = none →
      chance (reveal ν (Γ.cell z) u.2.1) (fun T' => Γ.Won T' ∧ ¬ Γ.Clash T' ∧ Γ.Quiet ((Γ.cell z).toFinset.biUnion Γ.names) u.2.1 T') ≤ e) :
    mean ((Γ.env ν E).answer x u) (fun r => ind r.2.2.2) ≤ ind u.2.2 + x.isRight.toNat *
      (.ofReal e + c * ((k * (c * q) : ℕ) * .ofReal γ) + ∑ j ∈ range c, ((c * i + j : ℕ) : ℝ≥0∞) * .ofReal γ) := by
  rcases x with g | z
  · refine le_add_right (mean_le _ fun r hr => ?_)
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact le_rfl
  by_cases m : u.2.2
  · exact (mean_ind_le_one _ _).trans ((ind_pos m).ge.trans le_self_add)
  have nw := fun w => m (h.mark (.inl w))
  have nc := fun w => m (h.mark (.inr w))
  rw [env_inr E (ok.self z) u (F' := fun T' => ind (Γ.Won T' ∨ Γ.Clash T')) fun T' _ v _ => ind_congr (by simp [m])]
  by_cases hz : u.2.1 z = none
  swap
  · rw [reveal_known (h.ready z hz), mean_pure, ind_neg (not_or.2 ⟨nw, nc⟩)]; exact zero_le
  have hγ := fun z d => mean_le_of_chance (ok.spread z d)
  let A := (Γ.cell z).toFinset.biUnion Γ.names
  have size : (Γ.named A u.2.1).encard ≤ (k * (c * q) : ℕ) := by
    refine le_trans (Set.encard_le_encard fun d hd => ?_) (Links.names_encard ok.few
      (S := Γ.tied u.2.1 ∪ ↑((Γ.cell z).filter fun x => ¬ Γ.Loose x).toFinset) ((Set.encard_union_le ..).trans ?_))
    · rcases hd with hd | ⟨x, a, b⟩
      · obtain ⟨x, a, b⟩ := mem_biUnion.1 hd
        exact ⟨x, .inr (by simpa using ⟨by simpa using a, fun l => by simp [l.1] at b⟩), b⟩
      · exact ⟨x, .inl ⟨a, fun l => by simp [l.1] at b⟩, b⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]
      refine (add_le_add h.size (Nat.cast_le.2 ((List.toFinset_card_le _).trans (ok.small z)))).trans ?_
      rw [← Nat.cast_add, ← Nat.mul_succ]; exact Nat.cast_le.2 (Nat.mul_le_mul_left _ hi)
  have a := mean_le_of_chance (he z rfl nc nw hz)
  have b := Links.quiet_run hγ (o := Γ.tie) (fun x hx => (by simpa [Links.tie] using hx : Γ.Loose x).2) (ok.cell_calls z) size
  have d := Links.clash_run hγ (ok.cell_calls z) h.size
  rw [ind_neg nc, zero_add, ← mean_reveal _ _ fun T => ind (Γ.Clash T)] at d
  rw [← mean_reveal _ _ fun T => ind (¬ Γ.Quiet A u.2.1 T)] at b
  refine le_add_left ?_
  simp only [Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, one_mul]
  refine le_trans ?_ (add_le_add (add_le_add a b) d)
  refine le_trans ?_ ((mean_ind_or_le _ _ _).trans (add_le_add_left (mean_ind_or_le _ _ _) _))
  exact mean_ind_mono _ fun T' _ w => by tauto
theorem Ok.step (ok : Γ.Ok ν ε γ k c) {q : ℕ} (x : G ⊕ Z) (u : (Γ.env ν E).σ) (i : ℕ) (hi : i + x.isRight.toNat ≤ q)
    (h : Keeps Γ c i u.2.1 u.2.2) : mean ((Γ.env ν E).answer x u) (fun r => ind r.2.2.2) ≤ ind u.2.2 + x.isRight.toNat *
      (.ofReal ε + c * ((k * (c * q) : ℕ) * .ofReal γ) + ∑ j ∈ range c, ((c * i + j : ℕ) : ℝ≥0∞) * .ofReal γ) :=
  ok.step_at E x u i hi h fun z _ => ok.rare _ z h.ready
end Game

theorem sum_clash (c q : ℕ) : 2 * ∑ i ∈ range q, ∑ j ∈ range c, (c * i + j) ≤ (c * q) ^ 2 := by
  have inner : ∀ s n, 2 * ∑ j ∈ range n, (s + j) ≤ 2 * n * s + n ^ 2 := fun s n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; nlinarith
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ]; have := inner (c * q) c; nlinarith

theorem sum_bound {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (k c q : ℕ) : ∑ i ∈ range q, (ENNReal.ofReal ε +
    c * ((k * (c * q) : ℕ) * .ofReal γ) + ∑ j ∈ range c, ((c * i + j : ℕ) : ℝ≥0∞) * .ofReal γ) ≤ .ofReal (bound ε γ k c q) := by
  have s : ((∑ i ∈ range q, ∑ j ∈ range c, (c * i + j) : ℕ) : ℝ) ≤ (c * q) ^ 2 / 2 := by
    have : ((2 * ∑ i ∈ range q, ∑ j ∈ range c, (c * i + j) : ℕ) : ℝ) ≤ ((c * q) ^ 2 : ℕ) := Nat.cast_le.2 (sum_clash c q)
    push_cast at this ⊢; linarith
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum]
  generalize ∑ i ∈ range q, ∑ j ∈ range c, (c * i + j) = n at s
  simp only [← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold bound; push_cast; nlinarith [mul_le_mul_of_nonneg_right s hγ]
theorem lucky : Lucky := by
  intro G Z D α RG V Γ ν E p
  refine ⟨Game.run_fst E p, fun ε γ k c q ok hε hγ hp => ?_⟩
  have hb : 0 ≤ bound ε γ k c q := by unfold bound; positivity
  refine chance_le_of_mean hb ?_
  simp only [Game.run, mean_map, mean_bind]
  refine mean_le _ fun u hu => ?_
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  refine (budget (Ψ := fun u : (Γ.env ν E).σ => ind u.2.2) (Inv := fun i u => Game.Keeps Γ c i u.2.1 u.2.2) (q := q)
    (ok.keeps E) (ok.step E) hp (i := 0) (by omega) ⟨fun _ h => (h rfl).elim, ?_, by simp [Links.tied]⟩).trans ?_
  · rintro (w | ⟨z, _, _, _, a, _⟩)
    · exact ok.start w
    · exact a.ne_none rfl
  simpa only [ind_false, zero_add] using sum_bound hε hγ k c q
end Vrf.Rounds
