import Vrf.Vole.Statement.QuantumIdeal
import Vrf.Vole.Quantum.Proof.Chained
import Vrf.Vole.Quantum.Proof.Pinned
/-! # Adaptive soundness beside an ideal primitive -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Symmetric.Keys Function
open Quantum (Tabled Still)
open scoped ENNReal
variable {Ω U Z Z' G K Y α : Type} {V : Z → Type} {V' : Z' → Type} {RG : G → Type} {E : Env G RG} {a : G → Bool} {q d h : ℕ} {ε ε' : ℝ}

/-- Planting beside a side world, with the mean heap. -/
theorem plant_mean {τ : PMF Ω} {tab : Ω → Table V} {P : Planting Ω α} {win} {o : Z → Bool} (cov : P.Covers τ win)
    (load : ∀ w z, P.load tab w z ≤ (o z).toNat * .ofReal ε) (heap : mean τ (fun w => ⨆ y, P.heap w y) ≤ .ofReal ε')
    (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (t : Tabled E a) {p : Prog (Z ⊕ G) (Two V RG) α} (pl : Player a o q d h p) :
    mean τ (fun w => mean (E.law (given (tab w) p)) fun y => ind (win w y)) ≤ .ofReal ((√(ε' + h * ε) + 2 * √(q * d * ε)) ^ 2) := by
  refine mixed_le t τ _ (fun w y => ind (win w y)) fun σ H u still => ?_
  have c := covered cov (fun w => (lawWith (withTable H (tab w)) p u).map Prod.fst) fun _ => 1
  simp only [mul_one, Common.mean_map] at c
  simp only [law_given]
  obtain ⟨B, hB, same⟩ := pl
  have st (g : Table V) : Still (Sum.elim Qrom.all a) (withTable H g) := fun
    | .inl z, _, _ => ⟨g z, rfl⟩
    | .inr x, u, hx => still x u hx
  refine (root_counts (j := 1) (q := q) (d := d) (h := h) h0 h0' fun lam hl => c.trans ?_).trans_eq (by simp)
  have each (w) := family_form (H₀ := withTable H (tab w)) (H := fun i => withTable H (tab (P.altered w i))) (w := P.weight w)
    (ε := .ofReal ε) (st _) (fun x u => by
      cases x with
      | inr x => simp [withTable]
      | inl z =>
        refine le_trans (ENNReal.tsum_le_tsum fun i => mul_le_mul_right (ind_mono fun k => ?_) _) (load w z)
        obtain ⟨_, ⟨⟩, k⟩ := withTable_ne k
        exact k) (hB.2 ()) (φ := fun i y => ind (P.outputs w i y.1)) (ε' := ⨆ y, P.heap w y) (fun _ _ => ind_le_one _)
    (fun y => le_iSup (P.heap w) y.1) B.start u hl
  simp only [hB.1, ENNReal.ofReal_one, mul_one] at each
  refine (mean_mono τ fun w _ => le_trans (le_of_eq (tsum_congr fun i => congrArg _ ?_)) (each w)).trans ?_
  · rw [same]; exact Quantum.mean_eq_form _ _ _ (hB.2 ()) (fun f s u => law_reads (st _) u s) hB.1 u
  · simp only [mean_add_const, Common.mean_mul]
    gcongr

variable (μ : PMF U) (t : U → Table V') (ν : (z : Z) → PMF (V z))
/-- The calls of the primitive, answered by its table. -/
def fixIdeal (u : U) : (c : (Z' ⊕ Z) ⊕ G) → Prog (Z ⊕ G) (Two V RG) (Two (Two V' V) RG c)
  | .inl (.inl z) => .ret (t u z)
  | .inl (.inr z) => .ask (.inl z) .ret
  | .inr x => .ask (.inr x) .ret
theorem given_fix (u g) (p : Prog _ (Two (Two V' V) RG) α) : given g (p.via (fixIdeal t u)) = given (tabs t id (u, g)) p := by
  induction p with
  | ret y => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => rcases x with (z | z) | x <;> [exact ih _; exact ih _; exact congrArg (Prog.ask x) (funext ih)]
theorem law_ideal (p : Prog _ (Two (Two V' V) RG) α) : (Core.beside (Core.beside (Core.table μ t) (.random ν)) E).law p =
    μ.bind fun u => (Core.beside (.random ν) E).law (p.via (fixIdeal t u)) := by
  have one (u T s) : (lawWith (Core.beside (Core.beside (Core.table μ t) (.random ν)) E).answer p ((u, T), s)).map Prod.fst =
      (lawWith (Core.beside (.random ν) E).answer (p.via (fixIdeal t u)) (T, s)).map Prod.fst := by
    induction p generalizing T s with
    | ret a => simp only [lawWith, Prog.via, PMF.pure_map]
    | draw p k ih => simp only [lawWith, Prog.via, PMF.map_bind, ih]
    | ask x k ih =>
      let A := (Core.beside (Core.beside (Core.table μ t) (.random ν)) E).answer
      rcases x with (z | z) | x
      · have : A (.inl (.inl z)) ((u, T), s) = .pure (t u z, (u, T), s) :=
          (congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)
        exact (congrArg (PMF.map Prod.fst) ((congrArg (PMF.bind · _) this).trans (PMF.pure_bind ..))).trans (ih _ T s)
      · have : A (.inl (.inr z)) ((u, T), s) = ((Env.random ν).answer z T).map fun r => (r.1, (u, r.2), s) := PMF.map_comp ..
        refine (congrArg (PMF.map Prod.fst) (congrArg (PMF.bind · _) this)).trans ?_
        refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans (PMF.bind_map ..)).symm))
        exact congrArg ((Env.random ν).answer z T).bind (funext fun r : V z × (Env.random ν).σ => ih r.1 r.2 s)
      · refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans (PMF.bind_map ..)).symm))
        exact congrArg (E.answer x s).bind (funext fun r : RG x × E.σ => ih r.1 T r.2)
  refine ext_mean fun φ => ?_
  have two (u T s) := congrArg (mean · φ) (one u T s)
  simp only [Env.law, Core.beside, Core.table, Common.mean_bind, Common.mean_map] at two ⊢
  simp only [two]
theorem ideal_le (p : Prog _ (Two (Two V' V) RG) α) (φ : U → α → Prop) (need : α → List Z) {c : ℝ≥0∞}
    (h : ∀ l : List Z, mean (pair μ (drawOn ν l)) (fun w => mean (E.law (given (tabs t id w) p)) fun y =>
      ind (Fits ν w.2 ∧ φ w.1 y ∧ ∀ z ∈ need y, z ∈ l)) ≤ c) : mean μ (fun u => passes ν E (p.via (fixIdeal t u)) (φ u)) ≤ c := by
  have dr {Q R} (E : Env Q R) (k : U → Prog Q R α) (F : U × α → ℝ≥0∞) :
      mean (E.law (.draw μ fun u => (u, ·) <$> k u)) F = mean μ fun u => mean (E.law (k u)) fun y => F (u, y) := by
    simp only [Env.law, lawWith, lawWith_map, Common.mean_bind, Common.mean_map]; exact mean_comm ..
  simp only [passes, law_map, ← mean_ind_true, Common.mean_map]
  rw [← dr _ _ fun r => ind (φ r.1 r.2)]
  refine beside_le ν E _ _ (fun r => need r.2) fun l => le_trans ?_ (h l)
  simp only [pair, Common.mean_bind, Common.mean_map]
  rw [mean_comm]
  refine mean_mono _ fun g hg => le_of_eq ?_
  have : given g (.draw μ fun u => (u, ·) <$> p.via (fixIdeal t u)) = .draw μ fun u => (u, ·) <$> given (tabs t id (u, g)) p :=
    congrArg (Prog.draw μ) (funext fun u => (given_seq g _ _).trans (by rw [given_fix]; rfl))
  simp only [this, dr, ← ind_and, drawOn_fits ν l g hg, true_and]
theorem player_fix {o : Z → Bool} {p : Prog _ (Two (Two V' V) RG) α} (c : Player a (Sum.elim Qrom.all o) q d h p) (u) :
    Player a o q d h (p.via (fixIdeal t u)) := by
  have := counted_via c (f := fixIdeal t u) (a' := Sum.elim Qrom.all a) (o' := Sum.elim o fun _ => false) (k := 1)
    (fun | .inl (.inl _) => trivial | .inl (.inr z) => ⟨by cases e : o z <;> simp [e], fun _ => trivial⟩ | .inr _ => ⟨le_rfl, fun _ => trivial⟩)
    fun | .inl (.inl _), _ => trivial | .inl (.inr z), _ => ⟨rfl, by cases e : o z <;> simp [e], fun _ => trivial⟩
        | .inr _, e => ⟨e, le_rfl, fun _ => trivial⟩
  rwa [one_mul, one_mul] at this
theorem play_val {P : PublicCoin V α Y} {o n} (ok : P.Ok o n) (p) (g) {y} (hy : y ∈ (E.law (given g (P.play ν p))).support)
    (s : y.isSome) : ∃ x, val g (P.verify x) = true ∧ P.untrue x ∧ y = some (P.view g x) := by
  rw [PublicCoin.play, law_then E g p (f := P.run ν) fun x => noDraw_map _ (traced_plain (ok.plain x) _)] at hy
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have e : (val g (traced (P.verify x) fun z => (ν z).support_nonempty.some)).1 = val g (P.verify x) := by
    rw [← val_map g Prod.fst, traced_fst]
  simp only [PublicCoin.run, val_map, e] at s ⊢
  split_ifs at s ⊢ with h
  · exact ⟨x, h.1, h.2, by rw [ok.sees g _ x h.1 (traced_seen _ _)]⟩
  · cases s
/-- Any law, which fills the unread part of the verifier's table. -/
def filler : (c : Z' ⊕ Z) → PMF (Two V' V c) | .inl z => .pure (t μ.support_nonempty.some z) | .inr z => ν z
theorem cheatsIdeal_eq (P : PublicCoin (Two V' V) α Y) (p) : P.cheatsIdeal μ t ν E p =
    (mean μ fun u => passes ν E ((P.play (filler μ t ν) p).via (fixIdeal t u)) (·.isSome)).toReal := by
  have : (do let x ← p; let ok ← Core.left (P.verify x); pure (ok = true ∧ P.untrue x)) =
      (fun y => y.isSome = true) <$> P.play (RG := RG) (filler μ t ν) p := by
    rw [PublicCoin.play, _root_.map_bind]
    refine bind_congr fun x => ?_
    rw [← traced_fst (P.verify x) fun z => (filler μ t ν z).support_nonempty.some, PublicCoin.run, left_map, left_map, bind_map_left,
      Functor.map_map]
    refine bind_congr fun r => congrArg pure ?_
    by_cases h : r.1 = true ∧ P.untrue x <;> simp [h]
  rw [PublicCoin.cheatsIdeal, cheats, this, Env.Pr, law_ideal, ← mean_ind_true, Common.mean_bind]
  simp only [passes, mean_ind_true, via_map]

theorem runningIdeal : RunningIdeal := by
  intro U Z Z' G K Cm α Y V V' RG _ μ t ν E a P cell lucky _ o amb named names p q d h n r r₀ m ε ε₀ C o' h0 h0' tb ok hard hm hr pl okP f
  have m0 : 0 ≤ max ε ε₀ := le_max_of_le_left h0
  rw [cheatsIdeal_eq]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg _) m0) (ideal_le μ t ν _ _
    (fun y => y.elim [] fun y => (names y).toList.flatMap fun k => (Finset.univ.toList (α := Fib cell k)).map Subtype.val) fun l => ?_)
  obtain ⟨-, -, P₀, cov, l1, l2, hp⟩ := hard _ (drawOn ν l) Z (Option Y) V id (fun _ y => y.elim ∅ named) m fun _ y => by cases y <;> simp [hm]
  choose P₁ s₁ using fun u => (cells_serve (ν := ν) cell (lucky := lucky u) h0 (fun g k e => ((ok u).last g Fin.elim0 k e).1)
    (fun g k => (ok u).rare g Fin.elim0 k) names hr l).choose_spec.opt
  let P₂ : Planting (U × Table V) (Option Y) := ⟨Σ u, (P₁ u).ι, fun w c => ind (c.1 = w.1) * (P₁ c.1).weight w.2 c.2,
    fun w c => (w.1, (P₁ c.1).altered w.2 c.2), fun w c => (P₁ c.1).outputs w.2 c.2⟩
  have sum (u) (F : (Σ u, (P₁ u).ι) → ℝ≥0∞) : ∑' c, ind (c.1 = u) * F c = ∑' i, F ⟨u, i⟩ := by
    rw [ENNReal.tsum_sigma', tsum_eq_single u fun u' e => by simp [ind_neg e]]; simp
  have pr (u g) : pair μ (drawOn ν l) (u, g) = μ u * drawOn ν l g := by
    rw [← mean_ind_eq, ← mean_ind_eq, ← mean_ind_eq]
    simp only [pair, Common.mean_bind, Common.mean_map, Prod.mk.injEq, ind_and, Common.mean_mul, mean_mul_const]
  have cov₂ : P₂.Covers (pair μ (drawOn ν l)) fun w y => ∃ v, y = some v ∧ ∃ k ∈ names v, lucky w.1 w.2 k ∧ ∀ z, cell z = k → z ∈ l := by
    rintro ⟨u, g⟩ y e
    rw [pr, ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine le_trans ?_ (ENNReal.le_tsum u)
    refine (mul_le_mul_right ((s₁ u).1 g y e) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun g' => ?_
    simp only [P₂, pr, mul_assoc, ENNReal.tsum_mul_left, sum u fun c => (P₁ c.1).weight g' c.2 * _, Prod.mk.injEq, true_and]
  obtain ⟨cj, j⟩ := joins _ _ _ _ (pair μ (drawOn ν l)) (tabs t id) P₀ P₂ _ _
  refine le_trans (mean_mono _ fun w _ => mean_mono _ fun y hy => ind_mono ?_) ((plant_mean (cj cov cov₂) (o := o') (ε := max ε ε₀)
    (ε' := r₀ * m * ε₀ + r * ε) (fun w z => ?_) ?_ m0 (by positivity) tb (PublicCoin.play_player _ okP pl)).trans
      (ENNReal.ofReal_le_ofReal ?_))
  · rintro ⟨fit, s, inside⟩
    obtain ⟨x, a1, a2, rfl⟩ := play_val _ okP p _ hy s
    refine (f w.1 w.2 x fit a1 a2).imp id fun ⟨k, hk, lk⟩ => ⟨_, rfl, k, hk, lk, fun z e => inside z ?_⟩
    exact List.mem_flatMap.2 ⟨k, Finset.mem_toList.2 hk, List.mem_map.2 ⟨⟨z, e⟩, by simp, rfl⟩⟩
  · rw [(j w).1]
    cases z with
    | inl z =>
      have : P₂.load (tabs t id) w (.inl z) = 0 := by simp [Planting.load, P₂, tabs]
      simpa [this, o'] using (l1 w z).trans (ENNReal.ofReal_le_ofReal (le_max_right ε ε₀))
    | inr z =>
      have : P₂.load (tabs t id) w (.inr z) = (P₁ w.1).load id w.2 z := by
        simp only [Planting.load, P₂, mul_assoc, tabs]; exact sum w.1 fun c => (P₁ c.1).weight w.2 c.2 * _
      rw [l2, zero_add, this]
      cases e : o (cell z)
      · exact ((s₁ w.1).2.1 _ z (by simp [e])).le.trans zero_le
      · simpa [o', e] using ((s₁ w.1).2.2.1 _ z).trans (ENNReal.ofReal_le_ofReal (le_max_left ε ε₀))
  · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans (mean_mono _ fun w _ => iSup_le fun y => ?_) ((mean_add_const _ _ _).le.trans (add_le_add_left hp _))
    rw [(j w).2.1]
    refine add_le_add (le_iSup _ y) (le_trans (le_of_eq ?_) ((s₁ w.1).2.2.2 w.2 y))
    simp only [Planting.heap, P₂, mul_assoc]; exact sum w.1 fun c => (P₁ c.1).weight w.2 c.2 * _
  · refine (root_le_work (n := r + r₀ * m) m0 ?_ ..).trans_eq (by push_cast; rw [add_assoc (h + n : ℝ)])
    rw [add_mul, add_comm]
    gcongr <;> simp

theorem chainedIdeal_of (dig : Digests) (sh : DigestsShared) : ChainedIdeal := by
  intro U Z Z' G K Cm α Y V V' RG _ μ t ν E a P J D _ _ C _ o o₁ k amb named script p q d h n r₀ m ε ε₀ M o' h0 h0' hM card tb ok fin
    apart near hard hm pl okP f
  have w0 := mul_nonneg (work_nonneg q d (h + n + r₀ * m)) h0'
  let b := (if ∀ u, (C u).Apart then chainBound else sharedBound) (Core.work q d (h + n + 1)) ε M J
  have b0 : 0 ≤ b := by
    have := work_nonneg q d (h + n + 1)
    simp only [b]; split_ifs <;> [unfold chainBound; unfold sharedBound] <;> positivity
  have pl' := PublicCoin.play_player (filler μ t ν) okP pl
  obtain ⟨x₀, -⟩ := ((Core.beside (Core.beside (Core.table μ t) (.random ν)) E).law p).support_nonempty
  let y₀ := P.view (fun z => (filler μ t ν z).support_nonempty.some) x₀
  let g₀ : Table V := fun z => (ν z).support_nonempty.some
  let l := fin.toFinset.toList
  have hl (z) : z ∈ l ↔ k z := by simp [l]
  rw [cheatsIdeal_eq]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg w0 b0) ?_
  rw [ENNReal.ofReal_add w0 b0]
  refine (mean_mono _ fun u _ => passes_split _ _ fun y : Option Y => ∃ c ∈ y.elim ∅ named, amb u c).trans ((mean_add ..).le.trans (add_le_add ?_ ?_))
  · refine ideal_le μ t ν _ _ (fun _ => []) fun l => ?_
    obtain ⟨-, -, P₀, cov, l1, l2, hp⟩ := hard _ (drawOn ν l) Z (Option Y) V id (fun _ y => y.elim ∅ named) m fun _ y => by cases y <;> simp [hm]
    refine le_trans (mean_mono _ fun w _ => mean_mono _ fun y _ => ind_mono fun k => k.2.1.2) ((plant_mean cov (o := o') (fun w z => ?_) hp h0'
      (by positivity) tb pl').trans (ENNReal.ofReal_le_ofReal ((root_le_work h0' le_rfl ..).trans_eq (by push_cast; rfl))))
    cases z with
    | inl z => simpa [o'] using l1 w z
    | inr z => exact (l2 w z).le.trans zero_le
  · refine mean_le _ fun u _ => ?_
    let p' := (P.play (filler μ t ν) p).via (fixIdeal t u) >>= fun y => Core.left (R' := RG) ((y, ·) <$> readAll l g₀)
    let test (y : Option Y) := y.isSome ∧ ¬ ∃ c ∈ y.elim ∅ named, amb u c
    have e : passes ν E ((P.play (filler μ t ν) p).via (fixIdeal t u)) test = passes ν E p' (test ·.1) := by
      simp only [passes, p', left_map]; rw [law_drop _ _ _ test]
    have key (ap : Prop) (bd) (H : OnChains ap (fun a o p => Player a o q d (h + n) p) bd) (hap : ap → (C u).Apart) :=
      H Z G K _ V RG J D (C u) ν E a o p' (test ·.1) (fun y => script u y.2 (y.1.getD y₀)) ∅ (fun _ => False) ε M 0 h0 hM le_rfl (by simp)
        card (ok u).1 hap tb ((ok u).2 ▸ Counted.bind (n := 0) (player_fix t pl' u) fun y =>
          calls_left (lawCalls_map _ (readAll_calls (fun z hz => apart z ((hl z).1 hz)) g₀))) fun g hg y hy k => by
        rw [law_then E g _ fun y => noDraw_map _ (readAll_plain l g₀), given_fix] at hy
        obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        simp only [val_map] at k ⊢
        obtain ⟨x, a1, a2, rfl⟩ := play_val _ okP p _ hy' k.1
        rw [Option.getD_some, near u g _ _ fun z hz => readAll_val g g₀ ((hl z).2 hz)]
        exact .inr ((f u g x hg a1 a2).resolve_left k.2)
    simp only [add_zero] at key
    refine e.trans_le ?_
    simp only [b]
    split_ifs with ap
    · simpa using key _ _ (dig q d (h + n)) fun _ => ap u
    · simpa using key _ _ (sh q d (h + n)) False.elim
end Vrf.Vole
