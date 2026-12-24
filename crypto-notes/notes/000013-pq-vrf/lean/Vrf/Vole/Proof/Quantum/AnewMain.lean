import Vrf.Vole.Proof.Quantum.AnewLaw
import Vrf.Vole.Proof.Quantum.Digest
import Vrf.Math.Late.Close
/-! # With a new salt for each request, the real prover and the simulator are close -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open Quantum.Textbook (Close)
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
theorem grading_close {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) : Grading fun i a b => Close |a| |b| (i * x) (i * e) :=
  ⟨fun a => by simpa using close_of_gap (a := |a|) (b := |a|) (e := 0) (by simp), fun _ _ _ => close_symm, fun i j a b c h h' => by
    push_cast
    rw [add_mul, add_mul]
    exact close_trans h h' (abs_nonneg _) (abs_nonneg _) (by positivity) (by positivity) (by positivity) (by positivity)⟩
namespace Kit
variable (κ : Kit R X ζ) (wit : Wit0 R) (r : X.Sent)
def spun (f : Tab X R → R.St → X.Salt → Note R X → PMF κ.Out') (g : Tab X R) (s : R.St) (σ : X.Salt) : PMF κ.Out' :=
  (wit s).elim (.pure ⟨none, none, fun _ => none, False⟩) fun y => (f g s σ (r, y)).map fun o => { o with writes := (saltOv s r σ).or o.writes }
theorem anewing_eq (f) : κ.anewing wit r f = fun g s => (unif X.Salt).bind (κ.spun wit r f g s) := by
  funext g s
  unfold anewing spun
  cases wit s
  exacts [(PMF.bind_const ..).symm, rfl]
variable [Fintype (Pt R X)]
/-- A request draws its salt, its coins and all points under the salt. -/
def salting (s : R.St) : PMF (Option (X.Salt × Note R X × κ.Coin) × Ov X R) := (unif X.Salt).bind fun σ =>
  (wit s).elim ((pi Pt.law).map fun B => (none, Late.cover (Pt.ownedBy σ) B fun _ => none)) fun y => (unif κ.Coin).bind fun k => (pi Pt.law).map fun B =>
    (some (σ, (r, y), k), ((saltOv s r σ).or (coinsOv s σ y.1 (κ.e.symm k.1, k.2))).or (Late.cover (Pt.ownedBy σ) B fun _ => none))
def tail (f : R.St → X.Salt → Note R X × κ.Coin → Kern (Pt.Ans (R := R) (X := X)) (Proof κ.O)) (g : Tab X R) (s : R.St) : PMF κ.Out' :=
  (unif X.Salt).bind fun σ => (wit s).elim ((pi Pt.law).map fun B => ⟨none, none, Late.cover (Pt.ownedBy σ) B fun _ => none, False⟩) fun y =>
    (unif κ.Coin).bind fun k => (onNew Pt.law (Pt.ownedBy σ) (f s σ ((r, y), k)) g).map fun x =>
      ⟨x.1, some σ, (saltOv s r σ).or ((coinsOv s σ y.1 (κ.e.symm k.1, k.2)).or x.2), False⟩
variable {κ wit r} (dg : κ.Digests) {ε : ℝ} (ok : κ.H.Ok ε)
omit [Fintype (Pt R X)] in
theorem cover_salt {s σ} (B) (T : Ov X R) : Late.cover (Pt.ownedBy σ) B ((saltOv s r σ).or T) = (saltOv s r σ).or (Late.cover (Pt.ownedBy σ) B T) :=
  funext fun _ => Option.or_assoc
omit [Fintype (Pt R X)] in
theorem side_none {s σ σ' w k} {z : Pt R X} (h : κ.Mine σ' z ∨ z.isLast ∨ z.isDigest) : ((saltOv s r σ).or (coinsOv s σ w k)) z = none := by
  have (m : κ.J σ' z) := κ.chain.sub _ _ m
  cases z with
  | salt => rcases h with (h | h | h) | h | h <;> first | exact h.elim | exact (this h).elim
  | coins => rcases h with (h | h | h) | h | h <;> first | exact h.elim | exact (this h).elim
  | _ => rfl
include dg
omit [Fintype (Pt R X)] in
theorem mine_owner {σ} {z : Pt R X} (h : κ.Mine σ z) : z.owner = some σ ∨ z.owner = none := by
  rw [Mine, dg.mine] at h
  rcases h with h | h | h <;> cases z <;> first | exact .inr rfl | exact .inl (congrArg some h) | exact h.elim
include ok
theorem led_tail {n} (m : n ≤ ζ.top R + 1) (b μ) : led (fun _ => κ.salting wit r) (κ.coreC n b μ) = κ.tail wit r (κ.coreC n b μ) := by
  funext g s
  refine ext_mean fun φ => ?_
  simp only [led, salting, tail, mean_bind]
  refine congrArg _ (funext fun σ => ?_)
  cases wit s with
  | none => simp only [Option.elim_none, mean_map, mean_pure]
  | some y =>
    simp only [Option.elim_some, onNew, coreC, mean_bind, mean_map]
    refine congrArg _ (funext fun k => congrArg _ (funext fun B => congrArg _ (funext fun hs => ?_)))
    rw [coreAt_congr dg ok m (g' := patch (Pt.ownedBy σ) B g) fun z a _ => by
      rw [fill_or, fill_none (side_none (a.imp_right .inl))]
      by_cases c : z.ownedBy σ <;> simp [Late.fill, Late.cover, patch, c]]
    refine mean_congr _ fun x hx => congrArg (fun w => φ ⟨_, _, w, _⟩) (funext fun z => ?_)
    rw [← Ov.or_assoc]
    by_cases c : x.2 z = none
    · simp only [Over.or, Ov.or, Late.cover, c, Option.none_or]
    · have := side_none (κ := κ) (r := r) (s := s) (σ := σ) (σ' := σ) (w := y.1) (k := (κ.e.symm k.1, k.2)) (.inr (coreAt_own dg ok m hx c).1.symm)
      simp only [Over.or, Ov.or, Late.cover, Option.none_or] at this ⊢
      rw [this]; rfl
theorem tail_first (b) : κ.tail wit r (κ.coreC 1 b (draws X 1)) = κ.tail wit r (κ.coreC 0 b (draws X 0)) := by
  have this (s σ x k g) : onNew Pt.law (Pt.ownedBy σ) (κ.coreC 1 b (draws X 1) s σ (x, k)) g = onNew Pt.law (Pt.ownedBy σ) (κ.coreC 0 b (draws X 0) s σ (x, k)) g :=
    step_digest dg ok fun _ _ _ => rfl
  funext g s
  simp only [tail, this]
omit dg in
theorem real_tail : (fun g s => (unif X.Salt).bind (renewed Pt.law Pt.owner (κ.spun wit r κ.realAt) g s)) =
    κ.tail wit r (κ.coreC 0 false (draws X 0)) := by
  funext g s
  refine congrArg _ (funext fun σ => ext_mean fun φ => ?_)
  simp only [renewed, spun, mean_bind, mean_map]
  cases wit s with
  | none => simp only [Option.elim_none, mean_map, mean_pure]; rfl
  | some y =>
    simp only [Option.elim_some, onNew, coreC, coreAt, draws, realAt, mean_bind, mean_map, mean_pure]
    rw [← law_coins s σ y.1, mean_comm, ← mean_unif_congr (κ.e.prodCongr (.refl _))]
    refine congrArg _ (funext fun k => congrArg _ (funext fun B => (mean_const (unif (Plan X)) _).symm.trans (congrArg _ (funext fun P => ?_))))
    have i (z : Pt R X) (c : coinsOv s σ y.1 k z ≠ none) : z.ownedBy σ := by rw [coinsOv_ne c]; rfl
    change φ ⟨κ.reply (patch (Pt.ownedBy σ) _ g) s σ (r, y) (Prod.map κ.e id (patch (Pt.ownedBy σ) _ g (coinsAt s σ y.1))), _,
      Late.cover (Pt.ownedBy σ) _ ((saltOv s r σ).or fun _ => none), _⟩ = φ ⟨κ.reply (patch (Pt.ownedBy σ) B g) s σ (r, y) (Prod.map κ.e id k), _,
      (saltOv s r σ).or ((coinsOv s σ y.1 (κ.e.symm (κ.e k.1), k.2)).or (Late.cover (Pt.ownedBy σ) B fun _ => none)), _⟩
    have n {z : Pt R X} (a : κ.Mine σ z ∨ z.isLast) (T : Tab X R) : Late.fill (coinsOv s σ y.1 k) T z = T z := fill_none
      (Option.or_eq_none_iff.1 (side_none (r := r) (a.imp_right .inl))).2
    rw [← fill_patch i, cover_salt, ← cover_fill i, Equiv.symm_apply_apply, show Late.fill (coinsOv s σ y.1 k) (patch (Pt.ownedBy σ) B g)
      (coinsAt s σ y.1) = k by simp [Late.fill, coinsOv, coinsAt], reply,
      rest_congr ok (g' := patch (Pt.ownedBy σ) B g) (fun z a => n (.inl a) _) fun _ => ⟨n (.inr (by trivial)) _, n (.inr (by trivial)) _⟩]
    rfl
omit dg in
theorem sim_tail (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (wh : κ.Whole) (hv : Valid wit) (g s) (ψ : κ.Out' → ℝ≥0∞) :
    mean ((unif X.Salt).bind (renewed Pt.law Pt.owner (κ.spun wit r κ.simAt) g s)) (fun o => ψ o * ind (¬ o.flag)) ≤
      mean (κ.tail wit r (κ.coreC 0 true (draws X 0)) g s) ψ := by
  simp only [tail, renewed, spun, mean_bind, mean_map]
  refine mean_mono _ fun σ _ => ?_
  cases e : wit s with
  | none => simp only [Option.elim_none, mean_map, mean_pure, not_false_eq_true, ind_true, mul_one]; rfl
  | some y =>
    simp only [Option.elim_some, onNew, coreC, coreAt, draws, simAt, keepLaw_eq, mean_bind, mean_map, mean_pure]
    simp only [mean_comm (pi Pt.law) (unif (Plan X)), mean_comm (unif κ.Coin) (unif (Plan X))]
    refine mean_mono _ fun P _ => ?_
    rcases f : κ.found P with _ | ⟨i, c⟩
    · simp [outOf]
    · have w (T k) : κ.writesAt 0 true T s σ (r, y) k (fun _ => Classical.arbitrary _) P = planOv (κ.lastOf T s σ (r, y) k) P :=
        funext fun _ => Option.or_none
      simp only [Option.elim_some, mean_bind, mean_map, outOf, reduceCtorEq, not_false_eq_true, ind_true, mul_one, w]
      refine le_of_eq (Eq.trans ?_ (sim_law ok hS hR wh (r := (r, y)) (hv s y e).1 (hv s y e).2 g σ f fun a T => ψ ⟨a, some σ, (saltOv s r σ).or T, False⟩))
      simp only [← cover_salt]
      rfl
omit dg ok in
theorem sim_flag (g s) : mean ((unif X.Salt).bind (renewed Pt.law Pt.owner (κ.spun wit r κ.simAt) g s)) (fun o => ind o.flag) ≤
    .ofReal κ.F.stuck := by
  simp only [renewed, spun, mean_bind, mean_map]
  refine mean_le _ fun σ _ => mean_le _ fun B _ => ?_
  cases wit s with
  | none => simp
  | some y =>
    rw [← stuck_eq, mean_drawn]
    simp only [Option.elim_some, simAt, keepLaw_eq, mean_bind, mean_map]
    refine mean_mono _ fun P _ => ?_
    cases κ.found P <;> simp [outOf, mean_map]
omit dg ok [Fintype (Pt R X)] in
theorem spun_own {f} (h : ∀ g s σ x, ∀ o ∈ (f g s σ x).support, ∀ z, o.writes z ≠ none → z.owner = some σ ∨ z.owner = none) (g s σ) :
    ∀ o ∈ (κ.spun wit r f g s σ).support, ∀ z σ', z.owner = some σ' → σ' ≠ σ → o.writes z = none := fun o ho z σ' e ne => by
  unfold spun at ho
  cases c : wit s <;> rw [c] at ho
  · rw [(PMF.mem_support_pure_iff ..).1 ho]
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    refine Option.or_eq_none_iff.2 ⟨by_contra fun n => by have := saltOv_ne n; (cases z <;> first | exact this | cases e), by_contra fun n => ?_⟩
    rcases h _ _ _ _ x hx z n with a | a <;> rw [e] at a
    exacts [ne (Option.some.inj a), nomatch a]
variable {side : Table RG} {p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop} {j q d h n : ℕ} (hp : Vole.Plays j q d h n p)
include hp
theorem anew_close (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (wh : κ.Whole) (hv : Valid wit) {M : ℝ} (h0 : 0 < M) (h1 : M ≤ card X.Salt)
    (h2 : M ≤ card X.D) : let J : ℝ := 4 * R.more + 12
    Close (won (play side True (pi Pt.law) (κ.anewing wit r κ.realAt) p)) (won (play side True (pi Pt.law) (κ.anewing wit r κ.simAt) p))
      (J * (2 * √(j * q * d * (n / M)))) (J * (h * (n / M) + n ^ 2 / 2 / M) + n * κ.F.stuck) := by
  set x := 2 * √(j * q * d * (n / M))
  set e := h * (n / M) + n ^ 2 / 2 / M
  have x0 : 0 ≤ x := by positivity
  have e0 : 0 ≤ e := by positivity
  have s0 : 0 ≤ κ.F.stuck := ENNReal.toReal_nonneg
  have w0 {μ : PMF (Prop × Book (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt)} : 0 ≤ won μ := ENNReal.toReal_nonneg
  have use (D : Type) [Fintype D] [Nonempty D] (l : M ≤ card D) (pre : Pt R X → Option D) (f : Tab X R → R.St → D → PMF κ.Out') (a b) :=
    close_mono (prefixes_close Pt.law side True pre f (plays hp).1 (plays hp).2 a b) (x' := x) (e' := e) (by simp only [x]; gcongr) (by simp only [e]; gcongr)
  have a := use _ h1 Pt.owner (κ.spun wit r κ.realAt) (fun g g' s σ c => ?_) (spun_own fun g s σ y o ho z n => ?_)
  have b := use _ h1 Pt.owner (κ.spun wit r κ.simAt) (fun g g' s σ c => ?_) (spun_own fun g s σ y o ho z n => ?_)
  have c := middle dg ok (π := fun _ => κ.salting wit r) (game := fun f => won (play side True (pi Pt.law) f p)) (fun _ _ _ => rfl)
    (fun _ s y hy z hz => ?_) (grading_close (x := x + x) (e := e + e) (by positivity) (by positivity)) fun pre f f' u v same => by
      have a := use _ h2 pre f (fun g g' s y c => (u g g' s y c).1) fun g s y r hr => v g s y r (.inl hr)
      have b := use _ h2 pre f' (fun g g' s y c => (u g g' s y c).2) fun g s y r hr => v g s y r (.inr hr)
      rw [same] at a
      simpa only [abs_of_nonneg w0, Nat.cast_one, one_mul] using close_trans a (close_symm b) w0 w0 x0 x0 e0 e0
  · have f := close_of_gap (flagged side True (pi Pt.law) _ _ s0 (plays hp).2 sim_flag (sim_tail (r := r) ok hS hR wh hv))
    simp only [abs_of_nonneg w0, led_tail dg ok (show 1 ≤ ζ.top R + 1 by omega), tail_first dg ok] at c
    rw [real_tail ok, ← anewing_eq] at a
    rw [← anewing_eq] at b
    refine close_mono (close_trans (close_trans (close_trans a c w0 w0 x0 (by positivity) e0 (by positivity)) f w0 w0 (by positivity) le_rfl
      (by positivity) (by positivity)) (close_symm b) w0 w0 (by positivity) x0 (by positivity) e0) (le_of_eq ?_) (le_of_eq ?_) <;>
      push_cast <;> ring
  · obtain ⟨σ, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    have (B : Tab X R) : Late.cover (Pt.ownedBy σ) B (fun _ => none) z = none := if_neg (by cases z <;> first | exact (hz rfl).elim | nofun)
    cases c : wit s <;> rw [c] at hy
    · obtain ⟨B, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact this B
    · obtain ⟨k, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨B, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact Option.or_eq_none_iff.2 ⟨by cases z <;> first | exact (hz rfl).elim | rfl, this B⟩
  · simp only [spun, simAt, keepLaw, mk_congr ok fun z m => c z (mine_owner dg m)]
  · obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rcases m with _ | m
    · exact (n rfl).elim
    obtain ⟨_, _, _, _, _, _, -, -, em⟩ := mem_keepLaw hm
    obtain rfl : m.σ = σ := by rw [em]; rfl
    by_cases a : planOv (κ.d m.v.h) m.plan z = none
    · cases b : κ.tells.guess m z with
      | none => simp [outOf, writes, Ov.or, a, told, b] at n
      | some δ =>
        refine .inl ?_
        cases z with
        | label σ t k l => exact congrArg some (Option.ite_none_right_eq_some.1 b).1.1
        | _ => rcases wh.own m _ δ b with a | ⟨_, _, a⟩ <;> first | exact tree_owner (.inl a) | (cases a; rfl) | cases a
    · obtain ⟨i, rfl | rfl⟩ := planOv_ne a <;> exact .inr rfl
  · simp only [spun, realAt, c (.coins _ σ _) (.inl rfl), given_congr ok fun z m => c z (m.elim (mine_owner dg) fun m => .inr (by
      cases z <;> first | rfl | exact m.elim))]
  · rw [(PMF.mem_support_pure_iff ..).1 ho] at n; exact (n rfl).elim
end Kit
theorem anewStep : AnewStep := by
  intro S R X _ ζ fine T t sa co H path A ε M r G RG side wit p j q d h n κ ok hS hR wh hv h0 h1 h2 hp J
  refine close_mono (Kit.anew_close (κ := κ) (digestKitAt_digests ..) ok hp hS hR wh hv h0 h1 h2) ?_ ?_
  · rw [mul_div_assoc, mul_comm 2 J, mul_assoc J]; simp only [J]; gcongr; norm_num
  · rw [mul_div_assoc]; simp only [J]; gcongr; norm_num
end Vrf.Vole
