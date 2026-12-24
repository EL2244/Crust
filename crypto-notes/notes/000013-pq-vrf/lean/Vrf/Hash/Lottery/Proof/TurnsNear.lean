import Vrf.Hash.Lottery.Proof.TurnsQuantum
/-! The quantum bound on labels that are placed in turn. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias Vrf.Database Function
open scoped ENNReal
variable {X Y K B ι Show Key In Lab : Type} [Fintype Y] [Nonempty Y] [Fintype Lab] {S : Paths X Y Key In} [IsEmpty S.Dg]
  {β : History K B → K → PMF B} {place : History K B → Lab → Option (Key × In)} {epoch : Lab → ℕ} {age : Key × In → ℕ}
  {W : List (Lab × Y) → Prop} {γ μ : ℝ} {a n J : ℕ}
def stepsIn (spot : History K B → X → Option ι) : (c : X ⊕ K) → Over K B X Y →
    Prog (Call X K) (Call.Reply Y (B × (ι → Y))) (Two (fun _ => Y) (fun _ => B) c × Over K B X Y)
  | .inl x, s => (·, s) <$> (readOver s).asks _ K x
  | .inr k, s => (fun r => (r.1, onward spot s k r)) <$> call (R := Call.Reply Y _) (.step k)
theorem turns_quantum (ok : S.Ok γ) (t : Timed β place epoch age a μ) (hμ : 0 ≤ μ) (few : ∀ h l u, u ∈ place h l → epoch l < J)
    {V : History K B → Show → Program X Y (List (Lab × Y))} (hV : ∀ h σ, S.Checks n (place h) (V h σ))
    (A : Attacker Unit (X ⊕ K) (Two (fun _ => Y) fun _ => B) Show) {q d k : ℕ} (hA : A.Caps Sum.isLeft 1 q d k) :
    Bias.Within ((q + k : ℕ) + n + a) (1 / Fintype.card Y + γ) (J * μ) true
      (inTurn β (fun h σ => Holds W <$> V h σ) (A.shadow ())) (pr (unif (Lab → Y)) (Meets W)) := by
  have := ok.finite.2.1
  let : Fintype S.Dg := .ofIsEmpty; let := Fintype.ofFinite S.Sec
  choose V' same plain backs using hV
  have caps := (framed_holds _ _ _ _ A Sum.isLeft 1 q d k).2 hA
  let spot h := S.spot (newest place epoch h)
  let pts h : List X := (Finset.univ : Finset (Name S Lab)).toList.filterMap fun u =>
    (newest place epoch h u.1).map fun a => S.keyed (a, u.2)
  have hp f x : x ∈ pts f ↔ (spot f x).isSome := by
    simp only [pts, spot, Paths.spot, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and, Option.map_eq_some_iff,
      Option.isSome_dite, Option.mem_def, eq_comm (a := x)]
  have hs f : Names (spot f) := fun x x' i h h' => by
    obtain ⟨a, u, rfl⟩ := Paths.spot_some h
    obtain ⟨a', u', rfl⟩ := Paths.spot_some h'
    cases u.symm.trans u'; rfl
  have hJ c h x (l : J ≤ h.length) : spot (c :: h) x = none := Option.eq_none_iff_forall_ne_some.2 fun w e => by
    obtain ⟨u, hu, -⟩ := Paths.spot_some e
    have := few _ _ _ (newest_some hu).2; have := (newest_some hu).1
    rw [List.length_cons] at this; omega
  let fin (σ : Show) (h : History K B) : Program X Y Bool := (decide <| Holds W ·) <$> V' h σ
  have pl σ h : Law.Plain (fun _ => true) (fin σ h) n :=
    (plain h σ).bind (b := 0) (f := fun L => .ret (decide <| Holds W L)) fun _ => trivial
  have rp := reprogramManyRule _ _ A.framed _ 1 q d k caps 1 n J μ hμ
  have eta : A.framed.shadow () = framed fun _ : Unit => A.shadow () := framed_shadow ..
  rw [eta] at rp
  have fit₀ : (around (resetsIn β J pts) [] fun σ h => (fin σ h).via (askit B)).Fits _ (· matches .ask _) (· matches .ask _)
      (framed fun _ => A.shadow ()) 1 n := around_fits (o := Sum.isLeft) _ _ _
    (fun | .inl x, s, _ => ⟨askit B x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩)
    (fun | .inl x, _, h => absurd rfl h
         | .inr k, h, _ => by
            show Law.Calls _ (if _ then _ else _) 0; split
            exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial])
    (fun σ s => calls_askit (pl σ s) _) _
  have near := (rp X B Y _ fit₀ (by
    rw [around_run]
    refine sets_in β (A.shadow ()) fin (fun h k z => ?_) []
    by_cases i : ∃ u, z = S.keyed u
    · obtain ⟨u, rfl⟩ := i
      refine le_trans (mean_ind_mono _ fun b _ i => ?_) ((pr_le_iff hμ).1 (t.hid h k u.1))
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hp ..).1 i)
      obtain ⟨a, ha, e⟩ := Paths.spot_some hw
      cases S.keyed.injective e; exact ⟨_, Nat.succ_injective (newest_some ha).1, (newest_some ha).2⟩
    · refine (mean_le _ fun b _ => (ind_neg fun c => ?_).le).trans zero_le
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hp ..).1 c)
      obtain ⟨a, -, e⟩ := Paths.spot_some hw
      exact i ⟨_, e⟩)).1
  rw [around_run, ReprogramMany.chance, ReprogramMany.chance, false_in, true_in β _ fin hs hp hJ, ← pr_true, ← pr_true] at near
  let Γ := gameIn β S place epoch
  let last σ (s : Over K B X Y) : Prog (Call X K) (Call.Reply Y (B × (Name S Lab → Y))) Bool :=
    (fun _ => true) <$> (fin σ s.1).via ((readOver s).looks _ K)
  have fit := around_fits (o := Sum.isLeft) (a := (· matches .ask _)) (c := fun c => !c matches .step _)
    (stepsIn spot) ([], fun _ => none) last
    (fun | .inl x, s, _ => ⟨_, plain_asks x, rfl⟩)
    (fun | .inl x, _, h => absurd rfl h
         | .inr k, _, _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun y s => Law.calls_map.2 (calls_looks (pl y s.1) _)) (A.shadow ())
  have db := (blendIn (W := W) (N := q + k + n) ok t).quantum (fun _ _ => id) A.framed caps le_rfl
    (fun _ => around (stepsIn spot) ([], fun _ => none) last)
    (fun _ => by rw [eta]; exact fit) (pr_pos ..)
  rw [eta] at db
  have le : pr (random (idealRun β spot (A.shadow ()) fin ([], fun _ => none))) (· = true) ≤ _ := le_trans (pr_le_of (random_le fun g => by
    have sm x s D : (stepsIn spot x s).serve (answer Γ) (s, D) = (fun r => (r, r.2, D)) <$> idealIn β spot x s := by
      cases x
      · simp [stepsIn, idealIn, serve_asks]
      · rfl
    rw [around_run, fixed_seq, fixed_seq, show fixed g (sample (gameIn β S place epoch).start) = .pure _ from PMF.bind_pure _,
      PMF.pure_bind]
    simp only [last, Common.serve_map, serve_seq, fixed_map, fixed_seq, Common.mean_map, Common.mean_bind]
    rw [show Prog.serve (answer (gameIn β S place epoch)) _ _ = _ from serve_same sm .., fixed_map, Common.mean_map]
    refine mean_mono _ fun r _ => ?_
    obtain ⟨w, hw⟩ := run_some ((readOver r.2).hash g) (pl r.1 r.2.1)
    obtain ⟨D, -, c, b⟩ := recorded Γ hw r.2 ∅
    erw [c]; rw [fixed_direct, fixed_run hw, Common.mean_pure, Common.mean_pure]
    refine ind_mono fun e G => (Classical.em _).symm.imp_right fun cov => .inr ?_
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ((run_map ..).symm.trans hw)
    obtain ⟨l, hl, i⟩ := of_decide_eq_true e
    refine ⟨l, hl, fun z hz => .inr ?_⟩
    obtain ⟨u, hu, s, U, -, e, o, c⟩ := backs _ _ _ v.1 v.2 hv z (i hz)
    refine ⟨u, hu, s, ⟨_, U, o, fun x hx p => ?_, fun d => isEmptyElim d⟩, ?_⟩
    · have : readOver r.2 x = .inr (x, id) := by rw [readOver, show r.2.2 x = none from cov.1 x p]; rfl
      simpa [Reading.hash, this] using b x (c x hx p) _ this
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (cov.2 _ u hu (.inr s))
      replace hy : r.2.2 (S.keyed (u, .inr s)) = some y := hy
      refine hy.trans ?_
      rw [← e]; simp [Reading.hash, readOver, hy])) db
  have real : inTurn β (fun h σ => Holds W <$> V h σ) (A.shadow ()) =
      pr (random ((A.shadow ()).serve (turns β) [] >>= fun r => fin r.1 r.2)) (· = true) := by
    refine le_antisymm (pr_le_of (random_le fun g => le_of_eq ?_)) (pr_le_of (random_le fun g => le_of_eq (Eq.symm ?_))) <;>
    · simp only [fixed_seq, Common.mean_bind]
      exact mean_congr _ fun r _ => by simp [fin, fixed_map, same]
  simp only [Bias.Within, if_true, real]
  unfold Near at near
  have hc : 0 ≤ 1 / (Fintype.card Y : ℝ) + γ := add_nonneg (by positivity) ok.rare.1
  generalize 1 / (Fintype.card Y : ℝ) + γ = c at *
  have p0 := pr_pos (random (idealRun β spot (A.shadow ()) fin ([], fun _ => none))) (· = true)
  push_cast at near le ⊢
  rw [show (1 * 1 * q + (n + 1 * k) : ℝ) * J * μ = (q + k + n) * (J * μ) by ring] at near
  change √(pr (random _) _) ≤ √(pr (random _) _ + _) + _ at near
  generalize pr (random (idealRun β spot (A.shadow ()) fin ([], fun _ => none))) (· = true) = P at *
  have n0 : (0 : ℝ) ≤ q + k + n := by positivity
  have m0 : (0 : ℝ) ≤ J * μ := by positivity
  generalize (q + k + n : ℝ) = M at *
  generalize (J * μ : ℝ) = m at *
  have h1 : √(P + M * m) ≤ √P + √(M * m) := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt p0, Real.sq_sqrt (by positivity)]; nlinarith [Real.sqrt_nonneg P, Real.sqrt_nonneg (M * m)]⟩
  have h2 : √(M * m) ≤ √((M + a) * m) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [a.cast_nonneg (α := ℝ)]) m0)
  have h3 := Real.sqrt_le_iff.2 ⟨by positivity, le⟩
  have h4 : M * (2 * √((M + a) * c)) ≤ √(10 * (M + a) ^ 3 * c) := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have : M ^ 2 ≤ (M + a) ^ 2 := by gcongr; linarith [a.cast_nonneg (α := ℝ)]
    have : 0 ≤ (M + a) * c := by positivity
    nlinarith [sq_nonneg (M + a)])
  linarith
end Vrf.Hash.Lottery
