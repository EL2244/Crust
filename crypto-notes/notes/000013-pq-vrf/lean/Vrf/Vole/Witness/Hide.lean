import Vrf.Vole.Witness.Complete
import Vrf.Vole.Proof.ExplainOne
import Vrf.Vole.Proof.ExplainParts
import Vrf.Vole.Proof.Hide.CountBase
import Vrf.Math.Ideal.Proof.Beside
/-! # Hiding: an instance, and what breaks it -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Gadget Shape Fintype Finset
open scoped ENNReal

/-! ## The premises hold together at nine trees and 112 bits -/
def lean : LeanForm :=
  { G, Tail := Fin 8, Pad := Empty, Com := Bits (Fin 136), dm := 8, ln := 4, z := sizes (2 ^ 48 / 9), co := .derived (), t := 1,
    Head := Fin 128, R := rel, sa := .hashed }
theorem served : (Outer.leak (S := lean.S) lean.R).hiding.rel ((), (), fun _ _ => ()) 1 :=
  ⟨holds, fun y hy _ e => by cases (PMF.mem_support_pure_iff _ _).1 hy; exact one_ne_zero (congrFun e (0 : Fin 128))⟩
theorem hides_9_112 (h : LeanHides) : (lean.system (Outer.leak (S := lean.S) lean.R).hiding).Hides Pt.law fun q n =>
    n / 2 ^ 1044 + 4 * (q + 2 * n * nv lean.S lean.R : ℝ) ^ 2 / 2 ^ 256 := fun Q RQ E B q n hB => by
  have c (k : ℕ) : (card (Bits (Fin k)) : ℝ) = 2 ^ k := by simp [ZMod.card]
  refine (h lean (2 ^ 256) Crt.exact_9_112 graded trivial one_pos (by positivity) (c 256).ge (c 256).ge
    (le_trans (by norm_num) (congrArg (· ^ 9) (c 136)).ge) Q RQ E B q n hB).trans ?_
  have := leanFigure G (sizes (2 ^ 48 / 9)) 112 9 0 (by omega) (by omega) (by omega) le_rfl (Crt.exact_sets (9, 112) (by decide)).2.2.1
    rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
  have e : lean.faker.stuck ≤ 1 / 2 ^ 1044 := (hashedStuck ..).trans_le this
  simp only [shared, lean, zero_add]
  gcongr
  exact (mul_le_mul_of_nonneg_left e n.cast_nonneg).trans_eq (mul_one_div ..)

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V)
/-! ## Two proofs with one salt and one set of coins give the witness -/
/-- Both openings give all leaves of a group in which the hidden leaves differ. -/
def thief (σ : O.Salt) (π π' : Proof O) (i : {i // S.lead i}) : Prog Z V (Bits S.Wit) := do
  let s ← O.T.regrow σ π.later.c π.opening
  let s' ← O.T.regrow σ π'.later.c π'.opening
  let r := fun j => (if j = part π.later.c i then s' else s).getD default i j
  let t ← all fun j => O.leaf σ i j (r j)
  pure (Sum.elim (∑ j, S.head (r j)) (π.fix.1 i + ∑ j, (t j).2.1))
theorem two_proofs {short} (hT : O.T.Correct short) (g x x' w σ a spare spare' c c' sent sent' k k' o o') (i : {i // S.lead i})
    (ne : part c i ≠ part c' i) (ho : val g (O.T.reveal σ a (w ∘ .inl) c) = some o) (ho' : val g (O.T.reveal σ a (w ∘ .inl) c') = some o') :
    let seeds := val g (O.T.grow σ a (w ∘ .inl))
    val g (thief O σ ((val g (O.upto x w σ seeds spare)).2 c sent k o) ((val g (O.upto x' w σ seeds spare')).2 c' sent' k' o') i) = w := by
  intro seeds
  obtain ⟨s, e, h⟩ := hT.opens g σ a _ c o ho
  obtain ⟨s', e', h'⟩ := hT.opens g σ a _ c' o' ho'
  have r (j) : (if j = part c i then some s' else some s).getD default i j = seeds i j := by
    split
    · next b => exact h' _ _ (b ▸ ne)
    · next b => exact h _ _ b
  simp only [thief, Ops.upto, val_bind, val_pure, val_allD, val_all, Option.mem_def.1 e, Option.mem_def.1 e', r]
  funext k
  rcases k with k | k
  · exact congrFun (hT.sum g σ a _ i i.2) k
  · simp only [Sum.elim_inr, Pi.add_apply, share, Prod.fst_sum, Finset.sum_apply, add_cancel2]

/-! ## Offset zero -/
/-- With cut w = 0 each garbled bit is f(u) for a mask u. -/
theorem garbled_zero (g x w σ s spare c sent k o) (h : S.cut w = 0) : ∃ y : S.Mask → S.K,
    ((val g (O.upto x w σ s spare)).2 c sent k o).garbled = fun e m => S.f e (y m) := by
  simp only [Ops.upto, val_bind, val_pure, val_allD, val_all, h, add_zero, add_self2, zero_add]
  exact ⟨_, rfl⟩
/-- One request and no query: accept if the garbled bits of the products in T add up to zero. -/
def compare (x : R.St × R.Say) (w : Bits S.Wit) (T : Finset S.E) : Nizk.Asker (G := Empty) (fun _ => Unit) V (R.St × R.Say) (Bits S.Wit) (Proof O) Prop :=
  (fun π => ∀ p ∈ π, ∑ e ∈ T, p.garbled e = 0) <$> call (Nizk.Ask.prove x w)
theorem garbled_rare {T : Finset S.E} (ne : T.Nonempty) :
    mean (unif S.Draws) (fun d => ind (∑ e ∈ T, d.2.1 e = 0)) = (2 ^ card S.Mask : ℝ≥0∞)⁻¹ := by
  obtain ⟨e, he⟩ := ne
  simp only [mean_unif_prod, mean_const]
  rw [Ideal.mean_unif_update e, mean_comm]
  simp only [Finset.sum_update_of_mem he, add_eq_zero_iff_eq_neg, mean_ind_eq, unif_apply, mean_const]
  simp [ZMod.card]
theorem forms_zero {T : Finset S.E} (hf : ∑ e ∈ T, S.f e = 0) (y : S.Mask → S.K) : ∑ e ∈ T, (fun m => S.f e (y m)) = 0 :=
  funext fun m => by rw [Finset.sum_apply, ← LinearMap.sum_apply, hf]; rfl
variable {O} in
/-- **Without the premise cut w ≠ 0 the proof does not hide,** if the forms f of some products add up to zero. -/
theorem offset_zero {short} (hT : O.T.Correct short) (hO : O.Plain) (F : Faker O) (hr : ∀ σ c o, Leaves (·.isSome) (O.T.regrow σ c o))
    (ν once t) {x w} (hx : R.Holds x w) (h0 : S.cut w = 0) {T : Finset S.E} (ne : T.Nonempty) (hf : ∑ e ∈ T, S.f e = 0) :
    1 - F.stuck - 1 / 2 ^ card S.Mask ≤ (O.system F (Outer.leak R) once t).slack (Nizk.rom .closed ν) (compare O x w T) := by
  let Γ := O.system F (Outer.leak R) once t
  have ad : Γ.Admits [] x w := ⟨hx, fun _ _ h => nomatch h⟩
  have real : (Nizk.rom .closed ν).Pr (Γ.real (compare O x w T)) = 1 := by
    refine le_antisymm (Env.pr_le_one ..) ?_
    rw [Env.pr_eq_mean, ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) (le_mean _ fun u hu => ?_)
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    simp only [Nizk.System.real, compare, serve_map, serve_call, Nizk.System.realHost, if_pos ad, Functor.map_map]
    rw [← bind_pure_comp]
    refine le_of_le_of_eq (le_mean _ fun r hr => ?_) (Nizk.System.mean_own_seq ν _ _ _ _ _ _).symm
    refine le_of_eq ((mean_lawWith_pure ..).trans (ind_pos (p := ∀ p ∈ r.1, ∑ e ∈ T, p.garbled e = 0) fun p hp => ?_)).symm
    obtain ⟨g, hg⟩ := exists_extends ν r.2
    obtain ⟨y, hy, m⟩ := (mem_fixed_bind g).1 (mem_fixed_of_ro ν hr hg).2
    obtain rfl : y = (w, x.2) := by
      have : y ∈ ((PMF.pure (w, x.2)).bind PMF.pure).support := hy
      simpa using this
    rw [O.prove_eq] at m
    obtain ⟨sent, -, m⟩ := (mem_fixed_bind g).1 m
    obtain ⟨σ, -, m⟩ := (mem_fixed_bind g).1 m
    obtain ⟨k, -, m⟩ := (mem_fixed_bind g).1 m
    rw [mem_fixed_val g (noDraw_bind (Ops.noDraw_draft hT hO ..) fun _ => noDraw_map _ (Ops.noDraw_search hO (hT.reveal _ _ _) _))] at m
    rw [Option.mem_def, m, val_bind, val_map, Option.map_eq_some_iff] at hp
    obtain ⟨y, -, rfl⟩ := hp
    simp only [Ops.draft, Ops.commit, val_bind, val_pure, val_all, h0, add_zero, add_self2, zero_add]
    exact forms_zero hf _
  have ideal : (Nizk.rom .closed ν).Pr (Prod.fst <$> Γ.ideal true (Γ.orGuessed (compare O x w T))) ≤ F.stuck + 1 / 2 ^ card S.Mask := by
    have hs : F.stuck = (mean F.plan fun p => ind (F.found p = .none)).toReal := by rw [mean_ind]; rfl
    rw [Env.pr_eq_mean, hs, show (1 / 2 ^ card S.Mask : ℝ) = ((2 ^ card S.Mask : ℝ≥0∞)⁻¹).toReal by simp,
      ← ENNReal.toReal_add (mean_ind_ne_top _ _) (by simp)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, by simp⟩) (mean_le _ fun u hu => ?_)
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    simp only [Nizk.System.ideal, Nizk.System.orGuessed, Nizk.System.forget, compare, serve_map, serve_call, serve_seq, serve_pure,
      Nizk.System.forgetHost, if_pos ad, Nizk.System.idealHost, Functor.map_map, bind_map_left, _root_.map_bind, pure_bind, map_pure]
    refine (Nizk.System.mean_own_seq ν _ _ _ _ _ _).trans_le ?_
    simp only [List.flatMap_nil, List.not_mem_nil, and_false, exists_false, or_false]
    refine (mean_congr _ fun _ _ => mean_lawWith_pure ..).trans_le ((Nizk.mean_record ν (Γ.simulate x Γ.start) [] _ fun r => ind (∀ p ∈ r.1.1, ∑ e ∈ T, p.garbled e = 0)).trans_le ?_)
    have same : (Γ.simulate x Γ.start).Same ((fun m => (m.map (·.π), [(x, m)])) <$> O.fake F x) := Prog.Same.sample_pure _ _
    rw [same, mean_lawWith_map, O.parts.2 F x]
    refine (mean_lawWith_seq ..).trans_le (mean_le _ fun sent _ => (mean_lawWith_seq ..).trans_le (mean_le _ fun σ _ => ?_))
    rw [mean_lawWith_sample_seq, ← mean_add_const]
    refine mean_mono _ fun p _ => ?_
    rcases F.found p with _ | ⟨i, c⟩
    · exact (mean_ind_le_one ..).trans ((ind_pos rfl).ge.trans le_self_add)
    simp only [mean_lawWith_sample_seq]
    refine mean_le _ fun o _ => le_trans (mean_mono _ fun d _ => mean_le _ fun r hr' => ind_mono fun a => ?_)
      ((garbled_rare ne).le.trans le_add_self)
    refine lawWith_leaves (P := fun m : Option (O.Made F) => (∀ p ∈ m.map (·.π), ∑ e ∈ T, p.garbled e = 0) → ∑ e ∈ T, d.2.1 e = 0)
      (Hop.leaves_bind (hr σ.1 c o) fun y hy => ?_) _ r hr' a
    rcases y with _ | y
    · cases hy
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ a => a _ rfl
  rw [Nizk.System.slack, real]; linarith
/-- Exact tables over F_2 with two products of one form. -/
abbrev twice : Gadget where
  K := F2
  E := Bool
  Spare := Empty
  τ := 1
  n _ := 0
  lead _ := True
  lift := .proj ⟨⟨0, 0⟩, trivial⟩
  free := 0
  f _ := .id
  g _ _ := 1
  weight _ := 0
  res := 0
  treeWeight _ := .proj (0 : Fin 1)
theorem twice_exact : twice.Exact ∧ twice.f true = twice.f false := by
  have u (p : {p : twice.Pos // twice.lead p.1}) : p = ⟨⟨0, 0⟩, trivial⟩ := by
    obtain ⟨⟨i, t⟩, _⟩ := p
    obtain rfl := Fin.fin_one_eq_zero i; obtain rfl := Fin.fin_one_eq_zero t; rfl
  have inj : Function.Injective twice.lift := fun a b e => funext fun p => by rw [u p]; exact e
  refine ⟨⟨fun ρ c x => ?_, inj, ⟨fun a b e => Prod.ext (inj (by simpa [mask] using e)) (Subsingleton.elim _ _),
    fun k => ⟨(fun _ => k, 0), by simp [mask]⟩⟩, fun _ e => one_ne_zero (congrFun e ⟨⟨0, 0⟩, trivial⟩)⟩, rfl⟩
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one, Finset.sum_eq_zero fun _ _ => smul_zero _, add_zero]
  show spot c ⟨0, 0⟩ * join ρ _ ⟨0, 0⟩ = (ρ ⟨⟨0, 0⟩, trivial⟩ + 0) * c ⟨⟨0, 0⟩, trivial⟩
  rw [spot, join, join, dif_pos trivial, dif_pos trivial, add_zero, mul_comm]
/-- A slim form on these tables with no constraint, long salts, digests and commitments, and ten counters. -/
abbrev bare : LeanForm :=
  { G := twice, Tail := Empty, Pad := Empty, Com := Bits (Fin 256), dm := 0, ln := 4, co := .derived (), t := 1, Head := Fin 128,
    z := { Salt := Bits (Fin 256), Sent := Unit, D := Bits (Fin 256), Key := Unit, counters := 10, num := 1, den := 1,
           covers := false, binds := false },
    R := plain (St := Unit) (NQ := Empty) (NH := Empty) nofun nofun, sa := .hashed }
/-- All premises of Theorem 3 hold at M = 2^256, and the witness zero is told apart with no query. -/
theorem needs_offset : (bare.G.Exact ∧ bare.R.Graded (bare.dm + 1) ∧ Apart bare.sa bare.co (2 ^ card bare.Head) (2 ^ 256) ∧
    (2 ^ 256 : ℝ) ≤ card bare.z.D ∧ (2 ^ 256 : ℝ) ≤ card bare.Com ^ bare.G.τ ∧ bare.faker.stuck = 1 / 2 ^ 10) ∧
    ¬ (bare.system (Outer.leak (S := bare.S) bare.R)).Hides Pt.law fun _ _ => 1 / 2 := by
  have c : (card (Bits (Fin 256)) : ℝ) = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have s : bare.faker.stuck = 1 / 2 ^ 10 := by
    have n : Nat.card twice.Chal = 2 := (Nat.card_congr (.ofBijective _ ⟨twice_exact.1.inj, fun k => ⟨fun _ => k, rfl⟩⟩)).trans (Nat.card_zmod 2)
    have n' : Nat.card {c : twice.Chal // c ≠ 0 ∧ True} = 1 := by
      simp only [and_true]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, n]
    refine (hashedStuck ..).trans ?_
    rw [n, n']; norm_num
  refine ⟨⟨twice_exact.1, ⟨nofun, nofun⟩, c.ge, c.ge, c.ge.trans_eq (pow_one _).symm, s⟩, fun h => ?_⟩
  have := (offset_zero (O := bare.ops) (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial)
    (hashed_plain (Space.Chain.Known.facts (.inl rfl)).1) bare.faker (fun _ _ _ => Hop.leaves_map _ fun _ => rfl) Pt.law _ _
    (x := ((), (), fun _ _ => ())) (w := 0) (fun _ => ⟨nofun, fun _ _ => nofun⟩) (map_zero _) (T := Finset.univ) Finset.univ_nonempty ((Fintype.sum_bool _).trans (LinearMap.ext fun _ => add_self2 _))).trans
    (h _ _ _ _ 0 1 ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩)
  rw [s, show card bare.S.Mask = 4 by simp [Shape.Mask]] at this
  norm_num at this
/-- The three products of the place X² + X + 1. -/
def three : Finset (Σ k, (Crt.places k).Form) := Finset.univ.map ⟨Sigma.mk 3, sigma_mk_injective⟩
/-- **In all tables on the crate's places the forms of these products add up to zero.** -/
theorem three_zero {τ} (b n lead p) : three.Nonempty ∧ ∑ e ∈ three, (Crt.tables (τ := τ) b n lead p Crt.places).f e = 0 := by
  refine ⟨Finset.map_nonempty.2 ⟨(0 : Fin 3), Finset.mem_univ _⟩, (Finset.sum_map ..).trans (LinearMap.ext fun u => ?_)⟩
  have z : ∀ t : Fin (Crt.places 3).deg, ∑ e : (Crt.places 3).Form, Math.bit (Crt.places 3).forms[e] t = 0 := by decide +kernel
  rw [LinearMap.sum_apply]
  show ∑ e, (Crt.places 3).form e _ = 0
  simp only [Crt.Place.form, Fintype.linearCombination_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, z, smul_zero, Finset.sum_const_zero]
theorem three_at : three.Nonempty ∧ ∑ e ∈ three, G.f e = 0 := three_zero ..
/-- Nine trees, 112 bits and the sizes of lean.py, with no constraint. -/
abbrev blank : LeanForm :=
  { G, Tail := Empty, Pad := Empty, Com := Bits (Fin 136), dm := 8, ln := 4, co := .derived (), t := 1, Head := Fin 128, z := sizes (2 ^ 48 / 9),
    R := plain (St := Unit) (NQ := Empty) (NH := Empty) nofun nofun, sa := .hashed }
/-- At the page's tables the witness zero is told apart with no query, but for 2^-11. -/
theorem zero_at_tables : (blank.G.Exact ∧ blank.R.Graded (blank.dm + 1)) ∧ ∀ once t, 1 - 1 / 2 ^ 11 ≤
    (blank.ops.system blank.faker (Outer.leak (S := blank.S) blank.R) once t).slack (Nizk.rom .closed Pt.law)
      (compare (S := blank.S) blank.ops ((), (), fun _ _ => ()) 0 three) := by
  refine ⟨⟨Crt.exact_9_112, nofun, nofun⟩, fun once t => le_trans ?_
    (offset_zero (O := blank.ops) (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial)
      (hashed_plain (Space.Chain.Known.facts (.inl rfl)).1) blank.faker (fun _ _ _ => Hop.leaves_map _ fun _ => rfl) Pt.law _ _
      (fun _ => ⟨nofun, fun _ _ => nofun⟩) (map_zero _) three_at.1 three_at.2)⟩
  have s : blank.faker.stuck ≤ 1 / 2 ^ 1044 := by
    have := leanFigure G (sizes (2 ^ 48 / 9)) 112 9 0 (by omega) (by omega) (by omega) le_rfl (Crt.exact_sets (9, 112) (by decide)).2.2.1
      rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
    rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul, Vole.valid] at this
    exact (hashedStuck ..).trans_le this
  have : (1 : ℝ) / 2 ^ 1044 ≤ 1 / 2 ^ 12 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  rw [show card blank.S.Mask = 12 by simp [Shape.Mask]]
  generalize (1 : ℝ) / 2 ^ 1044 = u at s this
  norm_num at this ⊢; linarith
end Vrf.Vole.Witness
