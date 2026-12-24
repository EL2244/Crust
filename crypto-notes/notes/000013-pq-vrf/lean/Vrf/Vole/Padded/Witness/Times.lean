import Vrf.Vole.Padded.Main
import Vrf.Vole.Hide.Main
import Vrf.Vole.Witness.Hide
/-! # Messages c·w + pad in two rounds, and a message in clear -/
noncomputable section
namespace Vrf.Vole.Padded.Witness
open Classical Common Gadget Shape Fintype Vole.Witness
open scoped ENNReal
section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z St W K : Type} {V : Z → Type} (U : Outer R St W K)
/-- What the premise says at one list of challenges, for a prover and a simulator that draw nothing. -/
theorem pin_padded (h : ∀ s w, ∃ y m, U.wit s w = pure y ∧ U.fake s = pure m) : U.Padded ↔ ∀ s w y m, U.rel s w → U.wit s w = pure y →
    U.fake s = pure m → ∀ l : List R.Ch, l.length = R.more + 1 →
    (unif (S.Pad → S.K)).map (fun u => (y.2.1, R.said (y.2.2 u) l)) = (unif (S.Pad → S.K)).map fun u => (m.1, R.said (m.2 u) l) := by
  have e (m : R.Say) (l) : R.heard (pure m) l = (unif (S.Pad → S.K)).map fun u => (m.1, R.said (m.2 u) l) := PMF.pure_bind ..
  have p (y : Bits S.Wit × R.Say) : (pure y : PMF _).map Prod.snd = pure y.2 := PMF.pure_map ..
  refine ⟨fun a s w y m r b c l n => ?_, fun a s w r l n => ?_⟩
  · have := a s w r l n; rwa [b, c, p, e, e] at this
  · obtain ⟨y, m, b, c⟩ := h s w; rw [b, c, p, e, e]; exact a s w y m r b c l n
/-- One request and no query: accept if the first message is m. -/
def reader (O : Ops R Z V) (s : St) (w : W) (m : R.M0) : Nizk.Asker (G := Empty) (fun _ => Unit) V St W (Proof O) Prop :=
  (fun π => ∀ p ∈ π, p.later.m0 = m) <$> call (Nizk.Ask.prove s w)
/-- **A message in clear** tells the games apart. -/
theorem read_off {O : Ops R Z V} {short} (hT : O.T.Correct short) (hO : O.Plain) (F : Faker O) (hr : ∀ σ c o, Leaves (·.isSome) (O.T.regrow σ c o))
    (ν once t) {s w y m} (hx : U.rel s w) (hy : U.wit s w = pure y) (hm : U.fake s = pure m) (ne : m.1 ≠ y.2.1) :
    1 - F.stuck ≤ (O.system F U once t).slack (Nizk.rom .closed ν) (reader O s w y.2.1) := by
  let Γ := O.system F U once t
  have ad : Γ.Admits [] s w := ⟨hx, fun _ _ h => nomatch h⟩
  have real : (Nizk.rom .closed ν).Pr (Γ.real (reader O s w y.2.1)) = 1 := by
    refine le_antisymm (Env.pr_le_one ..) ?_
    rw [Env.pr_eq_mean, ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) (le_mean _ fun u hu => ?_)
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    simp only [Nizk.System.real, reader, serve_map, serve_call, Nizk.System.realHost, if_pos ad, Functor.map_map]
    rw [← bind_pure_comp]
    refine le_of_le_of_eq (le_mean _ fun r hr => ?_) (Nizk.System.mean_own_seq ν _ _ _ _ _ _).symm
    refine le_of_eq ((mean_lawWith_pure ..).trans (ind_pos (p := ∀ p ∈ r.1, p.later.m0 = y.2.1) fun p hp => ?_)).symm
    obtain ⟨g, hg⟩ := exists_extends ν r.2
    obtain ⟨y', hy', k⟩ := (mem_fixed_bind g).1 (mem_fixed_of_ro ν hr hg).2
    obtain rfl : y' = y := by
      have : y' ∈ ((U.wit s w).bind PMF.pure).support := hy'
      rw [hy, PMF.bind_pure] at this; exact (PMF.mem_support_pure_iff ..).1 this
    rw [O.prove_eq] at k
    obtain ⟨sent, -, k⟩ := (mem_fixed_bind g).1 k
    obtain ⟨σ, -, k⟩ := (mem_fixed_bind g).1 k
    obtain ⟨c, -, k⟩ := (mem_fixed_bind g).1 k
    rw [mem_fixed_val g (noDraw_bind (Ops.noDraw_draft hT hO ..) fun _ => noDraw_map _ (Ops.noDraw_search hO (hT.reveal _ _ _) _))] at k
    rw [Option.mem_def, k, val_bind, val_map, Option.map_eq_some_iff] at hp
    obtain ⟨y, -, rfl⟩ := hp
    simp only [Ops.draft, Chain.talk, val_bind, val_pure]
  have ideal : (Nizk.rom .closed ν).Pr (Prod.fst <$> Γ.ideal true (Γ.orGuessed (reader O s w y.2.1))) ≤ F.stuck := by
    have hs : F.stuck = (mean F.plan fun p => ind (F.found p = .none)).toReal := by rw [mean_ind]; rfl
    rw [Env.pr_eq_mean, hs]
    refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_le _ fun u hu => ?_)
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    simp only [Nizk.System.ideal, Nizk.System.orGuessed, Nizk.System.forget, reader, serve_map, serve_call, serve_seq, serve_pure,
      Nizk.System.forgetHost, if_pos ad, Nizk.System.idealHost, Functor.map_map, bind_map_left, _root_.map_bind, pure_bind, map_pure]
    refine (Nizk.System.mean_own_seq ν _ _ _ _ _ _).trans_le ?_
    simp only [List.flatMap_nil, List.not_mem_nil, and_false, exists_false, or_false]
    refine (mean_congr _ fun _ _ => mean_lawWith_pure ..).trans_le ((Nizk.mean_record ν (Γ.simulate s Γ.start) [] _ fun r => ind (∀ p ∈ r.1.1, p.later.m0 = y.2.1)).trans_le ?_)
    have same : (Γ.simulate s Γ.start).Same ((fun m => (m.map (·.π), [(s, m)])) <$> O.fake F (U.st s, m)) := by
      show Prog.Same (sample (U.fake s) >>= _) _
      rw [hm]; exact Prog.Same.sample_pure _ _
    rw [same, mean_lawWith_map, O.parts.2 F]
    refine (mean_lawWith_seq ..).trans_le (mean_le _ fun sent _ => (mean_lawWith_seq ..).trans_le (mean_le _ fun σ _ => ?_))
    rw [mean_lawWith_sample_seq]
    refine mean_mono _ fun p _ => ?_
    rcases F.found p with _ | ⟨i, c⟩
    · exact (mean_ind_le_one ..).trans (ind_pos rfl).ge
    simp only [mean_lawWith_sample_seq]
    refine mean_le _ fun o _ => mean_le _ fun d _ => mean_le _ fun r hr' => (ind_neg ?_).trans_le zero_le
    refine lawWith_leaves (P := fun a : Option (O.Made F) => ¬ ∀ p ∈ a.map (·.π), p.later.m0 = y.2.1)
      (Hop.leaves_bind (hr σ.1 c o) fun y hy => ?_) _ r hr'
    rcases y with _ | y
    · cases hy
    · refine Hop.leaves_bind (P := fun v => ∀ i, (v.later i).m0 = m.1) ?_ fun _ e => Hop.leaves_map _ fun _ a => ne ((e _).symm.trans (a _ rfl))
      unfold Ops.look
      repeat refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      exact fun _ => rfl
  rw [Nizk.System.slack, real]; linarith
end Any

/-! ## An instance at nine trees and 112 bits -/
abbrev spot : Fin 128 ⊕ Fin 8 := .inr 0
/-- After the challenges c₁ and c₂ the prover sends c₁·w + u₁ and c₂·w + u₂. Nothing reads the first message. -/
@[reducible] def times : Rel G.K (Fin 128 ⊕ Fin 8) Bool where
  St := Unit
  M0 := F2
  Ch := G.K
  Msg := G.K
  NQ := Empty
  NH := Bool
  more := 1
  quad := nofun
  high _ _ l j x := let a := l.getD j.toNat 0; a.1 * x (.inl spot) + x (.inr j) - a.2
def say (m b : F2) : times.Say := (m, fun u l => l.headD 0 * algebraMap F2 G.K b + u (decide (l.length = 1)))
abbrev form : LeanForm :=
  { G, Tail := Fin 8, Pad := Bool, Com := Bits (Fin 136), dm := 8, ln := 4, z := ⟨Bits (Fin 256), Bits (Fin 256), Bits (Fin 256), Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, false, false⟩,
    co := .fresh, t := 1, Head := Fin 128, R := times, sa := .hashed }
/-- Each string with a nonzero head is a witness. With `clear` the first message is its bit. -/
def outer (clear : Bool) : Outer (S := form.S) times Unit (Bits form.S.Wit) (Bits form.S.Label) :=
  ⟨id, fun _ w => form.S.cut w ≠ 0, fun _ w => pure (w, say (cond clear (w spot) 0) (w spot)), fun _ => pure (say 0 0), form.S.cut, some,
    fun _ _ _ _ _ w => some w, fun _ _ => True⟩
theorem graded : times.Graded (8 + 1) := ⟨nofun, fun _ _ l j w v =>
  ⟨.C (l.getD j.toNat 0).1 * (.C (w (.inl spot)) + .X * .C (v (.inl spot))) + (.C (w (.inr j)) + .X * .C (v (.inr j))) - .C (l.getD j.toNat 0).2,
    by compute_degree!, fun t => by simp [mul_comm t]⟩⟩
theorem others (clear) : ¬ form.co.once ∧ Function.Injective (outer clear).st ∧ (outer clear).Honest ∧ (outer clear).Cuts :=
  ⟨id, fun _ _ => id, fun _ w _ y hy => by
    cases (PMF.mem_support_pure_iff ..).1 hy
    refine fun u => ⟨nofun, fun l n j => ?_⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 n
    cases j <;> simp [Rel.said, say, up],
  fun _ w h y hy => by cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨rfl, fun _ => h⟩⟩
theorem padded : (outer false).Padded := fun s w _ l n => by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 n
  rw [show ((outer false).wit s w).map Prod.snd = pure (say 0 (w spot)) from PMF.pure_map ..]
  exact heard_shift (S := form.S) (a := say 0 (w spot)) (b := say 0 0) rfl [a, b] (fun j => cond j b a * algebraMap F2 G.K (w spot)) fun u => by simp [Rel.said, say, add_comm]
def err (q n : ℕ) : ℝ := n.choose 2 / 2 ^ 256 + n / 2 ^ 1044 + 4 * (q + 2 * n * nv form.S form.R : ℝ) ^ 2 / 2 ^ 256
theorem stuck : form.faker.stuck ≤ 1 / 2 ^ 1044 := by
  have := leanFigure G form.z 112 9 0 (by omega) (by omega) (by omega) le_rfl (Crt.exact_sets (9, 112) (by decide)).2.2.1
    rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
  exact (hashedStuck ..).trans_le this
theorem handed : (form.system (Outer.leak (S := form.S) times).hiding).Hides Pt.law err := fun Q RQ E B q n hB => by
  have c (k : ℕ) : (card (Bits (Fin k)) : ℝ) = 2 ^ k := by simp [ZMod.card]
  refine (leanHides form (2 ^ 256) Crt.exact_9_112 graded trivial one_pos (by positivity)
    ⟨(c 256).ge, (c 256).ge.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))⟩ (c 256).ge
    (le_trans (by norm_num) (congrArg (· ^ 9) (c 136)).ge) Q RQ E B q n hB).trans ?_
  refine add_le_add_left (add_le_add (le_of_eq ?_) ((mul_le_mul_of_nonneg_left stuck n.cast_nonneg).trans_eq (mul_one_div ..))) _
  simp only [shared, pow_one, c 256]
/-- **All premises hold** with two witnesses that differ in the bit that the messages carry, and the proof hides. -/
theorem served : ((outer false).rel () 1 ∧ (outer false).rel () (Sum.elim 1 0)) ∧ (outer false).Padded ∧
    (form.system (outer false)).Hides Pt.law err :=
  have ⟨a, b, c, d⟩ := others false
  ⟨⟨fun e => one_ne_zero (congrFun e (0 : Fin 128)), fun e => one_ne_zero (congrFun e (0 : Fin 128))⟩, padded,
    (paddedHides _ _ _ _ _ _ _ _ _ _ _ _ a b c padded d).2 _ _ handed⟩
/-- **Control:** with the bit in clear all other premises hold, and one request tells the games apart. -/
theorem in_clear : (¬ form.co.once ∧ Function.Injective (outer true).st ∧ (outer true).Honest ∧ (outer true).Cuts) ∧ ¬ (outer true).Padded ∧
    ¬ (form.system (outer true)).Hides Pt.law fun _ _ => 1 / 2 := by
  have ⟨a, b, c, d⟩ := others true
  have r := read_off (O := form.ops) (outer true) (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial)
    (hashed_plain (Space.Chain.Known.facts (.inl rfl)).1) form.faker (fun _ _ _ => Hop.leaves_map _ fun _ => rfl) Pt.law form.co.once form.t
    (s := ()) (w := 1) (fun e => one_ne_zero (congrFun e (0 : Fin 128))) rfl rfl (zero_ne_one (α := F2))
  have f : (reader form.ops () (1 : Bits form.S.Wit) (1 : F2)).Fits 0 1 := ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  have s : form.faker.stuck ≤ 1 / 4 := stuck.trans (one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ one_le_two (by norm_num))))
  refine ⟨⟨a, b, c, d⟩, fun p => ?_, fun h => by have := r.trans (h _ _ _ _ 0 1 f); linarith⟩
  have := p () 1 (fun e => one_ne_zero (congrFun e (0 : Fin 128))) [0, 0] rfl
  rw [show ((outer true).wit () 1).map Prod.snd = pure (say 1 1) from PMF.pure_map ..] at this
  have k := congrArg (fun μ => (μ.map Prod.fst).support) this
  have e (m b) : (times.heard (S := form.S) (pure (say m b)) [0, 0]).map Prod.fst = PMF.pure m := by
    rw [Rel.heard, show (pure (say m b) : PMF _) = PMF.pure _ from rfl, PMF.pure_bind, PMF.map_comp]; exact PMF.map_const ..
  simp only [outer, e, PMF.support_pure] at k
  exact one_ne_zero (Set.singleton_injective k)
end Vrf.Vole.Padded.Witness
