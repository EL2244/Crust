import Vrf.Transparency.Quantum.Statement.HashedFigures
import Vrf.Transparency.Quantum.Proof.Hashed
import Vrf.Transparency.Main.Figures
/-! Completeness, premises and numbers for hashed trees. -/
set_option exponentiation.threshold 700
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Math Vrf.Nizk Vrf.Vole Transparency.Lists Nets Alternating Trees Shapes
namespace Trees
variable {G Z α : Type} {RG : G → Type} {V : Z → Type} [Fintype Z]
/-- Read all points first, and then run on the table. -/
def tabled (B : World RG V α) : World RG V α := own (allD fun z => call z) >>= fun g => B.via fun
  | .inl x => call (R := Two RG V) (.inl x) | .inr z => pure (g z)
theorem tabled_pr (E : Env G RG) (ν : (z : Z) → PMF (V z)) (B : World RG V α) (k : α → World RG V Prop) :
    (Core.beside E (.random ν)).Pr (tabled B >>= k) = (Core.beside E (.random ν)).Pr (B >>= k) := by
  simp only [Env.Pr, law_inside, Qrom.law_random_pi]
  congr 3; funext s; congr 1; funext g
  have own {β} (p : Prog Z V β) : (own p : World RG V β).serve (inside E) s = (·, s) <$> p := by
    rw [own, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
  rw [tabled, LawfulMonad.bind_assoc, serve_seq, own, bind_map_left, _root_.map_bind, fixed_bind_val g (noDraw_allD fun _ => noDraw_call _),
    val_allD]
  simp only [val_call]
  clear own
  induction B generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih =>
    rcases x with x | z
    · exact congrArg (E.answer x s).bind (funext fun r => ih r.1 r.2)
    · exact ih (g z) s
theorem tabled_calls (B : World RG V α) : Law.Calls Sum.isRight (tabled B) (card Z * 1 + 0) :=
  Hop.calls_add (calls_own (calls_allD (f := fun z => call (R := V) z) (o := fun _ => true) (a := 1) fun _ => ⟨le_rfl, fun _ => trivial⟩).law) fun _ =>
    calls_via_zero (fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => trivial) B
theorem tabled_leaves {A : α → Prop} {B : World RG V α} (h : Leaves A B) : Leaves A (tabled B) :=
  Hop.leaves_bind (Hop.leaves_true _) fun _ _ => leaves_via h _
end Trees
theorem hashedComplete : HashedComplete := fun F Key Pub U Y S I _ C e rel J G RG E p hJ ne => by
  have := p.nodes
  have s0 : 0 ≤ F.faker.stuck := ENNReal.toReal_nonneg
  refine ⟨fun B l => ?_, fun w B q l c => ?_⟩
  · have st (i) : Finite (((J i).live F).lists C).St := have := (hJ i).1; inferInstanceAs (Finite {_s : (J i).A.St // _})
    have fz (o) : Finite (orIdle (fun i => (J i).piece F e) o).Z := by
      cases o; exacts [inferInstanceAs (Finite Empty), finite_points (L := ((J _).live F).lists C)]
    have := Fintype.ofFinite (Σ o, (orIdle (fun i => (J i).piece F e) o).Z)
    have := completes F Key Pub U Y S I C e rel J G RG E _ (tabled B) p.toSized (fun i => (hJ i).2) ne (tabled_calls B) (tabled_leaves l)
    refine ((tabled_pr ..).symm.trans (pr_rom ..)).trans_le (this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    rw [stall, ← stuck]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) s0
  · have := joinsComplete _ _ _ rel (fun i => runningPiece F e (J i) (w i)) (fun _ => stall F.z (valid F.G F.z (Fits F.G F.tree F.cap)))
      (fun i => ⟨(hJ i).2, runningComplete F _ _ _ _ _ _ _ _ (w i) p.toSized (((J i).live F).fit e p.two)⟩) G RG E q B c l ne
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    refine (pr_rom ..).trans_le (this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    rw [stall, ← stuck]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) s0
theorem allDigests : AllDigests := fun c t hc F hF => by
  have key (dm g cap) (h : (padded dm g cap (2 ^ 20) t).faker.stuck ≤ 1 / 2 ^ 160) :
      card (Bits (Fin 256)) * (covering (padded dm g cap c t) 256).faker.stuck ≤ 1 / 2 ^ 380 := by
    rw [((coveredAt c t 256 le_rfl).2.2 dm g cap 0).2, card_fun, ZMod.card, card_fin, stuck]
    rw [stuck] at h
    have a : 0 ≤ 1 - valid _ (padded dm g cap c t).z (Fits _ (padded dm g cap c t).tree cap) :=
      invalid_nonneg (S := (padded dm g cap c t).S) (X := (padded dm g cap c t).X) _
    have b : 1 - valid _ (padded dm g cap c t).z (Fits _ (padded dm g cap c t).tree cap) ≤ 1 := sub_le_self _ (by unfold valid; positivity)
    have := (pow_le_pow_of_le_one a b hc).trans ((pow_mul _ (2 ^ 20) 4).le.trans (pow_le_pow_left₀ (pow_nonneg a _) h 4))
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (by norm_num)
  have g := givingUp (2 ^ 20) t 0 le_rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  exacts [key _ _ _ g.1, key _ _ _ (g.2.2.1.trans (by norm_num))]
theorem jobsFinite : JobsFinite := fun K S X _ _ _ _ long P ν ν' D o o' => by
  have a : Finite (Alternating.Pub S F320) := .of_injective (fun p => (p.odd, p.seed, p.c, p.h, p.α, p.β)) fun x y => by cases x; cases y; simp
  have b : Finite (Block.Pub S Block) := .of_injective (fun p => (p.seed, p.c₀, p.c₁, p.β)) fun x y => by cases x; cases y; simp
  have c : Finite (Anchored.AnchorRow F320) := .of_injective (fun p => (p.y, p.t, p.c, p.h₀, p.h₁, p.h₂)) fun x y => by cases x; cases y; simp
  have d : Finite (Anchored.CarryRow F320 (Fin 160 → Vole.F2)) := .of_injective
    (fun p => (p.label, p.t, p.c, p.e, p.D, p.h, p.m₀, p.m₁, p.share, p.gives, p.takes, p.record)) fun x y => by cases x; cases y; simp
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · cases i; exacts [inferInstanceAs (Finite {_x : _ × _ // _}), inferInstanceAs (Finite (_ × _))]
  · cases i; exacts [inferInstanceAs (Finite {_x : _ × _ // _}), inferInstanceAs (Finite (_ × _))]
  · rcases i with _ | _ | _ <;> exact inferInstanceAs (Finite (_ × _))
theorem written : Written := fun F Key Pub U Y S I _ C rel J hJ => by
  let A (i) := Script (S := (wrap F (((J i).live F).lists C)).S) (((J i).live F).lists C).rel F.z.Sent
  have fin (i) : Finite (A i) := by
    have := hJ i
    have : Finite (((J i).live F).lists C).rel.St := inferInstanceAs (Finite {_s : (J i).A.St // _})
    have : Finite (wrap F (((J i).live F).lists C)).S.Fix := inferInstance
    have : Finite (wrap F (((J i).live F).lists C)).S.First := inferInstance
    have : Finite (((J i).live F).lists C).rel.M0 := inferInstanceAs (Finite Unit)
    have : Finite (((J i).live F).lists C).rel.Msg := inferInstanceAs (Finite (Fin 2 → F.G.K))
    infer_instance
  refine ⟨∑ i, Nat.card (A i), fun b hb => ⟨fun i => (?_ : Nonempty (A i ↪ Bits (Fin b))).some⟩⟩
  have := Fintype.ofFinite (A i)
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [card_fun, ZMod.card, card_fin, ← Nat.card_eq_fintype_card]
  exact ((Finset.single_le_sum (f := fun i => Nat.card (A i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hb).trans Nat.lt_two_pow_self.le
theorem hideFigures : HideFigures := by
  refine ⟨fun s W n r W0 hW n0 hn hs hr => ?_, ?_, ?_, ?_⟩
  · have a : √W ≤ 2 ^ 60 := Real.sqrt_le_iff.2 ⟨by positivity, hW.trans (by norm_num)⟩
    have b : hideErr s W n ≤ √(W / 2 ^ 128) + 1 / 2 ^ 46 := by
      have : n ^ 2 / 2 ^ 127 ≤ (2 ^ 40) ^ 2 / 2 ^ 127 := by gcongr
      have : n * s ≤ 2 ^ 40 * (1 / 2 ^ 160) := (mul_le_mul_of_nonneg_left hs n0).trans (by gcongr)
      have : 8 * √W / 2 ^ 128 ≤ 8 * 2 ^ 60 / 2 ^ 128 := by gcongr
      unfold hideErr; norm_num at *; linarith
    have c : chained (r + 3) (2 ^ 256) W n ≤ 1 / 2 ^ 35 := by
      have j : ((r + 3 : ℕ) : ℝ) ≤ 1815 := by exact_mod_cast Nat.add_le_add_right hr 3
      have x : √(W * n / 2 ^ 256) ≤ 1 / 2 ^ 48 := Real.sqrt_le_iff.2 ⟨by positivity,
        (show W * n / 2 ^ 256 ≤ 2 ^ 120 * 2 ^ 40 / 2 ^ 256 by gcongr).trans (by norm_num)⟩
      calc _ ≤ 1815 * (4 * (1 / 2 ^ 48) + 4 * (2 ^ 40) ^ 2 / 2 ^ 256 : ℝ) := by unfold chained; gcongr
        _ ≤ _ := by norm_num
    refine ⟨b, c, fun h => ?_⟩
    have : √(W / 2 ^ 128) ≤ 0.0442 := Real.sqrt_le_iff.2 ⟨by norm_num, (show W / 2 ^ 128 ≤ 2 ^ 119 / 2 ^ 128 by gcongr).trans (by norm_num)⟩
    norm_num at *; linarith
  · have : √((2 : ℝ) ^ 120 / 2 ^ 128) = 1 / 16 := by rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
    have : 0 ≤ 8 * √((2 : ℝ) ^ 120) / 2 ^ 128 := by positivity
    unfold hideErr; norm_num at *
  all_goals unfold hideErr; norm_num
theorem soundFigures : SoundFigures := by
  unfold SoundFigures; intro b
  have m : √(2 ^ 256 : ℝ) = 2 ^ 128 := by rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have up (W s : ℝ) (r : ℕ) (hr : r ≤ 1812) (s0 : 0 ≤ s) (h : W ≤ s ^ 2) (h' : W ≤ 2 ^ 116) :
      b W r ≤ W / 2 ^ 129 + 1.002 * W * (1.7321 / 2 ^ 64 + (r + 4 : ℕ) * s / 2 ^ 128) ^ 2 ∨ W < 0 := by
    refine (lt_or_ge W 0).symm.imp_left fun W0 => ?_
    have J : ((r + 4 : ℕ) : ℝ) ≤ 1816 := by exact_mod_cast Nat.add_le_add_right hr 4
    have x : 8 * W ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 21 := (show 8 * W ^ 2 / 2 ^ 256 ≤ 8 * (2 ^ 116) ^ 2 / 2 ^ 256 by gcongr).trans (by norm_num)
    have e : (1 + 8 * W ^ 2 / 2 ^ 256) ^ (r + 4) ≤ 1.002 := by
      calc (1 + 8 * W ^ 2 / 2 ^ 256) ^ (r + 4) ≤ Real.exp (1 / 2 ^ 21) ^ (r + 4) := by
            gcongr; linarith [Real.add_one_le_exp (1 / 2 ^ 21 : ℝ)]
        _ = Real.exp ((r + 4 : ℕ) * (1 / 2 ^ 21)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (1816 * (1 / 2 ^ 21)) := by gcongr
        _ ≤ 1 / (1 - 1816 * (1 / 2 ^ 21)) := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
        _ ≤ 1.002 := by norm_num
    have u : √(3 / 2 ^ 128 : ℝ) ≤ 1.7321 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have v : √W ≤ s := Real.sqrt_le_iff.2 ⟨s0, h⟩
    simp only [b, Select.chainBound, m]; gcongr
  have at' (k : ℕ) (c s : ℝ) (r : ℕ) (hr : r ≤ 1812) (s0 : 0 ≤ s) (c0 : 0 ≤ c) (hk : k ≤ 116) (hs : 2 ^ k ≤ s ^ 2)
      (num : c * (2 ^ k / 2 ^ 129 + 1.002 * 2 ^ k * (1.7321 / 2 ^ 64 + (r + 4 : ℕ) * s / 2 ^ 128) ^ 2) ≤ 1 / 2)
      (W) (W0 : 0 ≤ W) (h : W ≤ 2 ^ k) : c * b W r ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ((chain W r h W0).trans ((up _ s r hr s0 hs
      (pow_le_pow_right₀ one_le_two hk)).resolve_right (not_lt.2 (by positivity)))) c0) num
  have low (k : ℕ) (c s : ℝ) (r : ℕ) (s0 : 0 ≤ s) (c0 : 0 ≤ c) (hs : s ^ 2 ≤ 2 ^ k)
      (num : 1 / 2 < c * (2 ^ k * (1.732 / 2 ^ 64 + (r + 4 : ℕ) * s / 2 ^ 128) ^ 2)) : 1 / 2 < c * b (2 ^ k) r := by
    refine num.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) c0)
    have u : 1.732 / 2 ^ 64 ≤ √(3 / 2 ^ 128 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have v : s ≤ √(2 ^ k) := Real.le_sqrt_of_sq_le hs
    have e : (1 : ℝ) ≤ (1 + 8 * (2 ^ k) ^ 2 / 2 ^ 256) ^ (r + 4) := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    rw [Select.chainBound, m, mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) e)
    gcongr
  refine ⟨fun W W0 => ⟨at' 116 5 (2 ^ 58) _ (by omega) (by positivity) (by norm_num) le_rfl (by norm_num) (by norm_num) W W0,
    fun h => ⟨at' 115 5 (1.4143 * 2 ^ 57) _ (by omega) (by positivity) (by norm_num) (by omega) (by norm_num) (by norm_num) W W0 h,
      at' 115 6 (1.4143 * 2 ^ 57) _ (by omega) (by positivity) (by norm_num) (by omega) (by norm_num) (by norm_num) W W0 h⟩,
    fun h => by norm_num at *; linarith, fun h => by norm_num at *; linarith⟩,
    low 117 5 (2 ^ 58) _ (by positivity) (by norm_num) (by norm_num) (by norm_num),
    low 116 5 (2 ^ 58) _ (by positivity) (by norm_num) (by norm_num) (by norm_num),
    low 116 6 (2 ^ 58) _ (by positivity) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
where chain {W' : ℝ} (W : ℝ) (r : ℕ) (h : W ≤ W') (W0 : 0 ≤ W) : W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4) ≤
    W' / 2 ^ 129 + Select.chainBound W' (3 / 2 ^ 128) (2 ^ 256) (r + 4) :=
  add_le_add (by gcongr) (chain_mono W0 h (by positivity) le_rfl)
end Vrf.Transparency.Post
