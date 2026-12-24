import Vrf.Vole.QuantumHide.Pins
import Vrf.Vole.QuantumHide.Witness
import Vrf.Math.Named.Proof
/-! # Forms that lose the game: a simulator that does not answer hidden leaves, and the offset zero -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Gadget Shape Fintype Nizk Qrom
open scoped ENNReal
attribute [local implicit_reducible] hashed hashedFaker
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}

/-- The hidden commitment that the simulator sends is uniform beside the rest of the proof's opening. -/
theorem keep_hidden {Z : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O) (hr : ∀ σ c o, Leaves (·.isSome) (O.T.regrow σ c o)) (g x)
    (ψ : O.Sent → S.Chal → O.T.Open → S.Com) (i) : mean (fixed g (O.keep F x)) (fun m => ind (∀ k ∈ m,
      ψ k.proof.sent k.proof.later.c k.proof.opening = k.proof.hidden i)) ≤ .ofReal F.stuck + (card S.Com : ℝ≥0∞)⁻¹ := by
  simp only [Ops.keep, fixed_bind, mean_bind, Math.fixed_sample]
  refine mean_le _ fun r _ => mean_le _ fun σ _ => ?_
  rw [Faker.stuck, ENNReal.ofReal_toReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _), ← mean_ind, ← mean_add_const]
  refine mean_mono _ fun P _ => ?_
  rcases F.found P with _ | ⟨k, c⟩
  · exact (mean_ind_le_one ..).trans (by simp)
  simp only [fixed_bind, mean_bind, Math.fixed_sample]
  refine le_add_left (mean_le _ fun o _ => (mean_mono _ (g' := fun d : S.Draws => ind (d.2.2.1 i = ψ r c o)) fun d _ =>
    mean_le _ fun l _ => mean_le _ fun s hs => ?_).trans (le_of_eq ?_))
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (Qrom.leaves_support (hr ..) g s hs)
    have : Leaves (fun v => (v.later k).c = c) (O.look x σ c s d) := by
      iterate 8 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      rfl
    simp only [fixed_bind, mean_bind]
    refine mean_le _ fun v hv => (mean_pure ..).trans_le (ind_mono fun a => ?_)
    rw [← Qrom.leaves_support this g v hv]
    exact (a _ rfl).symm
  · simp only [mean_unif_prod, mean_const]
    convert (mean_unif_eval i fun c' => ind (c' = ψ r c o)).trans ((mean_ind_eq ..).trans (unif_apply _))
theorem draft_spec {Z : Type} {V : Z → Type} (O : Ops R Z V) (g x w r σ k y i) : let π := (val g (O.draft x w r σ k)).2 y
    π.sent = r ∧ π.later.c = y.2.1 ∧ π.opening = y.2.2 ∧
      π.hidden i = (val g (O.leaf σ i (part y.2.1 i) (val g (O.T.grow σ k.1 (w ∘ .inl)) i (part y.2.1 i)))).1 := by
  simp only [Ops.draft, Ops.commit, Chain.talk, val_bind, val_pure, val_allD, val_all, and_self]
theorem sum_reveal {Z H : Type} {V : Z → Type} (g) (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)) (a δ n j) :
    (val g (revealTree T a δ n j)).2 = δ + ∑ t, (val g (revealTree T a δ n j)).1 t := by
  have two (b : F2) (x y : Bits H) : y + b • x = x + (y + (b + 1) • x) := by
    rw [add_smul, one_smul, add_left_comm x, add_comm _ x, ← add_assoc x, add_self2, zero_add]
  induction n with
  | zero => simpa [revealTree] using two ..
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [revealTree, val_bind, val_pure, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← add_assoc δ, ← ih]; exact two ..

theorem lean_hidden (G : Gadget) {Z Salt Head Tail Pad Com : Type} {V : Z → Type} [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com]
    [Inhabited Com] {dm ln} (T) (g : (z : Z) → V z) (σ : Salt) (a δ c o)
    (e : val g ((leanTrees G (Head := Head) (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) T).reveal σ a δ c) = some o) (i) :
    val g ((leanTrees G T).grow σ a δ) i (part c i) = δ + above G o i (G.n i + 1) := by
  simp only [leanTrees, val_map, val_allD] at e ⊢
  cases e
  rw [← val_revealTree, sum_reveal]
  exact congrArg _ (Finset.sum_congr (by ext t; simpa using Nat.lt_succ_iff.1 t.2) fun _ _ => rfl)
variable {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {t C co} (e : R.St × X.Sent ↪ X.Salt)
abbrev Lone (T t C co) := Asker (G := Empty) (fun _ => Unit) (Pt.Ans (R := R) (X := X)) R.St Unit (Proof (hashed T t C (.direct e) co))
/-- It asks for a proof, finds the hidden seed of tree i by hid, hashes that leaf, and compares with the commitment that was sent. -/
def peeks (s : R.St) (i : Fin S.τ) (hid : S.Chal → T.Open → S.Seed) : Lone e T t C co Prop := do
  (← call (R := Ask.Reply _ _ _) (.prove s ())).elim (pure True) fun π => (fun y : S.Tape i => y.1 = π.hidden i) <$>
    call (R := Ask.Reply _ Pt.Ans _) (.hash (.leaf (e (s, π.sent)) i (part π.later.c i) (hid π.later.c π.opening)))
theorem peeks_plays (s i hid) : Plays 0 0 0 1 1 (peeks (T := T) (t := t) (C := C) (co := co) e s i hid) :=
  ⟨(counting.2.1 _ _ _ _ _ _).1 1 ⟨Nat.zero_le _, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem peeks_gap [Fintype (Pt R X)] {short} (hT : T.Correct short) (hr : ∀ σ c o, Leaves (·.isSome) (T.regrow σ c o)) (hC : C.Plain)
    (d n sh op path s) (y : Bits S.Wit × R.Say) (i hid)
    (h : ∀ g σ a c o, val g (T.reveal σ a (y.1 ∘ .inl) c) = some o → val g (T.grow σ a (y.1 ∘ .inl)) i (part c i) = hid c o) :
    let K : Faker (hashed T t C (.direct e) co) := hashedFaker d n sh op path
    1 - K.stuck - 1 / card S.Com ≤ gap K (.none K) (.fixed nofun) (fun _ => pure (some y)) (peeks e s i hid) := by
  intro K
  let wit : Wits R fun _ : Empty => Unit := fun _ => pure (some y)
  have real (g : Tab X R) (k) : mean (fixed (Math.join nofun g) ((peeks (t := t) (C := C) (co := co) e s i hid).via (proving wit (rekeyed k)))) ind = 1 := by
    rw [peeks, via_bind, via_call, fixed_bind, mean_bind]
    erw [fixed_own, rekeyed, fixed_map, mean_map]
    refine le_antisymm (mean_le_one _ fun _ => mean_ind_le_one ..) (le_mean _ fun π hπ => ?_)
    rcases π with _ | π
    · exact ((mean_pure ..).trans (ind_pos trivial)).ge
    obtain ⟨r, c, u, hu, e₀⟩ := Ops.mem_prove g (O := hashed T t C (.direct e) (co.rekey k)) hT
      ⟨hC, fun _ _ => trivial, fun _ _ _ _ => noDraw_call _, fun _ _ _ _ => noDraw_call _⟩ hπ
    have o := h _ _ _ _ _ (Ops.val_search g _ hu).2.2
    obtain ⟨a, b, c, d⟩ := e₀ ▸ draft_spec _ g _ _ r _ c u i
    refine ((mean_pure ..).trans (ind_pos (p := (g (.leaf (e (s, π.sent)) i (part π.later.c i) (hid π.later.c π.opening))).1 = π.hidden i) ?_)).ge
    erw [a, b, c, d, o]; rfl
  have sim (g : Tab X R) : mean (fixed (Math.join nofun g) (((hashedTells K (.none K)).simulate co.once (peeks e s i hid)).via wit.answer)) ind ≤
      .ofReal K.stuck + (card S.Com : ℝ≥0∞)⁻¹ := by
    refine le_of_eq_of_le ?_ (keep_hidden _ K hr g (s, y.2) (fun r c o => (g (.leaf (e (s, r)) i (part c i) (hid c o))).1) i)
    simp only [Ops.Tells.simulate, peeks, serve_seq, serve_call, Ops.Tells.host, List.find?_nil, _root_.map_bind, via_bind, via_map, via_call,
      fixed_bind, fixed_map, mean_bind, mean_map, Wits.answer]
    refine (mean_pure ..).trans ?_
    simp only [Option.map_some, via_bind, via_via, via_call, fixed_bind, mean_bind]
    erw [fixed_own]
    refine mean_congr _ fun m _ => (mean_pure ..).trans ?_
    rcases m with _ | m
    · exact (mean_pure ..).trans (congrArg ind (by simp))
    · exact (mean_pure ..).trans (congrArg ind (propext ⟨fun a _ h => by cases h; exact a, fun a => a _ rfl⟩))
  rw [gap, rom_pr, rom_pr, pr_side, pr_side]
  simp only [fixed_bind, Math.fixed_sample, mean_bind]
  erw [(mean_congr _ fun g _ => (mean_congr _ fun k _ => real g k).trans (mean_const ..)).trans (mean_const ..)]
  have := ENNReal.toReal_mono (by simp) (mean_le (Subgaussian.pi Pt.law) fun g _ => sim g)
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (show 0 ≤ K.stuck from ENNReal.toReal_nonneg)] at this
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast] at this
  rw [ENNReal.toReal_one, one_div]; linarith
theorem lean_peeks (F : LeanForm) [Finite (Pt (S := F.S) F.R F.X)] (e) {C : F.X.Chain F.R} (hC : C.Plain) (d n y) (s : F.R.St) (i : Fin F.G.τ) (one ε)
    (hy : Wits.Valid (S := F.S) (R := F.R) (RG := fun _ : Empty => Unit) fun _ => pure (some y)) :
    let K := leanFaker F.G F.z C d n (.direct e) F.co
    QHides K (.none K) one (fun _ _ _ => ε) → 1 - K.stuck - 1 / card F.Com ≤ ε := by
  intro K H
  have := Fintype.ofFinite (Pt (S := F.S) F.R F.X)
  refine le_trans ?_ ((le_abs_self _).trans (gapPin _ _ _ _ _ _ _ _ K _ one _ _ _ _ _ _ 0 0 0 1 1 H (Math.steady_fixed nofun) hy (peeks_plays
    (S := F.S) (X := F.X) (T := F.trees) e s i fun c o => y.1 ∘ .inl + above F.G o i (F.G.n i + 1)) (.inl zero_le_one)))
  unfold K leanFaker
  exact peeks_gap (S := F.S) (X := F.X) (T := F.trees) (short := fun _ => True) e
    (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial)
    (fun _ _ _ => leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ => rfl)) hC d n _ _ _ s y i _
    fun g σ a c o e => lean_hidden F.G _ g σ a _ c o e i
/-- **The answers at hidden leaves are needed.** In the instance of lean_runs, a simulator without them loses to a player that knows
the offset, with one request and one query. -/
theorem untold (one) : let F := keyed All (.direct named); let K := leanFaker F.G F.z (running (S := F.S) F.R F.X (.refl _)) id rfl F.sa F.co
    ¬ QHides K (.none K) one fun _ _ _ => 1 / 2 := by
  intro F K H
  have := (fine All (.direct named)).2.2.1
  have b : 1 - K.stuck - _ ≤ _ := lean_peeks F named (C := running (S := F.S) F.R F.X (.refl _)) 
    (running_plain (S := F.S) (R := F.R) (X := F.X) .plain (.refl _)) id rfl _ () 0 one _ valid H
  have s : K.stuck ≤ 1 / 2 ^ 1044 := stuck_form _ _ _ rfl rfl rfl
  have c : (card F.Com : ℝ) = 2 ^ 136 := Witness.bits 136
  have : (1 : ℝ) / 2 ^ 1044 ≤ 1 / 2 ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  rw [c] at b
  generalize (1 : ℝ) / 2 ^ 1044 = u at s this
  generalize K.stuck = x at s b
  norm_num at b this; linarith
variable {κ : Kit R X} [Fintype (Pt R X)] {ε : ℝ}
/-- The player of offset_zero meets the counts, and its advantage is the gap of QHides. -/
theorem zero_gap (ok : κ.H.Ok ε) (s say) {w} (h0 : S.cut w = 0) {T : Finset S.E} (ne : T.Nonempty) (hf : ∑ e ∈ T, S.f e = 0) :
    Plays 0 0 0 0 1 (compares κ s T) ∧
    1 - κ.F.stuck - 1 / 2 ^ card S.Mask ≤ gap κ.F κ.A (.fixed nofun) (fun _ => pure (some (w, say))) (compares κ s T) := by
  refine ⟨⟨(counting.2.1 _ _ _ _ _ _).1 0 ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, ?_⟩
  rw [gap, Named.pr_draw, le_sub_iff_add_le, le_div_iff₀ (by exact_mod_cast card_pos), mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun k _ => le_sub_iff_add_le.1 (offset_zero ok s say k h0 ne hf)
end Vrf.Vole.QHide
