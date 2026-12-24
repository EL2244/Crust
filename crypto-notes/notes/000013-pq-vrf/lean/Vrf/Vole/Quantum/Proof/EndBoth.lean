import Vrf.Vole.Quantum.Proof.EndRuns
import Vrf.Vole.Quantum.Proof.Pinned
import Vrf.Vole.Statement.EndingsIdeal
/-! # Adaptive soundness for hashed forms, for each ending -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function Fintype Gadget
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
  {T : Trees S (Pt.Ans (R := R) (X := z.space S N NO Tops)) z.Salt} {e : Tops ≃ T.Tops} {sa : Salting R.St z.Sent z.Salt}
  {co : Coins z.Key z.Sent}
namespace Ending
variable {μ : Ending (z.space S N NO Tops)} {C : (z.space S N NO Tops).Chain R} {d : C.D → z.D} (H : μ.Named d) {n ε₀ ε : ℝ}
  (D : R.Doom ε) (ok : μ.Ok R) (inj : Injective S.lift) (gr : R.Graded (S.dm + 1))
def Named.seen (g : Tab R (z.space S N NO Tops)) (x : R.St × Proof (hashed T e C sa co)) : View R (z.space S N NO Tops) :=
  H.view g x.1 x.2.sent ((hashed T e C sa co).saltOf g x) ((hashed T e C sa co).firstOf g x).1 ((hashed T e C sa co).firstOf g x).2 x.2.later
include ok inj gr
theorem forces (K : Counts (hashed T e C sa co) n ε₀) {g x} (acc : val g (μ.verify (hashed T e C sa co) x.1 x.2) = true)
    (no : D.False x.1 x.2.later.m0 x.2.later.m1) {u} (s : Vole.Seen g u (μ.verify (hashed T e C sa co) x.1 x.2)) :
    H.seen u x = H.seen g x ∧ (∀ y, Pt.cell y ∈ (H.seen g x).names → μ.reads y → u y = g y) ∧
    (K.win g (x, u) ∨ ∃ k ∈ (H.seen g x).names, μ.Hits D K.PS n g (H.seen g x) k) := by
  obtain ⟨a, t, b, c⟩ := μ.accepted (hashed T e C sa co) g x acc
  obtain ⟨c1, c2, c3, c4, c5⟩ := c u s
  replace c4 := Chain.saw_replay c4 c5
  refine ⟨by rw [Named.seen, c1, c3]; exact H.same _ c4, H.reads _ c4 b, (K.fit g u x a c1 c2 c3).imp_right fun ⟨i, l⟩ => ?_⟩
  obtain ⟨k, hk, w⟩ := H.found x.2.sent ok inj gr i t b no
  exact ⟨k, hk, H.names_at _ hk, l, w⟩
theorem sound_running (h0 : 0 ≤ ε₀) (c) (K : Counts (hashed T e (μ.running R c) sa co) n ε₀) :
    μ.QSound (hashed T e (μ.running R c) sa co) (.random Pt.law) D fun q d h => work S R q d h * max (roundErr S z n ε) ε₀ := by
  intro G RG E a p q d h t pl
  let _ : ∀ k, Fintype ((μ.runChain D K.PS n c).Cell k) := fun k => inferInstanceAs (Fintype (Fib Pt.cell k))
  refine (running_holds _ G _ _ _ _ RG _ E a (μ.coin _ D) (μ.runChain D K.PS n c) _ K.m K.win (fun y => ((μ.named_running c).seen y.2 y.1).names)
    p q d h _ (R.more + 3) K.r₀ _ _ (roundErr_nonneg ..) h0 t (runChain_ok D n (fun g g' k => (K.near g g' fun y hy => k y (K.free y hy)).1) c)
    K.planted K.apart (fun _ => View.names_card _) (player_mark (fun _ _ => rfl) pl) (μ.coin_ok _ D K.small _)
    fun g x _ acc no => ?_).trans (mul_le_mul_of_nonneg_right (work_le _ _ ?_) (le_max_of_le_right h0))
  · obtain ⟨a, -, b⟩ := forces (μ.named_running c) D ok inj gr K acc no seen_cutTo
    refine b.imp_right fun ⟨k, hk, w⟩ => ⟨k, a ▸ hk, _, μ.running_script c _ _ _ _ _ _ _, w⟩
  · have := K.few; norm_cast; omega
theorem sound_chain (ch : Chained) (h0 : 0 ≤ ε₀) (K : Counts (hashed T e (μ.chain R) sa co) n ε₀) {M : ℝ} (hM : 0 < M)
    (room : z.binds ∨ sa.Room M) (hD : M ≤ card z.D) : μ.QSound (hashed T e (μ.chain R) sa co) (.random Pt.law) D fun q d h =>
      work S R q d h * ε₀ + chainBound (work S R q d h) (roundErr S z n ε) M (R.more + 4) := by
  intro G RG E a p q d h t pl
  have main (use : Prop) (D₀ : Type) [Fintype D₀] [Nonempty D₀] (κ : z.Salt → D₀) (hκ : use → (unif z.Salt).map κ = unif D₀)
      (bind : z.binds ∨ use ∨ ∃ e, sa = .direct e) (h₀ : M ≤ card D₀) (hs : use → sa = .hashed) :
      (μ.coin (hashed T e (μ.chain R) sa co) D).cheats Pt.law E p ≤
      Core.work q d (h + nv S R + K.r₀) * ε₀ + chainBound (Core.work q d (h + nv S R + 1)) (roundErr S z n ε) M (R.more + 4) := by
    let _ : ∀ k, Fintype ((μ.digChain D K.PS n use κ sa).Cell k) := fun k => inferInstanceAs (Fintype (Fib Pt.cell k))
    rw [← if_pos (c := (μ.digChain D K.PS n use κ sa).Apart) (t := chainBound) (e := sharedBound) (digChain_apart D K.PS n use κ sa)]
    let mix (g u : Tab R (z.space S N NO Tops)) : Tab R _ := fun y => if K.m y then g y else u y
    let pick (u) (v : View R (z.space S N NO Tops)) := if h : ∃ k ∈ v.names, μ.Hits D K.PS n u v k then h.choose else .one (v.nm 0)
    refine ch _ G _ _ _ _ RG _ E a (μ.coin _ D) _ _ (μ.digChain D K.PS n use κ sa) _ K.m K.win
      (fun g y => (fun i => (μ.named_chain.seen y.2 y.1).link i, pick (mix g y.2) (μ.named_chain.seen y.2 y.1))) p q d h _ K.r₀ _ _ M
      (roundErr_nonneg ..) h0 hM (Fin.cases h₀ fun _ => hD) t
      (digChain_ok D n (fun g g' k => (K.near g g' fun y hy => k y (K.free y hy)).1) hκ bind) K.planted K.apart
      (fun g g' y k => ⟨?_, (K.near g g' k).2 y⟩) (player_mark (fun _ _ => rfl) pl) (μ.coin_ok _ D K.small _) fun g x _ acc no => ?_
    · rw [show mix g' y.2 = mix g y.2 from funext fun y => if_ctx_congr .rfl (k y) fun _ => rfl]
    · obtain ⟨a, r, b⟩ := forces μ.named_chain D ok inj gr K acc no seen_cutTo
      refine b.imp_right fun ⟨k, hk, w⟩ => ?_
      simp only [coin, a]
      generalize cutTo g _ = u at r
      have eP := (K.near g (mix g u) fun y hy => if_pos hy).1
      have eT (y) (hy : Pt.cell y ∈ (μ.named_chain.seen g x).names) (rd : μ.reads y) : mix g u y = g y := by simp only [mix, r y hy rd, ite_self]
      have ex : ∃ k ∈ _, μ.Hits D K.PS n (mix g u) (μ.named_chain.seen g x) k := ⟨k, hk, w.1, eP ▸ w.2.1, eP ▸ w.2.2.table hk eT⟩
      simp only [pick, dif_pos ex]
      obtain ⟨hk', w'⟩ := ex.choose_spec
      refine μ.digChain_hit D K.PS n κ sa ?_ (fun u => ?_) (fun i hi => μ.chain_out _ _ _ _ _ _ _ hi)
        ⟨w'.1, eP ▸ w'.2.1, Wins.table hk' (fun y hy rd => (eT y hy rd).symm) (eP ▸ w'.2.2)⟩
      · cases sa <;> trivial
      · obtain rfl := hs u; rfl
  have := K.few
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (work_le _ _ (c := h + nv S R + K.r₀) (by norm_cast; omega)) h0)
    (chainBound_mono (work_nonneg ..) (work_le _ _ (c := h + nv S R + 1) (by norm_cast; omega)) hM _))
  by_cases b : z.binds
  · exact main False z.D (fun _ => Classical.arbitrary _) nofun (.inl b) hD nofun
  · have room := room.resolve_left b
    cases sa with
    | hashed => exact main True z.Salt id (fun _ => PMF.map_id _) (.inr (.inl trivial)) room fun _ => rfl
    | direct c => exact main False z.D (fun _ => Classical.arbitrary _) nofun (.inr (.inr ⟨c, rfl⟩)) hD nofun
    | bare c => exact room.elim
omit ok inj gr
variable (μ)
theorem small_chain (h : (hashed T e (digests R _) sa co).Small) : (hashed T e (μ.chain R) sa co).Small :=
  { h with chi := fun _ => ⟨μ.noDraw_chi _, μ.calls_chi _⟩, third := fun _ _ _ => ⟨μ.noDraw_third .., μ.calls_third ..⟩
           last := fun _ _ => ⟨μ.noDraw_last .., μ.calls_last ..⟩ }
theorem small_running (c) (h : (hashed T e (digests R _) sa co).Small) : (hashed T e (μ.running R c) sa co).Small :=
  { Vole.small_running c h with
    chi := fun _ => ⟨μ.noDraw_chi _, μ.calls_chi _⟩, third := fun _ _ _ => by cases μ <;> exact .pure _ _
    last := fun _ _ => ⟨μ.noDraw_last .., μ.calls_last ..⟩ }
end Ending

theorem wholeEndQuantum_of (ch : Chained) : WholeEndQuantum := fun F μ _ D ok inj gr =>
  ⟨fun c => Ending.sound_running (S := F.S) D ok inj gr (leafErr_nonneg _) c (leafCounts (μ.small_running c F.small)),
    fun _ => Ending.sound_chain (S := F.S) D ok inj gr ch (leafErr_nonneg _) (leafCounts (μ.small_chain F.small))⟩
theorem longEndQuantum_of (ch : Chained) : LongEndQuantum := fun F μ _ D ok inj gr =>
  ⟨fun c => Ending.sound_running (S := F.S) D ok inj gr (leafErr_nonneg _) c (leafCounts (μ.small_running c F.small)),
    fun _ => Ending.sound_chain (S := F.S) D ok inj gr ch (leafErr_nonneg _) (leafCounts (μ.small_chain F.small))⟩
theorem leanEndQuantum_of (ch : Chained) : LeanEndQuantum := fun F μ _ D x ok inj gr hH hC hτ hn hx =>
  ⟨fun c => Ending.sound_running (S := F.S) D ok inj gr (by positivity) c (leanCounts F _ (μ.small_running (S := F.S) c F.small) x hH hC hτ hn hx),
    fun _ => Ending.sound_chain (S := F.S) D ok inj gr ch (by positivity) (leanCounts F _ (μ.small_chain (S := F.S) F.small) x hH hC hτ hn hx)⟩
theorem Ending.QSound.mono {X : Space (S := S)} {μ : Ending X} {Z V} {O : Ops R Z V} {E₀ ε} {D : R.Doom ε} {b b'} (h : μ.QSound O E₀ D b)
    (l : ∀ q d h, b q d h ≤ b' q d h) : μ.QSound O E₀ D b' := fun G RG E a p q d n t pl => (h G RG E a p q d n t pl).trans (l ..)
theorem leanEndQuantumAt_of (H : LeanEndQuantum) : LeanEndQuantumAt := fun F μ b D ok P hg hh gr y hy sh => by
  obtain ⟨x, hc, hτ, hn, hm, hp⟩ := sh.margin hy
  have B := H F μ _ D x ok P.inj gr hh hc hτ hn hm
  have r := roundErr_two (S := F.S) P.field P.lines P.bits hg hp
  refine ⟨fun c => (B.1 c).mono fun q d h => ?_, fun room => (B.2 _ (by positivity) room (room_cast P.digest)).mono fun q d h => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (max_le r (by norm_num)) (work_nonneg ..)).trans_eq (mul_one_div ..)
  · have := work_nonneg q d (h + 2 * nv F.S F.R)
    rw [mul_one_div]; unfold chainBound work; gcongr
theorem wholeEndQuantumBits_of (H : WholeEndQuantum) : WholeEndQuantumBits := fun F μ b g D ok P hg gr => by
  intro ε
  have r : roundErr F.S F.z (card F.G.Chal) (2 ^ (-128 : ℤ)) ≤ ε := by
    simpa only [ε, cast_d] using roundErr_one (S := F.S) P.field P.lines P.bits hg
  have B := H F μ _ D ok P.inj gr
  refine ⟨fun c => (B.1 c).mono fun q d h => mul_le_mul_of_nonneg_left (max_le_max_right _ r) (work_nonneg ..),
    fun room => (B.2 _ (by positivity) room (room_cast P.digest)).mono fun q d h => ?_, fun h hs hc => max_le ?_ ?_⟩
  · have := work_nonneg q d (h + 2 * nv F.S F.R)
    unfold chainBound work; gcongr
  · simp only [ε]
    generalize F.toForm.d = d at h
    simp only [refSets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  · rw [leafErr, show card F.S.Seed = _ from hs, show card F.S.Com = _ from hc]; norm_num
theorem grindsOnce : GrindsOnce := fun F b hb hc hd hn => ⟨by
    rw [Form.Ground, hn, hd]
    calc _ = F.toForm.d * (2 ^ (b - 64) / F.toForm.d) * (2 ^ b * 2 ^ 128) := by ring
      _ ≤ 2 ^ (b - 64) * (2 ^ b * 2 ^ 128) := Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega,
  ⟨equivOfCardEq (by rw [card_prod, card_fin, card_fin, hc, hn])⟩⟩
theorem endPlainQuantum : EndPlainQuantum := fun _ _ _ => ⟨fun _ => rfl, rfl, fun μ _ _ _ _ _ _ _ n => by
  cases μ
  case one => exact (n rfl).elim
  all_goals exact .rfl⟩
theorem endPinnedBy : EndPinnedBy := by
  intro Z G Key V RG S R X μ O E₀ ε D b E a U P _ T two A q d h n n₁ n₂ H tab st ok fits chk un pl sh h₁ h₂
  obtain ⟨main, count⟩ := (pinned _ _ Key _ U P).2 A
  have m : (Sum.isLeft : Z ⊕ G → Bool) = Sum.elim Qrom.all fun _ => false := funext fun x => by cases x <;> rfl
  refine (main _ T two ok fits st).trans (add_le_add_left (le_trans ?_ (H G RG E a (P.liar A) q d _ tab
    (count _ _ 1 q d h n n₁ n₂ pl sh (m ▸ h₁) fun x => chk x ▸ calls_left (h₂ ..)))) _)
  refine pr_bind_mono _ _ fun x s => ?_
  simp only [chk, bind_eq, lawWith_bind, Common.mean_bind]
  exact mean_mono _ fun r _ => by simpa [lawWith, pure] using ind_mono fun k => ⟨k.1, un x k.2⟩
theorem endToSystem : EndToSystem := by
  intro Z St W K V S R X μ O F U once t ε D b G RG E a B q d h dooms tab c
  suffices main : ∀ E₀, μ.QSound O E₀ D b → (μ.system O F U once t).sound (Core.beside E E₀) B ≤ b q d h from ⟨main, fun ν H => by
    have := main _ H
    rwa [Nizk.System.sound, Env.Pr, Math.law_beside, ← Nizk.rom_law] at this⟩
  intro E₀ H
  have pl := (counted_via c (f := swap) (a' := Sum.elim Qrom.all a) (o' := Sum.elim Qrom.all fun _ => false) (k := 1)
    (fun | .inl _ | .inr _ => ⟨le_rfl, fun _ => trivial⟩) fun | .inl _, u | .inr _, u => ⟨u, le_rfl, fun _ => trivial⟩).map
    fun x => (U.st x.1, x.2)
  rw [one_mul, one_mul] at pl
  refine le_trans ?_ (H G RG E a _ q d h tab pl)
  rw [Nizk.System.sound, Env.Pr, law_swap, via_bind, cheats, bind_map_left]
  refine pr_bind_mono _ _ fun x s => ?_
  simp only [via_bind, own_swap, Ending.system]
  split_ifs with e
  · simp only [bind_eq, lawWith_bind, Common.mean_bind]
    exact mean_mono _ fun r _ => by
      simpa [lawWith, Prog.via, pure] using ind_mono fun k => ⟨k.1, dooms _ (by simpa using k.2) _ _ e⟩
  · exact (le_of_eq (by simp [lawWith, Prog.via, pure, Core.left, bind_eq, Prog.bind])).trans zero_le
end Vrf.Vole
