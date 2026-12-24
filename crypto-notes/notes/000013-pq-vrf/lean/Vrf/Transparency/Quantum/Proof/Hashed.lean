import Vrf.Transparency.Quantum.Proof.Lists
import Vrf.Transparency.Quantum.Proof.Joins
import Vrf.Transparency.Main.Quantum
import Vrf.Transparency.Main.AesSystem
import Vrf.Qrom.Witness.Trees
/-! Soundness, hiding and counts for the directory on hashed trees. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
namespace Trees
section List
variable {F : Whole} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z} (U : L.Use Wit)
theorem finite_points [Finite L.St] [Finite F.P] : Finite (Pt (S := (wrap F L).S) L.rel (wrap F L).X) :=
  @Qrom.Normal.Trees.Witness.finite_pt _ _ _ ‹_› (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite (Fin 2 → F.G.K))) ‹_› (inferInstanceAs (Finite (Option _)))
theorem fine [Finite L.St] (p : Covered F) (f : Fit F L) : (wrap F L).Fine :=
  have := p.nodes
  ⟨p.exact, f.graded p.toSized, finite_points, trivial, p.covers⟩
theorem salted_le (p : Covered F) (stuck Wk n W' : ℝ) : salted (card (wrap F L).Seed) (16 / card (wrap F L).Seed ^ 2) (wrap F L).classes
    (wrap F L).co.load stuck Wk n (meet (wrap F L).sa (wrap F L).co n W') ≤ hideErr stuck Wk n := by
  have s : (card F.Seed : ℝ) = 2 ^ 128 := by exact_mod_cast p.seed
  have t : (card F.z.Sent : ℝ) = 2 ^ 128 := by exact_mod_cast p.sent
  have c : (2 : ℝ) ^ 256 ≤ card F.Com := by exact_mod_cast p.com
  have l : ((F.tree.1.leaves ++ F.tree.2.leaves).length : ℝ) ≤ 2 ^ 15 := by
    exact_mod_cast F.formed.1.length_le_card.trans ((card_leaves ..).trans_le p.leaves)
  have b : ((card F.Seed).choose 5 : ℝ) ≤ (card F.Seed : ℝ) ^ 5 / 120 := by
    simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 5 (card F.Seed)
  have cl : (wrap F L).classes ≤ 1 / 2 ^ 231 := by
    show (card F.z.Sent : ℝ) * (F.tree.1.leaves ++ F.tree.2.leaves).length * (card F.Seed).choose 5 *
      (1 / (card F.Com : ℝ) ^ 4 + (16 / (card F.Seed : ℝ) ^ 2) ^ 4) ≤ _
    rw [s] at b; rw [t, s]
    generalize hN : (2 : ℝ) ^ 128 = N at *
    have N0 : 0 < N := hN ▸ by positivity
    have c' : N ^ 2 ≤ card F.Com := by rw [← hN, ← pow_mul]; exact c
    calc _ ≤ N * 2 ^ 15 * (N ^ 5 / 120) * (1 / (N ^ 2) ^ 4 + (16 / N ^ 2) ^ 4) := by gcongr
      _ = 2 ^ 15 * 65537 / 120 / N ^ 2 := by field_simp; ring
      _ ≤ _ := by rw [← hN]; norm_num
  have r : √(Wk * (16 / ((2 : ℝ) ^ 128) ^ 2)) = 4 * √Wk / 2 ^ 128 := by
    rw [show (16 : ℝ) / (2 ^ 128) ^ 2 = (4 / 2 ^ 128) ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have m : meet (wrap F L).sa (wrap F L).co n W' = n ^ 2 / 2 / 2 ^ 128 := (add_zero _).trans (congrArg (n ^ 2 / 2 / ·) t)
  rw [salted, m, hideErr, show (card (wrap F L).Seed : ℝ) = 2 ^ 128 from s, r, show (wrap F L).co.load = 0 from rfl, mul_zero, Real.sqrt_zero]
  have : (1 : ℝ) / 2 ^ 230 = 2 * (1 / 2 ^ 231) := by norm_num
  have e : n ^ 2 / 2 ^ 127 = 4 * (n ^ 2 / 2 / 2 ^ 128) := by ring
  linarith [mul_div_assoc 8 (√Wk) (2 ^ 128), mul_div_assoc 4 (√Wk) (2 ^ 128)]
theorem pr_rom {G Z : Type} {RG : G → Type} {V : Z → Type} (E : Env G RG) (ν : (z : Z) → PMF (V z)) (p : World RG V Prop) :
    (Core.beside E (.random ν)).Pr p = (rom E ν).Pr p := by rw [Env.Pr, Math.law_beside, ← rom_law]; rfl
theorem lawful_of {X : Space (S := (wrap F L).S)} {Tr e C sa co} (K : Faker (Vole.hashed (R := L.rel) (X := X) Tr e C sa co)) (T : Ops.Tells _ K) (once once' t c)
    (H : (Vole.hashed Tr e C sa co).Small) (hn : ∀ σ π, (K.note σ π).Calls (fun _ => true) (2 * (wrap F L).S.width))
    (hc : C.counters = c) {r} (hr : nv (wrap F L).S L.rel ≤ r) :
    Lawful ((Vole.hashed Tr e C sa co).system K U.outer once t) ((blank U).tester T once') (r + 2 * c) r r := by
  have a := H.lawful K hn U.outer once t (r + 2 * c) r ((le_nv ..).trans hr) (by
    show _ + 2 * C.counters ≤ _
    unfold nv at hr; unfold Shape.width
    omega)
  refine ⟨a.plain, a.prove, a.verify, fun s u => ?_⟩
  simp only [Blank.tester]
  split
  · trivial
  · exact Law.calls_map.2 (Law.calls_mono (H.keep K _) hr)
theorem finite_answers {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (z : Pt R X) : Finite z.Ans := inferInstance
theorem list_hides [Finite L.St] (p : Covered F) (f : Fit F L) (nz : U.Nonzero) {r} (hr : z.steps.length ≤ r) :
    Hides U.system (tester U) (.random Pt.law) false fun q d h n =>
      hideErr F.faker.stuck (Core.work q d h) n + chained (r + 3) (2 ^ 256) (Core.work q d h) n := fun G RG E wit B q d h n s v pl => by
  have H := (wholeSalted _ (fine p f)).2
  unfold Whole.QHides at H
  refine (hides_of U nz _ F.t H G RG E wit B q d h n s v pl).trans (add_le_add (salted_le p ..) ?_)
  have D : (2 : ℝ) ^ 256 ≤ card F.z.D := by exact_mod_cast p.digest
  have k : ((z.steps.length + 3 : ℕ) : ℝ) ≤ (r + 3 : ℕ) := by exact_mod_cast Nat.add_le_add_right hr 3
  have := Qrom.work_nonneg q d h
  show chained (z.steps.length + 3) (card F.z.D) _ _ ≤ _
  unfold chained; gcongr
theorem list_hides_running [Finite L.St] (p : Covered F) (f : Fit F L) (nz : U.Nonzero) (w : Writes F L) :
    Hides (U.running w) (testerRunning U w) (.random Pt.law) false fun q d h n => hideErr F.faker.stuck (Core.work q d h) n :=
  fun G RG E wit B q d h n s v pl => by
  have H := (wholeSalted _ (fine p f)).1 w
  unfold Whole.QHides at H
  exact (hides_of U nz _ F.t H G RG E wit B q d h n s v pl).trans (salted_le p ..)
end List
theorem work_le {q d h a b : ℕ} (e : a ≤ b) : Core.work q d (h + 2 * a) ≤ Core.work q d (h + 2 * b) := by
  unfold Core.work; gcongr
theorem chain_mono {W W' ε M : ℝ} {J J' : ℕ} (h0 : 0 ≤ W) (h : W ≤ W') (hM : 0 < M) (hJ : J ≤ J') :
    Select.chainBound W ε M J ≤ Select.chainBound W' ε M J' := by
  have := h0.trans h
  have a : (1 + 8 * W ^ 2 / M) ^ J ≤ (1 + 8 * W' ^ 2 / M) ^ J' :=
    (pow_le_pow_left₀ (by positivity) (by gcongr) _).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hJ)
  unfold Select.chainBound; gcongr
end Trees
open Trees
theorem hashedDigests : Digests := fun F Key Pub U Y S I _ C e rel J r p hJ => by
  have := p.nodes
  have st (i) : Finite (((J i).live F).lists C).St := have := (hJ i).1; inferInstanceAs (Finite {_s : (J i).A.St // _})
  have fit (i) := ((J i).live F).fit e p.two
  have nvr := nv_le (F := F) fun i => (hJ i).2
  obtain ⟨a, b, c⟩ := joinsPost S _ I rel (fun i => (J i).piece F e) (fun i => tester (use F e (J i)))
    fun i => ⟨finite_points (L := ((J i).live F).lists C), finite_answers⟩
  refine ⟨?_, fun keep => ?_, c _ _ _ fun i => lawful_of _ _ _ _ _ _ _ (wrap F _).small (fun σ π => ((wrap F _).small.labels σ π).2) rfl (nvr i)⟩
  · have := a (fun _ q d h => let W := Core.work q d (h + 2 * calls F r)
      W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4)) (fun _ q d h => by
        have := Qrom.work_nonneg q d (h + 2 * calls F r); unfold Select.chainBound; positivity) fun i G RG E a B q d h tab cnt => by
      refine (pr_rom ..).trans_le ((theorem1Quantum F _ _ _ _ _ _ _ _ G RG E a B q d h p.toSized (fit i)
        (((J i).live F).use_reads _ _) tab cnt).trans ?_)
      have w := work_le (q := q) (d := d) (h := h) (nvr i)
      exact add_le_add (div_le_div_of_nonneg_right w (by positivity))
        (chain_mono (Qrom.work_nonneg ..) w (by positivity) (Nat.add_le_add_right (hJ i).2 4))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; exact this
  · have := b (fun _ q d h n => hideErr F.faker.stuck (Core.work q d h) n + chained (r + 3) (2 ^ 256) (Core.work q d h) n)
      (fun i => list_hides (use F e (J i)) p (fit i) (((J i).live F).use_nonzero _ _ (·.2)) (hJ i).2) keep
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; exact this
theorem hashedRunning : Running := fun F Key Pub U Y S I _ C e rel J w r p hJ => by
  have := p.nodes
  have st (i) : Finite (((J i).live F).lists C).St := have := (hJ i).1; inferInstanceAs (Finite {_s : (J i).A.St // _})
  have fit (i) := ((J i).live F).fit e p.two
  have nvr := nv_le (F := F) fun i => (hJ i).2
  have sm (i) := small_running (S := (wrap F _).S) (w i) (wrap F (((J i).live F).lists C)).small
  obtain ⟨a, b, c⟩ := joinsPost S _ I rel (fun i => runningPiece F e (J i) (w i)) (fun i => testerRunning (use F e (J i)) (w i))
    fun i => ⟨finite_points (L := ((J i).live F).lists C), finite_answers⟩
  refine ⟨?_, fun keep => ?_, c _ _ _ fun i => lawful_of _ _ _ _ _ _ _ (sm i) (fun σ π => ((sm i).labels σ π).2) rfl (nvr i)⟩
  · have := a (fun _ q d h => 3 * Core.work q d (h + 2 * calls F r) / 2 ^ 128) (fun _ q d h => by
        have := Qrom.work_nonneg q d (h + 2 * calls F r); positivity) fun i G RG E a B q d h tab cnt => by
      refine (pr_rom ..).trans_le ((theorem1Running F _ _ _ _ _ _ _ _ (w i) G RG E a B q d h p.toSized (fit i)
        (((J i).live F).use_reads _ _) tab cnt).trans ?_)
      have w := work_le (q := q) (d := d) (h := h) (nvr i)
      simp only [Vole.work]
      gcongr
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; exact this
  · have := b (fun _ q d h n => hideErr F.faker.stuck (Core.work q d h) n)
      (fun i => list_hides_running (use F e (J i)) p (fit i) (((J i).live F).use_nonzero _ _ (·.2)) (w i)) keep
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; exact this
theorem Trees.relabel_count {P P' ι : Type} (f : P → P') (hid : ι → Prop) (t : Tr P ι) : (Tr.relabel f t).count hid = t.count hid := by
  induction t with
  | leaf => rfl
  | node p l r a b => simp only [Tr.relabel, Tr.count, Tr.leaves, Tr.relabel_spec, a, b]; congr
theorem coveredAt : CoveredAt := fun c t b hb => by
  have D : 2 ^ 256 ≤ card (Bits (Fin b)) := by rw [card_fun, ZMod.card, card_fin]; exact Nat.pow_le_pow_right two_pos hb
  have l : ∑ i : Fin 11, 2 ^ (Crt.depth 11 121 i - 1 + 1) ≤ 2 ^ 15 := by decide
  obtain ⟨p, p', n⟩ := paddedSized c t
  refine ⟨⟨{ p with digest := D }, rfl, inferInstance, l⟩, ⟨{ p' with digest := D }, rfl, inferInstance, l⟩,
    fun dm g cap r => ⟨n dm g cap r, ?_⟩⟩
  rw [stuck, stuck]
  have : Fits _ (covering (padded dm g cap c t) b).tree cap = Fits _ (padded dm g cap c t).tree cap :=
    funext fun x => by simp only [Fits, relabel_count]
  exact congrArg (fun f => (1 - valid _ (padded dm g cap c t).z f) ^ c) this
end Vrf.Transparency.Post
