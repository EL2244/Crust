import StatelessSigner.CompressingInterface
import StatelessSigner.StepWidthLeaves
import StatelessSigner.FreeEvaluations
import StatelessSigner.ParameterSet
/-! Compressing chains: honest signatures parse; the functions cut to widths. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.Par
variable {Γ Val Out Y : Type} {π : Par Γ Val Out Y} [Inhabited Γ] [Inhabited Val]
/-- Vf on a signature evaluates honest messages at addresses in range. -/
theorem honest_trace {h V S D b} (hV : ∀ T, V T = h T (π.graph.msg V S T)) (hs : π.signT V S D = some b) :
    ∀ e ∈ π.trace h b.raw D, π.ok e.1 ∧ e.2 = π.graph.msg V S e.1 := by
  unfold signT at hs
  split_ifs at hs with hg
  cases hs
  have cl : ∀ (ad : ℕ → ℕ → Addr Γ) (path x n),
      (∀ j β, π.kids (ad (j + 1) β) = [.inl (ad j (2 * β)), .inl (ad j (2 * β + 1))]) →
      (∀ j ≤ n, π.ok (ad j (x / 2 ^ j))) → (∀ j < n, path j = π.tr (V (ad j (sib (x / 2 ^ j))))) →
      ∀ e ∈ π.climbT h ad path x (V (ad 0 x)) n, π.ok e.1 ∧ e.2 = π.graph.msg V S e.1 := by
    intro ad path x n a b c e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hj
    refine ⟨b _ this, ?_⟩
    rw [climb_ok hV ad path x j a fun i hi => c i (by omega), c j this]
    have hd : x / 2 ^ (j + 1) = x / 2 ^ j / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    simp only [Graph.msg, graph, a, List.map_cons, List.map_nil, Graph.cell, pair, hd, sib]
    split_ifs with hb
    · rw [show 2 * (x / 2 ^ j / 2) = x / 2 ^ j by omega]
    · rw [show 2 * (x / 2 ^ j / 2) + 1 = x / 2 ^ j by omega, show 2 * (x / 2 ^ j / 2) = x / 2 ^ j - 1 by omega]
  have wk : ∀ l α i p, π.okS (.start l α i) → p ≤ π.dgt V l α i → ∀ e ∈ π.walkT h l α i p (π.graph.cell V S (π.xc l α i p)),
      π.ok e.1 ∧ e.2 = π.graph.msg V S e.1 := by
    intro l α i p ho
    induction p with
    | zero => intro _ e he; cases he
    | succ p ih =>
      intro hp e he
      have hw : p < π.w := hp.trans (π.dgt_le _ _ _ _)
      have e1 : h (.chain l α i p) [π.graph.cell V S (π.xc l α i (p + 1))] = _ := (hV (.chain l α i p)).symm
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨⟨ho.1, ho.2.1, ho.2.2, hw⟩, rfl⟩
      · refine ih (by omega) e ?_
        rw [show π.xc l α i p = .inl (.chain l α i p) from if_pos hw]; rw [e1] at he; exact he
  generalize hσ : Body.raw (π := π) _ = σ
  have f1 : ∀ i < π.k, σ.fs i = S (.fors (π.idx D) i (π.lf D i)) := fun i hi => by simp [← hσ, Body.raw, hi]
  have f2 : ∀ i < π.k, ∀ j < π.a, σ.fp i j = π.tr (V (.fnode (π.idx D) i j (sib (π.lf D i / 2 ^ j)))) :=
    fun i hi j hj => by simp [← hσ, Body.raw, hi, hj]
  have h1 : ∀ l < π.L, π.gs V l (π.al (π.idx D) (l + 1)) = some (σ.ctr l) :=
    fun l hl => by simp [← hσ, Body.raw, hl]
  have h2 : ∀ l < π.L, ∀ i < π.v, σ.xs l i = π.graph.cell V S
      (π.xc l (π.al (π.idx D) (l + 1)) i (π.dgt V l (π.al (π.idx D) (l + 1)) i)) :=
    fun l hl i hi => by simp [← hσ, Body.raw, hl, hi]
  have h3 : ∀ l < π.L, ∀ j < π.hs l,
      σ.path l j = π.tr (V (.node l j (sib (π.al (π.idx D) (l + 1) / 2 ^ j)))) :=
    fun l hl j hj => by simp [← hσ, Body.raw, hl, hj]
  have f3 : ∀ i < π.k, π.fleafO h σ D i = V (.fnode (π.idx D) i 0 (π.lf D i)) := fun i hi => by
    rw [fleafO, f1 i hi]; exact (hV (.fnode (π.idx D) i 0 (π.lf D i))).symm
  have hI : π.idx D < 2 ^ π.cum π.L := π.idx_lt D
  have f5 : π.froots h σ D = π.graph.msg V S (.fkey (π.idx D)) := by
    simp only [froots, Graph.msg, graph, kids, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [f3 i hi, climb_ok hV (.fnode (π.idx D) i) _ _ _ (fun _ _ => rfl) (f2 i hi),
      Nat.div_eq_of_lt (π.lf_lt D i)]; rfl
  have f4 : h (.fkey (π.idx D)) (π.froots h σ D) = V (.fkey (π.idx D)) := by rw [f5, ← hV]
  have up : ∀ l ≤ π.L, ∀ e ∈ π.upT h σ l (π.al (π.idx D) l) (V (π.root l (π.al (π.idx D) l))),
      π.ok e.1 ∧ e.2 = π.graph.msg V S e.1 := by
    intro l
    induction l with
    | zero => intro _ e he; cases he
    | succ l ih =>
      intro hl e he
      have ha := al_lt hI hl
      set α := π.al (π.idx D) (l + 1)
      have hy0 : h (.dg l α (σ.ctr l)) [π.tr (V (π.root (l + 1) α))] = _ := (hV (.dg l α (σ.ctr l))).symm
      have hy : ∀ i, π.digit (π.yv h σ l α (V (π.root (l + 1) α))) i = π.dgt V l α i := fun i => by
        rw [yv, hy0]; simp only [dgt, α, h1 l hl]
      have he' : π.endsV h σ l α (V (π.root (l + 1) α)) = (π.ends l α).map (π.graph.cell V S) := by
        simp only [endsV, ends, List.map_map]
        refine List.map_congr_left fun i hi => ?_
        rw [hy, h2 l hl i (List.mem_range.1 hi)]
        exact walk_ok hV _ _ _ _ (π.dgt_le _ _ _ _)
      have h0 : h (.leaf0 l α) ((π.endsV h σ l α (V (π.root (l + 1) α))).take π.sp) = V (.leaf0 l α) := by
        rw [he', ← List.map_take]; exact (hV (.leaf0 l α)).symm
      have hm : h (.node l 0 α) (π.leafM h σ l α (V (π.root (l + 1) α))) = V (.node l 0 α) := by
        rw [hV (.node l 0 α), leafM, h0, he', ← List.map_drop]; rfl
      rw [upT, layer, layerT, hm, climb_ok hV (.node l) _ _ _ (fun _ _ => rfl) (h3 l hl), al_succ hl] at he
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range] at he
      rcases he with rfl | (⟨i, hi, he⟩ | rfl | rfl | he) | he
      · exact ⟨⟨hl, ha⟩, rfl⟩
      · rw [hy, h2 l hl i hi] at he; exact wk _ _ _ _ ⟨hl, ha, hi⟩ le_rfl e he
      · exact ⟨⟨hl, ha⟩, by rw [he', ← List.map_take]; rfl⟩
      · exact ⟨⟨hl, Nat.zero_le _, π.cum_succ l ▸ ha⟩, by rw [leafM, h0, he', ← List.map_drop]; rfl⟩
      · exact cl (.node l) _ _ _ (fun _ _ => rfl) (fun j hj => ⟨hl, hj, div_pow_lt (π.cum_succ l ▸ ha) hj⟩)
          (h3 l hl) e he
      · refine ih (by omega) e ?_
        rwa [root, if_pos (show l < π.L from hl)]
  intro e he
  simp only [trace, forsT, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with (⟨i, hi, rfl | he⟩ | rfl) | he
  · exact ⟨⟨hI, hi, Nat.zero_le _, π.lf_lt D i⟩, by rw [f1 i hi]; rfl⟩
  · rw [f3 i hi] at he
    exact cl (.fnode (π.idx D) i) _ _ _ (fun _ _ => rfl) (fun j hj => ⟨hI, hi, hj, by
      simpa using div_pow_lt (c := 0) (by simpa using π.lf_lt D i) hj⟩) (f2 i hi) e he
  · exact ⟨hI, f5⟩
  · refine up π.L le_rfl e ?_
    rwa [show π.al (π.idx D) π.L = π.idx D by simp [al], root, if_neg (lt_irrefl _), ← f4]
variable {U Seed K P O M R C : Type}
theorem sign_parses (F : FnsC π Seed K P O M R) (s o m σ) (h : F.sign s o m = some σ) :
    π.Vf F.Hc F.H8 (F.vk s) m σ ∧ F.parses (F.vk s) m σ := by
  refine ⟨sign_ok _ _ _ _ _ _ _ h, ?_⟩
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  intro e he
  obtain ⟨a, c⟩ := honest_trace (π.graph.tab_eq _ _) hb e he
  rw [c, π.code_ok a, FnsC.wfm]
  show List.Forall₂ _ _ ((π.kids e.1).map _)
  rw [← π.kidsF_val ⟨e.1, a⟩, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
  rintro (x | x) _
  · show F.wid _ (π.tr (π.graph.tab _ _ x.1)); rw [Graph.tab_eq, FnsC.Hc, π.code_val]; exact F.H_wid _ _ _
  · show F.wid _ (π.extS _ x.1); rw [extS, dite_eq_left x.2]; exact F.B_wid _ _
/-- keep i cuts a word to the width of position i; the digest is the value of width 0. -/
structure Widths (W : π.WideC) where
  keep : ℕ → Val → Val
  keep_keep : ∀ i x, keep i (keep i x) = keep i x
  dv_inj : ∀ x x', W.dv (keep 0 x) = W.dv (keep 0 x') → keep 0 x = keep 0 x'
def posA : Addr Γ → ℕ
  | .chain _ _ _ p => p
  | _ => 0
def posS (w : ℕ) : Sec → ℕ
  | .start .. => w
  | _ => 1
variable {W : π.WideC} (w : Widths W)
/-- A step to position p keeps the width of p; starts have the top width, FORS secrets width 1;
the top output is kept whole. -/
noncomputable def Widths.fns (B11 : Seed → K × K × P) (B9 : K → π.SecF → Val) (B12 : K → O × M → R)
    (H : P → π.AdF → List Val → Out) (H8 : P → R → Out → M → Out) : FnsC π Seed K P O M R where
  B11 := B11
  B9 k s := w.keep (posS π.w s.1) (B9 k s)
  B12 := B12
  H p T x := if T.1 = π.top then H p T x else W.lift (w.keep (posA T.1) (π.tr (H p T x)))
  H8 := H8
  wid c x := match c with
    | .inl T => T.1 = π.top ∨ w.keep (posA T.1) x = x
    | .inr s => w.keep (posS π.w s.1) x = x
  H_wid p T x := by
    by_cases h : T.1 = π.top
    · exact .inl h
    · refine .inr ?_; rw [if_neg h, W.tr_lift, w.keep_keep]
  B_wid _ _ := w.keep_keep _ _
  H_4 := by
    rintro p ⟨T, _⟩ ⟨T', _⟩ x x' ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
    simp only [top, reduceCtorEq, if_false, W.dig_tr, W.tr_lift]; exact w.dv_inj _ _
variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R]
  [Fintype Val] [Fintype C] [Inhabited R] [Nonempty Seed] [Nonempty K] [Nonempty C]
theorem fns_msE (B11 B9 B12 H H8) (A : ForgerC π U Seed K P O M R C) (z : Γ) (k) :
    (setupC W (w.fns B11 B9 B12 H H8) A z).B9 k =
      MarkingChances.Setup.sec ((setupC W (w.fns B11 B9 B12 H H8) A z).msE w.keep) (B9 k) := by
  funext ⟨s, hs⟩
  unfold MarkingChances.Setup.sec MarkingChances.Setup.msE
  cases s
  · rw [if_neg (by rintro ⟨_, _, _, ⟨⟩⟩)]; rfl
  · rw [if_pos ⟨_, _, _, rfl⟩]; rfl
end HashSigs.Par
