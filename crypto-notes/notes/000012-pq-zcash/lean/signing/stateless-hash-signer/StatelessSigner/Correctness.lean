import StatelessSigner.Descent
/-! Correctness, the number of evaluations, and: a signature holds public values and opened secrets only. -/
open Finset BigOperators
namespace HashSigs
namespace Par
variable {Γ Val Out Y : Type} {π : Par Γ Val Out Y}
variable {h : Addr Γ → List Val → Out} {σ : Raw Γ Val} {V : Addr Γ → Out} {S : Sec → Val}

theorem climb_ok (hV : ∀ T, V T = h T (π.graph.msg V S T)) (ad : ℕ → ℕ → Addr Γ) (path x) (n : ℕ)
    (hk : ∀ j β, π.kids (ad (j + 1) β) = [.inl (ad j (2 * β)), .inl (ad j (2 * β + 1))])
    (hp : ∀ j < n, path j = π.tr (V (ad j (sib (x / 2 ^ j))))) :
    π.climb h ad path x (V (ad 0 x)) n = V (ad n (x / 2 ^ n)) := by
  induction n with
  | zero => simp [climb]
  | succ n ih =>
    rw [climb, ih (fun j hj => hp j (by omega)), hp n (by omega), hV (ad (n + 1) _)]
    congr 1
    have hd : x / 2 ^ (n + 1) = x / 2 ^ n / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    simp only [Graph.msg, graph, hk, List.map_cons, List.map_nil, Graph.cell, pair, hd, sib]
    split_ifs with hb
    · have e : 2 * (x / 2 ^ n / 2) = x / 2 ^ n := by omega
      rw [e]
    · have e : 2 * (x / 2 ^ n / 2) + 1 = x / 2 ^ n := by omega
      have e' : 2 * (x / 2 ^ n / 2) = x / 2 ^ n - 1 := by omega
      rw [e, e']
theorem walk_ok (hV : ∀ T, V T = h T (π.graph.msg V S T)) (l α i p) (hp : p ≤ π.w) :
    π.walk h l α i p (π.graph.cell V S (π.xc l α i p)) = π.graph.cell V S (π.xc l α i 0) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [walk, ← ih (by omega)]; congr 1
    rw [show π.xc l α i p = .inl (.chain l α i p) from if_pos hp]
    exact congrArg π.tr (hV (.chain l α i p)).symm
theorem al_succ {I l} (hl : l < π.L) : π.al I (l + 1) / 2 ^ π.hs l = π.al I l := by
  unfold al
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  have := π.cum_mono (show l + 1 ≤ π.L from hl)
  have := π.cum_succ l
  congr 2; omega
theorem al_lt {I l} (hI : I < 2 ^ π.cum π.L) (hl : l ≤ π.L) : π.al I l < 2 ^ π.cum l := by
  unfold al
  have := π.cum_mono hl
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [show π.cum l + (π.cum π.L - π.cum l) = π.cum π.L by omega]
theorem up_ok (hV : ∀ T, V T = h T (π.graph.msg V S T)) {I} (hI : I < 2 ^ π.cum π.L)
    (h1 : ∀ l < π.L, π.gs V l (π.al I (l + 1)) = some (σ.ctr l))
    (h2 : ∀ l < π.L, ∀ i < π.v, σ.xs l i = π.graph.cell V S
      (π.xc l (π.al I (l + 1)) i (π.dgt V l (π.al I (l + 1)) i)))
    (h3 : ∀ l < π.L, ∀ j < π.hs l, σ.path l j = π.tr (V (.node l j (sib (π.al I (l + 1) / 2 ^ j)))))
    (l) (hl : l ≤ π.L) : π.up h σ (V π.top) l (π.al I l) (V (π.root l (π.al I l))) := by
  induction l with
  | zero =>
    have : π.al I 0 = 0 := by simpa [cum] using al_lt hI hl
    rw [this, root, if_pos π.L_pos]; rfl
  | succ l ih =>
    set α := π.al I (l + 1)
    have hy : π.yv h σ l α (V (π.root (l + 1) α)) = π.dig (V (.dg l α (σ.ctr l))) :=
      congrArg π.dig (hV (.dg l α (σ.ctr l))).symm
    have hg := h1 l hl
    have he : π.endsV h σ l α (V (π.root (l + 1) α)) = (π.ends l α).map (π.graph.cell V S) := by
      simp only [endsV, ends, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hd : π.dgt V l α i = π.digit (π.dig (V (.dg l α (σ.ctr l)))) i := by
        simp only [dgt, α, hg]
      rw [hy, h2 l hl i (List.mem_range.1 hi), ← hd]
      exact walk_ok hV _ _ _ _ (π.dgt_le _ _ _ _)
    have hm : h (.node l 0 α) (π.leafM h σ l α (V (π.root (l + 1) α))) = V (.node l 0 α) := by
      rw [hV (.node l 0 α), leafM, he, ← List.map_take, ← List.map_drop]
      congr 2
      exact congrArg π.tr (hV (.leaf0 l α)).symm
    refine ⟨?_, ?_⟩
    · rw [hy]
      exact π.win_sum _ (List.find?_some (p := fun γ => π.win (π.dig (V (.dg l α γ)))) hg)
    · rw [layer, hm, climb_ok hV (.node l) _ _ _ (fun _ _ => rfl) (h3 l hl), al_succ hl]
      have := ih (by omega)
      rwa [root, if_pos (show l < π.L from hl)] at this

variable [Inhabited Γ] [Inhabited Val]
theorem signT_ok (hV : ∀ T, V T = h T (π.graph.msg V S T)) {D b} (hs : π.signT V S D = some b) :
    π.vfD h b.raw (V π.top) D := by
  unfold signT at hs
  split_ifs at hs with hg
  cases hs
  have hf : ∀ σ : Raw Γ Val, (∀ i < π.k, σ.fs i = S (.fors (π.idx D) i (π.lf D i))) →
      (∀ i < π.k, ∀ j < π.a, σ.fp i j = π.tr (V (.fnode (π.idx D) i j (sib (π.lf D i / 2 ^ j))))) →
      h (.fkey (π.idx D)) (π.froots h σ D) = V (.fkey (π.idx D)) := by
    intro σ a b
    rw [hV (.fkey _)]; congr 1
    simp only [froots, Graph.msg, graph, kids, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have : π.fleafO h σ D i = V (.fnode (π.idx D) i 0 (π.lf D i)) := by
      rw [fleafO, a i hi]; exact (hV (.fnode (π.idx D) i 0 (π.lf D i))).symm
    rw [this, climb_ok hV (.fnode (π.idx D) i) _ _ _ (fun _ _ => rfl) (b i hi),
      Nat.div_eq_of_lt (π.lf_lt D i)]; rfl
  rw [vfD, hf _ (fun i hi => by simp [Body.raw, hi]) (fun i hi j hj => by simp [Body.raw, hi, hj])]
  have e : π.al (π.idx D) π.L = π.idx D := by simp [al]
  have := fun σ a b c => up_ok (σ := σ) hV (π.idx_lt D) a b c π.L le_rfl
  rw [e, root, if_neg (lt_irrefl _)] at this
  apply this
  · intro l hl; simp [Body.raw, hl]
  · intro l hl i hi; simp [Body.raw, hl, hi]
  · intro l hl j hj; simp [Body.raw, hl, hj]

/-- Correctness. -/
theorem sign_ok {P R M : Type} (H : P → Addr Γ → List Val → Out) (H8 : P → R → Out → M → Out)
    (p S r m σ) (hs : π.sign H H8 p S r m = some σ) : π.Vf H H8 (π.vkOf H p S) m σ := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hs
  exact signT_ok (π.graph.tab_eq _ _) hb
omit [Inhabited Γ] [Inhabited Val]
theorem sib_lt {x n : ℕ} (h : x < 2 ^ (n + 1)) : sib x < 2 ^ (n + 1) := by
  unfold sib; rw [pow_succ] at *; split_ifs <;> omega
/-- The signer reads addresses in range, public values and the selected secrets only. -/
theorem signT_congr {V' S'} {D} (hV : ∀ T, π.ok T → ¬ π.hid V (.inl T) → V' T = V T)
    (hS : ∀ s, π.okS s → (¬ π.hid V (.inr s) ∨ s ∈ π.sel D) → S' s = S s) :
    π.signT V' S' D = π.signT V S D := by
  have hI : π.idx D < 2 ^ π.cum π.L := π.idx_lt D
  have ha : ∀ l : Fin π.L, π.al (π.idx D) (l + 1) < 2 ^ π.cum (l + 1) := fun l => al_lt hI l.2
  have hdg : ∀ (l : Fin π.L) γ, V' (.dg l (π.al (π.idx D) (l + 1)) γ) = V (.dg l _ γ) :=
    fun l γ => hV _ ⟨l.2, ha l⟩ id
  have hg := fun l : Fin π.L => π.gs_congr (hdg l)
  have hd := fun l : Fin π.L => π.dgt_congr (hdg l)
  unfold signT
  simp only [hg, hd]
  split_ifs with hc
  swap; · rfl
  congr 2
  · funext i; exact hS _ ⟨hI, i.2, π.lf_lt D i⟩ (.inr ⟨i, i.2, rfl⟩)
  · funext i j
    refine congrArg π.tr (hV _ ⟨hI, i.2, j.2.le, ?_⟩ id)
    have := div_pow_lt (c := 0) (by simpa using π.lf_lt D i) j.2.le
    have e : π.a - j = π.a - j - 1 + 1 := by have := j.2; omega
    rw [Nat.zero_add, e] at this; rw [e]; exact sib_lt this
  · funext l i
    have h1 := π.ok_xc (π.dgt V l (π.al (π.idx D) (l + 1)) i) l.2 (ha l) i.2
    have h2 := (π.hid_xc V (π.dgt_le V l (π.al (π.idx D) (l + 1)) i)).not.2 (lt_irrefl _)
    revert h1 h2
    rcases π.xc l _ i _ with T | s <;> intro h1 h2
    · exact congrArg π.tr (hV T h1 h2)
    · exact hS s h1 (.inl h2)
  · funext l j
    refine congrArg π.tr (hV _ ⟨l.2, j.2.le, ?_⟩ id)
    have := div_pow_lt (π.cum_succ l ▸ ha l) j.2.le
    have e : π.cum l + (π.hs l - j) = π.cum l + (π.hs l - j - 1) + 1 := by have := j.2; omega
    rw [e] at this ⊢; exact sib_lt this

theorem walkT_length (l α i p z) : (π.walkT h l α i p z).length = p := by
  induction p generalizing z with
  | zero => rfl
  | succ p ih => simp [walkT, ih]
theorem upT_length {vk} (l α o) (hu : π.up h σ vk l α o) :
    (π.upT h σ l α o).length = l * (π.d + 3) + π.cum l := by
  induction l generalizing α o with
  | zero => simp [upT, cum]
  | succ l ih =>
    have : ∑ i ∈ range π.v, π.digit (π.yv h σ l α o) i = π.d := hu.1
    replace this : ((List.range π.v).map fun i => π.digit (π.yv h σ l α o) i).sum = π.d := this
    simp only [upT, List.length_append, ih _ _ hu.2, layerT, List.length_cons, List.length_flatMap,
      walkT_length, climbT, List.length_map, List.length_range, cum_succ, this]
    ring
/-- Evaluations of an accepting run, without the one of type 8. -/
theorem trace_length {vk D} (hv : π.vfD h σ vk D) :
    (π.trace h σ D).length = π.k * (π.a + 1) + 1 + π.L * (π.d + 3) + π.cum π.L := by
  simp [trace, upT_length _ _ _ hv, forsT, List.length_flatMap, climbT]
  ring
end Par
end HashSigs
