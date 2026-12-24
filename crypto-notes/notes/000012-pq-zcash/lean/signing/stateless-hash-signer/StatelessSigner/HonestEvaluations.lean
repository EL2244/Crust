import StatelessSigner.Correctness
/-! The evaluations of Vf on an honest signature return public values of the table. -/
open Finset BigOperators
namespace HashSigs.Par
variable {Γ Val Out Y : Type} {π : Par Γ Val Out Y}
variable {h : Addr Γ → List Val → Out} {σ : Raw Γ Val} {V : Addr Γ → Out} {S : Sec → Val}
variable (π h V) in
def Hon (e : Addr Γ × List Val) : Prop := π.ok e.1 ∧ ¬ π.hid V (.inl e.1) ∧ h e.1 e.2 = V e.1
theorem climb_hon (hV : ∀ T, V T = h T (π.graph.msg V S T)) (ad : ℕ → ℕ → Addr Γ) (path x) (n : ℕ)
    (hk : ∀ j β, π.kids (ad (j + 1) β) = [.inl (ad j (2 * β)), .inl (ad j (2 * β + 1))])
    (hp : ∀ j < n, path j = π.tr (V (ad j (sib (x / 2 ^ j)))))
    (hh : ∀ j β, ¬ π.hid V (.inl (ad j β))) (hok : ∀ j ≤ n, π.ok (ad j (x / 2 ^ j))) :
    ∀ e ∈ π.climbT h ad path x (V (ad 0 x)) n, π.Hon h V e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  have hj := List.mem_range.1 hj
  exact ⟨hok _ hj, hh _ _, climb_ok hV ad path x (j + 1) hk fun i hi => hp i (by omega)⟩
theorem walk_hon (hV : ∀ T, V T = h T (π.graph.msg V S T)) {l α i} (h1 : l < π.L)
    (h2 : α < 2 ^ π.cum (l + 1)) (h3 : i < π.v) (p) (hp : p ≤ π.dgt V l α i) :
    ∀ e ∈ π.walkT h l α i p (π.graph.cell V S (π.xc l α i p)), π.Hon h V e := by
  have := π.dgt_le V l α i
  induction p with
  | zero => simp [walkT]
  | succ p ih =>
    have e : h (.chain l α i p) [π.graph.cell V S (π.xc l α i (p + 1))] = V (.chain l α i p) :=
      (hV (.chain l α i p)).symm
    rw [walkT, e]
    refine List.forall_mem_cons.2 ⟨⟨⟨h1, h2, h3, by omega⟩, fun k => by have := k.1; omega, e⟩, ?_⟩
    have := ih (by omega)
    rwa [show π.xc l α i p = .inl (.chain l α i p) from if_pos (by omega)] at this
theorem up_hon (hV : ∀ T, V T = h T (π.graph.msg V S T)) {I} (hI : I < 2 ^ π.cum π.L)
    (h1 : ∀ l < π.L, π.gs V l (π.al I (l + 1)) = some (σ.ctr l))
    (h2 : ∀ l < π.L, ∀ i < π.v, σ.xs l i = π.graph.cell V S
      (π.xc l (π.al I (l + 1)) i (π.dgt V l (π.al I (l + 1)) i)))
    (h3 : ∀ l < π.L, ∀ j < π.hs l, σ.path l j = π.tr (V (.node l j (sib (π.al I (l + 1) / 2 ^ j)))))
    (l) (hl : l ≤ π.L) : ∀ e ∈ π.upT h σ l (π.al I l) (V (π.root l (π.al I l))), π.Hon h V e := by
  induction l with
  | zero => simp [upT]
  | succ l ih =>
    have hα := al_lt hI hl
    set α := π.al I (l + 1)
    have hy : π.yv h σ l α (V (π.root (l + 1) α)) = π.dig (V (.dg l α (σ.ctr l))) :=
      congrArg π.dig (hV (.dg l α (σ.ctr l))).symm
    have hg := h1 l hl
    have hd : ∀ i, π.dgt V l α i = π.digit (π.dig (V (.dg l α (σ.ctr l)))) i := fun i => by
      simp only [dgt, α, hg]
    have he : π.endsV h σ l α (V (π.root (l + 1) α)) = (π.ends l α).map (π.graph.cell V S) := by
      simp only [endsV, ends, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      rw [hy, h2 l hl i (List.mem_range.1 hi), ← hd]
      exact walk_ok hV _ _ _ _ (π.dgt_le _ _ _ _)
    have hm : h (.node l 0 α) (π.leafM h σ l α (V (π.root (l + 1) α))) = V (.node l 0 α) := by
      rw [hV (.node l 0 α), leafM, he, ← List.map_take, ← List.map_drop]
      congr 2
      exact congrArg π.tr (hV (.leaf0 l α)).symm
    have hok : ∀ j ≤ π.hs l, π.ok (.node l j (α / 2 ^ j)) := fun j hj =>
      ⟨hl, hj, div_pow_lt (π.cum_succ l ▸ hα) hj⟩
    rw [upT]
    refine List.forall_mem_append.2 ⟨?_, ?_⟩
    · rw [layerT, hm]
      refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨⟨⟨hl, hα⟩, id, (hV (.dg l α (σ.ctr l))).symm⟩, ?_⟩,
        List.forall_mem_cons.2 ⟨⟨⟨hl, hα⟩, id, ?_⟩, List.forall_mem_cons.2 ⟨⟨by simpa using hok 0 (by omega), id, hm⟩,
          climb_hon hV (.node l) _ _ _ (fun _ _ => rfl) (h3 l hl) (fun _ _ => id) hok⟩⟩⟩
      · intro e he
        obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
        have hi := List.mem_range.1 hi
        rw [hy, h2 l hl i hi, ← hd] at he
        exact walk_hon hV hl hα hi _ le_rfl e he
      · show h _ (List.take _ _) = _
        rw [he, ← List.map_take]; exact (hV (.leaf0 l α)).symm
    · rw [layer, hm, climb_ok hV (.node l) _ _ _ (fun _ _ => rfl) (h3 l hl), al_succ hl]
      have := ih (by omega)
      rwa [root, if_pos (show l < π.L from hl)] at this
variable [Inhabited Γ] [Inhabited Val]
theorem trace_hon (hV : ∀ T, V T = h T (π.graph.msg V S T)) {D b} (hs : π.signT V S D = some b) :
    ∀ e ∈ π.trace h b.raw D, π.Hon h V e := by
  unfold signT at hs
  split_ifs at hs with hg
  cases hs
  have hf : ∀ σ : Raw Γ Val, (∀ i < π.k, σ.fs i = S (.fors (π.idx D) i (π.lf D i))) →
      (∀ i < π.k, ∀ j < π.a, σ.fp i j = π.tr (V (.fnode (π.idx D) i j (sib (π.lf D i / 2 ^ j))))) →
      h (.fkey (π.idx D)) (π.froots h σ D) = V (.fkey (π.idx D)) ∧ ∀ e ∈ π.forsT h σ D, π.Hon h V e := by
    intro σ a b
    have fl : ∀ i < π.k, π.fleafO h σ D i = V (.fnode (π.idx D) i 0 (π.lf D i)) := fun i hi => by
      rw [fleafO, a i hi]; exact (hV (.fnode (π.idx D) i 0 (π.lf D i))).symm
    have fk : h (.fkey (π.idx D)) (π.froots h σ D) = V (.fkey (π.idx D)) := by
      rw [hV (.fkey _)]; congr 1
      simp only [froots, Graph.msg, graph, kids, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      rw [fl i hi, climb_ok hV (.fnode (π.idx D) i) _ _ _ (fun _ _ => rfl) (b i hi),
        Nat.div_eq_of_lt (π.lf_lt D i)]; rfl
    refine ⟨fk, List.forall_mem_append.2 ⟨fun e he => ?_, List.forall_mem_singleton.2 ⟨π.idx_lt D, id, fk⟩⟩⟩
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨⟨π.idx_lt D, hi, Nat.zero_le _, π.lf_lt D i⟩, id, fl i hi⟩
    · rw [fl i hi] at he
      refine climb_hon hV (.fnode (π.idx D) i) _ _ _ (fun _ _ => rfl) (b i hi) (fun _ _ => id) (fun j hj =>
        ⟨π.idx_lt D, hi, hj, ?_⟩) e he
      simpa using div_pow_lt (c := 0) (by simpa using π.lf_lt D i) hj
  rw [trace]
  refine List.forall_mem_append.2 ⟨(hf _ (fun i hi => by simp [Body.raw, hi])
    (fun i hi j hj => by simp [Body.raw, hi, hj])).2, ?_⟩
  rw [(hf _ (fun i hi => by simp [Body.raw, hi]) (fun i hi j hj => by simp [Body.raw, hi, hj])).1]
  have e : π.al (π.idx D) π.L = π.idx D := by simp [al]
  have := fun σ a b c => up_hon (σ := σ) hV (π.idx_lt D) a b c π.L le_rfl
  rw [e, root, if_neg (lt_irrefl _)] at this
  apply this
  · intro l hl; simp [Body.raw, hl]
  · intro l hl i hi; simp [Body.raw, hl, hi]
  · intro l hl j hj; simp [Body.raw, hl, hj]
end HashSigs.Par
