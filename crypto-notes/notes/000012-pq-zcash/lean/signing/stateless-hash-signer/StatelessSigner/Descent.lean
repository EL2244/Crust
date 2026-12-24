import StatelessSigner.RangeInterface
/-! digits_incomparable and the descent lemma. -/
open Finset BigOperators
namespace HashSigs
namespace Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y)
theorem digits_incomparable {y y' : Y} (hy : π.inD y) (hy' : π.inD y') (h : ∀ i < π.v, π.digit y' i ≤ π.digit y i) :
    y' = y := by
  apply π.digit_inj
  intro i hi
  exact (Finset.sum_eq_sum_iff_of_le (fun i hi => h i (mem_range.1 hi))).1 (hy'.trans hy.symm) i
    (mem_range.2 hi)

theorem div_pow_lt {x c n j : ℕ} (hx : x < 2 ^ (c + n)) (hj : j ≤ n) : x / 2 ^ j < 2 ^ (c + (n - j)) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  have : c + (n - j) + j = c + n := by omega
  rwa [this]

variable (h : Addr Γ → List Val → Out) (σ : Raw Γ Val) (V : Addr Γ → Out) (S : Sec → Val)
/-- Vf evaluates (T, M) to o, at an address in range. -/
def evOf (E : Ev Γ Val) (T : Addr Γ) (M : List Val) (o : Out) : Prop :=
  π.ok T ∧ (T, M) ∈ E ∧ h T M = o
variable {π h σ V S} {E : Ev Γ Val}

theorem noInner (hI : ¬ π.abs.Inner V S (π.evOf h E)) {T M} (ho : π.ok T) (hE : (T, M) ∈ E)
    (hh : π.hit V T (h T M)) (hop : ∀ c ∈ π.kids T, ¬ π.hid V c) (hl : M.length = (π.kids T).length) :
    M = π.graph.msg V S T := by
  by_contra hne
  exact hI ⟨T, M, _, ⟨ho, hE, rfl⟩, hh, hop, hl, hne⟩

theorem climb_down (hI : ¬ π.abs.Inner V S (π.evOf h E)) (ad : ℕ → ℕ → Addr Γ) (path x o) (n : ℕ)
    (hk : ∀ j β, π.kids (ad (j + 1) β) = [.inl (ad j (2 * β)), .inl (ad j (2 * β + 1))])
    (hp : ∀ j β, ¬ π.hid V (.inl (ad j β)))
    (hok : ∀ j ≤ n, π.ok (ad j (x / 2 ^ j)))
    (hc : ∀ j < n, ∀ β o, π.tr o = π.tr (V (ad j β)) → π.hit V (ad j β) o)
    (hE : π.climbT h ad path x o n ⊆ E)
    (hh : π.hit V (ad n (x / 2 ^ n)) (π.climb h ad path x o n)) : π.hit V (ad 0 x) o := by
  induction n with
  | zero => simpa [climb] using hh
  | succ n ih =>
    have hE' : π.climbT h ad path x o (n + 1) = π.climbT h ad path x o n ++
        [(ad (n + 1) (x / 2 ^ (n + 1)), pair (x / 2 ^ n) (π.tr (π.climb h ad path x o n)) (path n))] := by
      simp only [climbT, List.range_succ, List.map_append]; rfl
    rw [hE'] at hE
    apply ih (fun j hj => hok j (by omega)) (fun j hj => hc j (by omega))
      (fun _ hx => hE (List.mem_append_left _ hx))
    apply hc n (by omega)
    have := noInner hI (hok (n + 1) le_rfl) (hE (List.mem_append_right _ (List.mem_singleton.2 rfl))) hh
      (by rw [hk]; intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> exact hp _ _)
      (by rw [hk]; unfold pair; split_ifs <;> rfl)
    have hd : x / 2 ^ (n + 1) = x / 2 ^ n / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    simp only [Graph.msg, graph, hk, List.map_cons, List.map_nil, Graph.cell, pair, hd] at this
    split_ifs at this with hb
    · have e : 2 * (x / 2 ^ n / 2) = x / 2 ^ n := by omega
      rw [e] at this; exact (List.cons.inj this).1
    · have e : 2 * (x / 2 ^ n / 2) + 1 = x / 2 ^ n := by omega
      rw [e] at this; exact (List.cons.inj (List.cons.inj this).2).1

/-- A walk from position p that ends at x_0 starts at x_p with p ≤ a_i, or passes the edge. -/
theorem walk_down (hI : ¬ π.abs.Inner V S (π.evOf h E)) (hC : ¬ π.abs.EdgeChain V (π.evOf h E))
    {l α i} (h1 : l < π.L) (h2 : α < 2 ^ π.cum (l + 1)) (h3 : i < π.v) (p : ℕ) (hp : p ≤ π.w) (z)
    (hE : π.walkT h l α i p z ⊆ E) (hw : π.walk h l α i p z = π.graph.cell V S (π.xc l α i 0)) :
    p ≤ π.dgt V l α i ∧ z = π.graph.cell V S (π.xc l α i p) := by
  induction p generalizing z with
  | zero => exact ⟨Nat.zero_le _, hw⟩
  | succ p ih =>
    obtain ⟨ha, hz⟩ := ih (by omega) _ (fun _ hx => hE (List.mem_cons_of_mem _ hx)) hw
    have hok : π.ok (.chain l α i p) := ⟨h1, h2, h3, hp⟩
    have hh : π.hit V (.chain l α i p) (h (.chain l α i p) [z]) := by
      refine ⟨fun e => (by cases e), ?_⟩
      rw [hz, xc, if_pos (show p < π.w from hp)]; rfl
    have hm := hE (List.mem_cons_self ..)
    by_cases hlt : π.dgt V l α i < p + 1
    · refine (hC ⟨_, z, _, ⟨hok, hm, rfl⟩, hh, fun hx => ?_, _, List.mem_singleton.2 rfl,
        (π.hid_xc V hp).2 hlt, ?_⟩).elim
      · exact absurd hx.1 (by omega)
      · rintro s hs ⟨I, j, J, rfl⟩; exact π.xc_ne_fors hs
    · refine ⟨by omega, ?_⟩
      have := noInner hI hok hm hh
        (by intro c hc; rw [List.mem_singleton.1 hc, π.hid_xc V hp]; exact hlt) rfl
      exact (List.cons.inj this).1

theorem root_ne_top (l α) : π.root (l + 1) α ≠ π.top := by
  unfold root top; split_ifs <;> simp
theorem hit_root {l α o} (e : π.tr o = π.tr (V (π.root (l + 1) α))) : π.hit V (π.root (l + 1) α) o := by
  have := root_ne_top (π := π) l α
  revert this e; unfold root; split_ifs <;> exact fun e hn => ⟨fun x => absurd x hn, e⟩

theorem layer_down (hI : ¬ π.abs.Inner V S (π.evOf h E)) (hC : ¬ π.abs.EdgeChain V (π.evOf h E))
    {l α o} (h1 : l < π.L) (h2 : α < 2 ^ π.cum (l + 1)) (hE : π.layerT h σ l α o ⊆ E)
    (hD : π.inD (π.yv h σ l α o))
    (hh : π.hit V (π.root l (α / 2 ^ π.hs l)) (π.layer h σ l α o)) : π.hit V (π.root (l + 1) α) o := by
  rw [root, if_pos h1] at hh
  have h2' := h2; rw [cum_succ] at h2'
  have a1 := climb_down hI (.node l) _ _ _ _ (fun _ _ => rfl) (fun _ _ => id)
    (fun j hj => ⟨h1, hj, div_pow_lt h2' hj⟩)
    (fun j hj β o e => ⟨fun x => (by cases x; omega), e⟩)
    (fun x hx => hE (by simp [layerT, hx])) hh
  have hlen : (π.endsV h σ l α o).length = (π.ends l α).length := by simp [endsV, ends]
  have a2 := noInner hI (T := .node l 0 α) ⟨h1, Nat.zero_le _, h2'⟩ (hE (by simp [layerT])) a1
    (by intro c hc; rcases List.mem_cons.1 hc with rfl | hc
        · exact id
        · exact π.hid_ends V (List.mem_of_mem_drop hc))
    (by simp [leafM, kids, hlen])
  obtain ⟨a3, a4⟩ := List.cons.inj a2
  have a5 := noInner hI (T := .leaf0 l α) ⟨h1, h2⟩ (hE (by simp [layerT])) ⟨fun x => (by cases x), a3⟩
    (fun c hc => π.hid_ends V (List.mem_of_mem_take hc)) (by simp [kids, hlen])
  have a6 : π.endsV h σ l α o = (π.ends l α).map (π.graph.cell V S) := by
    rw [← List.take_append_drop π.sp (π.endsV h σ l α o), a5, a4, ← List.take_append_drop π.sp (π.ends l α),
      List.map_append, List.take_append_drop]; rfl
  have a7 : ∀ i < π.v, π.digit (π.yv h σ l α o) i ≤ π.dgt V l α i := by
    intro i hi
    refine (walk_down hI hC h1 h2 hi _ (π.digit_le _ _) (σ.xs l i) (fun x hx => hE ?_) ?_).1
    · simp only [layerT, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
      exact .inr (.inl ⟨i, hi, hx⟩)
    · simp only [endsV, ends, List.map_map] at a6
      exact List.map_inj_left.1 a6 i (List.mem_range.2 hi)
  apply hit_root
  have a8 : π.hit V (.dg l α (σ.ctr l)) (h (.dg l α (σ.ctr l)) [π.tr o]) := by
    cases hg : π.gs V l α with
    | none =>
      simp only [dgt, hg, Nat.le_zero] at a7
      have := π.d_pos
      rw [← hD, Finset.sum_eq_zero (fun i hi => a7 i (mem_range.1 hi))] at this; omega
    | some γ =>
      simp only [dgt, hg] at a7
      exact ⟨γ, hg, π.digits_incomparable (π.win_sum _ (List.find?_some (p := fun γ => π.win (π.dig (V (.dg l α γ)))) hg)) hD a7⟩
  have a9 := noInner hI (T := .dg l α (σ.ctr l)) ⟨h1, h2⟩ (hE (by simp [layerT])) a8
    (by intro c hc; rw [List.mem_singleton.1 hc]; exact π.hid_root V _ _) rfl
  exact (List.cons.inj a9).1

theorem up_down (hI : ¬ π.abs.Inner V S (π.evOf h E)) (hC : ¬ π.abs.EdgeChain V (π.evOf h E))
    (l : ℕ) (h1 : l ≤ π.L) {α o} (h2 : α < 2 ^ π.cum l) (hE : π.upT h σ l α o ⊆ E)
    (hu : π.up h σ (V π.top) l α o) : π.hit V (π.root l α) o := by
  induction l generalizing α o with
  | zero =>
    have : α = 0 := by simpa [cum] using h2
    subst this
    rw [root, if_pos π.L_pos]; exact (π.abs.hit_top V o).2 hu
  | succ l ih =>
    refine layer_down hI hC h1 h2 (fun _ hx => hE (List.mem_append_left _ hx)) hu.1
      (ih (by omega) ?_ (fun _ hx => hE (List.mem_append_right _ hx)) hu.2)
    rw [cum_succ] at h2; simpa using div_pow_lt h2 le_rfl

variable (π h σ V S)
/-- Descent under the key's own parameter. It holds for any table V with V top = vk. -/
theorem descent (D : Out) (hv : π.vfD h σ (V π.top) D) :
    π.abs.Desc V S (π.evOf h (π.trace h σ D)) D := by
  by_cases hI : π.abs.Inner V S (π.evOf h (π.trace h σ D)); · exact .inl hI
  by_cases hC : π.abs.EdgeChain V (π.evOf h (π.trace h σ D)); · exact .inr (.inl hC)
  refine .inr (.inr ?_)
  have a1 := up_down hI hC π.L le_rfl (π.idx_lt D) (fun _ hx => List.mem_append_right _ hx) hv
  rw [root, if_neg (lt_irrefl _)] at a1
  have a2 := noInner hI (T := .fkey (π.idx D)) (π.idx_lt D) (by simp [trace, forsT]) a1
    (by intro c hc; simp only [kids, List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc; exact id)
    (by simp [froots, kids])
  rintro s ⟨i, hi, rfl⟩
  simp only [froots, Graph.msg, graph, kids, List.map_map] at a2
  have a3 := List.map_inj_left.1 a2 i (List.mem_range.2 hi)
  have hJ := π.lf_lt D i
  have sub : ∀ x ∈ (Addr.fnode (π.idx D) i 0 (π.lf D i), [σ.fs i]) ::
      π.climbT h (.fnode (π.idx D) i) (σ.fp i) (π.lf D i) (π.fleafO h σ D i) π.a, x ∈ π.trace h σ D :=
    fun x hx => List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hx⟩))
  refine ⟨σ.fs i, _, ⟨⟨π.idx_lt D, hi, Nat.zero_le _, hJ⟩, sub _ (List.mem_cons_self ..), rfl⟩, ?_⟩
  refine climb_down hI (.fnode (π.idx D) i) (σ.fp i) _ _ π.a (fun _ _ => rfl) (fun _ _ => id)
    (fun j hj => ⟨π.idx_lt D, hi, hj, by simpa using div_pow_lt (c := 0) (by simpa using hJ) hj⟩)
    (fun j hj β o e => ⟨fun x => (by cases x), e⟩) (fun x hx => sub x (List.mem_cons_of_mem _ hx))
    ⟨fun x => (by cases x), ?_⟩
  rw [Nat.div_eq_of_lt hJ]; exact a3

/-- The last evaluation of an accepting run is at the top address and gives vk. -/
theorem up_last (vk) (l : ℕ) {α o} (h2 : α < 2 ^ π.cum (l + 1)) (hu : π.up h σ vk (l + 1) α o) :
    ∃ M, (π.upT h σ (l + 1) α o).getLast? = some (π.top, M) ∧ M.length = (π.kids π.top).length ∧
      h π.top M = vk := by
  induction l generalizing α o with
  | zero =>
    have h3 : α < 2 ^ π.hs 0 := by simpa [cum] using h2
    have hu2 : π.layer h σ 0 α o = vk := hu.2
    unfold layer at hu2
    simp only [upT, List.append_nil, layerT, top]
    cases hh : π.hs 0 with
    | zero =>
      have : α = 0 := by simpa [hh] using h3
      subst this
      rw [hh] at hu2
      exact ⟨_, by rw [List.getLast?_append]; rfl, by simp [leafM, kids, endsV, ends], hu2⟩
    | succ n =>
      rw [hh] at hu2 h3
      simp only [climb, Nat.div_eq_of_lt h3] at hu2
      refine ⟨_, ?_, ?_, hu2⟩
      · simp only [climbT, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          Nat.div_eq_of_lt h3, ← List.cons_append, ← List.append_assoc, List.getLast?_concat]
      · unfold pair; split_ifs <;> rfl
  | succ l ih =>
    rw [cum_succ] at h2
    obtain ⟨M, e1, e2⟩ := ih (by simpa using div_pow_lt h2 le_rfl) hu.2
    refine ⟨M, ?_, e2⟩
    rw [upT, List.getLast?_append, e1]; rfl
theorem vf_last (vk D) (hv : π.vfD h σ vk D) :
    ∃ M, (π.trace h σ D).getLast? = some (π.top, M) ∧ M.length = (π.kids π.top).length ∧
      h π.top M = vk := by
  obtain ⟨l, hl⟩ : ∃ l, π.L = l + 1 := ⟨π.L - 1, by have := π.L_pos; omega⟩
  have h2 : π.idx D < 2 ^ π.cum π.L := π.idx_lt D
  unfold vfD at hv; unfold trace
  rw [hl] at hv h2 ⊢
  obtain ⟨M, e1, e2⟩ := π.up_last h σ vk l h2 hv
  exact ⟨M, by rw [List.getLast?_append, e1]; rfl, e2⟩
end Par
end HashSigs
