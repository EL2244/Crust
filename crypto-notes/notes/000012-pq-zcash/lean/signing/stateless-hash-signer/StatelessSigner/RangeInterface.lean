import StatelessSigner.Scheme
/-! The scheme meets the abstract interface; restriction to the addresses in range. -/
open Finset BigOperators
namespace HashSigs
namespace Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y)
theorem hid_xc (V) {l α i p} (hp : p ≤ π.w) : π.hid V (π.xc l α i p) ↔ π.dgt V l α i < p := by
  unfold xc; split_ifs with h
  · simp [hid, h]
  · have : p = π.w := by omega
    simp [hid, this]
theorem hid_root (V) (l α) : ¬ π.hid V (.inl (π.root l α)) := by
  unfold root; split_ifs <;> simp [hid]
theorem hid_ends (V) {l α c} (h : c ∈ π.ends l α) : ¬ π.hid V c := by
  obtain ⟨i, _, rfl⟩ := π.mem_ends h
  rw [π.hid_xc V (Nat.zero_le _)]; omega
theorem hid_kid {V T c} (h : c ∈ π.kids T) (hc : π.hid V c) :
    (∃ l α i p, T = .chain l α i p ∧ c = π.xc l α i (p + 1)) ∨
    ∃ I i J, T = .fnode I i 0 J ∧ c = .inr (.fors I i J) := by
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
  · exact .inl ⟨_, _, _, _, rfl, List.mem_singleton.1 h⟩
  · exact absurd hc (π.hid_ends V (List.mem_of_mem_take h))
  · rcases List.mem_cons.1 h with rfl | h
    · exact hc.elim
    · exact absurd hc (π.hid_ends V (List.mem_of_mem_drop h))
  · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact hc.elim
  · rw [List.mem_singleton.1 h] at hc; exact absurd hc (π.hid_root V _ _)
  · exact .inr ⟨_, _, _, rfl, List.mem_singleton.1 h⟩
  · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact hc.elim
  · simp only [kids, List.mem_map] at h
    obtain ⟨i, _, rfl⟩ := h; exact hc.elim
theorem gs_congr {V V' : Addr Γ → Out} {l α} (h : ∀ γ, V' (.dg l α γ) = V (.dg l α γ)) :
    π.gs V' l α = π.gs V l α := by simp only [gs, h]
theorem dgt_congr {V V' : Addr Γ → Out} {l α} (h : ∀ γ, V' (.dg l α γ) = V (.dg l α γ)) (i) :
    π.dgt V' l α i = π.dgt V l α i := by simp only [dgt, π.gs_congr h, h]
theorem dgt_le (V l α i) : π.dgt V l α i ≤ π.w := by
  unfold dgt; split
  · omega
  · exact π.digit_le _ _
theorem xc_ne_fors {l α i p I j J} : π.xc l α i p ≠ .inr (.fors I j J) := by
  unfold xc; split_ifs <;> simp

def abs : Abs (Addr Γ) Sec Val Out where
  toGraph := π.graph
  top := π.top
  hid := π.hid
  hit := π.hit
  isF s := ∃ I i J, s = .fors I i J
  sel := π.sel
  leaf s := match s with
    | .fors I i J => .fnode I i 0 J
    | _ => π.top
  sel_F := by rintro D s ⟨i, _, rfl⟩; exact ⟨_, _, _, rfl⟩
  leaf_kids := by rintro s ⟨I, i, J, rfl⟩; rfl
  leaf_only := by
    rintro s T ⟨I, i, J, rfl⟩ h
    rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
    · exact absurd (List.mem_singleton.1 h).symm π.xc_ne_fors
    · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_take h); exact absurd h.symm π.xc_ne_fors
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_drop h); exact absurd h.symm π.xc_ne_fors
    · simp [graph, kids] at h
    · simp [graph, kids] at h
    · cases List.mem_singleton.1 h; rfl
    · simp [graph, kids] at h
    · simp [graph, kids] at h
  hid_F := by rintro V s ⟨I, i, J, rfl⟩; trivial
  hid_single := by
    intro V T c h hc
    rcases π.hid_kid h hc with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl
  hid_up := by
    intro V T h
    rcases T with ⟨l, α, i, p⟩ | _ | _ | _ | _ | _ <;> try exact h.elim
    refine ⟨π.xc l α i (p + 1), List.mem_singleton.2 rfl, ?_, ?_⟩
    · rw [π.hid_xc V h.2]; exact Nat.lt_succ_of_lt h.1
    · rintro s hs ⟨I, j, J, rfl⟩; exact π.xc_ne_fors hs
  hid_congr := by
    intro V V' h
    have hd := fun l α i => π.dgt_congr (fun γ => h (.dg l α γ) id) i
    funext c
    rcases c with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [hid, hd]
  hit_congr := by
    intro V V' T h hT
    have hg := fun l α => π.gs_congr (fun γ => h (.dg l α γ) id)
    have hd := fun l α γ => h (.dg l α γ) id
    funext o
    rcases T with _ | _ | _ | _ | _ | _ <;> simp only [hit, hg, hd, h _ hT]
  top_open := by
    intro V c h hc
    rcases π.hid_kid h hc with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  hit_top := by
    intro V o
    exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, congrArg _ h⟩⟩
  hit_edge := by
    intro V T c o h hc
    rcases π.hid_kid h hc with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> simp [hit, top, graph]

theorem cum_succ (l) : π.cum (l + 1) = π.cum l + π.hs l := Finset.sum_range_succ _ _
theorem cum_zero : π.cum 0 = 0 := rfl
theorem cum_mono {l l'} (h : l ≤ l') : π.cum l ≤ π.cum l' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)
def okC : Addr Γ ⊕ Sec → Prop := Sum.elim π.ok π.okS
theorem ok_xc {l α i} (p) (h1 : l < π.L) (h2 : α < 2 ^ π.cum (l + 1)) (h3 : i < π.v) :
    π.okC (π.xc l α i p) := by
  unfold xc; split_ifs with h
  · exact ⟨h1, h2, h3, h⟩
  · exact ⟨h1, h2, h3⟩
theorem ok_root {l α} (h1 : l ≤ π.L) (h2 : α < 2 ^ π.cum l) : π.ok (π.root l α) := by
  unfold root; split_ifs with h
  · exact ⟨h, le_rfl, by simpa using h2⟩
  · have : l = π.L := by omega
    subst this; exact h2
theorem ok_top : π.ok π.top := ⟨π.L_pos, le_rfl, by positivity⟩
theorem ok_kids {T c} (hT : π.ok T) (h : c ∈ π.kids T) : π.okC c := by
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
  · rw [List.mem_singleton.1 h]; exact π.ok_xc _ hT.1 hT.2.1 hT.2.2.1
  · obtain ⟨i, hi, rfl⟩ := π.mem_ends (List.mem_of_mem_take h); exact π.ok_xc _ hT.1 hT.2 hi
  · have h2 : β < 2 ^ π.cum (l + 1) := by rw [cum_succ]; exact hT.2.2
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨hT.1, h2⟩
    · obtain ⟨i, hi, rfl⟩ := π.mem_ends (List.mem_of_mem_drop h); exact π.ok_xc _ hT.1 h2 hi
  · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨h1, h2, h3⟩ := hT
    have : π.cum l + (π.hs l - j) = π.cum l + (π.hs l - (j + 1)) + 1 := by omega
    rcases h with rfl | rfl <;> refine ⟨h1, by omega, ?_⟩ <;> rw [this, pow_succ] <;> omega
  · rw [List.mem_singleton.1 h]; exact π.ok_root hT.1 hT.2
  · rw [List.mem_singleton.1 h]; exact ⟨hT.1, hT.2.1, hT.2.2.2⟩
  · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨h0, h1, h2, h3⟩ := hT
    have : π.a - j = π.a - (j + 1) + 1 := by omega
    rcases h with rfl | rfl <;> refine ⟨h0, h1, by omega, ?_⟩ <;> rw [this, pow_succ] <;> omega
  · simp only [kids, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h; exact ⟨hT, hi, le_rfl, by positivity⟩
theorem ok_sel {D s} (h : s ∈ π.sel D) : π.okS s := by
  obtain ⟨i, hi, rfl⟩ := h; exact ⟨π.idx_lt D, hi, π.lf_lt D i⟩
end Par
end HashSigs
