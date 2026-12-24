import ServiceChild.KeyedSteps
/-! rt is computed by |D| passes, so the finder runs on it. un reads a number back from its word. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.CachedHistory
open Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (un : W → U) (k0 : W) (D : List (Safe.Call W))
def under (ks : List W) (c : Safe.Call W) : Bool := let k := c.2.getD 0 k0; c = dg o k (c.2.getD 1 k0) (un (c.2.getD 2 k0)) ∧ k ∈ ks
def keys : Nat → List W | 0 => [k0] | n + 1 => k0 :: (D.filter (under o un k0 (keys n))).map (hc o)
def rtc : List (Safe.Call W) := let ks := keys o un k0 D D.length; D.filter fun c => c.1 ≠ 1044 ∨ under o un k0 ks c
variable {o un k0 D}
theorem keys_rt : ∀ {n k}, k ∈ keys o un k0 D n → Rt o k0 D k
  | 0, _, m => mem_singleton.1 m ▸ .top
  | n + 1, _, m => by
    obtain rfl | m := mem_cons.1 m; exact .top
    obtain ⟨c, u, rfl⟩ := mem_map.1 m; have ⟨a, b⟩ := mem_filter.1 u; have b := of_decide_eq_true b
    rw [b.1] at a ⊢; exact (keys_rt b.2).dn a
theorem casc_suf {c} : ∀ {l}, c ∈ cascC o k0 l → ∃ r, cascC o k0 r <+ cascC o k0 l ∧ hc o c = casc o k0 r
  | x :: l, m => (mem_cons.1 m).elim (fun e => ⟨x :: l, .refl _, e ▸ rfl⟩) fun m => let ⟨r, a, b⟩ := casc_suf m; ⟨r, a.cons _, b⟩
theorem casc_nd : ∀ {l}, cascC o k0 l ⊆ D → ∃ r, cascC o k0 r ⊆ D ∧ (cascC o k0 r).Nodup ∧ casc o k0 l = casc o k0 r
  | [], s => ⟨[], s, .nil, rfl⟩
  | x :: l, s => by
    have s := cons_subset.1 s; obtain ⟨r, a, b, e⟩ := casc_nd s.2; rw [casc, e]; rw [e] at s
    by_cases m : dg o (casc o k0 r) x.1 x.2 ∈ cascC o k0 r
    · obtain ⟨t, u, v⟩ := casc_suf m; exact ⟨t, Subset.trans u.subset a, b.sublist u, v⟩
    · exact ⟨x :: r, cons_subset.2 ⟨s.1, a⟩, nodup_cons.2 ⟨m, b⟩, rfl⟩
variable (hu : ∀ w, un ((val o).n w) = w)
include hu
theorem under_dg {ks k g w} (m : k ∈ ks) : under o un k0 ks (dg o k g w) = true := decide_eq_true ⟨by simp [dg, hu], m⟩
theorem casc_keys : ∀ {l n}, cascC o k0 l ⊆ D → (cascC o k0 l).length ≤ n → casc o k0 l ∈ keys o un k0 D n
  | [], 0, _, _ | [], _ + 1, _, _ => .head _
  | _ :: _, _ + 1, s, e => have s := cons_subset.1 s; .tail _ (mem_map_of_mem (mem_filter.2 ⟨s.1, under_dg hu (casc_keys s.2 (Nat.le_of_succ_le_succ e))⟩))
theorem rtc_eq : rtc o un k0 D = rt o k0 D := filter_congr fun c _ => decide_eq_decide.2 <| or_congr_right ⟨fun b => have b := of_decide_eq_true b; ⟨_, _, _, b.1, keys_rt b.2⟩, by
  rintro ⟨_, g, w, rfl, l, s, rfl⟩; obtain ⟨r, a, b, e⟩ := casc_nd s; exact under_dg hu (e ▸ casc_keys hu a (subperm_of_subset b a).length_le)⟩
end LedgerRules.ChainCircuits.CachedHistory
#print axioms LedgerRules.ChainCircuits.CachedHistory.rtc_eq
