import Vrf.Transparency.Statement.Published
import Vrf.Transparency.Proof.Histories.Agreement
import Vrf.Nizk.Main
/-! # The audit with hashes that are not fixed before the run -/
noncomputable section
namespace Vrf.Transparency.Agreement.Published
open Game Classical Common Vrf.Nizk Merkle
variable {G₀ U Y Key Pub Pk D N P : Type} {R₀ : G₀ → Type} {L : Labelling R₀ U Y Key Pub} {pub : Pk → Pub} {T : Tree Pk Y D N}
  {l : List (Says U Y Pub × P)}
/-- The same hashes on keys that the statements name, and those of `a` on the others. -/
def within (l : List (Says U Y Pub × P)) (pub : Pk → Pub) (a x : Pk) : Pub := if pub x ∈ l.flatMap (·.1.pubs) then pub x else pub a
theorem named {s : Says U Y Pub} (h : s ∈ l.map (·.1)) {p} (m : p ∈ s.pubs) : p ∈ l.flatMap (·.1.pubs) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact List.mem_flatMap.2 ⟨x, hx, m⟩
theorem within_eq {s : Says U Y Pub} (h : s ∈ l.map (·.1)) {a x} (m : pub x ∈ s.pubs) : within l pub a x = pub x := if_pos (named h m)
theorem looks {root u a} (b) (h : Looks pub T (l.map (·.1)) root u a) : Looks (within l pub b) T (l.map (·.1)) root u a := by
  obtain ⟨⟨r, hr, m⟩, c⟩ := h
  exact ⟨⟨r, by rwa [within_eq hr (by simp [Says.pubs])], m⟩, c⟩
theorem safe {root u a} (h : Looks pub T (l.map (·.1)) root u a) {w : List (Key × Key)} (nb : ∀ b ∈ pairs l w, ¬ Holds L T b)
    (pks : List Pk) : ∀ b ∈ Agreement.pairs pks (keys w), ¬ Agreement.Holds L (within l pub a.1) T b := by
  intro b hb
  obtain ⟨⟨x, k⟩, m, rfl⟩ := List.mem_map.1 hb
  obtain ⟨⟨r, hr, -⟩, -⟩ := h
  have : within l pub a.1 x ∈ l.flatMap (·.1.pubs) := by
    unfold within; split_ifs with c
    exacts [c, named hr (by simp [Says.pubs])]
  exact nb (.inl (_, k)) (List.mem_map_of_mem (List.pair_mem_product.2 ⟨this, (List.pair_mem_product.1 m).2⟩))
theorem agree_proof : Agree := by
  intro G₀ G U Y Key Pub Pk D N Z P K R₀ R V L T Γ E
  refine ⟨fun B => ⟨fun h0 => wins_le' E h0 _ _ fun o w e ⟨pub, a, a', ne⟩ => by_contra fun no => ne ?_, costs_same⟩,
    fun B => ⟨fun inj ap h0 => wins_le' E h0 _ _ fun o w e ⟨⟨pub, au, le, a, a'⟩, ne⟩ => by_contra fun no => ne ?_, costs_same⟩⟩
  · simp only [not_exists, not_and, List.forall_mem_append] at no
    obtain ⟨nb, nt⟩ := no
    rw [List.forall_mem_map] at nt
    have nb := safe a nb [o.a.1]
    have a := looks o.a.1 a
    have a' := looks o.a.1 a'
    rw [← e] at a a'
    have pk : o.a.1 = o.a'.1 := (Point.root.inj ((clean nt).inj _ (.head _) _ (.head _) (a.2.2.2.trans a'.2.2.2.symm))).1
    obtain ⟨k, m, op, l⟩ := a.key
    obtain ⟨k', m', op', l'⟩ := a'.key
    rw [← pk] at op' l'
    obtain rfl := same_key nb (.head _) m m' op op'
    exact (one_root_proof _ _ _ _ T _ _ _ _ _ a.2 a'.2 (l.symm.trans l') nt).2
  · simp only [not_exists, not_and, List.forall_mem_append, List.map_append] at no
    obtain ⟨nb, n1, n2⟩ := no
    rw [List.forall_mem_map] at n1 n2
    have nb := safe a nb ((List.range (o.e' + 1)).map o.pk)
    have au : o.Audited (within o.proofs pub o.a.1) T (o.proofs.map (·.1)) :=
      ⟨au.distinct, au.root, au.grows, fun i hi rows hr => ⟨(au.rotates i hi rows hr).1, fun r m => by
        obtain ⟨l, hl, m⟩ := (au.rotates i hi rows hr).2 r m
        exact ⟨l, by rwa [within_eq hl (by simp [Says.pubs]), within_eq hl (by simp [Says.pubs])], m⟩⟩⟩
    have a := looks o.a.1 a
    have a' := looks o.a.1 a'
    rw [← e] at au a a'
    have s v := shows (v := v) au nb ap le a n1
    have s' v := shows (v := v) au nb ap le_rfl a' n2
    have fw v (h : o.a.2.leaf = some v) := (s' v).2 (forward inj au nb le le_rfl ((s v).1 h))
    exact ⟨fw, fun all => Option.ext fun v => ⟨fw v, fun h => (s v).2 (backward inj au nb le le_rfl all ((s' v).1 h))⟩⟩
end Vrf.Transparency.Agreement.Published
