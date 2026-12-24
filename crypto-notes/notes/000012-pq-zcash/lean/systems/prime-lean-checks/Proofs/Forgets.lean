import LedgerSpec.CoinSet
import Proofs.ProofBase
/-! Forgets. -/
namespace PrimeDesign.InputForget
def strip (b : Nat × Body) : Nat × Body := (b.1, { b.2 with eff := { b.2.eff with ins := [] } })
structure Rel {Hi : Hist} (v u : View Hi) : Prop where
  st : v.st = u.st
  ow : v.owed = u.owed
  ar : v.arch = u.arch
  ln : v.ch.len = u.ch.len
  al : v.ch.all.map strip = u.ch.all.map strip
variable {c : Cfg} {Hi : Hist} {acc : W → W → Str → Bool} {E : Env} {C : Ev → Prop}
theorem pool_strip (ch : Chain) : ch.pool = (Chain.mk 0 (ch.all.map strip)).pool := by
  simp only [Chain.pool, Chain.bodies, List.filter_map, List.map_map]; rfl
theorem step1 {v u u' : View Hi} {s : Str} (R : Rel v u) (h1 : Ok E C (block c Hi acc u s) u') : ∃ v', Ok E C (onto c Hi acc v s) v' ∧ Rel v' u' := by
  obtain ⟨st, ⟨ln, al⟩, ow, ar⟩ := v
  obtain ⟨h2, h3, h4, h5, h6⟩ := R
  simp only at h2 h3 h4 h5 h6; subst h2 h3 h4 h5
  have e : (al.map fun b => (b.1, { b.2 with eff := { b.2.eff with ins := [] } })) = u.ch.all.map strip := h6
  simp only [onto, e]
  simp only [block, ok_bind, ok_get, ok_need, ok_pure] at h1 ⊢
  obtain ⟨txs, p, ids, i, _, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, r, hr, t, ht, rfl⟩ := h1
  refine ⟨_, ⟨txs, p, ids, i, (), ⟨a1, a2, a3, a4, a5, ?_, ?_, a8⟩, r, hr, t, ht, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
  · intro b hb
    simp only [Chain.bodies, List.mem_filter, List.mem_map] at hb
    obtain ⟨⟨x, hx, rfl⟩, ho⟩ := hb
    exact a6 x (List.mem_filter.mpr ⟨hx, ho⟩)
  · rw [List.flatMap_append] at a7 ⊢
    have : (u.ch.all.map strip).flatMap (fun b => b.2.eff.ins.map (·.id)) = [] := by
      rw [List.flatMap_map]; exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    rw [this]; exact (List.nodup_append.mp a7).2.1
  · simp only [List.map_append, List.map_map]; rfl
theorem steps : ∀ {bs : List Str} {v u u' : View Hi}, Rel v u → Ok E C (bs.foldlM (block c Hi acc) u) u' → ∃ v', Ok E C (bs.foldlM (onto c Hi acc) v) v' ∧ Rel v' u'
  | [], v, _, _, R, h1 => by simp only [List.foldlM_nil, ok_pure] at h1 ⊢; exact ⟨v, rfl, h1 ▸ R⟩
  | _ :: _, _, _, _, R, h1 => by
    simp only [List.foldlM_cons, ok_bind] at h1 ⊢
    obtain ⟨_, h2, h3⟩ := h1; obtain ⟨w, h4, R'⟩ := step1 R h2; obtain ⟨z, h5, R''⟩ := steps R' h3
    exact ⟨z, ⟨w, h4, h5⟩, R''⟩
theorem forgets0 {bs : List Str} {u : View Hi} (h1 : (validate c Hi acc bs).run E = some u) :
    ∃ v ∈ (forget c Hi acc bs).run E, v.st = u.st ∧ v.owed = u.owed ∧ v.ch.pool = u.ch.pool := by
  have h2 : Ok E (fun _ => True) (validate c Hi acc bs) u := ⟨h1, fun _ _ => trivial⟩
  simp only [validate, ok_bind] at h2; obtain ⟨s, hs, h3⟩ := h2
  obtain ⟨v, h4, R⟩ := steps ⟨rfl, rfl, rfl, rfl, rfl⟩ h3
  have : Ok E (fun _ => True) (forget c Hi acc bs) v := by simp only [forget, ok_bind]; exact ⟨s, hs, h4⟩
  exact ⟨v, this.1, R.st, R.ow, by rw [pool_strip, pool_strip u.ch, R.al]⟩
theorem forgets (hist : Cfg → Hist) : Forgets hist := fun _ _ _ _ _ => forgets0
end PrimeDesign.InputForget
