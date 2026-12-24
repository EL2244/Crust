import FeeChannel.PayerNode
import FeeChannel.HonestHosts
/-! The premise of MineH.honest on the byte node's chain (kernel): a deposit, a long payment from its change, and a short payment on the channel note of that payment. -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
section
variable (o : Ops W4) (F : Fam o P0 H0)
/-- up to height 2, a logged and mined request is funded from the pool, or spends a note that the reader finds from its seed, or the fee note or a kept output of a lower request; the one at height 2 pays short -/
def fed : Bool := (rows sc.bl).all (fun y => 2 < y.1 || sc.lg.all fun l => l.2.1.q.hd != y.2.toHd || y.2.coin != 0 ||
    (baseH o P0 (X o) (au o) (vr o) 1 (rows sc.bl) []).any (fun f => (l.2.1.q.acts true).any fun n => match f with | .hld _ w => w.2 == n | _ => false) ||
    (rows sc.bl).any fun b => b.1 < y.1 && sc.lg.any fun u => !u.1 && u.2.1.q.hd == b.2.toHd && u.2.1.c.avk o 2 u.2.1.sd == au o && (pr o F false u.2.1 u.2.2.1).any fun r =>
      r.1.1.1.ins == u.2.1.q.acts true && (r.1.1.1.chg.any (fun n => (l.2.1.q.acts true).contains (atFee n b.2.fee.toNat)) ||
        (r.1.1.1.outs.zip r.1.1.2.1).any fun x => x.2.kept && (l.2.1.q.acts true).contains x.1)) &&
  (rows sc.bl).any fun y => y.1 == 2 && y.2.coin == 0 && sc.lg.any fun l => !l.1 && l.2.1.q.hd == y.2.toHd && l.2.1.c.avk o 2 l.2.1.sd == au o &&
    (pr o F false l.2.1 l.2.2.1).any fun r => r.1.1.2.1.any fun s => s.fp != zero o && !s.first
end
theorem fed_ok : fed oM FM = true := by decide +kernel
theorem honest_ex : (∀ y ∈ rows sc.bl, y.1 ≤ 2 → ∀ q ∈ logAt oQ 2 (Lg oQ sc) (au oQ), q.hd = y.2.toHd →
      y.2.coin ≠ 0 ∨ ∃ t n, RcH oQ P0 H0 (X oQ) (au oQ) (vr oQ) 1 (rows sc.bl) [] (.hld t n) ∧ n.2 ∈ q.acts true) ∧
    ∃ y ∈ rows sc.bl, y.1 = 2 ∧ y.2.coin = 0 ∧ ∃ x ys ss r, (false, x, ys, ss) ∈ sc.lg ∧ x.q ∈ logAt oQ 2 (Lg oQ sc) (au oQ) ∧ x.q.hd = y.2.toHd ∧
      pr oQ FF false x ys = some r ∧ ∃ s ∈ r.1.1.2.1, s.fp ≠ zero oQ ∧ s.first = false := by
  have g : ∀ H e, fed _ (FK H e) = true → fed oQ FF = true := fun _ e => by subst e; exact id
  have h := g _ tb_ok fed_ok
  simp only [fed, Bool.and_eq_true, Bool.or_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq,
    contains_iff_mem] at h
  obtain ⟨h, y, my, ⟨t, z⟩, ⟨n, x, ys, ss⟩, ml, ⟨⟨rfl, hd⟩, ea⟩, r, p, s⟩ := h
  have at' {l} (m : l ∈ sc.lg) (e : l.2.1.c.avk oQ 2 l.2.1.sd = au oQ) : l.2.1.q ∈ logAt oQ 2 (Lg oQ sc) (au oQ) :=
    mem_map.2 ⟨_, mem_filter.2 ⟨mem_map_of_mem m, decide_eq_true e⟩, rfl⟩
  refine ⟨fun y my => ?_, y, my, t, z, x, ys, ss, r, ml, at' ml ea, hd, p, s⟩
  clear s p ea hd ml t z
  induction e : y.1 using Nat.strongRecOn generalizing y with
  | _ k ih =>
    subst e
    intro le q mq hq
    obtain ⟨_, m, rfl⟩ := mem_map.1 mq
    obtain ⟨l, ml, rfl⟩ := mem_map.1 (mem_filter.1 m).1
    obtain ((u | u) | ⟨f, mf, n, i, u⟩) | ⟨b, mb, lo, ⟨n, x, ys, ss⟩, mu, ⟨⟨rfl, hb⟩, ea⟩, r, p, ei, u⟩ := ((h y my).resolve_left (Nat.not_lt.2 le)) l ml
    · exact absurd hq u
    · exact .inl u
    · cases f with
      | hld t w => exact .inr ⟨t, w, .base mf, (beq_iff_eq.1 u) ▸ i⟩
      | _ => cases u
    obtain ⟨a, c⟩ := ((payer_ex.1 x ys ss r mu p b mb (by rw [hb])).2).honest mb (at' mu ea) hb ei
      fun y' m' l' => ih _ (Nat.lt_of_le_of_lt l' lo) y' m' rfl (by omega)
    obtain ⟨n, e, i⟩ | ⟨v, mv, k, i⟩ := u
    · obtain ⟨w, a⟩ := a n e; exact .inr ⟨_, _, a, i⟩
    · obtain ⟨_, w, a⟩ | ⟨_, f, _⟩ := c v mv
      · exact .inr ⟨_, _, a, i⟩
      · rw [f] at k; cases k
end LedgerRules.Safe.Node
#print axioms LedgerRules.Safe.Node.honest_ex
