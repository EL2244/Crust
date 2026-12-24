import Ledger.LivenessLocality
/-! Rows 1 to 7, one for each claim: the breaks (collisions under one tag, across two tags, and zero values) that its reduction may output. Given its other premises, a claim holds when its list of calls is free of the breaks in its row. -/
namespace PrunedLedger
open Tag
def one : Nat → List Tag
  | 1 => [cell, link] | 2 => [an, nd, cm]
  | 3 => [cell, link, an, nd, cm, own, pk, nk, mk, hn, gap, pad, .rho, pub, tx]
  | 4 => [cell, link, an, nd, cm, own, pk, nk, mk, hn, gap, pad, .rho, pub, tx, nf]
  | 5 | 7 => [own, cm, pk, nk, mk, nf, cell, rk, link, acts, sp, out, fee, ak, rng, tx, .msg]
  | _ => [cell, link, an, nd, cm, own, pk, nk, mk, hn, gap, pad, .rho, pub, tx, nf, rk, acts, sp, out, fee, ak, rng,
      .msg, co]
def across : Nat → List (Tag × Tag)
  | 1 => [] | 2 => [(nf, cm)] | 3 => [(nf, cm), (pad, cell), (cm, pub)]
  | 4 => [(nf, cm), (pad, cell), (cm, pub), (nf, pad), (cm, pad)] | 5 => [(sp, out)]
  | 7 => [(sp, out), (nf, cm), (nf, pad)]
  | _ => [(nf, cm), (pad, cell), (cm, pub), (nf, pad), (cm, pad), (sp, out)]
def zero : Nat → List Tag
  | 1 => [] | 2 => [nd, cm] | 3 | 4 => [nd, cm, hn, gap, nf, pad] | 5 | 7 => [sp, out, fee]
  | _ => [nd, cm, hn, gap, nf, pad, sp, out, fee]
abbrev Cells (r : Nat) (t t' : Tag) : Prop := (t = t' ∧ t ∈ one r) ∨ (t, t') ∈ across r ∨ (t', t) ∈ across r
/-- D has no break of the kinds that row r lists -/
def CleanOn (r : Nat) (H : Hash Nat) (D : List Call) : Prop :=
  (∀ c ∈ D, ∀ c' ∈ D, Cells r c.1 c'.1 → c.val H = c'.val H → c = c') ∧ ∀ c ∈ D, c.1 ∈ zero r → c.val H ≠ 0

/-! proof device -/
class Ok (r : Nat) (t t' : Tag) : Prop where h : Cells r t t'
class Zo (r : Nat) (t : Tag) : Prop where h : t ∈ zero r
instance {r} [a : Zo r sp] [b : Zo r out] (s : Bool) : Zo r (if s then sp else out) := by cases s; exacts [b, a]
structure InjR (r : Nat) (H : Hash Nat) : Prop where
  eq' : ∀ t t' a a', Cells r t t' → H t a = H t' a' → t = t' ∧ a = a'
  ne' : ∀ t a, t ∈ zero r → H t a ≠ 0
theorem InjR.eq {r H} (h : InjR r H) {t t' a a'} [o : Ok r t t'] : H t a = H t' a' ↔ t = t' ∧ a = a' :=
  ⟨h.eq' _ _ _ _ o.h, fun e => by rw [e.1, e.2]⟩
theorem InjR.ne {r H} (h : InjR r H) {t a} [o : Zo r t] : H t a ≠ 0 := h.ne' _ _ o.h
theorem liftR {r H D} {C : Hash Nat → Prop} (inj : ∀ H', InjR r H' → C H')
    (loc : ∀ H', Agree H H' D → C H' → C H) (h : CleanOn r H D) : C H := by
  obtain ⟨enc, he⟩ := Countable.exists_injective_nat Call
  let m := (D.map (·.val H)).sum
  have hm : ∀ c ∈ D, H c.1 c.2 ≤ m := fun c hc => le_sum' (List.mem_map.2 ⟨c, hc, rfl⟩)
  refine loc (fun t a => if (t, a) ∈ D then H t a else m + 1 + enc (t, a)) (fun c hc => by simp [hc])
    (inj _ ⟨fun t t' a a' c e => ?_, fun t a z => ?_⟩)
  · rw [← Prod.mk.injEq]
    by_cases h1 : (t, a) ∈ D <;> by_cases h2 : (t', a') ∈ D <;> simp only [h1, h2, if_true, if_false] at e
    · exact h.1 _ h1 _ h2 c e
    · have := hm _ h1; simp only at this; omega
    · have := hm _ h2; simp only at this; omega
    · exact he (by omega)
  · split
    · exact h.2 _ ‹_› z
    · omega
end PrunedLedger
