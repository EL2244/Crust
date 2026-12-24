import Validator.Planted.PlantedWeak
import Authority.Planted.Data
/-! The planted chain parses whatever its words; krfl leaves the check of rfl to the kernel. -/
namespace ByteValidator.PlantedCases
open Lean Elab Tactic Meta in
elab "krfl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← instantiateMVars (← g.getType)).eq? | throwError "no eq"
  g.assign (← mkEqRefl l)
def vec (n : ℕ) (f : ℕ → Byte) : Str := (List.range n).map f
theorem vec_of {n} {s : Str} (h : s.length = n) : ∃ f, s = vec n f :=
  ⟨(s[·]!), List.ext_getElem (by simp [vec, h]) fun i a _ => by simp [vec, a]⟩
variable (a b c d e f : ℕ → Byte)
theorem p1 : parse c0 (bs2 (vec 64 a) (vec 62 b) (vec 62 c) (vec 32 d) (vec 32 e) (vec 32 f)) =
  some ⟨2, [mintW (vec 64 a)], [fm 1 [vec 62 b, vec 62 c] [vec 32 d, vec 32 e]]⟩ := by krfl
theorem p2 : txs c0 (bs2 (vec 64 a) (vec 62 b) (vec 62 c) (vec 32 d) (vec 32 e) (vec 32 f)) =
  some [(fm 1 [vec 62 b, vec 62 c] [vec 32 d, vec 32 e], sg (vec 62 c))] := by krfl
theorem p3 : purse c0 (bs2 (vec 64 a) (vec 62 b) (vec 62 c) (vec 32 d) (vec 32 e) (vec 32 f)) = some 0 := by krfl
attribute [local irreducible] H
theorem parses (x : Place) {e : Str} (l : e.length = 32) :
    parse c0 (bsC x e) = some (chC x) ∧ txs c0 (bsC x e) = some [(xC x, sC)] ∧ purse c0 (bsC x e) = some 0 := by
  obtain ⟨a, ha⟩ := vec_of (H_len ((oA x).owc c0))
  obtain ⟨b, hb⟩ := vec_of (n := 62) (s := (out 1 0 9).cm c0) (by simp [Note.cm])
  obtain ⟨c, hc⟩ := vec_of (n := 62) (s := (out 1 1 0).cm c0) (by simp [Note.cm])
  obtain ⟨d, hd⟩ := vec_of (n := 32) (s := (oA x).nf c0 0) (by simp [Note.nf, name, nmf])
  obtain ⟨g, hg⟩ := vec_of (n := 32) (s := dum 1) (by simp [dum, name, nmf])
  obtain ⟨f, hf⟩ := vec_of l
  rw [bsC, chC, xC, sC, ha, hb, hc, hd, hg, hf]
  exact ⟨p1 .., p2 .., p3 ..⟩
theorem smallC (x) : Small c0 (chC x) := of_decide_eq_true (by krfl)
theorem smallD : Small c0 chD := of_decide_eq_true (by krfl)
theorem clean_pair {l} {S : Str → Prop} (n : Clean l) (h : ∀ s, S s → s ∈ l) : ¬ Pair nmf S := fun ⟨_, _, a, b, d, e⟩ =>
  d (List.inj_on_of_nodup_map n (List.mem_eraseDups.mpr (h _ a)) (List.mem_eraseDups.mpr (h _ b)) (congrArg val e))
theorem npC {x} (h : FactC x) : ¬ Pair nmf ((clC x).Pub c0 (chC x) [(xC x, sC)]) := clean_pair h fun s p => by
  simp only [pubsC, List.mem_append]
  cases p with
  | chain p => exact .inl (pub_mem (smallC x) p)
  | signed m i => cases List.mem_singleton.mp m; exact .inr (.inl i)
  | plan m => cases m
  | acct m p d i =>
    cases List.mem_singleton.mp m
    exact .inr (.inr (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr p, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr d, i⟩⟩))
theorem npD (h : FactD) : ¬ Pair nmf ((⟨[], [], [qD], []⟩ : Claims).Pub c0 chD [(xD, sD)]) := clean_pair h.2.2.2 fun s p => by
  simp only [List.mem_append]
  cases p with
  | chain p => exact .inl (pub_mem smallD p)
  | signed m i => cases List.mem_singleton.mp m; exact .inr (.inl i)
  | plan m i => cases List.mem_singleton.mp m; exact .inr (.inr i)
  | acct m => cases m
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.parses
