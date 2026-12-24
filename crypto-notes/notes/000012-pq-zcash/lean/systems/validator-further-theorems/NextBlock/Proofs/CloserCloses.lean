import NextBlock.Proofs.LastLevelFits
import NextBlock.Proofs.InnerLevelFits
import NextBlock.Proofs.SealsAnyList
/-! The explicit closer closes. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator
open XP SealLevels PP _root_.Seal
theorem levels_fit {top : Lv} (ft : SealLevels.Fine top) (s : SealLevels.Small top) (s' : top.gg ≤ 24 ∧ top.np + 2 ^ top.lm < 1022 ∧ top.k ≤ 8192 ∧ top.t ≤ 20) : ∀ l, Seal.Chain top l →
    (∀ v ∈ l, SealLevels.Fine v.1 ∧ SealLevels.Small v.1) → let x := l.map fun v => toX v.1; let R := rowsB (toX top) x
    (low l top).w ≤ 2 ^ R ∧ RunsF (low l top) R (XL.levels (toX top) x) (levelsP (toX top) x) (7000 * (l.length + 1))
  | [], _, _ => ⟨le_lg _, last_fits ft s s'⟩
  | v :: l, ch, hs => by
    obtain ⟨w, r⟩ := levels_fit ft s s' l ch.2 fun v m => hs v (.tail _ m)
    have := inner_fits (hs v (.head _)).1 (hs v (.head _)).2 ch.1.2.1 w ch.1.2.2.2 r
    rw [← head_eq] at this
    exact ⟨ch.1.2.1, this⟩
theorem only_of {E : Ent} {R} (H : E.Shape) (w : E.lv0.w ≤ 2 ^ R) (f0 : SealLevels.Fine E.lv0) {In : ℕ → St} (p : ∀ s, E.J ≤ s → In s = padIn) {T : V}
    (k : ∀ s n, rho E s (eno n) < E.lv0.w ∧ ion E s (eno n) < E.lv0.k → tfB.repr T[2 ^ R * ion E s (eno n) + rho E s (eno n)]! (jno s (eno n)) = bits (mid (In s) 3) n)
    {t Os cx ts} (x : HonT E.lv0 (2 ^ R) T t) (u : List.length ts = List.length Os) : Only In ⟨⟨E.lv0.n, E.lv0.w, E.lv0.lm, E.lv0.H, cx⟩ :: ts, [], E.g⟩ (t :: Os) := by
  let φ : Fin (2 ^ R) × Fin E.lv0.k → F := fun y => T[2 ^ R * y.2.1 + y.1.1]!
  have c : ∀ {r I}, r < E.lv0.w → I < E.lv0.k → tabN (.refl _) φ r I = T[2 ^ R * I + r]! := fun a b => dif_pos ⟨a.trans_le w, b⟩
  exact ⟨t, Os, _, ts, ⟨rfl, rfl, u, x.1⟩, fun _ v1 v2 _ _ _ => holds_in (φ := φ) (.refl _) H f0 p (fun s n q => by rw [c q.1 q.2]; exact k s n q)
    ⟨x.1, fun q r u => (x.2 q r u).trans (congrArg (eval _) (nv_congr fun I b => (c u b).symm))⟩ v1 v2⟩
attribute [local irreducible] tableOf firstP first levelsP XL.levels xents Only PP.along in
theorem back_fits {sites front pf In} (l : sites ≤ 2 ^ 21) (p : ∀ s, sites ≤ s → In s = padIn) (hf : FrontF sites front pf In) :
    Fits (fun z _ Us σ _ => σ = 0 ∧ Only In z (Us.map Tb.tr)) (back sites front) (backP sites front pf In) [] 1 65535 := by
  unfold back backP
  cases e : xents.find? (sites ≤ ·.J)
  · obtain ⟨E, m, u⟩ := ents_top
    exact absurd (decide_eq_true (l.trans u.ge)) (List.find?_eq_none.1 e E m)
  have ls := List.find?_some e
  obtain ⟨E, m, rfl⟩ := List.mem_map.1 (xents_eq ▸ List.mem_of_find?_eq_some e)
  have ls : sites ≤ E.J := of_decide_eq_true ls
  have H := (ents_hold E m).shape
  obtain ⟨ft, -, fi⟩ := ents_fine E m
  obtain ⟨s1, s2, ⟨s3, f0⟩, s4⟩ := ents_small E m
  obtain ⟨w, r⟩ := levels_fit ft s1 s2 E.ins H.2.2.2 fun v m => ⟨fi v m, s4 v m⟩
  have p' := fun s u => p s (ls.trans u)
  obtain ⟨z, k⟩ := table_ok H w (In := In)
  have j : lg E.J ≤ 21 := lg_le' H.1.2.2
  have f := (hf (lg E.J) ((Nat.pow_lt_pow_iff_right one_lt_two).1 (H.1.2.1.trans_le (le_lg _) : 2 ^ 7 < _)) j (ls.trans (le_lg _))).along fun a _ x => ft_first H w p' x
  exact .fin (r [] _ _ _ _ 1 (fun l Us => Only In ⟨l, [], E.g⟩ (Us.map Tb.tr)) (fun t Os _ ts x u => only_of H w f0 p' k x (u.trans (List.length_map _).symm))
    z (fun _ => f.fa) le_rfl _ _ (by omega) fun _ _ _ _ x => ⟨rfl, x⟩)
/-- Closed, with the bytes named. -/
def ClosedBy (sites : ℕ) (front : ℕ → XP Front) (In : ℕ → St) (sid s : Str) (h : Log) : Prop := ∃ r, s.length ≤ 2 ^ 20 ∧ (back sites front).verify h sid s = some r ∧
  r.1.trees.length ≤ r.2.1.length ∧ ∀ V : Validator, V.tf = TF.toList → V.om = CB.toList.take 26 → ∀ h' a, h.Le h' → Seal.Read V {r.1 with roots := r.2.1} h' a → ∃ i, a = mid (In i) 3
theorem by_of {sites front In sid s h} : (∃ r, List.length s ≤ 16 * 65535 + 3 ∧ (back sites front).verify h sid s = some r ∧
    ∃ Us, Only In r.1 Us ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us r.2.1) → ClosedBy sites front In sid s h := by
  rintro ⟨r, a, b, _, ⟨t, _, y0, _, ⟨rfl, e0, e3, e1, e2⟩, o⟩, q⟩
  obtain ⟨rt, _, ⟨q1, q2⟩, -, e⟩ := List.forall₂_cons_left_iff.1 q
  refine ⟨r, by omega, b, by rw [e0, ← q.length_eq]; exact Nat.succ_le_succ e3.le, fun V v1 v2 g x l ⟨n, U, u, y⟩ => o V v1 v2 _ U x (fun p m => ?_) y⟩
  have bj : Bij (gr g) := ⟨fun _ _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => by rw [← b, ← d, Option.some.inj (a.symm.trans c)],
    fun _ _ k a b => n k.1 _ _ (gave'.2 ⟨k, rfl, a⟩) (gave'.2 ⟨k, rfl, b⟩)⟩
  have f : ∀ c, y0.Found g (r.2.1.getD 0 []) p c ↔ Col (gr g) (dirs (lg t.N) p) ((t.nb + 87) / 88) rt c := fun c => by
    simp only [Tree.Found, pth', lg_eq, e1, e2, e]; rfl
  obtain ⟨_, -, z⟩ := open_ex q1 (q2.mono l) (qs := [p]) (by simpa [e1])
  obtain ⟨c, -⟩ := List.forall₂_cons.1 (openc_ok (z []))
  exact (u 0 p y0 (congrArg (·[0]?) e0)).elim (fun d => ((f _).1 d).uniq bj c) fun d => absurd ((f _).2 c) (d.2 _)
theorem Pg.Ends.imp {α : Type} {Φ Ψ : α → Log → Prop} : ∀ {t : Pg 0 α} {n g}, t.Ends Φ n g → (∀ x h, Log.Le g h → Φ x h → Ψ x h) → t.Ends Ψ n g
  | .out _, _, g, x, k => k _ g (.refl g) x
  | .ask .., _, _, x, k => ⟨x.1, fun a h u v => imp (x.2 a h u v) fun y i l => k y i (u.trans l)⟩
/-- **The explicit closer**, from any log and on all answers. -/
theorem back_ends {sites front pf In sid g} (l : sites ≤ 2 ^ 21) (p : ∀ s, sites ≤ s → In s = padIn) (f : FrontF sites front pf In) (hs : List.length sid = 32)
    (r : (back sites front).Rn 1600) : (closeP sid (back sites front) (backP sites front pf In)).Ends (fun s h => DeadP h ∨ ClosedBy sites front In sid s h) (2 ^ 44) g :=
  ((close_ends (back_fits l p f) hs r).imp fun _ _ _ => .imp_right by_of).le (by norm_num)
theorem back_ends' : BackEnds := fun _ _ _ _ _ _ l p f hs r => (back_ends l p f hs r).imp fun _ _ _ => .imp_right (.imp fun _ x => ⟨x.1, x.2.1, x.2.2.1⟩)
end ByteValidator
#print axioms ByteValidator.back_ends'
