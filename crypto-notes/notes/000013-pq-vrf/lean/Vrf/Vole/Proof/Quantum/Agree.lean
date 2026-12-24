import Vrf.Vole.Proof.Quantum.Core
/-! # On tables with the hidden entries the prover sends the kept proof -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
theorem finRange_cast {a b : ℕ} (n : a = b) : List.finRange a = (List.finRange b).map (Fin.cast n.symm) := by subst n; simp
/-- Entries at labels, one for each product. -/
def labOv (σ : X.Salt) (t : X.Tag) (l : S.E → Bits S.Label) (y : S.E → Bits S.Mask) : Ov X R
  | .label σ' t' k l' => if σ' = σ ∧ t' = t ∧ l' = l k then some (y k) else none
  | _ => none
namespace Kit
variable {κ : Kit R X ζ} {g g' : Tab X R} {σ : X.Salt}
abbrev Plan (X : Space (S := S)) := Fin X.counters → Fin X.den × S.Chal
theorem found_ok {P : Plan X} {i c} (h : κ.F.found P = some (i, c)) : ζ.takes c ∧ κ.H.short c := by
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 ((ζ.foundAt_eq ..).symm.trans h)
  cases e
  have := List.find?_some hj
  exact (of_decide_eq_true this).2
variable (κ) in
def seeds (g : Tab X R) (σ : X.Salt) (c : S.Chal) (o : κ.T.Open) : S.Leaves S.Seed := (val g (κ.T.regrow σ c o)).getD default
variable (κ) in
/-- What the simulator keeps, on the table g. -/
def mk' (g : Tab X R) (x : R.St × R.Say) (sent : X.Sent) (σ : X.Salt) (P : Plan X) (i : Fin κ.C.counters) (c : S.Chal) (o : κ.T.Open)
    (d : S.Draws) (left : S.Left) : κ.O.Kept κ.F := ⟨x, sent, σ, P, i, c, o, d, left, val g (κ.O.look x σ c (κ.seeds g σ c o) d)⟩
/-- The entries at the labels that the verifier lacks. -/
def lack (m : κ.O.Kept κ.F) (w : Bits S.Wit) : Ov X R :=
  labOv m.σ (X.tag fun i j => (m.v.t i j).1) (fun k => m.v.lab k + S.cut w) (m.unseen w).2.2
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
theorem val_found {h} {P : Plan X} (hp : ∀ i, g (.grind (κ.d h) i) = (P i).1 ∧ g (.delta (κ.d h) i) = (P i).2) {i c}
    (hf : κ.F.found P = some (i, c)) {a δ o} (ho : val g (κ.T.reveal σ a δ c) = some o) :
    val g (ζ.search κ.O h (κ.T.reveal σ a δ) (List.finRange _)) = some (i, c, o) := by
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 ((ζ.foundAt_eq ..).symm.trans hf)
  cases e
  have last (j) : val g (κ.O.C.last h j) = if (P (j.cast κ.n)).1.val < X.num then some (ζ.chal (P (j.cast κ.n))) else none :=
    (val_last h j).trans (by rw [(hp _).1, (hp _).2])
  refine ζ.val_search_find κ.O g h _ (fun j => ζ.chal (P (j.cast κ.n))) (fun j => decide (ζ.Valid κ.H.short (P (j.cast κ.n))))
    (fun k => ?_) _ (j := j.cast κ.n.symm) ?_ ho
  · rw [last]
    by_cases a : (P (k.cast κ.n)).1.val < X.num
    · rw [if_pos a]
      refine ⟨fun e => ⟨rfl, (of_decide_eq_true e).2.1⟩, fun e => .inr ⟨_, rfl, ?_⟩⟩
      exact (Classical.em _).symm.imp_right fun b => ok.long _ (fun c => of_decide_eq_false e ⟨a, b, c⟩) ..
    · rw [if_neg a]
      exact ⟨fun e => (a (of_decide_eq_true e).1).elim, fun _ => .inl rfl⟩
  · erw [finRange_cast κ.n, List.find?_map]
    exact Option.map_eq_some_iff.2 ⟨j, hj, rfl⟩
omit ok in
theorem val_search {κ : Kit R X} (ok : κ.H.Ok ε) {h} {P : Plan X} (hp : ∀ i, g (.grind (κ.d h) i) = (P i).1 ∧ g (.delta (κ.d h) i) = (P i).2)
    {i c} (hf : κ.F.found P = some (i, c)) {a δ o} (ho : val g (κ.T.reveal σ a δ c) = some o) :
    val g (κ.O.search h (κ.T.reveal σ a δ) (List.finRange _)) = some (i, c, o) := val_found ok hp hf ho
variable (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {x w sent} {P : Plan X} {i c y u d left} (hx : R.Holds x w)
  (hw : Nonempty S.E → S.cut w ≠ 0) (hf : κ.F.found P = some (i, c)) (hy : y ∈ (κ.H.shown c).support)
  {m} (hm : m = κ.mk' g x sent σ P i c (κ.H.opens (w ∘ .inl) c y) d left)
  (hT : ∀ z, z.isTree σ → g' z = fill (κ.H.hid σ c y u (m.unseen w).1) g z) (hL : ∀ z, z.isLabel σ → g' z = fill (lack m w) g z)
  (hJ : ∀ z, κ.J σ z → g' z = g z)
include hS hR hx hw hf hy hm hT hL hJ
theorem agree_front : let a := κ.H.shift (w ∘ .inl) c (κ.H.base c y u); let r := val g' (κ.front x w σ (a, (m.unseen w).2.1))
    r.1 = m.v.h ∧ r.2 c = κ.O.shown d m.v ∧ val g' (κ.T.reveal σ a (w ∘ .inl) c) = some m.o ∧ κ.I σ m.v.h := by
  have sh := (found_ok hf).2
  have nd : ∀ z, z.isNode σ → g' z = fill (κ.H.nodes σ c y u) g z := fun z hz => (hT z (node_tree hz)).trans (by
    cases z <;> first | exact hz.elim | simp [fill, Paths.hid, Ov.or, leafOv])
  have lf : ∀ i j s, g' (.leaf σ i j s) = (leafOv σ c (κ.H.seed c y u) (m.unseen w).1 (.leaf σ i j s)).getD (g (.leaf σ i j s)) :=
    fun i j s => (hT (.leaf σ i j s) rfl).trans (by simp only [fill, Paths.hid, Ov.or, ok.own σ c y u (.leaf σ i j s) id, Option.none_or])
  obtain ⟨rv, ⟨s, hs, off⟩, hid, sum⟩ := ok.opened σ (w ∘ .inl) c y hy u g' sh fun z v e => by
    rw [nd z (by_contra fun n => by simp [ok.own σ c y u z n] at e), fill, e]; rfl
  have es : κ.seeds g σ c (κ.H.opens (w ∘ .inl) c y) = s := by
    rw [seeds, ← ok.unread σ _ c y hy u g sh, ← (ok.regrow ..).2 g' _ nd, show val g' _ = some s from hs]; rfl
  have hv : m.v = val g (κ.O.look x σ c s d) := by rw [hm, ← es]; rfl
  have lk := look_congr (κ := κ) (g := g) (g' := g') (x := x) (c := c) (s := s) (d := d) (fun z h => (hJ z h).symm)
    (fun i j n => by rw [lf]; simp [leafOv, n]) (fun k => by
      rw [hL (.label ..) rfl, ← hv]
      have : ¬ m.v.lab k = m.v.lab k + S.cut w := fun e => hw ⟨k⟩ (by simpa using e)
      simp [fill, lack, labOv, this])
  have un : m.unseen w = Ops.explain x w c d left (val g' (κ.O.look x σ c s d)) := by rw [← lk.1, ← hv, hm]; rfl
  have := explains' S R _ _ κ.O g' x w σ c s _ d left hS hR hx (κ.wide hS.inj _ (found_ok hf).1) off sum (fun i => by
      rw [← un]; erw [hid i]; exact (lf ..).trans (by simp [leafOv])) fun k => by
    rw [← un, ← lk.1, ← hv]
    exact (hL (.label ..) rfl).trans (by simp [fill, lack, labOv, hm, mk'])
  rw [← un, ← lk.1, ← hv] at this
  refine ⟨?_, ?_, hm ▸ rv, hv ▸ lk.2⟩
  · rw [front, val_bind]; exact this.1
  · rw [front, val_bind]; exact this.2
theorem agree (hP : ∀ i, g' (.grind (κ.d m.v.h) i) = (P i).1 ∧ g' (.delta (κ.d m.v.h) i) = (P i).2) :
    val g' (κ.rest x w sent σ (κ.H.shift (w ∘ .inl) c (κ.H.base c y u), (m.unseen w).2.1)) = some m.proof := by
  obtain ⟨a, b, r, -⟩ := agree_front ok hS hR hx hw hf hy hm hT hL hJ
  simp only [rest, val_bind, val_map, a]
  rw [val_found ok hP hf r]
  refine congrArg some ((congrFun₃ b ..).trans ?_)
  rw [hm]; rfl
end Kit
end Vrf.Vole
