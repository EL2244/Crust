import PrunedLedger.HidingMoves
/-! Honest code commutes with maps that respect H and numbers (evaluation of terms is one). -/
namespace PrunedLedger
variable {W W' : Type} [NatCast W] [NatCast W'] (f : W → W') {P : Params} {H : Hash W} {H' : Hash W'}
structure Hom (f : W → W') (H : Hash W) (H' : Hash W') : Prop where
  h : ∀ t a, f (H t a) = H' t (a.map f)
  n : ∀ n : Nat, f n = n
def Tri.map (x : Tri W) : Tri W' := ⟨f x.κ, f x.ψ, x.v⟩
def Note.map (x : Note W) : Note W' := ⟨f x.pk, x.v, f x.ψ, f x.rcm⟩
def Full.map (x : Full W) : Full W' := ⟨f x.ak, f x.nk, x.v, f x.ψ, f x.rcm⟩
def Keys.map (x : Keys W) : Keys W' := ⟨f x.avk, f x.hk, fun k => f (x.β k), fun k => f (x.nk k), x.bd⟩
def Opening.map (x : Opening W) : Opening W' := ⟨f x.rk, f x.B, f x.ρ, x.σ, x.o, x.eb⟩
def Eff.map (x : Eff W) : Eff W' := ⟨x.n, x.vb, x.id, x.ext, x.memo, x.A.map f⟩
def Act.map : Act W → Act W' | .spend N θ => .spend (N.map f) (f θ) | .out a v θ κ s => .out (f a) v (f θ) (f κ) (f s)
def Cell.map (c : Cell W) : Cell W' :=
  ⟨c.prev.map f, f c.γ, f c.ρ, f c.τ, f c.g, c.acts.map (Act.map f), c.vacant.map f, c.eb, c.new, c.clear, f c.κs, c.w, c.cap⟩
def DAct.map (x : DAct W) : DAct W' := ⟨x.spend, x.N.map f, f x.θ⟩
def FeeNote.map (x : FeeNote W) : FeeNote W' := ⟨f x.pk, f x.rcm, x.w, x.cap⟩
def DCell.map (c : DCell W) : DCell W' :=
  ⟨c.acts.map (DAct.map f), c.β.map f, f c.ζ, f c.ρ, c.σ, c.o, c.eb, c.fee.map (FeeNote.map f)⟩
def Req.map (q : Req W) : Req W' :=
  ⟨q.ins.map fun x => (x.1, x.2.map f), q.outs.map fun x => (f x.1, x.2), f q.pks, q.w, q.cap, q.vb, q.id, q.ext, q.eb, q.text⟩
def Item.map (x : Item W) : Item W' := ⟨x.act.map f, x.d.map f, f x.β⟩
def ordMap (x : ((Nat × Note W) ⊕ (W × Nat)) × Nat) : ((Nat × Note W') ⊕ (W' × Nat)) × Nat :=
  (x.1.map (fun y => (y.1, y.2.map f)) (fun y => (f y.1, y.2)), x.2)
variable {f} (o : Hom f H H')
include o
theorem Hom.cm (x : Tri W) : f (x.cm H) = (x.map f).cm H' := by simp [Tri.cm, Tri.map, o.h, o.n]
theorem Hom.tri (x : Note W) : (x.tri H).map f = (x.map f).tri H' := by simp [Note.tri, Tri.map, Note.map, o.h]
theorem Hom.pk (x : Full W) : f (x.pk H) = (x.map f).pk H' := by simp [Full.pk, Full.map, o.h]
theorem Hom.ftri (x : Full W) : (x.tri H).map f = (x.map f).tri H' := by
  simp [Full.tri, o.tri, Full.note, Note.map, o.pk, Full.map]
theorem Hom.fcm (x : Full W) : f (x.cm H) = (x.map f).cm H' := by simp [Full.cm, o.cm, o.ftri]
theorem Hom.nf (x : Full W) (e) : f (x.nf H e) = (x.map f).nf H' e := by simp [Full.nf, Full.mk', Full.map, o.h, o.n]
theorem Hom.full (K : Keys W) (k N) : (K.full H k N).map f = (K.map f).full H' k (N.map f) := by
  simp [Keys.full, Full.map, Keys.map, Note.map, o.h]
theorem Hom.rest (x : Opening W) : f (x.rest H) = (x.map f).rest H' := by simp [Opening.rest, Opening.map, o.h, o.n]
theorem Hom.desc (x : Opening W) : f (x.desc H) = (x.map f).desc H' := by
  simp [Opening.desc, o.h, o.rest]; rfl
theorem Hom.nats (l) : (nats l : List W).map f = nats l := by simp [PrunedLedger.nats, o.n]
theorem Hom.eargs (x : Eff W) : x.args.map f = (x.map f).args := by simp [Eff.args, Eff.map, o.nats, o.n]
theorem Hom.tx (x : Eff W) : f (x.tx H) = (x.map f).tx H' := by simp [Eff.tx, o.h, o.eargs]
theorem Hom.a (x : Eff W) (j) : f (x.a j) = (x.map f).a j := by
  simp only [Eff.a, Eff.map, List.getD_eq_getElem?_getD, List.getElem?_map]; cases x.A[j]? <;> simp [o.n]
theorem Hom.atri (a : Act W) (ρ) : (a.tri H ρ).map f = (a.map f).tri H' (f ρ) := by
  cases a; exact o.ftri _; simp [Act.tri, Act.map, Tri.map, o.h]
theorem Hom.pair (a : Act W) (ρ e) : (f (a.pair H ρ e).1, f (a.pair H ρ e).2) = (a.map f).pair H' (f ρ) e := by
  cases a; simp [Act.pair, Act.map, o.nf]; simp [Act.pair, Act.map, Act.tri, Tri.cm, o.h, o.n]
omit o [NatCast W] [NatCast W'] in
theorem Cell.ins_map (c : Cell W) : (c.map f).ins = c.ins.map (Full.map f) := by
  simp only [Cell.ins, Cell.map, List.filterMap_map, List.map_filterMap]; congr 1; funext a; cases a <;> rfl
theorem Hom.outs (c : Cell W) : (c.outs H).map (Tri.map f) = (c.map f).outs H' := by
  simp only [Cell.outs, Cell.map, List.filter_map, List.map_map]
  rw [show ((fun x : Act W' => !x.isSpend) ∘ Act.map f) = fun x => !x.isSpend from by funext a; cases a <;> rfl]
  exact List.map_congr_left fun a _ => o.atri a _
theorem Hom.bArgs (c : DCell W) : (c.bArgs P H).map f = (c.map f).bArgs P H' := by
  obtain ⟨acts, β, ζ, ρ, σ, oo, eb, fee⟩ := c
  cases fee <;>
  simp [DCell.bArgs, PrunedLedger.bArgs, DCell.map, o.n, alpha, o.h, DAct.map, o.cm, o.tri, FeeNote.map, FeeNote.κ, Function.comp_def] <;>
  exact fun _ _ => rfl
theorem Hom.qargs (q : Req W) : q.args.map f = (q.map f).args := by
  simp [Req.args, Req.map, o.n, o.nats, List.map_flatMap, List.flatMap_map, Note.map]
theorem Hom.coin (K : Keys W) (q z r i) : f (coin H K q z r i) = coin H' (K.map f) (q.map f) (f z) r i := by
  simp only [PrunedLedger.coin, coinArgs, o.h, List.map_cons, List.map_append, o.qargs, o.n, List.map_nil, List.cons_append]; rfl
theorem Hom.zeta (K : Keys W) (q z j) : f (zeta H K q z j) = zeta H' (K.map f) (q.map f) (f z) j := by
  simp only [PrunedLedger.zeta, ← o.coin, show (K.map f).bd ((q.map f).text.getD 0 0 :: (q.map f).ext) = K.bd (q.text.getD 0 0 :: q.ext) from rfl]; split <;> simp [o.h, o.n]
omit o [NatCast W] [NatCast W'] in
@[simp] theorem Req.n_map (q : Req W) : (q.map f).n = q.n := by simp [Req.n, Req.map]
omit o [NatCast W] [NatCast W'] in
@[simp] theorem Req.c_map (q : Req W) : (q.map f).c P = q.c P := by simp [Req.c]
omit o in
/-- the two decoders read the same order coins and mask -/
def DecEq (f : W → W') (H : Hash W) (H' : Hash W') (K : Keys W) (q : Req W) (z : W) (d : W → Nat) (d' : W' → Nat) : Prop :=
  (∀ i < q.n, d (coin H K q z 0 i) = d' (coin H' (K.map f) (q.map f) (f z) 0 i)) ∧
  d (coin H K q z 7 0) = d' (coin H' (K.map f) (q.map f) (f z) 7 0)
variable {K : Keys W} {q : Req W} {z : W} {d : W → Nat} {d' : W' → Nat} (hd : DecEq f H H' K q z d d')
include hd
omit o in
theorem order_map : (order H K q z d).map (ordMap f) = order H' (K.map f) (q.map f) (f z) d' := by
  unfold order
  rw [List.map_insertionSort _ (fun x y => d' (coin H' (K.map f) (q.map f) (f z) 0 x.2) ≤ d' (coin H' (K.map f) (q.map f) (f z) 0 y.2))]
  · congr 1
    have : ((q.map f).ins.map Sum.inl ++ (q.map f).outs.map Sum.inr) = (q.ins.map Sum.inl ++ q.outs.map Sum.inr).map
        (Sum.map (fun y : Nat × Note W => (y.1, y.2.map f)) (fun y : W × Nat => (f y.1, y.2))) := by
      simp [Req.map, Function.comp_def]
    rw [this, List.zipIdx_map]; rfl
  · intro a ha b hb
    have l : ∀ a ∈ (q.ins.map Sum.inl ++ q.outs.map Sum.inr).zipIdx, a.2 < q.n := fun a ha => by
      have := List.snd_lt_of_mem_zipIdx ha; simpa [Req.n] using this
    rw [hd.1 _ (l a ha), hd.1 _ (l b hb)]; rfl
theorem Hom.ground : f (ground H K q z d) = ground H' (K.map f) (q.map f) (f z) d' := by
  unfold PrunedLedger.ground
  rw [← order_map hd, List.findSome?_map]
  by_cases h : q.id ≠ 0
  · rw [if_pos h, if_pos (show (q.map f).id ≠ 0 from h)]; simp [o.h, o.n, Req.map]
  · rw [if_neg h, if_neg (show ¬ (q.map f).id ≠ 0 from h)]
    have : ((fun x : ((Nat × Note W') ⊕ (W' × Nat)) × Nat => x.1.getLeft?) ∘ ordMap f) =
        (Option.map fun y : Nat × Note W => (y.1, y.2.map f)) ∘ fun x => x.1.getLeft? := by
      funext x; obtain ⟨x | x, _⟩ := x <;> rfl
    rw [this, ← List.map_findSome?]
    cases List.findSome? (fun x => x.1.getLeft?) (order H K q z d) <;> simp [o.n, o.cm, o.tri]
omit o in
theorem clearAt_map : clearAt P H K q z d = clearAt P H' (K.map f) (q.map f) (f z) d' := by
  unfold clearAt
  rw [← order_map hd, List.findIdx_map]
  have : ((fun x : ((Nat × Note W') ⊕ (W' × Nat)) × Nat => x.1.isLeft) ∘ ordMap f) = fun x => x.1.isLeft := by
    funext x; obtain ⟨x | x, _⟩ := x <;> rfl
  rw [this]; rfl
theorem Hom.rho : f (rho H K q z d) = rho H' (K.map f) (q.map f) (f z) d' := by
  simp [PrunedLedger.rho, o.h, o.coin, o.ground hd]
theorem Hom.items : (items H K q z d).map (Item.map f) = items H' (K.map f) (q.map f) (f z) d' := by
  unfold PrunedLedger.items
  rw [← order_map hd, List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨x | x, i⟩ := x
  · simp [Item.map, ordMap, Act.map, DAct.map, o.coin, o.full]; rfl
  · simp [Item.map, ordMap, Act.map, DAct.map, o.coin, o.h, Note.map, o.rho hd]; rfl
omit o hd in
theorem chunk_map' {α β} (g : α → β) (l : List α) (j) : chunk P (l.map g) j = (chunk P l j).map g := by
  simp [chunk, List.map_take, List.map_drop]
theorem Hom.vacant (j) : (vacantβ P H K q z d j).map f = vacantβ P H' (K.map f) (q.map f) (f z) d' j := by
  simp [vacantβ, ← o.items hd, chunk_map', o.coin]
theorem Hom.dcell (j) : (dcell P H K q z d j).map f = dcell P H' (K.map f) (q.map f) (f z) d' j := by
  have e : ((fun i : Item W' => i.act.net) ∘ Item.map f) = fun i => i.act.net := by
    funext i; obtain ⟨a, _, _⟩ := i; cases a <;> rfl
  simp only [PrunedLedger.dcell, DCell.map, ← o.items hd, chunk_map', ← o.vacant hd, ← o.coin, ← o.zeta, ← o.rho hd, ← clearAt_map hd,
    Req.c_map, List.map_append, List.map_map, ← List.map_take, e, hd.2]
  congr 1
  split <;> rfl
theorem Hom.popen (j) : (popen P H K q z d j).map f = popen P H' (K.map f) (q.map f) (f z) d' j := by
  simp only [PrunedLedger.popen, ← o.dcell hd, Run.opening, Opening.map, o.h, o.bArgs, Req.c_map]
  simp [rkArgs, o.h, o.n, DCell.map, Keys.map, Function.comp_def]
theorem Hom.pcell (j) : (pcell P H K q z d j).map f = pcell P H' (K.map f) (q.map f) (f z) d' j := by
  simp only [PrunedLedger.pcell, Cell.map, ← o.items hd, chunk_map', ← o.vacant hd, ← o.coin, ← o.zeta, ← o.rho hd, ← clearAt_map hd,
    Req.c_map, List.map_map, o.popen hd, ← o.ground hd, apply_ite f, o.n, o.h, List.map_cons, List.map_nil, Function.comp_def]
  rfl
theorem Hom.eff (m) : (plan P H K q z d m).run.eff.map f = (plan P H' (K.map f) (q.map f) (f z) d' m).run.eff := by
  simp only [plan, Eff.map, List.map_map, Function.comp_def, o.desc, o.popen hd, Req.c_map, Req.n_map]; rfl
theorem Hom.cells (m) : (plan P H K q z d m).cells.map (Cell.map f) = (plan P H' (K.map f) (q.map f) (f z) d' m).cells := by
  simp only [plan, List.map_map, Function.comp_def, o.pcell hd, Req.c_map]
theorem Hom.dcells (m) : (plan P H K q z d m).run.cells.map (DCell.map f) = (plan P H' (K.map f) (q.map f) (f z) d' m).run.cells := by
  simp only [plan, List.map_map, Function.comp_def, o.dcell hd, Req.c_map]
theorem Hom.msg (m) : f ((plan P H K q z d m).run.msg H) = (plan P H' (K.map f) (q.map f) (f z) d' m).run.msg H' := by
  simp only [Run.msg, PrunedLedger.msg, o.h, List.map_cons, List.map_nil, o.n, o.tx, o.eff hd]
  simp [plan]
omit hd in
theorem Hom.cser (c : Cell W) : c.ser.map f = (c.map f).ser := by
  have : ∀ a : Act W, a.ser.map f = (a.map f).ser := fun a => by cases a <;> simp [Act.ser, Act.map, Full.map, o.n]
  simp [Cell.ser, Cell.map, Opening.ser, Opening.map, o.n, List.map_flatMap, List.flatMap_map, this]
omit o hd [NatCast W] [NatCast W'] in
theorem dser_map (c : DCell W) : c.ser.map f = (c.map f).ser := by
  obtain ⟨acts, β, ζ, ρ, σ, oo, eb, fee⟩ := c
  cases fee <;> simp [DCell.ser, DCell.map, List.map_flatMap, List.flatMap_map, DAct.map, Note.map, FeeNote.map]
end PrunedLedger
