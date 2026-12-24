import TowerProofs.MaskedTopLink
import TowerProofs.ReferenceTree
/-! The masked top in the registry: columns are read by their first 38 words; both ends for V. -/
namespace TowerProofs
variable {Msg Cell S α : Type}
def mapRead (φ : ℕ → S → S) : IOP Msg Cell S α → IOP Msg Cell S α
  | .ret a => .ret a
  | .rej => .rej
  | .send n k => .send n fun m => mapRead φ (k m)
  | .commit n k => .commit n (mapRead φ k)
  | .coin n k => .coin n fun c => mapRead φ (k c)
  | .read l i k => .read l i fun s => mapRead φ (k (φ l s))
def mapT (φ : ℕ → S → S) (T : List (Tab S)) : List (Tab S) := T.mapIdx fun l u i => (u i).map (φ l)
open Classical in
theorem mapRead_safe [Fintype Cell] {ε Φ φ} {p : IOP Msg Cell S α} : ∀ {T}, p.Safe ε Φ (mapT φ T) → (mapRead φ p).Safe ε (fun T => Φ (mapT φ T)) T := by
  induction p with
  | ret => exact id
  | rej => exact id
  | send _ _ i => exact fun h m => i m (h m)
  | commit _ _ i => exact fun h u => i (by rw [mapT, List.mapIdx_concat]; exact h _)
  | coin _ _ i => exact fun h => le_trans (Nat.cast_le.mpr (Finset.card_le_card fun c m => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m ⊢; exact fun x => m (i c x))) h
  | read l j _ i => exact fun h s e => i _ (h _ (by
      obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.mp e; simp [mapT, List.getElem?_mapIdx, a, b]))
namespace ReferenceVerifier
open TowerProofs.BlakeCipher TowerProofs.SlotProgramsModel
def RdOk (φ : ℕ → List TowerField.K → List TowerField.K) : Ins → Prop
  | .opn t nw _ _ => ∀ u, u.length = 8 * ((nw + 3) / 4) → φ t u = fl ((toQ u).take nw)
  | .stm nr _ _ => ∀ u, φ nr u = u
  | _ => True
variable {π : BlakeCipher.Par} {n0 : ℕ} {B} {N : NF π n0} {f : N.X} [Fintype (NF.Cell0 n0)]
theorem run_exM {γ φ} {C : Cx (List TowerField.K) (NF.Cell0 n0)} (s : StdCx C) {S} {p : IOP _ _ _ γ} {l a} (r : C.Run p l a) (w : ∀ i ∈ l, RdOk φ i) :
    ∀ st pe rd off rts, Hi B N f C.tv C.ρ (C.x, S) l st pe rd off rts → Ex B N f (mapRead φ p) st pe rd off rts a := by
  have tl : ∀ {i : Ins} {l}, (∀ j ∈ i :: l, RdOk φ j) → ∀ j ∈ l, RdOk φ j := fun w _ m => w _ (.tail _ m)
  induction r with
  | ret => exact fun _ _ _ _ _ _ => .ret
  | snd _ ih => exact fun _ _ _ _ _ h => .send _ (by simp [s.enc, fl_len, Cx.vals]) (ih (tl w) _ _ _ _ _ (s.enc ▸ h))
  | snd2 _ ih => exact fun _ _ _ _ _ h => ih (List.forall_mem_cons.mpr ⟨trivial, tl (tl w)⟩) _ _ _ _ _ (by simpa only [Hi, vals, List.append_assoc, ← fl_append, ← List.map_append, List.range'_append_1] using h)
  | nonce _ ih => exact fun _ _ _ _ _ h => .send _ (by rw [s.enc]; rfl) (ih w _ _ _ _ _ (by rw [s.enc]; exact (List.append_nil _).symm ▸ h))
  | coin _ ih => exact fun _ _ _ _ _ ⟨_, _, _, _, a, b, c, d, e, h⟩ => d ▸ .coin a b c fun y g => ih y (s.tw y ▸ (e y g).1) (fun i u => (s.cw y i).trans ((e y g).2 i u)) (tl w) _ _ _ _ _ h
  | com _ ih => exact fun _ _ _ _ _ ⟨r, o, a, h⟩ => .commit r o a (ih (tl w) _ _ _ _ _ h)
  | stm _ ih => exact fun _ _ _ _ _ ⟨r, o, a, ⟨_, b, c, d, _⟩, h⟩ => .commit r o a (.read b c ((w _ (.head _) _).symm ▸ ih (fun i u => by
      have := congrArg (·.getD i 0) d; rw [s.dK]; simpa [vals, u, List.getElem?_take] using this) (tl w) _ _ _ _ _ h))
  | lag _ ih => exact fun _ _ _ _ _ ⟨m, a, h⟩ => .send m a (ih m (tl w) _ _ _ _ _ h)
  | opn0 _ ih => exact fun _ _ _ _ _ h => ih (tl w) _ _ _ _ _ h.2
  | @opn t nw q qs v _ _ _ _ ih =>
    intro _ _ _ _ _ h
    obtain ⟨b, r, x, u, o, c, d⟩ := h.1 (q, 0) (.head _)
    have n := w _ (.head _)
    refine .read u (show Opn π B _ _ r x by rw [Cx.pos]; simp only [Cx.D_g]; rw [← pos_eq _ _ b, List.length_map] at o; exact o) ?_
    beta_reduce
    rw [n x d, c, ← s.enc]
    refine ih (List.forall_mem_cons.mpr ⟨n, tl w⟩) _ _ _ _ _ ⟨fun y m => ?_, h.2⟩
    rw [Nat.add_assoc, Nat.add_comm nw]; exact h.1 (y.1, y.2 + 1) (.tail _ (by rw [List.zipIdx_succ]; exact List.mem_map.2 ⟨y, m, rfl⟩))
  | chk _ ih => exact fun _ _ _ _ _ h => ih h.1 (tl w) _ _ _ _ _ h.2
  | nz _ ih => exact fun _ _ _ _ _ h => ih h.1 (tl w) _ _ _ _ _ h.2
def cut38 (l : ℕ) (u : List TowerField.K) : List TowerField.K := if l = 0 then fl ((toQ u).take 38) else u
def shpM (n : ℕ) (l : List Ins) : Bool := (l.all fun | .opn t w _ _ => if t = 0 then w = 38 else w % 4 = 0 | .stm a _ _ => a = 1 | _ => true) && l.any fun | .stm _ _ c => c = n | _ => false
end ReferenceVerifier
namespace SlotProgramsModel.Rgs
open TowerProofs.BlakeCipher hiding words
open TowerProofs.ReferenceVerifier Leaf WeightExact
variable {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : Nat} {Cert : Type} {b : Build π n0 Cert} {r : Rgs b κ} {x : b.N.X} {ε : ℝ}
theorem valid_rows {f : ReferenceVerifier.Fmt} (kd : b.R.nc x = 2 ^ f.gg ∧ f.ns = f.nm + 2 ^ f.gg * f.np ∧ f.nm = 2 * (wds (b.R.kind x)).1 ∧ f.np = 2 * (wds (b.R.kind x)).2 ∧ 0 < f.np) (hV : ∀ g, g.1.2 = Rows.E g.1.1 → b.V g)
    {m0 o ce} {W : ℕ → Rows.Client} (st : b.st o = toD (words dK0 f m0)) (y : ∀ al < 2 ^ f.gg, (r.P x).Rows r.tv (pubV f (words dK0 f m0) al) (W al)) :
    r.Valid x o ((List.range (2 ^ f.gg)).map fun al => ⟨W al, pubV f (words dK0 f m0) al, 0, 0, 0, ce⟩) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := kd
  have ne : b.R.kind x ≠ .r1 := fun e => by rw [e] at k4; exact k5.ne' k4
  have y := fun al (m : al ∈ List.range (2 ^ f.gg)) => y al (List.mem_range.mp m)
  refine ⟨⟨dg (dK0 m0 0) (dK0 m0 1), (List.range (2 ^ f.gg)).map fun a => toD ((List.range f.np).map fun k => dK0 m0 (f.nm + a * f.np + k)), ?_, by simp [k1], ?_⟩, fun g m => hV g ?_, fun g m => ?_⟩
  · rw [st, words, R, k2, k3, k4, toD_rows]; congr 1
    revert k4; cases b.R.kind x <;> intro k4 <;> first | rfl | exact (k5.ne' k4).elim
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun al m => .inr ⟨ne, ?_⟩))
    have l := Nat.mul_le_mul_right f.np (Nat.succ_le_of_lt (List.mem_range.mp m))
    rw [Nat.succ_mul] at l
    have w : ∀ i < f.ns, (words dK0 f m0).getD i 0 = dK0 m0 i := fun i t => by simp [words, R, t]
    have a : ∀ k < f.np, dK0 m0 (f.nm + al * f.np + k) = pubV f (words dK0 f m0) al (f.nm + 1 + k) := fun k t => by
      rw [pubV, if_neg (by omega), if_pos (by omega), w _ (by omega)]; congr 2; omega
    have d : ∀ k < f.nm, dK0 m0 k = pubV f (words dK0 f m0) al (k + 1) := fun k t => by rw [pubV, if_pos (by omega), w _ (by omega)]; rfl
    rw [List.map_congr_left fun k t => a k (List.mem_range.mp t)]
    refine ⟨?_, ?_, (y al m).2⟩
    · simp only; generalize pubV f (words dK0 f m0) al = z
      rw [k3, k4]; revert k4; cases b.R.kind x <;> intro k4 <;> first | rfl | exact (k5.ne' k4).elim
    · revert k3 k4; cases b.R.kind x <;> intro k3 k4 <;> first | rfl | exact (k5.ne' k4).elim | (rw [d 0 (k3 ▸ Nat.two_pos), d 1 (k3 ▸ Nat.one_lt_two)])
  · obtain ⟨_, m1, m2⟩ := List.mem_flatMap.mp m
    obtain ⟨al, m3, rfl⟩ := List.mem_map.mp m1
    obtain ⟨i, -, e⟩ := List.mem_filterMap.mp m2
    obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact Rows.n4_sound _ _ ((y al m3).1 i d e')
  · unfold kg at m; split at m
    · exact (ne ‹_›).elim
    · cases m
abbrev OM := List TowerField.K × List TowerField.K × List (List Q) × (ℕ → Q)
noncomputable def clM (n0 : ℕ) (f : ReferenceVerifier.Fmt) (P : Prog) (q u : ReferenceVerifier.Lv) (l : List ReferenceVerifier.Lv) (p v : LvC) (s : List LvC) (T : List (Tab (List TowerField.K))) (o : OM) : Rows.Client :=
  let N := (coin0 n0).core f.X dK0 (shY ((kl f).sys P)) (f.LN + 10) (lvM (coin0 n0) (unK dK0 o.1) f q p) []
  (kl f).cl (shW (f.LN + 10) (N.bits (lo (ext T o.2.2.2 ((lvs (coin0 n0) dK0 f 1 (u :: l) (v :: s)).map (·.toLv)) N.L0 0 2 o.2.2.1)))) 0
variable (r x) in
/-- the masked, sealed format: both ends proved; the fields are decidable checks -/
structure ClosedM (ε : ℝ) where
  f : ReferenceVerifier.Fmt
  TB : T2 Q
  D : Pads
  po : ℕ
  (q u : ReferenceVerifier.Lv)
  l : List ReferenceVerifier.Lv
  (p v : LvC)
  s : List LvC
  pk : OM → b.α
  ce : ℕ → Cert
  good : GoodM f (r.P x) TB D q u l p v s ∧ GoodX f (r.P x) ∧ GoodH f (r.P x) po q ∧ GoodR f TB D po (pass1 f po) ∧ f.lv = q :: u :: l
  tabs : Tabs f (r.P x) TB r.tv
  eps : 1 / 2 ^ (128 + f.X) ≤ ε
  tree : b.p x = (mapRead cut38 (VMX (coin0 n0) dK0 (unK dK0) f (r.P x) TB D q u l p v s)).bind fun o => .ret (pk o)
  st : ∀ o, b.st (pk o) = toD (words dK0 f o.2.1)
  ext : ∀ T o, r.E x T (pk o) = (List.range (2 ^ f.gg)).map fun al => ⟨clM n0 f (r.P x) q u l p v s (mapT cut38 T) o, pubV f (words dK0 f o.2.1) al, 0, 0, 0, ce⟩
  kind : b.R.nc x = 2 ^ f.gg ∧ f.ns = f.nm + 2 ^ f.gg * f.np ∧ f.nm = 2 * (wds (b.R.kind x)).1 ∧ f.np = 2 * (wds (b.R.kind x)).2 ∧ 0 < f.np
  agree : ∃ vid th ptr V, agree r.VT vid th ptr V (r.ns x) n0 (r.par x).length (r.body x) (refM f true po) = true
  shape : shpM f.ns (refM f true po) = true
theorem ClosedM.br (c : r.ClosedM x ε) (Z : Zx r.tv) : r.BrAt x := fun B a fn e => by
  obtain ⟨_, _, _, _, g⟩ := c.agree; obtain ⟨g1, g2, g3, g4, g5⟩ := c.good
  have w := c.shape
  simp only [shpM, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at w
  obtain ⟨w, i, m, t⟩ := w
  cases i <;> simp at t
  obtain ⟨ρ, y, u, h⟩ := agree_sound (cell_ex fn) Z g e
  obtain ⟨ky, o, k⟩ := Cx.runM (C := cx0 n0 r.tv ρ y) g1 g2 g3 c.tabs g5 g4
  have := ex_map c.pk (run_exM (φ := cut38) (cx0_std n0 _ _ _) k (fun i m => ?_) _ _ _ _ _ h)
  · refine ⟨c.pk (ky, y, o), c.tree ▸ this, ?_⟩
    have s := hi_stm _ _ _ _ _ _ h m; have n := hi_len _ _ _ _ _ _ h m
    rw [c.st, ← s]; rw [← s, List.length_take] at n
    exact congrArg _ (List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
      have : i < (toQ y).length := by simp at t; omega
      simp [words, R, dK0, this])
  · have := w i m
    cases i <;> try trivial
    · exact fun u => if_neg (by simp at this; omega)
    · rename_i t nw _ _; intro u l; unfold cut38; simp only at this; split_ifs at this ⊢
      · rw [of_decide_eq_true this]
      · have e := toQ_len nw u (by have := of_decide_eq_true this; omega); rw [List.take_of_length_le e.1.le, e.2]
theorem ClosedM.rbr (c : r.ClosedM x ε) (n : 1024 ≤ n0) (hV : ∀ g, g.1.2 = Rows.E g.1.1 → b.V g) : (r.build.p x).Safe ε (fun T a => r.Valid x a (r.E x T a)) [] := by
  show (b.p x).Safe _ _ _
  rw [c.tree]
  refine (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono c.eps (fun T o _ y => ?_) (mapRead_safe (safeMX dK0 (unK dK0) c.good.1 c.good.2.1 (by show 4096 ≤ 1 + 4 * n0; omega) c.tabs)))
  show r.Valid x _ _
  rw [c.ext]
  exact valid_rows c.kind hV (c.st o) fun al l => by
    rw [c.good.1.num.1] at l; cases Nat.lt_one_iff.mp l; exact y.2
#print axioms ClosedM.br
#print axioms ClosedM.rbr
end SlotProgramsModel.Rgs
end TowerProofs
