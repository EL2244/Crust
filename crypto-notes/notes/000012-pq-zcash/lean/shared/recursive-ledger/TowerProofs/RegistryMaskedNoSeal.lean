import TowerProofs.UnsealedMaskedFormats
import TowerProofs.RegistryMaskedTop
import TowerProofs.SidesFormats
import TowerProofs.SidesUnsealed
/-! Both ends for masked formats without seal. -/
namespace TowerProofs
namespace ReferenceVerifier
open Finset IndexMaps WeightExact Fmt Rows in
attribute [local irreducible] Mk.run MaskedSides.simG simG eqt eql in
theorem goodV0 {f : Fmt} {P : SlotProgramsModel.Prog} (TB) {po lw lp ui rl row q u r p v s} (h : (sides f P).all id = true) (hc : f.cls = (P.cls.getD · 0)) (ht : f.ct = ctOf P) (cb : f.CB = cbQ) (lv : BotM f q u r p v s)
    (k : (MaskedSides.sides0 f P po lw lp ui rl row).all id = true) : let D : Pads := ⟨lw, lp, ui, lg (rl.length + 12), rl⟩
    GoodM f P TB D q u r p v s ∧ GoodX f P ∧ GoodH f P po q ∧ GoodR0 f TB D po (pass0 f po) := by
  intro D
  have g := good0 TB h hc ht; have n := g.num
  have o : ([2, 1, 0, 5, 4, 3, 7, 6].map f.gb).sum = (clms f TB).off 8 := by simp [Clms.off, sum_range_succ, clms, go]; omega
  simp only [MaskedSides.sides0, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, and_true, o, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, k2, k3, k4, k5, k6, k7, k8⟩ := k
  have lf : ∀ i j, MaskedSides.leaf f P lw lp row i j = true → Leaf f P D i j := fun i j x => by
    simp only [MaskedSides.leaf, decide_eq_true_eq] at x; exact ⟨x.1, x.2.1, x.2.2.1, _, x.2.2.2⟩
  have fc : ∀ k, (facs f TB k = [] ∧ (clms f TB).Tb k = 0) ∨ ∃ q ∈ f.clm, facs f TB k = MaskedSides.ks q.2 := fun k => by
    simp only [facs, clms]
    cases e : f.clm[brev (lg f.clm.length) k]?; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, List.mem_of_getElem? e, rfl⟩]
  have w := fun q m => walk_ok' (D := D) (fun i j => lf _ _) _ _ _ (k8 q m)
  have nt : f.NT = lg f.neu := by rw [NT, k6.1]; rfl
  obtain ⟨⟨sn, ce, _⟩, e, rfl⟩ := Option.map_eq_some_iff.mp k5
  refine ⟨⟨lv.1, lv.2.1, ⟨cb, g.ok, g.A⟩, ⟨k6.1, n.1, by omega, by omega, n.2.2.2.2.2.1 k6.2.1, by rw [nt, show f.neu = f.C from g.fit.e.2.2.2.2.2.1]; exact le_lg _, k6.2.2.2.2.2.2⟩,
      fun k => ?_, fun k z => ?_, fun l x => nt ▸ lf _ _ (k7 l x), fun k => ?_⟩, ⟨g.fit, g.up, g.run, n.2.2.2.2.1, g.len⟩,
    ⟨⟨k6.2.1, n.2.2.2.2.2.2.1, k6.2.2.1, k6.2.2.2.1, lv.2.2.1, lv.2.2.2, k6.2.2.2.2.1, k6.2.2.2.2.2.1⟩, g.nd, g.ct⟩,
    Prod.ext (vs_inj a3 a1 a5) (vs_inj a4 a2 a6), k2, ⟨k3, by simp [klp], k6.1, rfl⟩, k4.1, k4.2, sn, ce, (simG_eq D ..).symm.trans e⟩
  · obtain ⟨z, -⟩ | ⟨q, m, z⟩ := fc k <;> rw [z]; exacts [trivial, (w q m).1]
  · obtain ⟨-, y⟩ | ⟨q, m, y⟩ := fc k; exacts [y, ((g.fit.c q m).2 (y.symm.trans z)).elim]
  · obtain ⟨z, -⟩ | ⟨q, m, z⟩ := fc k <;> rw [z]; exacts [trivial, (w q m).2]
open TowerProofs.BlakeCipher TowerProofs.SlotProgramsModel
def cut33 (l : ℕ) (u : List TowerField.K) : List TowerField.K := if l = 0 then fl ((toQ u).take 33) else u
def shpM0 (n : ℕ) (l : List Ins) : Bool := (l.all fun | .opn t w _ _ => if t = 0 then w = 33 else w % 4 = 0 | .stm a _ _ => a = 1 | _ => true) && l.any fun | .stm _ _ c => c = n | _ => false
end ReferenceVerifier
namespace SlotProgramsModel.Rgs
open TowerProofs.BlakeCipher hiding words
open TowerProofs.ReferenceVerifier Leaf WeightExact
variable {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : Nat} {Cert : Type} {b : Build π n0 Cert} {r : Rgs b κ} {x : b.N.X} {ε : ℝ}
variable (r x) in
/-- the masked format without seal: both ends proved; the fields are decidable checks -/
structure ClosedM0 (ε : ℝ) where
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
  good : GoodM f (r.P x) TB D q u l p v s ∧ GoodX f (r.P x) ∧ GoodH f (r.P x) po q ∧ GoodR0 f TB D po (pass0 f po) ∧ f.lv = q :: u :: l
  tabs : Tabs f (r.P x) TB r.tv
  eps : 1 / 2 ^ (128 + f.X) ≤ ε
  tree : b.p x = (mapRead cut33 (VM0 (coin0 n0) dK0 (fl (List.replicate 37 0)) f (r.P x) TB D q u l p v s)).bind fun o => .ret (pk o)
  st : ∀ o, b.st (pk o) = toD (words dK0 f o.2.1)
  ext : ∀ T o, r.E x T (pk o) = (List.range (2 ^ f.gg)).map fun al => ⟨clM n0 f (r.P x) q u l p v s (mapT cut33 T) o, pubV f (words dK0 f o.2.1) al, 0, 0, 0, ce⟩
  kind : b.R.nc x = 2 ^ f.gg ∧ f.ns = f.nm + 2 ^ f.gg * f.np ∧ f.nm = 2 * (wds (b.R.kind x)).1 ∧ f.np = 2 * (wds (b.R.kind x)).2 ∧ 0 < f.np
  agree : ∃ vid th ptr V, agree r.VT vid th ptr V (r.ns x) n0 (r.par x).length (r.body x) (refM f false po) = true
  shape : shpM0 f.ns (refM f false po) = true
theorem ClosedM0.br (c : r.ClosedM0 x ε) (Z : Zx r.tv) : r.BrAt x := fun B a fn e => by
  obtain ⟨_, _, _, _, g⟩ := c.agree; obtain ⟨g1, g2, g3, g4, g5⟩ := c.good
  have w := c.shape
  simp only [shpM0, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at w
  obtain ⟨w, i, m, t⟩ := w
  cases i <;> simp at t
  obtain ⟨ρ, y, u, h⟩ := agree_sound (cell_ex fn) Z g e
  obtain ⟨o, k⟩ := Cx.runM0 (C := cx0 n0 r.tv ρ y) g1 g2 g3 c.tabs g5 g4
  have := ex_map c.pk (run_exM (φ := cut33) (cx0_std n0 _ _ _) k (fun i m => ?_) _ _ _ _ _ h)
  · refine ⟨c.pk (_, y, o), c.tree ▸ this, ?_⟩
    have s := hi_stm _ _ _ _ _ _ h m; have n := hi_len _ _ _ _ _ _ h m
    rw [c.st, ← s]; rw [← s, List.length_take] at n
    exact congrArg _ (List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
      have : i < (toQ y).length := by simp at t; omega
      simp [words, R, dK0, this])
  · have := w i m
    cases i <;> try trivial
    · exact fun u => if_neg (by simp at this; omega)
    · rename_i t nw _ _; intro u l; unfold cut33; simp only at this; split_ifs at this ⊢
      · rw [of_decide_eq_true this]
      · have e := toQ_len nw u (by have := of_decide_eq_true this; omega); rw [List.take_of_length_le e.1.le, e.2]
theorem ClosedM0.rbr (c : r.ClosedM0 x ε) (n : 1024 ≤ n0) (hV : ∀ g, g.1.2 = Rows.E g.1.1 → b.V g) : (r.build.p x).Safe ε (fun T a => r.Valid x a (r.E x T a)) [] := by
  show (b.p x).Safe _ _ _
  rw [c.tree]
  refine (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono c.eps (fun T o _ y => ?_) (mapRead_safe (safeMX dK0 (unK dK0) c.good.1 c.good.2.1 (by show 4096 ≤ 1 + 4 * n0; omega) c.tabs _ [])))
  show r.Valid x _ _
  rw [c.ext]
  exact valid_rows c.kind hV (c.st o) fun al l => by
    rw [c.good.1.num.1] at l; cases Nat.lt_one_iff.mp l; exact y.2
#print axioms ClosedM0.br
#print axioms ClosedM0.rbr
end SlotProgramsModel.Rgs
end TowerProofs
