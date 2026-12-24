import RecursiveGate.Interface
/-! A run names ONE table: after the last coin the verifier takes no word and no root. The table lies on many opened places of tree 0. -/
open Finset
namespace RecursiveGate
open TowerProofs TowerProofs.IP TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep SeededPinCounts
open ChildLayoutSteps (Cell)
section
variable {M C S α β : Type}
/-- every message and root is followed by a coin; d = one is waiting -/
def Cn : IOP M C S α → Bool → Prop
  | .ret _, d => d = false | .rej, _ => True | .send _ k, _ => ∀ m, Cn (k m) true | .commit _ k, _ => Cn k true | .coin _ k, _ => ∀ c, Cn (k c) false | .read _ _ k, d => ∀ s, Cn (k s) d
theorem Cn.map {p : IOP M C S α} {f : α → β} : ∀ {d}, Cn p d → Cn (p.bind fun a => .ret (f a)) d := by induction p <;> simp_all [Cn, IOP.bind]
theorem cn_then {p : IP M C α} {k : α → IOP M C S β} (h : ∀ a d, Cn (k a) d) : ∀ d, Cn (p.andThen k) d := by induction p <;> simp_all [Cn, andThen]
theorem cn_read {l} : ∀ {t x} {k : (Fin t → S) → IOP M C S α}, (∀ c, Cn (k c) false) → Cn (readF l t x k) false
  | 0, _, _, h => h _
  | _ + 1, _, _, h => fun _ => cn_read fun _ => h _
theorem cn_chal {γ} {π : C → Option γ} {f : γ → IP M C α} {k : α → IOP M C S β} (h : ∀ y, Cn ((f y).andThen k) false) (d) : Cn ((chal π f).andThen k) d := fun _ c => by dsimp only; cases π c; exacts [trivial, h _]
theorem bt {γ} (p : IP M C α) (f : α → IP M C β) (k : β → IOP M C S γ) : (p.bind f).andThen k = p.andThen fun a => (f a).andThen k := by induction p <;> simp only [IP.bind, andThen, *]
variable {F K Q Q' : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q] [Fintype Q']
theorem cn_sr {e : M → ℕ → K} {π : C → Option K} : ∀ n c l (k : _ → IOP M C S β), (∀ a, Cn (k a) false) → Cn ((RecursiveVerifier.sr e π n c l).andThen k) false
  | 0, _, _, _, h => h _
  | n + 1, _, _, _, h => fun _ => cn_chal (fun _ => bt .. ▸ cn_sr n _ _ _ fun _ => h _) _
theorem cn_ask {n t l} {qc : C → Option (Q × K)} {ps : Q → Fin t → Fin n} {k : _ → _ → IOP M C S α} (h : ∀ w c, Cn (k w c) false) (d) : Cn (ask qc ps l k) d := cn_chal (f := .ret) (fun w => cn_read (h w)) d
theorem cn_gad (P : Pn F K Q M C S) (l s g A c d) : Cn (P.gad l s g A c) d := cn_then (fun _ => cn_ask fun _ _ => by
  rw [bt]; refine cn_sr _ _ _ _ fun _ => ?_; rw [bt]; refine cn_sr _ _ _ _ fun _ => ?_; simp only [andThen]; split <;> trivial) d
theorem cn_opw (P : Pn F K Q M C S) : ∀ r L l A c d, Cn (P.opwK r L l A c) d
  | [], _, _, _, _ => cn_then fun _ _ => cn_then (fun _ => cn_ask fun _ _ => (cn_gad ..).map) _
  | _ :: r, _, _, _, _ => cn_then fun _ _ => cn_then (fun _ => cn_ask fun _ _ => (cn_opw P r ..).map) _
theorem cn_opn (Z : NarrowIop F K Q Q' M C S) (e A c l d) : Cn (Z.opnK e A c l) d := cn_then (fun _ _ => cn_then (fun _ => cn_ask fun _ _ => (cn_gad ..).map) true) d
theorem cn_VK (Z : NarrowIop F K Q Q' M C S) (G d) : Cn (Z.VK G) d := fun _ _ _ => cn_then (fun _ _ => (cn_opn ..).map) _
theorem cn_VW (P : Pn F K Q M C S) (r L f d) : Cn (P.VWK r L f) d := fun _ _ => cn_then (fun _ _ => (cn_opw ..).map) _
theorem cn_opu (P : Pn F K Q M C S) (χ) : ∀ r L l V A c d, Cn (P.opu χ r L l V A c) d
  | [], _, _, _, _, _, _ => fun _ => cn_ask (fun _ _ => cn_sr _ _ _ _ fun _ => by split <;> trivial) _
  | _ :: r, _, _, _, _, _, _ => cn_then (fun _ => cn_ask fun _ _ => cn_then (fun _ _ => (cn_opu P χ r ..).map) _) _
theorem cn_PU (P : Pn F K Q M C S) (χ r L f d) : Cn (P.VU χ r L f) d := fun _ _ => cn_then (fun _ => cn_then fun _ _ => (cn_opu ..).map) _
theorem cn_BU (Z : NarrowIop F K Q Q' M C S) (χ r L G d) : Cn (Z.VU χ r L G) d := fun _ _ _ => cn_then (fun _ => cn_then fun _ _ => (cn_opu ..).map) _
end
attribute [local irreducible] Cn NarrowIop.VK Pn.VWK NarrowIop.VU Pn.VU in
theorem cn_Sx (x : Sx) (kl G d) : Cn (x.VN kl G) d := by
  unfold Sx.VN; cases x.un with
  | some w => rw [Option.elim_some, Shw.VU, Shw.VR]; split_ifs; exacts [(cn_VW w.s.pn ..).map, (cn_PU w.pU ..).map, (cn_BU (w.bU _) ..).map]
  | none => rw [Option.elim_none]; cases x with | inl s => rw [Sum.elim_inl, Shp.VU]; exact (cn_VK (s.builtIop _) ..).map | inr w => rw [Sum.elim_inr, Shw.VN]; exact (cn_VW w.s.pn ..).map
theorem cn_VN (R : Rg) (i) : Cn (R.VN i) false := by unfold Rg.VN; split; exacts [cn_Sx .., trivial]
theorem Rg.Ok.sx {R : Rg} (h : R.Ok) {i} (m : i ∈ R.ids) : Sx.ok (R.kl i) (R.sh i) := ⟨(h.2.2 i m).2.1, by unfold Rg.kl; cases R.sh i; exacts [nofun, fun _ _ _ _ => if_neg (by omega)]⟩
variable {α : Type} {N : WholeMessageStep.Lay} {B : Log Wi Cell} {x : N.X} (hc : ¬ sig.Col B)
theorem first {q : IOP _ _ _ α} {u t a c s} (h : N.fmt.Acc B x q u t a) (e : coins t = c :: s) : ∃ v z w, t = v ++ .coin c :: w ∧ N.fmt.Chain B x (u ++ v) z ∧ B (z, c) := by
  induction h with
  | ret => cases e
  | send _ i | commit _ i => obtain ⟨v, z, w, rfl, b⟩ := i e; exact ⟨_ :: v, z, w, rfl, by simpa only [List.append_assoc, List.singleton_append] using b⟩
  | coin a b => cases e; exact ⟨[], _, _, rfl, (List.append_nil _).symm ▸ a, b⟩
  | read _ _ _ i => exact i e
include hc
theorem head {q q' : IOP _ _ _ α} {u i j t t' a a'} (h : N.fmt.Acc B x q u (i :: t) a) (g : N.fmt.Acc B x q' u (j :: t') a') (e : coins (i :: t) = coins (j :: t')) (n : coins (i :: t) ≠ []) : i = j := by
  obtain ⟨c, s, y⟩ := List.exists_cons_of_ne_nil n; obtain ⟨v, z, _, a, b, d⟩ := first h y; obtain ⟨v', z', _, a', b', d'⟩ := first g (e ▸ y)
  cases Sig.uniq hc d d' rfl rfl; cases List.append_cancel_left (N.fmt.chain_uniq hc b b').2; cases v <;> cases a <;> cases a' <;> rfl
theorem quiet {p : IOP (List K) Cell (List K) α} : ∀ {d b u t a}, Cn p d → N.fmt.Acc B x (norm p b) u t a → coins t = [] → d = false ∧ ∀ {b' u' t' a'}, roots u = roots u' → N.fmt.Acc B x (norm p b') u' t' a' → a = a' ∧ t = t' := by
  induction p with
  | ret => intro _ _ _ _ _ c h _; cases h; exact ⟨c, fun _ g => by cases g; exact ⟨rfl, rfl⟩⟩
  | rej => intro _ _ _ _ _ _ h; cases h
  | send _ _ i => exact fun c h e => nomatch (i _ (c _) h e).1
  | commit _ _ i => intro _ _ _ _ _ c h e; cases h with | commit h => exact nomatch (i c h e).1
  | coin => intro _ _ _ _ _ _ h e; cases h; cases e
  | read _ _ _ i => intro _ _ _ _ _ c h e; cases h with | read m o h => exact (i _ (c _) h e).imp_right fun y _ _ _ _ r g => by cases g with | read m' o' g => cases (r ▸ m).symm.trans m'; cases N.fmt.opens_uniq hc o o'; exact y r g
theorem seg1 {p : IOP (List K) Cell (List K) α} {d u t t' a a'} (c : Cn p d) (i : ∀ {b u t t' a a'}, N.fmt.Acc B x (norm p b) u t a → N.fmt.Acc B x (norm p b) u t' a' → coins t = coins t' → a = a' ∧ roots t = roots t')
    (h : N.fmt.Acc B x (ver p) u t a) (g : N.fmt.Acc B x (ver p) u t' a') (e : coins t = coins t') : a = a' ∧ roots t = roots t' := by
  cases id h with | @send _ _ _ _ s _ h' => cases id g with | send g' =>
  by_cases n : coins s = []; obtain ⟨a, rfl⟩ := (quiet hc c h' n).2 (by simp [roots_append, roots]) g'; exact ⟨a, rfl⟩
  cases head hc h g e n; exact (i h' g' e :)
theorem det {p : IOP (List K) Cell (List K) α} : ∀ {d b u t t' a a'}, Cn p d → N.fmt.Acc B x (norm p b) u t a → N.fmt.Acc B x (norm p b) u t' a' → coins t = coins t' → a = a' ∧ roots t = roots t' := by
  induction p with
  | ret => intro _ _ _ _ _ _ _ _ h g _; cases h; cases g; exact ⟨rfl, rfl⟩
  | rej => intro _ _ _ _ _ _ _ _ h; cases h
  | send _ _ i => exact fun c => i _ (c _)
  | commit _ k i => intro _ _ _ _ _ _ _ c h g e; cases id h with | commit h' => cases id g with | commit g' =>
    cases head hc h g e fun n => nomatch (quiet hc (p := k) (d := true) c h' n).1
    exact (i c h' g' e).imp_right (congrArg (_ :: ·))
  | coin _ _ i => intro _ _ _ _ _ _ _ c h g e; cases h with | coin _ _ h => cases g with | coin _ _ g => obtain ⟨rfl, y⟩ := List.cons.inj e; exact (seg1 hc (c _) (i _ (c _)) h g y :)
  | read _ _ _ i => intro _ _ _ _ _ _ _ c h g e; cases h with | read m o h => cases g with | read m' o' g => cases m.symm.trans m'; cases N.fmt.opens_uniq hc o o'; exact i _ (c _) h g e
namespace Rg
variable {R : Rg} {n : Nm} {v v' : Asg}
omit hc in
theorem Named.mem (a : R.Named B n v) : n.id ∈ R.ids := by obtain ⟨_, _, ⟨a, -⟩, -⟩ := a; by_contra m; rw [VN, if_neg m] at a; cases a with | send a => cases a
/-- off collisions the coins of the run fix the table -/
theorem Named.one (h : R.Ok) (a : R.Named B n v) (b : R.Named B n v') : v = v' := by
  have o := h.sx a.mem; obtain ⟨t, y, ⟨a, e⟩, -, -, p⟩ := a; obtain ⟨t', y', ⟨b, e'⟩, -, -, q⟩ := b
  obtain ⟨rfl, r⟩ := seg1 hc (cn_VN R _) (det hc (cn_VN R _)) a b (e.trans e'.symm)
  rw [Fmt.tabs, r] at p; exact Sx.Tb.one o p q
/-- agreement a, dimension, rows, decoding of a column, word y of the table -/
noncomputable def cd (e : List K) (x : Sx) : ℕ × ℕ × ℕ × (List K → ℕ → FF) × ((ℕ → ℕ → FF) → ℕ → FF) := x.un.elim
  (x.elim (fun s => (s.a, 2 ^ s.kk * (2 ^ s.mm * s.H), 2 ^ s.k0 + 1, s.dc e, (s.builtIop fun _ _ _ => false).wd)) fun w => (w.l0.a, w.l0.k, 2 ^ w.l0.R, w.d0, Pn.wd (8 - w.l0.R)))
  fun w => (w.l0.a, w.l0.k, if w.s.rg ∨ w.s.k0 = 7 then (2 ^ w.l0.R, w.d0, Pn.wd (8 - w.l0.R)) else (2 ^ w.s.k0 + 1, w.s.dc e, (w.bU fun _ _ _ => false).wd))
omit hc in
theorem cand {x : Sx} {kl U o} (h : x.Ok) (p : x.Tb kl U o v) : let k := cd o.1.2 x
    0 < k.1 ∧ ∃ m f, Cand HiddenFolds.ptE m k.2.1 k.1 k.2.2.1 (fun x => (U.headD (fun _ => none) x).map k.2.2.2.1) f ∧ ∀ y, k.2.2.2.2 f (y + 256 * x.s.zb) = HiddenFolds.ek (v y) := by
  obtain ⟨e, ⟨s, rfl, o⟩ | ⟨w, rfl, o⟩⟩ | ⟨w, e, o, -, g⟩ | ⟨w, e, o, -, g⟩ := h.cases <;> rw [Sx.Tb, e] at p <;> rw [cd, e]; rotate_right
  · obtain ⟨f, ⟨_, _, p⟩, q⟩ := (if_pos g).mp p; rw [← (Sx.un_s e).1, Option.elim_some, if_pos (.inl g)]
    exact ⟨by have := o.chain; unfold chain at this; split at this <;> exact this.1.1.2.2.1.le, _, f, by have := p.1; rw [show w.s.pn.pK = HiddenFolds.ptE from funext pt_eq, ← List.headD_eq_getD] at this; exact this, q⟩
  · obtain ⟨f, p, q⟩ := p; exact ⟨o.1.1.2.2.1.le, _, f, by have := p.1; rw [NarrowIop.Cd, Shp.pt_builtIop] at this; exact this, q⟩
  · obtain ⟨f, ⟨_, _, p⟩, q⟩ := p
    exact ⟨by have := o.2.1; unfold chain at this; split at this <;> exact this.1.1.2.2.1.le, _, f, by have := p.1; rw [show w.s.pn.pK = HiddenFolds.ptE from funext pt_eq, ← List.headD_eq_getD] at this; exact this, q⟩
  obtain ⟨f, p⟩ := (if_neg g).mp p; refine ⟨by have := o.1; unfold chainU at this; split at this; exacts [this.1.2.2.1.le, this.1.1.2.2.1.le], w.l0.t * 2 ^ w.l0.d, f, ?_⟩
  simp only [← (Sx.un_s e).1, Option.elim_some, eq_false g, false_or]; split_ifs at p ⊢ <;> refine ⟨?_, p.2⟩
  · obtain ⟨_, -, q, -⟩ := p.1; rw [show w.pU.pK = HiddenFolds.ptE from funext pt_eq, ← List.headD_eq_getD] at q; exact q
  · have q := p.1.1; rw [NarrowIop.Cd, show (w.bU _).pt = HiddenFolds.ptE from funext pt_eq, show (w.bU _).kd = w.l0.k by simp [NarrowIop.kd, Pn.k]] at q; exact q
/-- under the first root of the run, the log opens a places or more that lie on the codeword of the named table -/
theorem Named.size (h : R.Ok) (a : R.Named B n v) : ∃ t o z, (R.lay.fmt.Acc B n.id (ver (R.VN n.id)) [] t o ∧ coins t = n.G.map (·.2) ∧ (roots t)[0]? = some z) ∧ let k := cd o.1.2 (R.sh n.id)
    ∃ (f : ℕ → ℕ → FF) (I : Finset ℕ), k.1 ≤ #I ∧ (∀ y, k.2.2.2.2 f (y + 256 * (R.s n.id).zb) = HiddenFolds.ek (v y)) ∧ ∀ X ∈ I, ∃ c, R.lay.Opn B n.id 0 z X c ∧ ∀ j < k.2.2.1, (cmb XP k.2.1 (f j)).eval (HiddenFolds.ptE X) = k.2.2.2.1 c j := by
  have o := (h.2.2 _ a.mem).2.1; obtain ⟨t, y, ⟨a, e⟩, -, -, p⟩ := a
  obtain ⟨k, m, f, ⟨-, c⟩, w⟩ := cand o p
  obtain ⟨X, u⟩ := card_pos.1 (k.trans_le c); unfold Fmt.tabs at c u
  cases r : roots t with
  | nil => rw [r] at u; obtain ⟨_, u, -⟩ := (mf.1 u).2; cases u
  | cons z _ =>
    rw [r] at c; refine ⟨t, y, z, ⟨a, e, by rw [r]; rfl⟩, f, _, c.trans_eq (card_map Fin.valEmbedding).symm, w, fun X q => ?_⟩
    obtain ⟨X, u, rfl⟩ := mem_map.1 q; obtain ⟨_, u, g⟩ := (mf.1 u).2; obtain ⟨c, b, rfl⟩ := Option.map_eq_some_iff.1 u
    exact ⟨c, (R.lay.fmt.tab_iff hc).1 (by rwa [List.mapIdx_cons] at b), g⟩
#print axioms Named.one
#print axioms Named.size
end Rg
end RecursiveGate
