import FeeChannel.MemoBuild
import LedgerRules.StaticEquivalence
/-! The memo on free terms, all sizes, on the payment inputs. Every field but tag and ciphertext is a plaintext xor a pad; a pad names its (A, r) or its note;
    pads under secret keys are opaque, level by level. Ideal KEM: recipes have no Decaps; xor and cuts are outside. -/
namespace LedgerRules.ChainCircuits.PS
open LedgerRules.Priv List
variable {ι : Type} {f : ι → Term} {o : Ops Term} {X : PS Term}
variable (o X) in
structure Ideal : Prop where
  H : o.H = Priv.H
  num : o.num = .num
  enc : ∀ e m, X.enc e m = ([Priv.H 301 (m :: e)], Priv.H 302 (m :: e))
variable (I : Ideal o X) (w : Words f)
include I
theorem pad_inj {r i ks r' i' ks'} (a : r < 8) (b : r' < 8) (e : pad o r i ks = pad o r' i' ks') : r = r' ∧ i = i' ∧ ks = ks' := by
  simp only [pad, I.H, I.num, H_inj, true_and] at e
  have := append_inj' e rfl; simp only [cons.injEq, Term.num.injEq, and_true] at this; exact ⟨by omega, by omega, this.1⟩
include w
theorem pad_opq {r i ks t} (s : Sec f t) (m : t ∈ ks) : Opq f (pad o r i ks) := by rw [pad, I.H]; exact opq_H w s (mem_append_left _ m)
end LedgerRules.ChainCircuits.PS
namespace LedgerRules.ChainCircuits.FeePay
open LedgerRules.Priv List PS
variable {ι : Type} {f : ι → Term} {o : Ops Term} {X : FeePay Term} {k k' s s' A A' au vr : Term} {a a' : AdF Term} {g g' : GoF Term} {p : Nat}
abbrev Pt := Nat × Nat × List Term
variable (o X k s a g A)
def coinM : Term := o.H DomainTagNumber.sm [k, X.fp o g.l.pk g.l.dg, X.cm o g]
def pd (x : Pt) : Term := pad o x.1 x.2.1 x.2.2
/-- pads on the nonce: j, the place under the shared key, the place under ovk -/
def onPl : Pt := (6, 0, [(X.enc a.ek (coinM o X k g)).2, s])
def onN : List Pt := [(2, 0, [a.tagKey, s]), onPl o X k s a g, (2, 0, [k, s])]
def onBox : List Pt := (0, 0, [kn o g.l g.psi, X.cm o g]) :: (range g.bx.2.length).map fun i => (1, i, [kn o g.l g.psi, X.cm o g])
/-- pads on the note: chi; o; pk, dg -/
def onChi : Pt := let c := X.enc a.ek (coinM o X k g); (3, 0, [X.cm o g, c.2, o.H DomainTagNumber.sc c.1])
def onOut : List Pt := [(5, 0, [k, X.cm o g]), (5, 1, [k, X.cm o g])]
def onCm : List Pt := onChi o X k a g :: (4, 0, [g.l.K, X.cm o g]) :: (onOut o X k g ++ onBox o X g)
/-- the head: place under K; record, rest, filler under ck -/
def onA (i : Nat) : Pt := (7, i, [k, A])
def tagN (nu : Nat) : Term := F o (F o k 7 []) 0 [o.num nu]
variable {o X k s a g A}
theorem mask_eq (r ks) (l : List Term) : X.mask o r ks l = zipWith X.xor l (((range l.length).map fun i => ((r, i, ks) : Pt)).map (pd o)) :=
  ext_getElem (by simp [mask]) (by simp [mask, pd])
/-- the bytes of an entry read these pads, the tag, the ciphertext and the plaintexts, nothing else -/
theorem entry_eq : X.fatE o k s a g p = let n := (onN o X k s a g).map (pd o); let b := (onBox o X g).map (pd o)
    ⟨X.tag o a.tagKey (X.cut 8 s), a.j ^^^ X.cut 16 n[0]!, p ^^^ X.cut 2 n[1]!, p ^^^ X.cut 2 n[2]!, X.xor g.l.h (pd o (4, 0, [g.l.K, X.cm o g])),
      X.xor (chi o k (X.fp o g.l.pk g.l.dg)) (pd o (onChi o X k a g)), zipWith X.xor [g.l.pk, g.l.dg] ((onOut o X k g).map (pd o)),
      (g.bx.1 ^^^ X.cut 10 b[0]!, zipWith X.xor g.bx.2 b.tail), (X.enc a.ek (coinM o X k g)).1⟩ := by
  simp only [fatE, box, shut, mask_eq]; rfl
theorem tag_eq {Y : PS Term} {q nu} : (PS.pf o Y q).tag o k nu = Y.un (tagN o k nu) % 2 ^ 64 := rfl
theorem head_eq {P q w c l} : let m := X.want o P au vr q w c l; let A := q.hd.A o; let k := X.ck o vr
    m.rc = (w.toNat + 2 ^ 56 * c.1.v.toNat + 2 ^ 112 * c.2) ^^^ X.cut 16 (pd o (onA k A 0)) ∧ m.rest = X.xor (rest o P au q) (pd o (onA k A 1)) ∧
    ((m.p, m.bx) = (X.cut 2 (pd o (onA k A 2)), X.cut 10 (pd o (onA k A 3)), []) ∨
      ∃ y ∈ l, (m.p, m.bx) = (y.2.1 ^^^ X.cut 2 (pd o (onA y.1.l.K A 0)), X.box o y.1)) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [want]; cases e : l.find? (·.2.2.isRight) with
  | none => exact .inl rfl
  | some y => exact .inr ⟨y, mem_of_find?_eq_some e, rfl⟩
theorem cm_shape : ∀ x ∈ onCm o X k a g, x.1 < 8 ∧ ¬ (x.1 = 2 ∨ x.1 = 6) ∧ x.1 ≠ 7 ∧ x.2.2[if x.1 = 3 then 0 else 1]? = some (X.cm o g) := by
  simp only [onCm, onChi, onOut, onBox, forall_mem_cons, forall_mem_append, forall_mem_map]; simp
theorem n_shape : ∀ x ∈ onN o X k s a g, (x.1 = 2 ∨ x.1 = 6) ∧ x.2.2[1]? = some s := by simp [onN, onPl]
variable (I : Ideal o X.toPS) (w : Words f)
include I
theorem pd_inj {x y : Pt} (a : x.1 < 8) (b : y.1 < 8) (e : pd o x = pd o y) : x = y :=
  let ⟨u, v, t⟩ := pad_inj I a b e; Prod.ext u (Prod.ext v t)
theorem F_inj {r r' xs xs'} (e : F o k r xs = F o k' r' xs') : k = k' ∧ r = r' ∧ xs = xs' := by
  simpa only [F, I.H, I.num, H_inj, true_and, cons.injEq, Term.num.injEq, Int.natCast_inj] using e
/-- a pad of two entries names one nonce, so one (A, r), or one note; the three families are apart -/
theorem meet_N {x y} (u : x ∈ onN o X k s a g) (v : y ∈ onN o X k' s' a' g') (e : pd o x = pd o y) : s = s' := by
  have := pd_inj I (by have := (n_shape _ u).1; omega) (by have := (n_shape _ v).1; omega) e
  exact Option.some.inj ((n_shape _ u).2.symm.trans (this ▸ (n_shape _ v).2))
theorem N_inj {h h' : Hd Term} {r r'} (e : N o h r = N o h' r') : h.A o = h'.A o ∧ r = r' := by
  have := F_inj I e; exact ⟨this.1, by simpa [I.num, Int.natCast_inj] using this.2.2⟩
theorem meet_cm {x y} (u : x ∈ onCm o X k a g) (v : y ∈ onCm o X k' a' g') (e : pd o x = pd o y) : X.cm o g = X.cm o g' :=
  Option.some.inj ((cm_shape _ u).2.2.2.symm.trans (pd_inj I (cm_shape _ u).1 (cm_shape _ v).1 e ▸ (cm_shape _ v).2.2.2))
theorem meet_A {i j} (e : pd o (onA k A i) = pd o (onA k' A' j)) : i = j ∧ k = k' ∧ A = A' := by
  simpa [onA] using pd_inj I (x := onA k A i) (y := onA k' A' j) (by simp [onA]) (by simp [onA]) e
theorem apart {x y i} (u : x ∈ onN o X k s a g') (v : y ∈ onCm o X k' a' g) : pd o x ≠ pd o y ∧ pd o x ≠ pd o (onA s' A i) ∧ pd o y ≠ pd o (onA s' A i) := by
  have n := (n_shape _ u).1; have c := cm_shape _ v
  exact ⟨fun e => c.2.1 (pd_inj I (by omega) c.1 e ▸ n), fun e => by have := pd_inj I (by omega) (by simp [onA]) e; simp [this, onA] at n,
    fun e => c.2.2.1 (pd_inj I c.1 (by simp [onA]) e ▸ rfl)⟩
theorem cm_nodup : ((onCm o X k a g).map (pd o)).Nodup := by
  refine pairwise_map.2 (Pairwise.imp_of_mem (R := fun a b => (a.1, a.2.1) ≠ (b.1, b.2.1)) (fun a b h e => h ?_) ?_)
  · rw [pd_inj I (cm_shape _ a).1 (cm_shape _ b).1 e]
  · simp [onCm, onChi, onOut, onBox, pairwise_map, pairwise_append, or_imp, forall_and]; exact nodup_range
/-- honest keys differ by tag or role: the three nonce pads, and slot against record -/
theorem n_nodup {ik pk j} : ((onN o X (X.ovk o vr) s (X.adr o ik pk j) g).map (pd o)).Nodup := by
  simp [onN, onPl, pd, pad, adr, tagKey, ovk, PS.key, F, I.H, I.num]
include w
theorem pd_opq {x : Pt} {t} (h : Sec f t) (m : t ∈ x.2.2) : Opq f (pd o x) := pad_opq I w h m
theorem F_opq {r xs} (h : Sec f k) : Opq f (F o k r xs) := by rw [F, I.H]; exact opq_H w h (.head _)
theorem F_sec {r xs} (h : Sec f k) (n : ∀ x, f x ≠ F o k r xs) : Sec f (F o k r xs) := (F_opq I w h).sec n
/-- payee (K, address, ik may be known): the payer's copies hide under ovk, the head and all own words under ck, o under its blind though avk is known -/
theorem payee_opq (h : Sec f k) : ∀ x ∈ (2, 0, [k, s]) :: onOut o X k g, Opq f (pd o x) := by
  simp only [onOut, forall_mem_cons]; exact ⟨pd_opq I w h (by simp), pd_opq I w h (by simp), pd_opq I w h (by simp), nofun⟩
theorem head_opq {i} (h : Sec f k) : Opq f (pd o (onA k A i)) := pd_opq I w h (.head _)
theorem o_opq {pk dg} (h : Sec f (X.ck o vr)) (n : ∀ x, f x ≠ X.bl o vr (X.fp o pk dg)) : Opq f (X.lnk o au vr pk dg).h := by
  have : Sec f (X.bl o vr (X.fp o pk dg)) := Opq.sec (by rw [bl, I.H]; exact opq_H w h (.head _)) n
  simp only [lnk, owOf, val]; rw [I.H]; exact opq_H w this (by simp)
theorem box_opq (h : Sec f g.l.K) (n : ∀ x, f x ≠ kn o g.l g.psi) : ∀ x ∈ onBox o X g, Opq f (pd o x) := by
  have := F_sec I w h n
  simp only [onBox, forall_mem_cons, forall_mem_map]; exact ⟨pd_opq I w this (.head _), fun _ _ => pd_opq I w this (.head _)⟩
/-- holder of the full address (tag key, ek, ct known): ovk and K secret; coin, shared key and kn not shown -/
theorem holder_opq (h : Sec f k) (hK : Sec f g.l.K) (n : ∀ x, f x ≠ coinM o X k g ∧ f x ≠ (X.enc a.ek (coinM o X k g)).2 ∧ f x ≠ kn o g.l g.psi) :
    ∀ x ∈ onPl o X k s a g :: onChi o X k a g :: (4, 0, [g.l.K, X.cm o g]) :: (2, 0, [k, s]) :: (onOut o X k g ++ onBox o X g), Opq f (pd o x) := by
  have m : Sec f (coinM o X k g) := Opq.sec (by rw [coinM, I.H]; exact opq_H w h (.head _)) (n · |>.1)
  have c : Sec f (X.enc a.ek (coinM o X k g)).2 := Opq.sec (by rw [I.enc]; exact opq_H w m (.head _)) (n · |>.2.1)
  have q := payee_opq (s := s) (g := g) I w h
  simp only [forall_mem_cons, forall_mem_append] at q ⊢
  exact ⟨pd_opq I w c (.head _), pd_opq I w c (by simp [onChi]), pd_opq I w hK (.head _), q.1, q.2, box_opq I w hK (n · |>.2.2)⟩
/-- the ciphertext is opaque while ovk is secret and the coin is not shown -/
theorem ct_opq (h : Sec f k) (n : ∀ x, f x ≠ coinM o X k g) : ∀ y ∈ (X.enc a.ek (coinM o X k g)).1, Opq f y := by
  have m : Sec f (coinM o X k g) := Opq.sec (by rw [coinM, I.H]; exact opq_H w h (.head _)) n
  rw [I.enc]; exact forall_mem_singleton.2 (opq_H w m (.head _))
/-- chain: tag and j -/
theorem tag_opq {nu} (h : Sec f k) (n : ∀ x, f x ≠ F o k 7 []) : Opq f (tagN o k nu) ∧ Opq f (pd o (2, 0, [k, s])) := ⟨F_opq I w (F_sec I w h n), pd_opq I w h (.head _)⟩
/-- a prover or request reader does not follow the link: with K secret and nk_b or rcm_b of this baton unshown, its mk, so each nf, is opaque -/
theorem next_opq {P : Par} (on : ∀ c, P.off c = false) (h : Sec f g.l.K) {e}
    (n : (∀ x, f x ≠ nkB o g.l (X.cm o g) g.x) ∨ ∀ x, f x ≠ (bat o g.l (X.cm o g) g.x A 0).rcm) (m : ∀ x, f x ≠ X.mkB o P g A) :
    Opq f (nfOf P (val o) (X.mkB o P g A) e) := by
  have : Opq f (X.mkB o P g A) := by
    simp only [mkB, mkOf, u, on, val]; rw [I.H]
    exact n.elim (fun n => opq_H w (F_sec I w h n) (.head _)) fun n => opq_H w (F_sec I w h n) (.tail _ (.tail _ (.head _)))
  simp only [nfOf, val]; rw [I.H]; exact opq_H w (this.sec m) (.head _)
/-- the rows of the recursive design that the coins change: with ck or rest secret a coin of the last cell is opaque; so are its handle, gamma, rk and A while the word below is unshown -/
theorem coin_opq {t i} (h : Sec f (X.ck o vr) ∨ Sec f t) : Opq f (X.coin o vr t i) := by
  rw [coin, F, I.H]; exact h.elim (opq_H w · (.head _)) (opq_H w · (by simp))
theorem cell_opq {P : Par} {t t' i lo hi os} (h : Sec f (X.ck o vr) ∨ Sec f t) (n : ∀ x, f x ≠ X.coin o vr t i) : let al := alOf o P (X.coin o vr t i) lo hi
    Opq f (owOf (val o) au (X.coin o vr t i)) ∧ Opq f al ∧ ((∀ x, f x ≠ al) → Opq f (rkOf (val o) P al os) ∧
      ((∀ x, f x ≠ rkOf (val o) P al os) → Opq f (cellOf (val o) (rkOf (val o) P al os) t'))) := by
  have c := (coin_opq I w h).sec n
  have H {g xs u} (s : Sec f u) (m : u ∈ xs) : Opq f (o.H g xs) := by rw [I.H]; exact opq_H w s m
  have a : Opq f (alOf o P (X.coin o vr t i) lo hi) := H c (.head _)
  exact ⟨H c (.tail _ (.head _)), a, fun u => have r : Opq f (rkOf (val o) P _ os) := H (a.sec u) (.head _); ⟨r, fun v => H (r.sec v) (.head _)⟩⟩
omit I w
example : Ideal ⟨Priv.H, .num, Term.lt⟩ (PS.pf ⟨Priv.H, .num, Term.lt⟩ ⟨2, 1, 2, 2, fun s => [Priv.H 300 [s.1]], fun _ => true,
  fun e m => ([Priv.H 301 (m :: e)], Priv.H 302 (m :: e)), fun _ _ => .nil, fun a b => Priv.H 303 [a, b], fun _ => 0, fun _ _ => true⟩ fun _ => 2).toPS := ⟨rfl, rfl, fun _ _ => rfl⟩
/-- An observer who is shown a mask of the head meets the hypotheses of head_opq. One who is shown the key rebuilds the mask. -/
theorem opq_ex : let m := pd ⟨Priv.H, .num, Term.lt⟩ (onA (.seed 0) (.adv 0) 0)
    Words (fun _ : Unit => m) ∧ Sec (fun _ : Unit => m) (.seed 0) ∧ ¬ Opq (fun _ : Unit => Term.seed 0) m :=
  ⟨fun _ _ _ => nofun, opq_seed.sec fun _ => nofun, fun h => h (.h DomainTagNumber.sx (.cons (.v ()) (.cons (.adv 0) (.cons (.num 7) .nil)))) trivial rfl⟩
#print axioms opq_ex
#print axioms cell_opq
#print axioms entry_eq
#print axioms head_eq
#print axioms meet_cm
#print axioms cm_nodup
#print axioms holder_opq
#print axioms ct_opq
#print axioms next_opq
end LedgerRules.ChainCircuits.FeePay
