import Premises.Found
/-! Notes are not lost, on witnesses, with Scan's trials symbolic. Any functions for the roles of G, en, ch, pd and the KEM. -/
namespace WitnessLedger.Par
variable {W : Type} {P : Par W}
structure Wal (P : Par W) where
  (Vr Pr Lb Ek Dk Ct Ss Txt A1 A2 Iv Sr A3 Ok Eta : Type)
  /-- bl, nk, the word sa of the address string and the key number i from a locator; the eight KEM keys, shared by all addresses; Decaps (total); ss from ss', bound to sa, ct, ek, pk, lb; rcm -/
  adr : Pr → Vr → Lb → P.K × P.K × P.K × Fin 8
  key : Pr → Vr → Fin 8 → Dk × Ek
  dec : Pr → Dk → Ct → Ss
  ss : Pr → Ss → P.K → Ct → Ek → W → Lb → P.K
  ch : P.K → P.K → P.K → ℕ → P.K
  /-- masks invert; fields parse back -/
  m1 : P.K → P.K → ℕ → A1 → A1
  m2 : Pr → Ss → Ek → P.K → ℕ → A2 → A2
  i1 : ∀ s a j x, m1 s a j (m1 s a j x) = x
  i2 : ∀ p s e a j x, m2 p s e a j (m2 p s e a j x) = x
  (vt : ℕ × Txt → A1) (tv : A1 → ℕ × Txt) (lz : Lb → A2) (zl : A2 → Option Lb)
  tv_vt : ∀ z, z.1 < 2 ^ 51 → tv (vt z) = z
  zl_lz : ∀ l, zl (lz l) = some l
  (enc : Pr → A1 × Ct × A2 → P.Ent) (cut : Pr → P.Ent → Option (A1 × Ct × A2))
  cut_enc : ∀ p x, cut p (enc p x) = some x
  /-- all texts read value and text at one place -/
  layout : ∀ p p' e x x', cut p e = some x → cut p' e = some x' → x.1 = x'.1
  /-- change: keys from iv, ok, η, rcm, masks on records and on w -/
  chg : Pr → Vr → Iv → P.K × P.K
  ok : Pr → Vr → Ok
  eta : Iv → ℕ → Sr → Eta
  ch0 : Ok → Eta → P.K
  m3 : Pr → Vr → Iv → Sr → Sr
  m4 : Ok → P.K → Iv → A3 → A3
  i3 : ∀ p v i x, m3 p v i (m3 p v i x) = x
  i4 : ∀ o a i x, m4 o a i (m4 o a i x) = x
  (wz : ℕ → A3) (zw : A3 → Option ℕ)
  zw_wz : ∀ w < 2 ^ 51, zw (wz w) = some w
  (enc0 : Pr → Sr × A3 × Iv → P.Ent) (cut0 : Pr → P.Ent → Option (Sr × A3 × Iv))
  cut_enc0 : ∀ p x, cut0 p (enc0 p x) = some x
  /-- handles -/
  hdl : Pr → Vr → P.Hn → P.K × P.K × P.K
namespace Wal
variable (Z : Wal P) (par : Z.Pr) (kd : W) (vr : Z.Vr)
/-- The trial of key i on output J of a form: it passes with opening o, secret s and text txt. -/
def Pass (i : Fin 8) (f : P.Form) (J : ℕ) (o : P.Opening) (s : P.K) (txt : Z.Txt) : Prop := ∃ e x lb, f.parts[J]? = some e ∧ Z.cut par e = some x ∧
  let ψ := P.al f.sd.as (J / 2); let ek := (Z.key par vr i).2; let s' := Z.dec par (Z.key par vr i).1 x.2.1; let a := Z.adr par vr lb
  Z.zl (Z.m2 par s' ek ψ J x.2.2) = some lb ∧ a.2.2.2 = i ∧ s = Z.ss par s' a.2.2.1 x.2.1 ek (P.pk kd a.1 a.2.1) lb ∧
  Z.tv (Z.m1 s ψ J x.1) = (o.v, txt) ∧ o.v < 2 ^ 51 ∧ o = ⟨kd, a.1, a.2.1, Z.ch s ψ (P.lam e) J, ψ, o.v, J % 2⟩ ∧ f.cms[J]? = some o.cm
/-- Approve built output J from the whole string of lb, with (ct, s') from Encaps. -/
def Paid (r : P.Req) (J : ℕ) (lb : Z.Lb) (ct : Z.Ct) (s' : Z.Ss) (txt : Z.Txt) : Prop :=
  let ψ := P.al r.as (J / 2); let a := Z.adr par vr lb; let ek := (Z.key par vr a.2.2.2).2; let pk := P.pk kd a.1 a.2.1
  let s := Z.ss par s' a.2.2.1 ct ek pk lb; let e := Z.enc par (Z.m1 s ψ J (Z.vt (r.v J, txt)), ct, Z.m2 par s' ek ψ J (Z.lz lb))
  r.parts[J]? = some e ∧ r.ow J = P.h (.ow (Z.ch s ψ (P.lam e) J) pk)
def Pass0 (f : P.Form) (o : P.Opening) (iv : Z.Iv) (w : ℕ) (sr : Z.Sr) : Prop := ∃ e x, f.parts[0]? = some e ∧ Z.cut0 par e = some x ∧ iv = x.2.2 ∧
  let ψ := P.al f.sd.as 0; Z.zw (Z.m4 (Z.ok par vr) ψ iv x.2.1) = some w ∧ sr = Z.m3 par vr iv x.1 ∧ f.fee ≤ w ∧ w < 2 ^ 51 ∧
  o = ⟨kd, (Z.chg par vr iv).1, (Z.chg par vr iv).2, Z.ch0 (Z.ok par vr) (Z.eta iv w sr), ψ, w - f.fee, 0⟩ ∧ f.cm0 = o.cm
def Kept (r : P.Req) (iv : Z.Iv) (sr : Z.Sr) : Prop :=
  r.parts[0]? = some (Z.enc0 par (Z.m3 par vr iv sr, Z.m4 (Z.ok par vr) (P.al r.as 0) iv (Z.wz r.w), iv)) ∧
  r.ow 0 = P.h (.ow (Z.ch0 (Z.ok par vr) (Z.eta iv r.w sr)) (P.pk kd (Z.chg par vr iv).1 (Z.chg par vr iv).2))
def handle (iv : P.Hn) : W := P.h (.ow (Z.hdl par vr iv).2.2 (P.pk kd (Z.hdl par vr iv).1 (Z.hdl par vr iv).2.1))
def PassM (m : P.Mint) (o : P.Opening) : Prop :=
  o = ⟨kd, (Z.hdl par vr m.r).1, (Z.hdl par vr m.r).2.1, (Z.hdl par vr m.r).2.2, P.c32 (P.h m.alc), m.v, m.i % 256⟩ ∧ m.cm = o.cm
variable {Z par kd vr} {V : View P} (nd : ¬ V.Dev) {x z} (hx : x ∈ V.ch) (hz : z ∈ V.lg) (em : P.tid x.f.sd = P.tid z.2.sd) (ok : z.2.Ok)
include nd hx hz em ok
/-- **Payees.** Off Dev and a wrong Decaps the owner's trial passes, at the logged value and text. -/
theorem finds {J lb ct s' txt} (J0 : 0 < J) (lt : J < z.2.n) (h : Z.Paid par kd vr z.2 J lb ct s' txt)
    (hit : Z.dec par (Z.key par vr (Z.adr par vr lb).2.2.2).1 ct = s') :
    ∃ o s, Z.Pass par kd vr (Z.adr par vr lb).2.2.2 x.f J o s txt ∧ o.v = z.2.v J ∧ o.kd = kd := by
  obtain ⟨a, b, -⟩ := View.as_logged nd hx hz em
  have c := View.paid nd hx hz em lt h.2
  rw [Req.made, if_neg J0.ne'] at c
  refine ⟨_, _, ⟨_, _, lb, a ▸ h.1, Z.cut_enc _ _, ?_, rfl, rfl, ?_, ok.vout J, ?_, c⟩, rfl, rfl⟩ <;> simp only [b, hit, Z.i1, Z.i2, Z.zl_lz]
  exact Z.tv_vt _ (ok.vout J)
/-- **Change.** -/
theorem finds0 {iv sr} (h : Z.Kept par kd vr z.2 iv sr) : ∃ o, Z.Pass0 par kd vr x.f o iv z.2.w sr ∧ o.v = z.2.w - x.f.fee ∧ o.kd = kd := by
  obtain ⟨a, b, d, -⟩ := View.as_logged nd hx hz em
  have c := Option.some.inj (View.paid nd hx hz em (lt_of_lt_of_le two_pos ok.two) h.2)
  refine ⟨_, ⟨_, _, a ▸ h.1, Z.cut_enc0 _ _, rfl, ?_, (Z.i3 ..).symm, d.trans ok.cap, ok.wlt, rfl, ?_⟩, rfl, rfl⟩
  · rw [b, Z.i4, Z.zw_wz _ ok.wlt]
  · rw [b]; exact c
omit nd hx hz em ok
theorem findsM {m : P.Mint} (h : m.ow = Z.handle par kd vr m.r) : ∃ o, Z.PassM par kd vr m o ∧ o.v = m.v :=
  ⟨_, ⟨rfl, by rw [Mint.cm, Mint.call, h]; rfl⟩, rfl⟩
variable {par' kd' vr'} {f : P.Form} {o o' : P.Opening} {C} (nc : NC P C) (c : o.calls ⊆ C) (c' : o'.calls ⊆ C)
include nc c c'
/-- Two passes at one output, under any accounts, keys and texts, credit one note and one text. -/
theorem one {i i' J s s' t t'} (h : Z.Pass par kd vr i f J o s t) (h' : Z.Pass par' kd' vr' i' f J o' s' t')
    (inj : ∀ e ∈ f.parts[J]?, TapeTheorems.NoColl (fun x => Z.ch x (P.al f.sd.as (J / 2)) (P.lam e) J) [s, s']) :
    o = o' ∧ t = t' := by
  obtain ⟨e, x, _, a1, a2, -, -, -, a3, -, a4, a5⟩ := h
  obtain ⟨e', x', _, b1, b2, -, -, -, b3, -, b4, b5⟩ := h'
  obtain rfl := Option.some.inj (a1.symm.trans b1)
  obtain rfl := opening_eq nc c c' (Option.some.inj (a5.symm.trans b5))
  obtain rfl := inj _ a1 _ (.head _) _ (.tail _ (.head _)) ((congrArg (·.rcm) a4).symm.trans (congrArg (·.rcm) b4))
  rw [Z.layout _ _ _ _ _ a2 b2, b3] at a3
  exact ⟨rfl, (Prod.mk.inj a3).2.symm⟩
theorem one0 {iv iv' w w' sr sr'} (h : Z.Pass0 par kd vr f o iv w sr) (h' : Z.Pass0 par' kd' vr' f o' iv' w' sr')
    (ch : TapeTheorems.NoColl (fun x : Z.Ok × Z.Eta => Z.ch0 x.1 x.2) [(Z.ok par vr, Z.eta iv w sr), (Z.ok par' vr', Z.eta iv' w' sr')])
    (en : TapeTheorems.NoColl (fun x : Z.Iv × ℕ × Z.Sr => Z.eta x.1 x.2.1 x.2.2) [(iv, w, sr), (iv', w', sr')]) : o = o' ∧ sr = sr' := by
  obtain ⟨_, _, -, -, -, -, -, -, -, a4, a5⟩ := h
  obtain ⟨_, _, -, -, -, -, -, -, -, b4, b5⟩ := h'
  obtain rfl := opening_eq nc c c' (a5.symm.trans b5)
  have a := ch _ (.head _) _ (.tail _ (.head _)) ((congrArg (·.rcm) a4).symm.trans (congrArg (·.rcm) b4))
  exact ⟨rfl, congrArg (·.2.2) (en _ (.head _) _ (.tail _ (.head _)) (congrArg (·.2) a))⟩
theorem oneM {m} (h : Z.PassM par kd vr m o) (h' : Z.PassM par' kd' vr' m o') : o = o' := opening_eq nc c c' (h.2.symm.trans h'.2)
end Wal
end WitnessLedger.Par
#print axioms WitnessLedger.Par.Wal.finds
#print axioms WitnessLedger.Par.Wal.finds0
#print axioms WitnessLedger.Par.Wal.findsM
#print axioms WitnessLedger.Par.Wal.one
#print axioms WitnessLedger.Par.Wal.one0
#print axioms WitnessLedger.Par.Wal.oneM
