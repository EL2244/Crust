import SymbolicModel
/-! Freshness as disjointness: every released field except a real nf names (r, cell, field). -/
namespace WalletSymbolic
open Tm

def adId : Tm → Option (Tm × Nat × Nat)
  | h .ad (_ ⊗ h .non (r ⊗ num i) ⊗ num j) => some (r, i, j)
  | _ => none
def kId : Tm → Option (Tm × Nat × Nat)
  | h .own (_ ⊗ a) => adId a
  | h .note (_ ⊗ a ⊗ _) => adId a
  | _ => none
def tg (n : Nat) (o : Option (Tm × Nat × Nat)) : Option (Nat × Tm × Nat × Nat) := o.map (fun x => (n, x))
def hId : Tag → Tm → Option (Nat × Tm × Nat × Nat)
  | .nf, _ ⊗ h .drcm (_ ⊗ _ ⊗ h .non (r ⊗ num i) ⊗ num j) ⊗ _ => some (0, r, i, j)
  | .cm, _ ⊗ _ ⊗ h .rcm (k ⊗ _) ⊗ _ => tg 1 (kId k)
  | .non, r ⊗ num i => some (2, r, i, 0)
  | .flc, r ⊗ num i => some (4, r, i, 1)
  | .flo, r ⊗ num i => some (5, r, i, 1)
  | .mu, _ ⊗ a ⊗ _ => tg 7 (adId a)
  | .note, _ ⊗ a ⊗ _ => tg 8 (adId a)
  | .rcm, k ⊗ _ => tg 9 (kId k)
  | .pk, _ ⊗ h .blo (k ⊗ _) => tg 10 (kId k)
  | .drho, _ ⊗ _ ⊗ h .non (r ⊗ num i) ⊗ num j => some (11, r, i, j)
  | .drcm, _ ⊗ _ ⊗ h .non (r ⊗ num i) ⊗ num j => some (12, r, i, j)
  | .dbl, _ ⊗ _ ⊗ h .non (r ⊗ num i) ⊗ num j => some (13, r, i, j)
  | _, _ => none
def pId : Tm → Option (Nat × Tm × Nat × Nat)
  | h .pad (k ⊗ _) => tg 3 (kId k)
  | h .out (_ ⊗ a ⊗ _) => tg 5 (adId a)
  | _ => none
/-- proof device (not an attacker capability): reads off the coins a term was built from -/
def idOf : Tm → Option (Nat × Tm × Nat × Nat)
  | h t x => hId t x
  | msk _ p => pId p
  | siv (h .mem k) _ => tg 6 (kId k)
  | enc _ _ _ (_ ⊗ a) => tg 4 (adId a)
  | _ => none
def Fld.code : Fld → Nat × Nat
  | .nf0 => (0,0) | .nf1 => (0,1) | .cm0 => (1,0) | .cm1 => (1,1) | .N => (2,0)
  | .hdr0 => (3,0) | .hdr1 => (3,1) | .c => (4,1) | .out => (5,1) | .mem => (6,1)
theorem Fld.code_inj {f g : Fld} (e : f.code = g.code) : f = g := by cases f <;> cases g <;> simp_all [Fld.code]
/-- the field is the nullifier of a real input -/
def Plan.real (p : Plan) : Fld → Bool
  | .nf0 => p.i0.isSome
  | .nf1 => p.i1.isSome
  | _ => false
theorem id_fld (p : Plan) (r : Tm) (i : Nat) (f : Fld) :
    idOf (p.fld r i f) = if p.real f then none else some (f.code.1, r, i, f.code.2) := by
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  cases f
  case nf0 => cases i0 <;> rfl
  case nf1 => cases i1 <;> rfl
  all_goals (cases o1 <;> rfl)

/-- A field that is not a real nf equals a field of any build only at the same coins, cell and position. -/
theorem fresh {p q : Plan} {r s : Tm} {i j : Nat} {f g : Fld} (hf : p.real f = false)
    (e : p.fld r i f = q.fld s j g) : r = s ∧ i = j ∧ f = g ∧ q.real g = false := by
  have a := id_fld p r i f
  rw [e, id_fld, hf] at a
  cases hq : q.real g <;> simp [hq] at a
  obtain ⟨a, b, c, d⟩ := a
  exact ⟨b.symm, c.symm, Fld.code_inj (Prod.ext a.symm d.symm), rfl⟩

/-- Distinct (z, hk, V): the two builds share nothing but real nullifiers, whatever the accounts, payees and inputs. -/
theorem disjoint {p q : Plan} {z hk V z' hk' V' : Tm} {i j : Nat} {f g : Fld}
    (ne : ¬ (z = z' ∧ hk = hk' ∧ V = V'))
    (e : p.fld (hedgedSalt z hk V) i f = q.fld (hedgedSalt z' hk' V') j g) : p.real f = true ∧ q.real g = true := by
  cases hp : p.real f
  · exact absurd (by simpa [hedgedSalt] using (fresh hp e).1) ne
  · cases hq : q.real g
    · have := (fresh hq e.symm).2.2.2; simp_all
    · exact ⟨rfl, rfl⟩

/-- a shared real nf is the same note of the same account -/
theorem real_nf_inj {n m : Real} {A B : Acct} (e : n.nf A = m.nf B) : n = m ∧ A = B := by
  cases n; cases m; cases A; cases B
  simp [Real.nf, nfOf, rcmOf, lamOf, Acct.nk, Acct.vs, Acct.Z] at e
  simp_all

/-- a pad is never used on two plaintexts, with any coins (justifies modelling xor as a free mask) -/
theorem hdr_pad_once {k pk v rho k' pk' v' rho' : Tm}
    (e : padOf k (cmOf k pk v rho) = padOf k' (cmOf k' pk' v' rho')) : hdrOf k pk v rho = hdrOf k' pk' v' rho' := by
  simp [padOf, cmOf, cmRaw] at e; simp [hdrOf, e]
theorem out_pad_once {o ad fs v rho o' ad' fs' v' rho' : Tm} {A A' : Addr}
    (e : opad o ad (cmOf (kPay o A ad fs) A.pk v rho) fs = opad o' ad' (cmOf (kPay o' A' ad' fs') A'.pk v' rho') fs') :
    A.adr = A'.adr := by
  simp [opad, cmOf, cmRaw, rcmOf, kPay, kNote, muOf] at e; simp [e]

variable [Sc]
/-- sanity: a retry on one real input with new z shares nf0 and nothing else -/
def exP : Plan := ⟨acct 0, acct 0, some ⟨nm 1, nm 2, num 9, nm 3, num 0⟩, none, acct 0, acct 0, num 4,
  .pay ((acct 1).addr (nm 4)) (num 5) (num 0) true⟩
example : exP.fld (hedgedSalt (nm 7) (hkOf 0) (num 0)) 0 .nf0 = exP.fld (hedgedSalt (nm 8) (hkOf 0) (num 0)) 0 .nf0 := rfl
example : exP.fld (hedgedSalt (nm 7) (hkOf 0) (num 0)) 0 .cm0 ≠ exP.fld (hedgedSalt (nm 8) (hkOf 0) (num 0)) 0 .cm0 :=
  fun e => by have := (disjoint (by simp) e).1; simp [Plan.real] at this
/-- negative: delete N from the label; the change commitment of a retry repeats for all coins -/
def cm0NoN (p : Plan) (r : Tm) (i : Nat) : Tm :=
  let ad := adOf (p.nf0 r i) (num 0) 0
  cmOf (kOwn p.b0.chg ad) (pkOwn p.b0.chg p.b0.ow ad) p.v0 (p.nf0 r i)
theorem noN_repeats (r s : Tm) : cm0NoN exP r 0 = cm0NoN exP s 0 := rfl
end WalletSymbolic
