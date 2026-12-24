import Proofs.Names
import Proofs.ByteSwap
import LedgerSpec.TickHistory
/-! The epoch history from calls. -/
namespace PrimeDesign.CircuitLink.FileCalls
variable {E : Env} {C : Ev → Prop} {c : Cfg}
theorem path_mod {t x i n} : ∀ {s : List W}, s.length ≤ n → path t x (i % 2 ^ n) s = path t x i s
  | [], _ => rfl
  | _ :: s, h => by simp only [path, path_mod (Nat.le_of_succ_le h), Nat.testBit_mod_two_pow, show s.length < n from h, decide_true, Bool.true_and]
theorem lift_of {a r b m i} {s : List W} (hs : s.length = c.dj) (h0 : Hs E C .em [] m) (ne : a ≠ m) (h1 : Ok E C (path .ys a i s) r) (h2 : Hs E C .zb [r] b) :
    Ok E C ((histFile c).lift none (.lift ⟨i % 2 ^ c.dj, s⟩) a) b := ok_bind.mpr ⟨r, ok_bind.mpr ⟨m, ok_h.mpr h0, ok_bind.mpr ⟨(),
      ok_need.mpr ⟨hs, Nat.mod_lt _ (Nat.two_pow_pos _), ne⟩, by rw [path_mod (Nat.le_of_eq hs)]; exact h1⟩⟩, ok_h.mpr h2⟩
theorem shut_of {a e f lo b} (he : e ≤ c.emax) (h : Hs E C .ez [a, num e, f, lo] b) : Ok E C (FileHist.shut c a e f lo) b := ok_bind.mpr ⟨(), ok_need.mpr he, ok_h.mpr h⟩
/-- The file of epoch e, with root r, lies between lo and hi. -/
def Ep (E : Env) (C : Ev → Prop) (e : Nat) (lo r hi : W) : Prop := ∃ fin u, Hs E C .ez [fin, num e, r, lo] u ∧ Hs E C .ep [u, num (e + 1)] hi
def Lf (E : Env) (C : Ev → Prop) (z z' r : W) : Prop := ∃ l i s, List.length s ≤ 64 ∧ Hs E C .yl [z, z'] l ∧ Ok E C (path .yf l i s) r
theorem look_of {ab : Bool} {e lo r hi z z' x} (he : e < c.emax) (h1 : Ep E C e lo r hi) (h2 : Lf E C z z' r) (h3 : if ab then z < swap x ∧ swap x < z' else swap x = z ∧ x ≠ 0) :
    ∃ w, Ok E C (FileHist.look c ab none w x) ⟨e, lo, hi⟩ :=
  let ⟨fin, _, k1, k2⟩ := h1; let ⟨_, i, s, k3, k4, k5⟩ := h2
  ⟨.gap e fin lo z z' ⟨i, s⟩, ok_bind.mpr ⟨(), ok_need.mpr ⟨he, k3, h3⟩, ok_bind.mpr ⟨_, ok_h.mpr k4, ok_bind.mpr ⟨_, k5,
    ok_bind.mpr ⟨_, shut_of (Nat.le_of_lt he) k1, ok_bind.mpr ⟨_, ok_h.mpr k2, ok_pure.mpr rfl⟩⟩⟩⟩⟩⟩
theorem gap_ne {z x : W} (h : z < swap x) : x ≠ 0 := fun e => by rw [e, swap_zero] at h; exact absurd h (by simp)
end PrimeDesign.CircuitLink.FileCalls
